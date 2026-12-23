//! Ergonomic auto-fixable lints and capability-narrowing checks:
//!
//! - [`Rule::IoRef`] (`blaze::io_ref`): rejects borrowed `&Io` / `&mut Io` / `&bstd::io::Io`
//!   parameters and fields so code asks only for the narrow capability it uses (`&Out`, `&Fs`,
//!   `&Clock`, `&Host`, `&Args`, `CxSpawn`, ...).
//! - [`Rule::UnusedImport`] (`blaze::unused_import`): detects unreferenced private `use` bindings
//!   and emits mechanical fixes that delete dead `use` lines, prune unused items from braced
//!   groups, and collapse single-item braces (`use a::{X, Y};` -> `use a::Y;`, `use a::{X};` ->
//!   `use a::X;`, `use a::{self, X};` -> `use a;`).
//! - [`Rule::UnusedMut`] (`blaze::unused_mut`): detects `let mut x = ...;` and `fn f(mut x: T)`
//!   bindings that are never mutated in their scope and emits a mechanical fix removing `mut `.

use blaze_own::{Alloc, AllocFailure, DropWith, Refused, replace_linear};
use blaze_own::cap::{BTreeMap, BTreeSet, Vec};

use crate::engine::{Cand, K, Pass, Plan, Tok};
use crate::loop_tokens::{is_double_colon, is_ident, is_pipe, is_punct, match_delim, text_slice, tok_str};
use crate::sequences::{W_AS, W_IF, W_LET, W_MATCH, W_MUT, W_PUB, W_REF, W_ROOT, W_STD_VEC, W_TYPE, W_USE, W_VEC, W_WHILE};
use crate::{Arg, Rule, Run, Span, Template};

/// Maximum entries in one single-level braced `use` group analyzed without heap allocation.
const MAX_USE_GROUP: usize = 64;

#[derive(Clone, Copy)]
struct UseEntry {
    /// Trimmed span of the entry (`Missing`, `Missing as M`, or `self`).
    text: Span,
    /// Span of the bound identifier in `text` (used for diagnostics and matching).
    name: Span,
    /// Entry is `self` (binds the module segment right before `::{`).
    is_self: bool,
    /// Entry is `... as _` (anonymous trait-in-scope import; never unused).
    is_anon: bool,
    /// Whether the bound name is referenced in the enclosing scope outside this `use`.
    used: bool,
}

impl UseEntry {
    const EMPTY: UseEntry = UseEntry {
        text: Span { start: 0, end: 0 },
        name: Span { start: 0, end: 0 },
        is_self: false,
        is_anon: false,
        used: false,
    };
}

pub(crate) struct IoRefs {
    local_io: bool,
    in_use: bool,
    skip_until: usize,
    bare: Vec<Span>,
}

impl IoRefs {
    pub(crate) const fn new() -> Self {
        Self { local_io: false, in_use: false, skip_until: 0, bare: Vec::new() }
    }

    pub(crate) fn free(self) using alloc: Alloc<'_> {
        self.bare.free();
    }
}

#[derive(Default)]
pub(crate) struct ParallelVecs {
    attr_end: usize,
    header_angle: Option<u32>,
    body: Option<VecFields>,
    local: Option<VecLocal>,
    local_run: VecRun,
}

#[derive(Default)]
struct VecRun {
    start: u32,
    end: u32,
    count: u32,
}

struct VecFields {
    run: VecRun,
    field: Option<VecField>,
}

struct VecField {
    start: u32,
    end: u32,
    after_vis: usize,
    vec: bool,
    depth: u32,
    angle: u32,
}

struct VecLocal {
    start: u32,
    typed_vec: bool,
    is_vec: bool,
    depth: u32,
}

fn path_is_vec(toks: &[Tok], text: &str, mut at: usize) -> bool {
    if is_double_colon(toks, at) {
        at += 2;
    }
    let mut is_vec = false;
    while let Some(&tok) = toks.get(at).filter(|t| t.k == K::Ident) {
        is_vec = matches!(tok.word(), W_VEC | W_STD_VEC);
        at += 1;
        if !is_double_colon(toks, at)
            || is_vec && toks.get(at + 2).is_some_and(|t| {
                t.k == K::Ident && tok_str(text, *t).bytes().next().is_some_and(|b| b.is_ascii_lowercase())
            })
        {
            break;
        }
        at += 2;
    }
    is_vec
}

pub(crate) struct Imports<'u> {
    top_level: bool,
    attr_end: usize,
    ref_use: bool,
    ref_first: bool,
    prefixed_until: usize,
    last_dispatch: Option<usize>,
    aliases: Option<BTreeSet<&'u str>>,
    last_hole: Option<usize>,
    current: Option<UseTree>,
    completed: Vec<UseTree>,
    references: BTreeMap<(&'u str, usize), ()>,
}

struct UseTree {
    start: usize,
    scope_start: usize,
    scope_end: usize,
    semi: usize,
    glob_or_complex: bool,
    group_depth: usize,
    brace: Option<usize>,
    entry_start: usize,
    entries: [UseEntry; MAX_USE_GROUP],
    entry_count: usize,
}

impl<'u> Imports<'u> {
    pub(crate) const fn new(top_level: bool) -> Self {
        Self {
            top_level, attr_end: 0, ref_use: false, ref_first: false, prefixed_until: 0,
            last_dispatch: None, aliases: None, last_hole: None,
            current: None, completed: Vec::new(), references: BTreeMap::new(),
        }
    }

    pub(crate) fn free(self) using alloc: Alloc<'_> {
        self.completed.free();
        self.references.free();
        if let Some(aliases) = self.aliases {
            aliases.free();
        }
    }

    fn used(&self, tree: &UseTree, name: &'u str, original: &str) -> bool {
        // A trait can be imported as a lowercase alias (`Ext as ext`).
        // Ordinary lowercase functions still need an explicit reference.
        let trait_like = name.chars().next().is_some_and(char::is_uppercase)
            || original.trim_start_matches("r#").chars().next().is_some_and(char::is_uppercase);
        (trait_like && self.last_dispatch.is_some_and(|at| at >= tree.scope_start))
            || self.references.range((name, tree.scope_start)..(name, tree.start)).next().is_some()
            || self.references.range((name, tree.semi + 1)..(name, tree.scope_end)).next().is_some()
    }
}

fn attr_end(toks: &[Tok], matches: &[u32], i: usize, tok: Tok) -> Option<usize> {
    if !is_punct(tok, b'#') {
        return None;
    }
    let open = if toks.get(i + 1).is_some_and(|t| is_punct(*t, b'!')) { i + 2 } else { i + 1 };
    if !toks.get(open).is_some_and(|t| is_punct(*t, b'[')) {
        return None;
    }
    match_delim(matches, open).map(|close| close + 1)
}

/// Checks if the token at `start` is immediately preceded by any attribute `#[...]` containing
/// one of `skip_words` (e.g. `cfg`, `allow`, `expect`).
fn has_leading_attr(text: &str, toks: &[Tok], match_pos: &[u32], start: usize, skip_words: &[&str]) -> bool {
    // Bound the per-token lookup. Decline the fix if a caller exceeds it.
    if skip_words.len() > 5 {
        return true;
    }
    let mut cur = start;
    // Walk backwards over contiguous outer attributes `#[...]`.
    // Bounded: `cur` strictly decreases on every iteration.
    while cur > 0 {
        let prev = cur - 1;
        let Some(t) = toks.get(prev) else { break };
        if !is_punct(*t, b']') {
            break;
        }
        let Some(open_idx) = match_delim(match_pos, prev) else { break };
        // Must be preceded by `#` (and not `#!`).
        let is_outer_attr = open_idx > 0 && toks.get(open_idx - 1).is_some_and(|p| is_punct(*p, b'#'));
        if !is_outer_attr {
            break;
        }
        // Scan inside `[...]` for any skip word.
        let mut k = open_idx + 1;
        while k < prev {
            if let Some(tok) = toks.get(k) {
                if tok.k == K::Ident {
                    let word = tok_str(text, *tok);
                    if skip_words.contains(&word) {
                        return true;
                    }
                }
            }
            k += 1;
        }
        cur = open_idx - 1;
    }
    false
}

/// Computes a clean line deletion span for a statement spanning `stmt_start..stmt_end`:
/// if only horizontal whitespace precedes `stmt_start` on its line and only horizontal whitespace
/// plus `\n` (or `\r\n`) follows `stmt_end`, deletes the whole line including its newline.
fn line_delete_span(bytes: &[u8], stmt_start: u32, stmt_end: u32) -> Span {
    let start = usize::try_from(stmt_start).unwrap_or(0);
    let end = usize::try_from(stmt_end).unwrap_or(0);
    // Scan backwards to start of line.
    let mut ls = start;
    while ls > 0 {
        let b = bytes.get(ls - 1).copied().unwrap_or(b'\n');
        if b == b' ' || b == b'\t' {
            ls -= 1;
        } else {
            break;
        }
    }
    let at_line_start = ls == 0 || bytes.get(ls - 1).copied() == Some(b'\n');
    // Scan forwards to end of line.
    let mut le = end;
    while let Some(&b) = bytes.get(le) {
        if b == b' ' || b == b'\t' {
            le += 1;
        } else {
            break;
        }
    }
    let at_line_end = match bytes.get(le).copied() {
        Some(b'\n') => {
            le += 1;
            true
        }
        Some(b'\r') if bytes.get(le + 1).copied() == Some(b'\n') => {
            le += 2;
            true
        }
        None => true,
        Some(_) => false,
    };
    if at_line_start && at_line_end {
        let s = u32::try_from(ls).unwrap_or(stmt_start);
        let e = u32::try_from(le).unwrap_or(stmt_end);
        Span::new(s, e)
    } else {
        Span::new(stmt_start, stmt_end)
    }
}


/// Checks if a `use` at `u` is preceded by `pub` or `pub(...)`.
fn is_pub_use(toks: &[Tok], match_pos: &[u32], u: usize) -> bool {
    if u == 0 {
        return false;
    }
    let Some(prev) = toks.get(u - 1) else { return false };
    if prev.word() == W_PUB {
        return true;
    }
    // `pub(crate) use`, `pub(super) use`, `pub(in ...) use`
    if is_punct(*prev, b')') {
        let Some(open) = match_delim(match_pos, u - 1) else { return false };
        return open > 0 && toks.get(open - 1).is_some_and(|p| p.word() == W_PUB);
    }
    false
}

/// Checks whether a token immediately following an identifier is an assignment or compound
/// assignment (`=`, `+=`, `-=`, `*=`, `/=`, `%=`, `&=`, `|=`, `^=`, `<<=`, `>>=`), excluding
/// `==` and `=>`.
fn is_assign_after(toks: &[Tok], ident_idx: usize) -> bool {
    let Some(t1) = toks.get(ident_idx + 1) else { return false };
    if is_punct(*t1, b'=') {
        // Reject `==` and `=>`.
        let next_same_op = toks
            .get(ident_idx + 2)
            .is_some_and(|t2| t1.end == t2.start && (is_punct(*t2, b'=') || is_punct(*t2, b'>')));
        return !next_same_op;
    }
    // Single-char compound ops: `+=`, `-=`, `*=`, `/=`, `%=`, `&=`, `|=`, `^=`.
    if let K::P(ch) = t1.k {
        if matches!(ch, b'+' | b'-' | b'*' | b'/' | b'%' | b'&' | b'|' | b'^') {
            if let Some(t2) = toks.get(ident_idx + 2) {
                return t1.end == t2.start && is_punct(*t2, b'=');
            }
        }
        // Shift compound ops: `<<=`, `>>=`.
        if matches!(ch, b'<' | b'>') {
            if let (Some(t2), Some(t3)) = (toks.get(ident_idx + 2), toks.get(ident_idx + 3)) {
                return t1.end == t2.start && t2.end == t3.start && is_punct(*t2, ch) && is_punct(*t3, b'=');
            }
        }
    }
    false
}

/// A conditional binding only lives in the branch. Its body can mutate the binding,
/// and a binding of the same name outside the branch remains visible afterwards.
fn conditional_let(toks: &[Tok], i: usize) -> bool {
    i > 0 && (matches!(toks[i - 1].word(), W_IF | W_WHILE) || is_punct(toks[i - 1], b'&'))
}

/// A by-value `mut` binding, guard or arm body does not borrow the matched place.
fn match_borrows(view: &crate::rules::View<'_, '_>, open: usize) -> bool {
    let mut borrowed = false;
    crate::rules::capability_shadowed::each_arm_at_open(view, open, |from, to, _| {
        borrowed |= (from..to.saturating_sub(1)).any(|i| {
            view.toks[i].word() == W_REF && view.toks[i + 1].word() == W_MUT
        });
    });
    borrowed
}

/// A pattern can borrow the scrutinee even when no arm writes its name.
/// Check whole parenthesized places as well as bare identifiers. The reverse
/// scans start at distinct equals signs and stop at the previous one.
fn pattern_borrow(view: &crate::rules::View<'_, '_>, start: usize, end: usize) -> bool {
    let toks = view.toks;
    let Some(before) = start.checked_sub(1) else { return false };
    if toks[before].word() == W_MATCH {
        return toks.get(end + 1).is_some_and(|t| is_punct(*t, b'{'))
            && match_borrows(view, end + 1);
    }
    if !is_punct(toks[before], b'=') {
        return false;
    }
    for i in (0..before).rev() {
        let t = toks[i];
        if t.word() == W_LET || matches!(t.k, K::P(b'=' | b';')) {
            break;
        }
        if t.word() == W_REF && toks[i + 1].word() == W_MUT {
            return true;
        }
    }
    false
}

/// The next statement boundary at one delimiter depth, read right to left.
#[derive(Clone, Copy)]
struct Statement {
    end: usize,
    semi: Option<usize>,
    eq: Option<usize>,
    may_write: bool,
}

/// Index potential writes by spelling and position. A simple shadow cuts off
/// only queries in its own block, after evaluating its initializer.
pub(crate) struct Mutations<'u> {
    writes: BTreeMap<(&'u str, usize), ()>,
    bindings: BTreeMap<(usize, &'u str, usize), Statement>,
}

impl<'u> Mutations<'u> {
    pub(crate) fn new(
        view: &crate::rules::View<'u, '_>, refused: &mut Option<AllocFailure>,
    ) -> Self using alloc: Alloc<'_> {
        let (text, toks, matches) = (view.text, view.toks, view.match_pos);
        let mut facts = Self { writes: BTreeMap::new(), bindings: BTreeMap::new() };
        let mut stack = Vec::new();
        let mut stmt = Statement { end: toks.len(), semi: None, eq: None, may_write: false };
        for (i, &tok) in toks.iter().enumerate().rev() {
            match tok.k {
                K::P(b'}' | b')' | b']') => {
                    if let Some(open) = match_delim(matches, i) {
                        if let Err(Refused { why, .. }) = stack.try_push(stmt) {
                            refused.get_or_insert(why);
                            break;
                        }
                        let in_macro = open >= 2
                            && is_punct(toks[open - 1], b'!')
                            && matches!(toks[open - 2].k, K::Ident | K::Raw);
                        // Grouping preserves a place. A call's result in `read(x).field` does not.
                        let prev = open.checked_sub(1).and_then(|p| toks.get(p));
                        let grouped = is_punct(tok, b')') && !prev.is_some_and(|p| {
                            matches!(p.k, K::Ident | K::Raw | K::P(b')' | b']')) && p.word() != W_MUT
                        });
                        let may_write = stmt.may_write || in_macro
                            || pattern_borrow(view, open, i)
                            || (is_assign_after(toks, i) && !prev.is_some_and(|p| p.word() == W_LET))
                            || (grouped && (prev.is_some_and(|p| p.word() == W_MUT)
                                || toks.get(i + 1).is_some_and(|t| matches!(t.k, K::P(b'.' | b'[' | b'(')))));
                        stmt = Statement { end: i, semi: None, eq: None, may_write };
                    }
                }
                K::P(b'{' | b'(' | b'[') => {
                    if match_delim(matches, i).is_some() {
                        if let Some(outer) = stack.pop() {
                            stmt = outer;
                        }
                    }
                }
                K::P(b';') => {
                    stmt.semi = Some(i);
                    stmt.eq = None;
                }
                K::P(b'=') => stmt.eq = Some(i),
                K::Ident | K::Raw => {
                    if tok.word() == W_LET && !conditional_let(toks, i) {
                        let pat = if toks.get(i + 1).is_some_and(|t| t.word() == W_MUT) { i + 2 } else { i + 1 };
                        if let Some(&name) = toks.get(pat) {
                            if name.k == K::Ident && toks.get(pat + 1).is_some_and(|t| matches!(t.k, K::P(b'=' | b':'))) {
                                let key = (stmt.end, tok_str(text, name), i);
                                if let Err(Refused { why, .. }) = facts.bindings.try_insert(key, stmt) {
                                    refused.get_or_insert(why);
                                    break;
                                }
                            }
                        }
                    }
                    let label = toks.get(i + 1).is_some_and(|t| is_punct(*t, b':')) && !is_double_colon(toks, i + 1);
                    let borrowed = i > 0 && (toks[i - 1].word() == W_MUT || is_punct(toks[i - 1], b'*'));
                    // A postfix match reads its scrutinee. A bare pipe target
                    // can be a FnMut even without explicit call parentheses.
                    let match_write = |keyword: usize| {
                        toks.get(keyword).filter(|t| t.word() == W_MATCH)?;
                        toks.get(keyword + 1).filter(|t| is_punct(**t, b'{'))?;
                        Some(match_borrows(view, keyword + 1))
                    };
                    let piped = i.checked_sub(2).is_some_and(|bar| is_pipe(toks, bar));
                    let accessed = piped || toks.get(i + 1).is_some_and(|t| match t.k {
                        K::P(b'[' | b'(') => true,
                        K::P(b'.') => match_write(i + 2).unwrap_or(true),
                        K::P(b'|') => is_pipe(toks, i + 1)
                            && match_write(i + 3) == Some(true),
                        K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => false,
                    });
                    if !tok.after_dot() && !tok.after_colons() && !label
                        && (stmt.may_write || borrowed || accessed || is_assign_after(toks, i)
                            || pattern_borrow(view, i, i))
                    {
                        let spelling = tok_str(text, tok);
                        let name = if tok.k == K::Raw { spelling.get(2..).unwrap_or(spelling) } else { spelling };
                        if let Err(Refused { why, .. }) = facts.writes.try_insert((name, i), ()) {
                            refused.get_or_insert(why);
                            break;
                        }
                    }
                }
                K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
            }
        }
        stack.free();
        facts
    }

    pub(crate) fn free(self) using alloc: Alloc<'_> {
        self.writes.free();
        self.bindings.free();
    }

    fn may_mutate(&self, name: &'u str, start: usize, end: usize) -> bool {
        if start >= end {
            return false;
        }
        let writes = |lo, hi| lo < hi && self.writes.range((name, lo)..(name, hi)).next().is_some();
        let mut shadows = self.bindings.range((end, name, start)..(end, name, end));
        if let Some((&(_, _, at), stmt)) = shadows.next() {
            // Do not count the new binding's own `mut x =` as a write to the old one.
            return writes(start, at) || stmt.eq.is_some_and(|eq| writes(eq + 1, stmt.semi.unwrap_or(end)));
        }
        writes(start, end)
    }
}

impl<'u, 's, 'a> Pass<'u, 's, 'a> {
    fn import_text(&mut self, pieces: &[&str]) -> Option<Run> using alloc: Alloc<'_> {
        match crate::rules::buffered_text(self.fix_buf, pieces) {
            Ok(run) => run,
            Err(why) => {
                self.refused.get_or_insert(why);
                None
            }
        }
    }

    /// Rule [`Rule::IoRef`]: flags borrowed `&Io` / `&mut Io` / `&bstd::io::Io` outside tests.
    pub(crate) fn io_ref_event(&mut self, i: usize, tok: Tok, state: &mut IoRefs) using alloc: Alloc<'_> {
            if tok.k == K::Ident && self.toks.get(i + 1).is_some_and(|t| is_ident(self.text, *t, "Io"))
                && matches!(tok_str(self.text, tok), "struct" | "enum" | "trait" | "type")
            {
                state.local_io = true;
            }
            if i < state.skip_until {
                return;
            }
            if tok.word() == W_USE {
                state.in_use = true;
                return;
            }
            if state.in_use {
                if is_punct(tok, b';') {
                    state.in_use = false;
                }
                return;
            }
            // Skip attributes `#[...]` / `#![...]`.
            if is_punct(tok, b'#') {
                let open = if self.toks.get(i + 1).is_some_and(|t| is_punct(*t, b'!')) { i + 2 } else { i + 1 };
                if self.toks.get(open).is_some_and(|t| is_punct(*t, b'[')) {
                    if let Some(close) = match_delim(self.match_pos, open) {
                        state.skip_until = close + 1;
                        return;
                    }
                }
            }
            if is_punct(tok, b'&') {
                // Skip `&&` (logical AND).
                if self.toks.get(i + 1).is_some_and(|n| is_punct(*n, b'&') && tok.end == n.start) {
                    state.skip_until = i + 2;
                    return;
                }
                let mut j = i + 1;
                let mut has_life_or_mut = false;
                if self.toks.get(j).is_some_and(|t| t.k == K::Life) {
                    has_life_or_mut = true;
                    j += 1;
                }
                if self.toks.get(j).is_some_and(|t| is_ident(self.text, *t, "mut")) {
                    has_life_or_mut = true;
                    j += 1;
                }
                // Guard against bitwise AND (`x & Io`): require type-position token before `&`
                // unless `'a` or `mut` unambiguously marks a reference.
                let type_before = has_life_or_mut
                    || i == 0
                    || self.toks.get(i - 1).is_some_and(|p| {
                        matches!(p.k, K::P(b':' | b'>' | b'(' | b',' | b'<' | b'[' | b'=' | b'|'))
                    });
                if type_before {
                    // Check `&Io`, `&bstd::Io`, `&bstd::io::Io`.
                    let bare = self.toks.get(j).is_some_and(|t| is_ident(self.text, *t, "Io"))
                        && !is_double_colon(self.toks, j + 1);
                    let hit_end = if bare {
                        self.toks.get(j).map(|t| t.end)
                    } else if self.toks.get(j).is_some_and(|t| is_ident(self.text, *t, "bstd"))
                        && is_double_colon(self.toks, j + 1)
                    {
                        let seg1 = j + 3;
                        if self.toks.get(seg1).is_some_and(|t| is_ident(self.text, *t, "Io"))
                            && !is_double_colon(self.toks, seg1 + 1)
                        {
                            self.toks.get(seg1).map(|t| t.end)
                        } else if self.toks.get(seg1).is_some_and(|t| is_ident(self.text, *t, "io"))
                            && is_double_colon(self.toks, seg1 + 1)
                            && self.toks.get(seg1 + 3).is_some_and(|t| is_ident(self.text, *t, "Io"))
                            && !is_double_colon(self.toks, seg1 + 4)
                        {
                            self.toks.get(seg1 + 3).map(|t| t.end)
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    if let Some(end) = hit_end {
                        let span = Span::new(tok.start, end);
                        if bare {
                            if !state.local_io {
                                if let Err(Refused { why, .. }) = state.bare.try_push(span) {
                                    self.refused.get_or_insert(why);
                                }
                            }
                        } else {
                            self.emit_io_ref(span);
                        }
                    }
                }
            }
    }

    fn emit_io_ref(&mut self, range: Span) using alloc: Alloc<'_> {
        self.cost.add(Rule::IoRef);
        self.push_cand(Cand { template: Template::IoRef, range, arg: None, plan: Plan::None });
    }

    pub(crate) fn finish_io_refs(&mut self, state: IoRefs) using alloc: Alloc<'_> {
        if !state.local_io {
            for &range in state.bare.iter() {
                self.emit_io_ref(range);
            }
        }
        state.free();
    }

    pub(crate) fn import_event(
        &mut self,
        i: usize,
        tok: Tok,
        scope_open: Option<usize>,
        state: &mut Imports<'u>,
    ) using alloc: Alloc<'_> {
        if tok.k == K::Hole {
            state.last_hole = Some(i);
        }
        let reference = if !state.ref_use && tok.word() == W_USE && !tok.in_attr() {
            state.ref_use = true;
            state.ref_first = true;
            false
        } else if state.ref_use {
            if is_punct(tok, b';') {
                state.ref_use = false;
                state.ref_first = false;
                false
            } else if i < state.prefixed_until {
                false
            } else if matches!(tok.k, K::P(b'{' | b',')) {
                // Anonymous groups introduce fresh path roots at every depth.
                // A named prefix instead qualifies the entire nested group.
                if is_punct(tok, b'{') && !state.ref_first {
                    state.prefixed_until = match_delim(self.match_pos, i).unwrap_or(i);
                }
                state.ref_first = true;
                false
            } else if state.ref_first && matches!(tok.k, K::Ident | K::Raw) {
                state.ref_first = false;
                true
            } else {
                if !is_punct(tok, b':') {
                    state.ref_first = false;
                }
                false
            }
        } else {
            let ident = matches!(tok.k, K::Ident | K::Raw);
            let method = ident && tok.after_dot() && (
                self.toks.get(i + 1).is_some_and(|t| is_punct(*t, b'('))
                || is_double_colon(self.toks, i + 1)
            );
            let associated = if !is_double_colon(self.toks, i + 1) {
                false
            } else if ident {
                let spelling = tok_str(self.text, tok);
                let name = spelling.strip_prefix("r#").unwrap_or(spelling);
                // A later `type number = ...` or `use ... as number` can make
                // `number::from_str` a trait call. Index both once on demand.
                if state.aliases.is_none() {
                    let mut aliases = BTreeSet::new();
                    let mut in_use = false;
                    for pair in self.toks.windows(2) {
                        let [keyword, alias] = pair else { break };
                        if keyword.in_attr() {
                            continue;
                        }
                        if keyword.word() == W_USE {
                            in_use = true;
                        } else if is_punct(*keyword, b';') {
                            in_use = false;
                        }
                        let binds_alias = keyword.word() == W_TYPE || (in_use && keyword.word() == W_AS);
                        if binds_alias && matches!(alias.k, K::Ident | K::Raw) {
                            let raw = tok_str(self.text, *alias);
                            if let Err(Refused { why, .. }) = aliases.try_insert(raw.trim_start_matches("r#")) {
                                self.refused.get_or_insert(why);
                                aliases.free();
                                return;
                            }
                        }
                    }
                    replace_linear(&mut state.aliases, Some(aliases)).drop_with(alloc);
                }
                name.chars().next().is_some_and(char::is_uppercase)
                    || state.aliases.as_ref().is_some_and(|aliases| aliases.contains(name))
                    || crate::rules::primitive_integer(name)
                    || matches!(name, "bool" | "char" | "str" | "f16" | "f32" | "f64" | "f128")
            } else {
                matches!(tok.k, K::P(b'>' | b']' | b')'))
            };
            if method || associated {
                state.last_dispatch = Some(i);
            }
            ident
        };
        // A qualified attribute such as #[blaze::reflect] does not use an
        // imported `reflect`. Keep unqualified derives and attribute arguments.
        let qualified_attr = tok.in_attr() && tok.after_colons()
            && i.checked_sub(3).and_then(|p| self.toks.get(p)).is_some_and(|head| matches!(head.k, K::Ident | K::Raw));
        if reference && !qualified_attr {
            let raw = tok_str(self.text, tok);
            let name = raw.strip_prefix("r#").unwrap_or(raw);
            if let Err(Refused { why, .. }) = state.references.try_insert((name, i), ()) {
                self.refused.get_or_insert(why);
                return;
            }
        }

        if let Some(tree) = &mut state.current {
            match tok.k {
                K::P(b'*') => tree.glob_or_complex = true,
                K::P(b'{') => {
                    tree.group_depth += 1;
                    if tree.brace.is_some() {
                        tree.glob_or_complex = true;
                    } else {
                        tree.brace = Some(i);
                        tree.entry_start = i + 1;
                    }
                }
                K::P(b',' | b'}') if tree.group_depth == 1 => {
                    if !tree.glob_or_complex {
                        self.use_entry(tree, i);
                    }
                    tree.entry_start = i + 1;
                    if is_punct(tok, b'}') {
                        tree.group_depth -= 1;
                    }
                }
                K::P(b'}') => tree.group_depth = tree.group_depth.saturating_sub(1),
                K::P(b':') if tree.group_depth != 0 => tree.glob_or_complex = true,
                K::P(b';') if tree.group_depth == 0 => {
                    if let Some(mut done) = state.current.take() {
                        done.semi = i;
                        if let Err(Refused { why, .. }) = state.completed.try_push(done) {
                            self.refused.get_or_insert(why);
                        }
                    }
                }
                K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
            }
            return;
        }

        if is_punct(tok, b'}') {
            self.close_import_scope(i, state);
        }
        if i < state.attr_end {
            return;
        }
        if let Some(end) = attr_end(self.toks, self.match_pos, i, tok) {
            state.attr_end = end;
            return;
        }
        if tok.word() != W_USE || state.top_level != scope_open.is_none()
            || (i >= 2 && is_double_colon(self.toks, i - 2))
            || is_pub_use(self.toks, self.match_pos, i)
            || has_leading_attr(self.text, self.toks, self.match_pos, i, &["cfg", "cfg_attr", "allow", "expect", "macro_use"])
        {
            return;
        }
        let (scope_start, scope_end) = match scope_open {
            Some(open) => {
                let Some(close) = match_delim(self.match_pos, open) else { return };
                (open + 1, close)
            }
            None => (0, self.toks.len()),
        };
        state.current = Some(UseTree {
            start: i, scope_start, scope_end, semi: 0, glob_or_complex: false, group_depth: 0,
            brace: None, entry_start: 0, entries: [UseEntry::EMPTY; MAX_USE_GROUP], entry_count: 0,
        });
    }

    fn use_entry(&self, tree: &mut UseTree, end: usize) {
        let start = tree.entry_start;
        if start == end {
            return;
        }
        if tree.entry_count == MAX_USE_GROUP {
            tree.glob_or_complex = true;
            return;
        }
        let first = self.toks[start];
        let last = self.toks[end - 1];
        let entry = match end - start {
            1 if matches!(first.k, K::Ident | K::Raw) => UseEntry {
                text: Span::new(first.start, first.end),
                name: Span::new(first.start, first.end),
                is_self: is_ident(self.text, first, "self"),
                is_anon: false,
                used: false,
            },
            // Keep aliased `self` grouped. Collapsing it to `a::self as alias` is invalid.
            3 if matches!(first.k, K::Ident | K::Raw) && !is_ident(self.text, first, "self")
                && matches!(last.k, K::Ident | K::Raw)
                && is_ident(self.text, self.toks[start + 1], "as") => UseEntry {
                text: Span::new(first.start, last.end),
                name: Span::new(last.start, last.end),
                is_self: false,
                is_anon: tok_str(self.text, last).trim_start_matches("r#") == "_",
                used: false,
            },
            _ => {
                tree.glob_or_complex = true;
                return;
            }
        };
        tree.entries[tree.entry_count] = entry;
        tree.entry_count += 1;
    }

    fn close_import_scope(&mut self, close: usize, state: &mut Imports<'u>) using alloc: Alloc<'_> {
        while state.completed.last().is_some_and(|tree| tree.scope_end == close) {
            if let Some(tree) = state.completed.pop() {
                if !state.last_hole.is_some_and(|hole| hole >= tree.scope_start) {
                    self.cost.add(Rule::UnusedImport);
                    self.finish_use_tree(tree, state);
                }
            }
        }
    }

    pub(crate) fn finish_imports(&mut self, mut state: Imports<'u>) using alloc: Alloc<'_> {
        self.close_import_scope(self.toks.len(), &mut state);
        state.free();
    }

    fn finish_use_tree(&mut self, tree: UseTree, refs: &Imports<'u>) using alloc: Alloc<'_> {
        if tree.glob_or_complex || tree.semi >= tree.scope_end || tree.semi <= tree.start + 1 {
            return;
        }
        let u_idx = tree.start;
        let semi_idx = tree.semi;
        let u_tok = self.toks[u_idx];
        let semi_tok = self.toks[semi_idx];
        match tree.brace {
            None => {
                let last = self.toks[semi_idx - 1];
                let bound = if is_ident(self.text, last, "self") {
                    if semi_idx < 4 || !is_double_colon(self.toks, semi_idx - 3) {
                        return;
                    }
                    self.toks[semi_idx - 4]
                } else {
                    last
                };
                if !matches!(bound.k, K::Ident | K::Raw) {
                    return;
                }
                let raw = tok_str(self.text, bound);
                let name = raw.strip_prefix("r#").unwrap_or(raw);
                let original = if semi_idx >= u_idx + 4 && is_ident(self.text, self.toks[semi_idx - 2], "as") {
                    tok_str(self.text, self.toks[semi_idx - 3])
                } else {
                    raw
                };
                if !name.starts_with('_') && !refs.used(&tree, name, original) {
                    let del = line_delete_span(self.bytes, u_tok.start, semi_tok.end);
                    let name_span = Span::new(bound.start, bound.end);
                    self.push_cand(Cand {
                        template: Template::UnusedImport,
                        range: name_span,
                        arg: Some(Arg::Span(name_span)),
                        plan: Plan::ReplaceBuf { range: del, text: Run::default() },
                    });
                }
            }
            Some(lbrace_idx) => {
                let Some(rbrace_idx) = match_delim(self.match_pos, lbrace_idx) else { return };
                if rbrace_idx + 1 != semi_idx || lbrace_idx < u_idx + 3 || !is_double_colon(self.toks, lbrace_idx - 2) {
                    return;
                }
                let lbrace_tok = self.toks[lbrace_idx];
                let rbrace_tok = self.toks[rbrace_idx];
                let colon1_tok = self.toks[lbrace_idx - 2];
                let mod_seg_tok = self.toks[lbrace_idx - 3];
                let count = tree.entry_count;
                let mut entries = tree.entries;
                for e in &mut entries[..count] {
                    let name_span = if e.is_self {
                        if !matches!(mod_seg_tok.k, K::Ident | K::Raw) {
                            continue;
                        }
                        Span::new(mod_seg_tok.start, mod_seg_tok.end)
                    } else {
                        e.name
                    };
                    let raw = text_slice(self.text, name_span);
                    let name = raw.strip_prefix("r#").unwrap_or(raw);
                    e.used = (!e.is_self && name.starts_with('_')) || refs.used(&tree, name, text_slice(self.text, e.text));
                }

                if count == 0 {
                    return;
                }

                let mut kept = 0usize;
                let mut first_unused = None;
                let mut only_kept = None;
                let mut idx = 0usize;
                while idx < count {
                    if let Some(e) = entries.get(idx) {
                        if e.used {
                            kept += 1;
                            only_kept = Some(*e);
                        } else if first_unused.is_none() {
                            first_unused = Some(*e);
                        }
                    }
                    idx += 1;
                }

                // A singleton group can still lose its braces without losing the binding.
                if kept == count && (count != 1 || only_kept.is_some_and(|e| e.is_anon)) {
                    return;
                }

                // Case B: Zero entries used -> delete entire `use` line!
                if kept == 0 {
                    let del = line_delete_span(self.bytes, u_tok.start, semi_tok.end);
                    let report = first_unused.map_or(Span::new(u_tok.start, semi_tok.end), |e| e.name);
                    self.push_cand(Cand {
                        template: Template::UnusedImport,
                        range: report,
                        arg: Some(Arg::Span(report)),
                        plan: Plan::ReplaceBuf { range: del, text: Run::default() },
                    });
                    return;
                }

                // Case C: Exactly 1 entry kept -> collapse braces to minimal single import!
                if let Some(e) = only_kept.filter(|_| kept == 1) {
                    let report = first_unused.map_or(Span::new(lbrace_tok.start, rbrace_tok.end), |u| u.name);
                    let (replace_range, replace_run) = if e.is_self {
                        // `use a::b::{self, Unused};` -> `use a::b;`
                        (Span::new(colon1_tok.start, rbrace_tok.end), Run::default())
                    } else {
                        // `use bstd::io::{Io, Missing};` -> `use bstd::io::Missing;`
                        let s = text_slice(self.text, e.text);
                        let Some(run) = self.import_text(&[s]) else { return };
                        (Span::new(lbrace_tok.start, rbrace_tok.end), run)
                    };
                    self.push_cand(Cand {
                        template: Template::UnusedImport,
                        range: report,
                        arg: Some(Arg::Span(first_unused.map_or(e.name, |u| u.name))),
                        plan: Plan::ReplaceBuf { range: replace_range, text: replace_run },
                    });
                    return;
                }

                // Case D: 2+ entries kept -> rebuild minimal `{A, C}`!
                let report = first_unused.map_or(Span::new(lbrace_tok.start, rbrace_tok.end), |u| u.name);
                // One prefix per kept name, plus the closing brace.
                let mut pieces = [""; MAX_USE_GROUP * 2 + 1];
                let mut slots = pieces.iter_mut();
                for (j, e) in entries.iter().take(count).filter(|e| e.used).enumerate() {
                    let (Some(prefix), Some(name)) = (slots.next(), slots.next()) else { return };
                    *prefix = if j == 0 { "{" } else { ", " };
                    *name = text_slice(self.text, e.text);
                }
                let Some(close) = slots.next() else { return };
                *close = "}";
                let Some(text) = self.import_text(&pieces[..kept * 2 + 1]) else { return };
                self.push_cand(Cand {
                    template: Template::UnusedImport,
                    range: report,
                    arg: Some(Arg::Span(report)),
                    plan: Plan::ReplaceBuf {
                        range: Span::new(lbrace_tok.start, rbrace_tok.end),
                        text,
                    },
                });
            }
        }
    }

    /// Fused single-pass check for [`Rule::UnusedMut`] Case 1 (`let mut <ident> ...;`) at `i`,
    /// called directly from `Pass::on_word` when `!self.frames.is_empty()`.
    pub(crate) fn check_unused_mut_let_at(&mut self, i: usize, mutations: &Mutations<'u>) using alloc: Alloc<'_> {
        if conditional_let(self.toks, i) {
            return;
        }
        let Some(&mut_tok) = self.toks.get(i + 1) else { return };
        if mut_tok.word() != W_MUT {
            return;
        }
        let Some(&var_tok) = self.toks.get(i + 2) else { return };
        let Some(end) = self.enclosing_brace_end() else { return };
        let name = tok_str(self.text, var_tok);
        let Some(stmt) = mutations.bindings.get(&(end, name, i)) else { return };
        let Some(semi) = stmt.semi else { return };
        if stmt.eq.is_none() || name.starts_with('_') || name == "ref"
            || has_leading_attr(self.text, self.toks, self.match_pos, i, &["allow", "expect", "cfg"])
        {
            return;
        }
        self.cost.add(Rule::UnusedMut);
        if !mutations.may_mutate(name, semi + 1, end) {
            self.push_cand(Cand {
                template: Template::UnusedMut,
                range: Span::new(mut_tok.start, mut_tok.end),
                arg: Some(Arg::Span(Span::new(var_tok.start, var_tok.end))),
                plan: Plan::ReplaceBuf {
                    range: Span::new(mut_tok.start, var_tok.start),
                    text: Run::default(),
                },
            });
        }
    }

    /// Fused single-pass check for [`Rule::UnusedMut`] Case 2 (`fn f(mut x: T) { ... }`) at `i`,
    /// called directly from `Pass::on_word` on `W_FN` when `SAW_MUT` is set.
    pub(crate) fn check_unused_mut_fn_at(&mut self, i: usize, mutations: &Mutations<'u>) using alloc: Alloc<'_> {
        if has_leading_attr(self.text, self.toks, self.match_pos, i, &["allow", "expect"]) {
            return;
        }
        let view = crate::rules::View {
            text: self.text,
            toks: self.toks,
            match_pos: self.match_pos,
            saw_allow_attr: self.saw_allow_attr,
            local_allows: self.local_allows,
            scope: self.scope,
        };
        let Some((p, rparen, open_b, close_b)) = crate::rules::find_fn_parts(&view, i) else { return };
        let mut q = p + 1;
        let mut ad = 0u32;
        let mut at_param_start = true;
        while q < rparen {
            let tk = self.toks[q];
            if ad == 0 && at_param_start && tk.word() == W_MUT {
                if let (Some(var_tok), Some(colon)) =
                    (self.toks.get(q + 1).copied(), self.toks.get(q + 2).copied())
                {
                    if var_tok.k == K::Ident && is_punct(colon, b':') && !is_double_colon(self.toks, q + 2) {
                        let var_name = tok_str(self.text, var_tok);
                        if !var_name.starts_with('_') && var_name != "self" {
                            self.cost.add(Rule::UnusedMut);
                            if !mutations.may_mutate(var_name, open_b + 1, close_b) {
                                self.push_cand(Cand {
                                    template: Template::UnusedMut,
                                    range: Span::new(tk.start, tk.end),
                                    arg: Some(Arg::Span(Span::new(var_tok.start, var_tok.end))),
                                    plan: Plan::ReplaceBuf {
                                        range: Span::new(tk.start, var_tok.start),
                                        text: Run::default(),
                                    },
                                });
                            }
                        }
                    }
                }
                at_param_start = false;
            } else {
                match tk.k {
                    K::P(b'(' | b'[' | b'{') => {
                        let Some(close) = match_delim(self.match_pos, q) else { return };
                        q = close;
                        at_param_start = false;
                    }
                    K::P(b'<') => ad = ad.saturating_add(1),
                    K::P(b'>') if !self.toks.get(q - 1).is_some_and(|prev| {
                        is_punct(*prev, b'-') && prev.end == tk.start
                    }) => ad = ad.saturating_sub(1),
                    K::P(b',') if ad == 0 => at_param_start = true,
                    K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => at_param_start = false,
                }
            }
            q += 1;
        }
    }

    /// Fused single-pass check for [`Rule::HeapLeak`] at `i` (called on `W_LEAK` inside `Pass::on_word`).
    #[inline]
    pub(crate) fn check_heap_leak_at(&mut self, i: usize, tok: Tok) using alloc: Alloc<'_> {
        if tok.in_comptime() || tok.in_attr() || i == 0 {
            return;
        }
        let call = self.toks.get(i + 1).is_some_and(|n| is_punct(*n, b'('));
        let piped = !call && i >= 3 && is_double_colon(self.toks, i - 2) && self.piped_call(i);
        if call || piped {
            let hit_start = if self.toks.get(i - 1).is_some_and(|p| is_punct(*p, b'.')) {
                self.toks.get(i - 1).map(|p| p.start)
            } else if i >= 3 && is_double_colon(self.toks, i - 2) {
                let owner = self.toks[i - 3];
                (owner.word() != W_ROOT && matches!(owner.k, K::Ident | K::Raw | K::P(b'>')))
                    .then_some(owner.start)
            } else {
                None
            };
            if let Some(start) = hit_start {
                self.cost.add(Rule::HeapLeak);
                self.push_cand(Cand {
                    template: Template::HeapLeak,
                    range: Span::new(start, tok.end),
                    arg: None,
                    plan: Plan::None,
                });
            }
        }
    }

    pub(crate) fn parallel_vecs_event(&mut self, i: usize, tok: Tok, state: &mut ParallelVecs) using alloc: Alloc<'_> {
        if i >= state.attr_end {
            if let Some(end) = attr_end(self.toks, self.match_pos, i, tok) {
                state.attr_end = end;
            }
        }
        if i < state.attr_end {
            return;
        }
        self.vec_field_event(i, tok, state);
        if let Some(stmt) = &mut state.local {
            match tok.k {
                K::P(b';') if stmt.depth == 0 => {
                    let is_vec = stmt.typed_vec || stmt.is_vec;
                    let start = stmt.start;
                    state.local = None;
                    self.vec_run_entry(&mut state.local_run, is_vec, start, tok.end);
                }
                K::P(b'(' | b'[' | b'{') => stmt.depth += 1,
                K::P(b')' | b']' | b'}') if stmt.depth > 0 => stmt.depth -= 1,
                // Re-entering path_is_vec at every second colon of a long
                // qualified path would rescan all its suffixes.
                K::P(b':') if stmt.depth == 0 && !is_double_colon(self.toks, i)
                    && !i.checked_sub(1).is_some_and(|p| is_double_colon(self.toks, p)) =>
                {
                    stmt.typed_vec |= path_is_vec(self.toks, self.text, i + 1);
                }
                K::P(b'|') if stmt.depth == 0 && is_pipe(self.toks, i) => {
                    stmt.is_vec = path_is_vec(self.toks, self.text, i + 2);
                }
                K::P(b'=') if stmt.depth == 0
                    && !self.toks.get(i + 1).is_some_and(|t| matches!(t.k, K::P(b'=' | b'>'))) =>
                {
                    stmt.is_vec |= path_is_vec(self.toks, self.text, i + 1);
                }
                K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
            }
        } else if tok.word() == W_LET {
            state.local = Some(VecLocal { start: tok.start, typed_vec: false, is_vec: false, depth: 0 });
        } else {
            self.finish_vec_run(&mut state.local_run);
        }
    }

    fn vec_field_event(&mut self, i: usize, tok: Tok, state: &mut ParallelVecs)
    using alloc: Alloc<'_> {
        if let Some(mut body) = state.body.take() {
            if body.field.is_none() {
                if is_punct(tok, b'}') {
                    self.finish_vec_run(&mut body.run);
                    return;
                } else {
                    let mut name = i;
                    if tok.word() == W_PUB {
                        name += 1;
                        if self.toks.get(name).is_some_and(|t| is_punct(*t, b'(')) {
                            if let Some(close) = match_delim(self.match_pos, name) {
                                name = close + 1;
                            }
                        }
                    }
                    let vec = self.toks.get(name).is_some_and(|t| t.k == K::Ident)
                        && self.toks.get(name + 1).is_some_and(|t| is_punct(*t, b':'))
                        && !is_double_colon(self.toks, name + 1)
                        && path_is_vec(self.toks, self.text, name + 2);
                    body.field = Some(VecField {
                        start: tok.start, end: tok.end, after_vis: name, vec, depth: 0, angle: 0,
                    });
                    if name > i {
                        state.body = Some(body);
                        return;
                    }
                }
            }
            if let Some(field) = &mut body.field {
                if i < field.after_vis {
                    state.body = Some(body);
                    return;
                }
                match tok.k {
                    K::P(b',' | b'}') if field.depth == 0 && field.angle == 0 => {
                        let end = if is_punct(tok, b',') { tok.end } else { field.end };
                        self.vec_run_entry(&mut body.run, field.vec, field.start, end);
                        body.field = None;
                        if is_punct(tok, b'}') {
                            self.finish_vec_run(&mut body.run);
                        } else {
                            state.body = Some(body);
                        }
                        return;
                    }
                    K::P(b'(' | b'[' | b'{') => field.depth += 1,
                    K::P(b')' | b']' | b'}') if field.depth > 0 => field.depth -= 1,
                    K::P(b'<') if field.depth == 0 => field.angle += 1,
                    K::P(b'>') if field.depth == 0 => field.angle = field.angle.saturating_sub(1),
                    K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
                }
                field.end = tok.end;
            }
            state.body = Some(body);
        } else if let Some(angle) = &mut state.header_angle {
            match tok.k {
                K::P(b'<') => *angle += 1,
                K::P(b'>') if *angle > 0 => *angle -= 1,
                K::P(b'(' | b';') if *angle == 0 => state.header_angle = None,
                K::P(b'{') if *angle == 0 => {
                    state.header_angle = None;
                    state.body = Some(VecFields { run: VecRun::default(), field: None });
                }
                K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
            }
        } else if is_ident(self.text, tok, "struct") && self.toks.get(i + 1).is_some_and(|t| t.k == K::Ident) {
            state.header_angle = Some(0);
        }
    }

    fn vec_run_entry(&mut self, run: &mut VecRun, is_vec: bool, start: u32, end: u32) using alloc: Alloc<'_> {
        if is_vec {
            if run.count == 0 {
                run.start = start;
            }
            run.end = end;
            run.count += 1;
        } else {
            self.finish_vec_run(run);
        }
    }

    fn finish_vec_run(&mut self, run: &mut VecRun) using alloc: Alloc<'_> {
        if run.count >= 3 {
            self.cost.add(Rule::ParallelVecs);
            self.push_cand(Cand {
                template: Template::ParallelVecs,
                range: Span::new(run.start, run.end),
                arg: Some(Arg::Int(run.count)),
                plan: Plan::None,
            });
        }
        run.count = 0;
    }

    pub(crate) fn finish_parallel_vecs(&mut self, mut state: ParallelVecs) using alloc: Alloc<'_> {
        self.finish_vec_run(&mut state.local_run);
        if let Some(mut body) = state.body {
            if let Some(field) = body.field {
                self.vec_run_entry(&mut body.run, field.vec, field.start, field.end);
            }
            self.finish_vec_run(&mut body.run);
        }
    }
}

#[test]
fn unused_mut_limits_writes_to_each_binding() {
    use crate::rules::tests::{FILE, found};
    let source = "fn f(mut a: T, mut b: T) { let mut c = a; let mut a = b; a.bump(); take(&mut b); let c = c; }";
    assert_eq!(found(Rule::UnusedMut, source, FILE).len(), 2);
    let source = "fn f(mut a: T) { let a = { call!(r#a) }; let mut b = a; { b += 1; } }";
    assert!(found(Rule::UnusedMut, source, FILE).is_empty());
}

#[test]
fn unused_mut_uses_the_function_body_after_signature_groups() {
    use crate::rules::tests::{FILE, found};
    for source in [
        "fn f(mut x: T) using { io: Io } { x.bump(); }",
        "fn f(mut x: T) where const { true } { x += 1; }",
        "fn f<F: Fn()>(mut x: T) -> A<{ 1 }> { take(&mut x); make() }",
        "fn f<F: Fn()>(mut x: i32, _: F) { ((x)) += 1; }",
        "fn f<F: Fn()>(mut x: T, _: F) { take(&mut (x)); }",
        "fn f<F: FnMut()>(mut x: F) { x(); }",
        "fn f<F: Fn()>(mut x: i32, _: F) { (x, _) = (1, 2); }",
    ] {
        assert!(found(Rule::UnusedMut, source, FILE).is_empty(), "{source}");
    }
    let source = "fn f<F: Fn()>(mut x: T) where const { true } { read(x); }";
    assert_eq!(found(Rule::UnusedMut, source, FILE).len(), 1);
    let source = "fn f(mut x: T) { read(x).bump(); }";
    assert_eq!(found(Rule::UnusedMut, source, FILE).len(), 1);
}

#[test]
fn prefix_patterns_preserve_required_mutability() {
    use crate::rules::tests::{FILE, found};
    for source in [
        "fn f(mut x: u32) { match x { ref mut y => *y = 1 } }",
        "fn f(mut x: T) { match x { None => {} Some(ref mut y) if ok(y) => edit(y) } }",
        "fn f(mut x: T) { match ((x)) { Some(ref mut y) => edit(y), None => () } }",
        "fn f() { let mut x = get(); if let Some(ref mut y) = x { edit(y); } }",
        "fn f(mut x: T) { while let Some(ref mut y) = (x) { edit(y); } }",
        "fn f(mut x: T) { let ref mut y = x; edit(y); }",
    ] {
        assert!(found(Rule::UnusedMut, source, FILE).is_empty(), "{source}");
    }
    for source in [
        "fn f(mut x: T) { match x { Some(y) => read(y), None => () } }",
        "fn f(mut x: T) { match x { Some(mut y) => y += 1, None => () } }",
        "fn f(mut x: T) { match x { Some(y) => { let ref mut z = other; edit(z); }, None => () } }",
        "fn f(mut x: T) { match x { Some(y) if let Some(ref mut z) = other => read(y), None => () } }",
    ] {
        assert_eq!(found(Rule::UnusedMut, source, FILE).len(), 1, "{source}");
    }
}

#[test]
fn import_dependencies_include_traits_and_anonymous_groups() {
    use crate::rules::tests::FILE;
    let alloc = blaze_own::testing::heap().alloc();
    for src in [
        "use blaze_text::{Put, Writes}; fn f<P: Put>(out: &mut P) { out.str(\"test\"); }",
        "use tr::Ext as ext; fn f(x: T) { x.method::<T>(); }",
        "use tr::Ext; fn f() { T::new(); }",
        "use core::str::FromStr; fn f(s: &str) { u32::from_str(s); }",
        "use core::str::FromStr; fn f() { number::from_str(\"1\"); } type number = u32;",
        "use core::str::FromStr; use core::num::NonZeroU32 as n; fn f() { n::from_str(\"1\"); }",
        "use tr::Ext; fn f() { f64::value(); }",
        "use tr::Ext; fn f() { str::value(); }",
        "use crate::m as mm; use {mm::T}; fn f(_: T) {}",
        "use crate::m as mm; use {a::{A, B}, {mm::T}}; fn f(_: T) {}",
    ] {
        let mut out = crate::Findings::new_in(alloc);
        assert!(crate::lint_file_imports(src, FILE, alloc, &mut out).is_ok());
        assert!(out.list.is_empty(), "{src}");
    }
    for src in [
        "use core::mem::size_of; fn f(s: &str) { s.len(); }",
        "use core::mem::size_of; use core::num::NonZeroU32 as n; fn f() { n::new(1); }",
        "use tr::{Ext as ext, size_of}; fn f(x: T) { x.method(); }",
    ] {
        let mut out = crate::Findings::new_in(alloc);
        assert!(crate::lint_file_imports(src, FILE, alloc, &mut out).is_ok());
        assert_eq!(out.list.len(), 1, "{src}");
        assert_eq!(out.list.first().map(|f| f.range.of(src)), Some("size_of"));
    }
}

#[test]
fn pipe_targets_and_postfix_match_preserve_required_mutability() {
    use crate::rules::tests::{FILE, found};
    for source in [
        "fn f(mut visit: F) { x |> visit; }",
        "fn f(mut x: T) { x.match { Some(ref mut v) => edit(v), None => () } }",
        "fn f(mut x: T) { x |> match { Some(ref mut v) => edit(v), None => () } }",
        "fn f(mut x: T) { x.bump(); }",
    ] {
        assert!(found(Rule::UnusedMut, source, FILE).is_empty(), "{source}");
    }
    for source in [
        "fn f(mut x: T) using alloc: Alloc<'_> { x.match { A => a(), B => b() } }",
        "fn f(mut x: T) { x |> visit; }",
        "fn f() { let mut x = get(); x.match { A => a(), B => b() } }",
    ] {
        assert_eq!(found(Rule::UnusedMut, source, FILE).len(), 1, "{source}");
    }
}

#[test]
fn leak_only_on_runtime_calls_including_pipe_targets() {
    use crate::rules::tests::{FILE, found};
    for source in [
        "fn f() { b |> Box::leak; }",
        "fn f() { b |> alloc::boxed::Box::leak; }",
        "fn f() { comptime { b |> Box::leak; } b |> Box::leak(); }",
    ] {
        assert_eq!(found(Rule::HeapLeak, source, FILE).len(), 1, "{source}");
    }
    for source in [
        "fn f() { b |> Root::leak; }",
        "fn f() { let leak_fn = Box::leak; }",
        "pub comptime fn f() -> type { Box::leak(b); T }",
        "fn f() { comptime { b.leak(); } }",
    ] {
        assert!(found(Rule::HeapLeak, source, FILE).is_empty(), "{source}");
    }
}

#[test]
fn qualified_reflect_is_not_a_use_of_the_imported_attribute() {
    use crate::rules::tests::FILE;
    let alloc = blaze_own::testing::heap().alloc();
    let mut out = crate::Findings::new_in(alloc);
    let src = "use tools::{reflect, Serialize}; #[blaze::reflect] #[derive(Serialize)] struct S;";
    assert!(crate::lint_file_imports(src, FILE, alloc, &mut out).is_ok());
    assert_eq!(out.list.len(), 1);
    assert_eq!(out.list.first().map(|f| f.range.of(src)), Some("reflect"));
}

#[test]
fn parallel_vecs_skip_nested_attribute_groups() {
    use crate::rules::tests::{FILE, found};
    let source = "#[blaze::reflect] struct S { a: Vec<A>, #[tool({x})] b: Vec<B>, c: Vec<C> }";
    assert_eq!(found(Rule::ParallelVecs, source, FILE).len(), 1);
    let source = "#[tool(struct S { a: Vec<A>, b: Vec<B>, c: Vec<C> })] struct T;";
    assert!(found(Rule::ParallelVecs, source, FILE).is_empty());
    let source = "fn f() { let a = x |> Vec::from; let b = y |> Vec::from; let c = z |> Vec::from; }";
    assert_eq!(found(Rule::ParallelVecs, source, FILE).len(), 1);
    let source = "fn f() { let a = x |> Vec::from |> len; let b = y |> Vec::from; let c = z |> Vec::from; }";
    assert!(found(Rule::ParallelVecs, source, FILE).is_empty());
}
