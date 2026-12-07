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

use blaze_own::Alloc;
use blaze_own::cap::{BTreeMap, Vec};

use crate::engine::{Cand, K, NO_MATCH_POS, Pass, Plan, Tok};
use crate::sequences::{W_AVEC, W_LET, W_MUT, W_PUB, W_ROOT, W_STD_VEC, W_USE, W_VEC};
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

/// Safe text slice helper (no panics / unchecked indexing).
#[inline]
fn text_slice(text: &str, span: Span) -> &str {
    let start = usize::try_from(span.start).unwrap_or(usize::MAX);
    let end = usize::try_from(span.end).unwrap_or(usize::MAX);
    text.get(start..end).unwrap_or("")
}

#[inline]
fn tok_str<'u>(text: &'u str, tok: Tok) -> &'u str {
    text_slice(text, Span::new(tok.start, tok.end))
}

#[inline]
fn is_ident(text: &str, tok: Tok, want: &str) -> bool {
    tok.k == K::Ident && tok_str(text, tok) == want
}

#[inline]
fn is_punct(tok: Tok, ch: u8) -> bool {
    tok.k == K::P(ch)
}

#[inline]
fn is_double_colon(toks: &[Tok], at: usize) -> bool {
    match (toks.get(at), toks.get(at + 1)) {
        (Some(a), Some(b)) => is_punct(*a, b':') && is_punct(*b, b':') && a.end == b.start,
        _ => false,
    }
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
    is_vec: bool,
    depth: u32,
}

fn path_is_vec(toks: &[Tok], text: &str, mut at: usize) -> bool {
    if is_double_colon(toks, at) {
        at += 2;
    }
    let mut is_vec = false;
    while let Some(&tok) = toks.get(at).filter(|t| t.k == K::Ident) {
        is_vec = matches!(tok.word(), W_VEC | W_AVEC | W_STD_VEC);
        at += 1;
        if !is_double_colon(toks, at)
            || toks.get(at + 2).is_some_and(|t| {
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
            top_level, attr_end: 0, ref_use: false, ref_first: false, last_hole: None,
            current: None, completed: Vec::new(), references: BTreeMap::new(),
        }
    }

    fn used(&self, tree: &UseTree, name: &'u str) -> bool {
        self.references.range((name, tree.scope_start)..(name, tree.start)).next().is_some()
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

/// O(1) matching closing delimiter lookup via precomputed `match_pos`.
#[inline]
fn match_delim(match_pos: &[u32], idx: usize) -> Option<usize> {
    let m = *match_pos.get(idx)?;
    (m != NO_MATCH_POS).then_some(m as usize)
}

/// Checks if the token at `start` is immediately preceded by any attribute `#[...]` containing
/// one of `skip_words` (e.g. `cfg`, `allow`, `expect`).
fn has_leading_attr(text: &str, toks: &[Tok], match_pos: &[u32], start: usize, skip_words: &[&str]) -> bool {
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
        _ => false,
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
    if is_punct(*prev, b')')
        && let Some(open) = match_delim(match_pos, u - 1)
    {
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

/// Scans `toks[scan_start..scan_end]` to see if local variable `var_name` may be mutated.
/// Conservative: returns `true` on any `&mut`, `*`, assignment/compound-assignment, method/field
/// access (`var.`), indexing (`var[`), or macro invocation argument containing `var`.
fn var_may_be_mutated(
    text: &str,
    toks: &[Tok],
    match_pos: &[u32],
    scan_start: usize,
    scan_end: usize,
    var_name: &str,
) -> bool {
    let var_len = var_name.len() as u32;
    let mut i = scan_start;
    let mut end = scan_end.min(toks.len());
    let mut brace_depth = 0u32;
    let mut paren_depth = 0u32;
    let mut bracket_depth = 0u32;
    // Track macro call delimiter depth so any occurrence of `var_name` inside `foo!(...)`
    // is conservatively treated as potentially mutated.
    let mut macro_until: Option<usize> = None;

    // Bounded: `i` advances by at least 1 each iteration.
    while i < end {
        if let Some(until) = macro_until {
            if i > until {
                macro_until = None;
            }
        }
        let tok = toks[i];

        match tok.k {
            K::P(b'{') => brace_depth = brace_depth.saturating_add(1),
            K::P(b'}') => brace_depth = brace_depth.saturating_sub(1),
            K::P(b'(') => paren_depth = paren_depth.saturating_add(1),
            K::P(b')') => paren_depth = paren_depth.saturating_sub(1),
            K::P(b'[') => bracket_depth = bracket_depth.saturating_add(1),
            K::P(b']') => bracket_depth = bracket_depth.saturating_sub(1),
            K::Ident => {
                // Detect shadowing `let [mut] <var_name>` at depth 0: finish scanning its initializer
                // (which can still mutate the outer `var_name`), then stop!
                if brace_depth == 0 && paren_depth == 0 && bracket_depth == 0 && tok.word() == W_LET {
                    let mut pat = i + 1;
                    if toks.get(pat).is_some_and(|t| t.word() == W_MUT) {
                        pat += 1;
                    }
                    if toks.get(pat).is_some_and(|t| t.k == K::Ident && t.end - t.start == var_len && tok_str(text, *t) == var_name)
                        && toks.get(pat + 1).is_some_and(|t| is_punct(*t, b'=') || is_punct(*t, b':'))
                    {
                        let mut k = pat + 1;
                        let mut d_b = 0u32;
                        let mut d_p = 0u32;
                        let mut d_k = 0u32;
                        let mut semi = end;
                        while k < end {
                            let tk = toks[k];
                            match tk.k {
                                K::P(b'{' | b'(' | b'[') if d_b == 0 && d_p == 0 && d_k == 0 => {
                                    if let Some(c) = match_delim(match_pos, k) {
                                        k = c + 1;
                                        continue;
                                    }
                                    match tk.k {
                                        K::P(b'{') => d_b = d_b.saturating_add(1),
                                        K::P(b'(') => d_p = d_p.saturating_add(1),
                                        _ => d_k = d_k.saturating_add(1),
                                    }
                                }
                                K::P(b'{') => d_b = d_b.saturating_add(1),
                                K::P(b'}') => d_b = d_b.saturating_sub(1),
                                K::P(b'(') => d_p = d_p.saturating_add(1),
                                K::P(b')') => d_p = d_p.saturating_sub(1),
                                K::P(b'[') => d_k = d_k.saturating_add(1),
                                K::P(b']') => d_k = d_k.saturating_sub(1),
                                K::P(b';') if d_b == 0 && d_p == 0 && d_k == 0 => {
                                    semi = k;
                                    break;
                                }
                                _ => {}
                            }
                            k += 1;
                        }
                        let mut eq = pat + 1;
                        while eq < semi && !toks.get(eq).is_some_and(|t| is_punct(*t, b'=')) {
                            eq += 1;
                        }
                        if eq < semi {
                            i = eq + 1;
                            end = semi;
                            continue;
                        }
                        return false;
                    }
                }

                // Detect macro invocation `ident ! ( ... )` / `[ ... ]` / `{ ... }`.
                if macro_until.is_none()
                    && toks.get(i + 1).is_some_and(|t| is_punct(*t, b'!'))
                    && let Some(open) = toks.get(i + 2)
                    && matches!(open.k, K::P(b'(' | b'[' | b'{'))
                    && let Some(c) = match_delim(match_pos, i + 2)
                {
                    macro_until = Some(c);
                }

                // Fast length check before slicing `text`!
                if tok.end - tok.start == var_len && tok_str(text, tok) == var_name {
                    // Skip field/method names (`.x`), path segments (`a::x`), and struct field labels (`x:`).
                    let after_dot = i > scan_start && tok.after_dot();
                    let after_colons = i >= scan_start + 2 && tok.after_colons();
                    let field_label = toks.get(i + 1).is_some_and(|n| is_punct(*n, b':'))
                        && !is_double_colon(toks, i + 1);
                    if !after_dot && !after_colons && !field_label {
                        if macro_until.is_some() {
                            return true;
                        }
                        if i > scan_start {
                            let prev = toks[i - 1];
                            if prev.word() == W_MUT || is_punct(prev, b'*') {
                                return true;
                            }
                        }
                        if is_assign_after(toks, i) {
                            return true;
                        }
                        if let Some(next) = toks.get(i + 1) {
                            if is_punct(*next, b'.') || is_punct(*next, b'[') {
                                return true;
                            }
                        }
                    }
                }
            }
            _ => {}
        }
        i += 1;
    }
    false
}

impl<'u, 's, 'a> Pass<'u, 's, 'a> {
    /// Appends `s` to `self.fix_buf` and returns its [`Run`].
    fn push_fix_str(&mut self, s: &str) -> Run using alloc: Alloc<'_> {
        let from = u32::try_from(self.fix_buf.len()).unwrap_or(u32::MAX);
        self.fix_buf.extend_from_slice(s.as_bytes());
        let to = u32::try_from(self.fix_buf.len()).unwrap_or(u32::MAX);
        Run { from, to }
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
                    let hit_end = if bare
                        && !is_double_colon(self.toks, j + 1)
                    {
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
                                state.bare.push(span);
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
        self.cands.push(Cand { template: Template::IoRef, range, arg: None, plan: Plan::None });
    }

    pub(crate) fn finish_io_refs(&mut self, state: IoRefs) using alloc: Alloc<'_> {
        if !state.local_io {
            for &range in state.bare.iter() {
                self.emit_io_ref(range);
            }
        }
        state.bare.free();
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
        let reference = if !state.ref_use && tok.word() == W_USE {
            state.ref_use = true;
            state.ref_first = true;
            false
        } else if state.ref_use {
            if is_punct(tok, b';') {
                state.ref_use = false;
                state.ref_first = false;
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
            matches!(tok.k, K::Ident | K::Raw)
        };
        if reference {
            let raw = tok_str(self.text, tok);
            let name = raw.strip_prefix("r#").unwrap_or(raw);
            let _ = state.references.insert((name, i), ());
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
                        state.completed.push(done);
                    }
                }
                _ => {}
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
            3 if matches!(first.k, K::Ident | K::Raw) && matches!(last.k, K::Ident | K::Raw)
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
        state.completed.free();
        state.references.free();
    }

    fn finish_use_tree(&mut self, tree: UseTree, refs: &Imports<'u>) using alloc: Alloc<'_> {
        if tree.glob_or_complex {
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
                if !name.starts_with('_') && !refs.used(&tree, name) {
                    let del = line_delete_span(self.bytes, u_tok.start, semi_tok.end);
                    let name_span = Span::new(bound.start, bound.end);
                    self.cands.push(Cand {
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
                    e.used = (!e.is_self && name.starts_with('_')) || refs.used(&tree, name);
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

                // Case A: All entries used, but redundant single-item braces `use a::{X};` or `use a::{self};`!
                if kept == count {
                    if count == 1 && let Some(e) = only_kept && !e.is_anon {
                        let (replace_range, replace_run) = if e.is_self {
                            (Span::new(colon1_tok.start, rbrace_tok.end), Run::default())
                        } else {
                            let s = text_slice(self.text, e.text);
                            let run = self.push_fix_str(s);
                            (Span::new(lbrace_tok.start, rbrace_tok.end), run)
                        };
                        self.cands.push(Cand {
                            template: Template::UnusedImport,
                            range: Span::new(lbrace_tok.start, rbrace_tok.end),
                            arg: Some(Arg::Span(e.name)),
                            plan: Plan::ReplaceBuf { range: replace_range, text: replace_run },
                        });
                    }
                    return;
                }

                // Case B: Zero entries used -> delete entire `use` line!
                if kept == 0 {
                    let del = line_delete_span(self.bytes, u_tok.start, semi_tok.end);
                    let report = first_unused.map_or(Span::new(u_tok.start, semi_tok.end), |e| e.name);
                    self.cands.push(Cand {
                        template: Template::UnusedImport,
                        range: report,
                        arg: Some(Arg::Span(report)),
                        plan: Plan::ReplaceBuf { range: del, text: Run::default() },
                    });
                    return;
                }

                // Case C: Exactly 1 entry kept -> collapse braces to minimal single import!
                if kept == 1 && let Some(e) = only_kept {
                    let report = first_unused.map_or(Span::new(lbrace_tok.start, rbrace_tok.end), |u| u.name);
                    let (replace_range, replace_run) = if e.is_self {
                        // `use a::b::{self, Unused};` -> `use a::b;`
                        (Span::new(colon1_tok.start, rbrace_tok.end), Run::default())
                    } else {
                        // `use bstd::io::{Io, Missing};` -> `use bstd::io::Missing;`
                        let s = text_slice(self.text, e.text);
                        let run = self.push_fix_str(s);
                        (Span::new(lbrace_tok.start, rbrace_tok.end), run)
                    };
                    self.cands.push(Cand {
                        template: Template::UnusedImport,
                        range: report,
                        arg: Some(Arg::Span(report)),
                        plan: Plan::ReplaceBuf { range: replace_range, text: replace_run },
                    });
                    return;
                }

                // Case D: 2+ entries kept -> rebuild minimal `{A, C}`!
                let report = first_unused.map_or(Span::new(lbrace_tok.start, rbrace_tok.end), |u| u.name);
                let from = u32::try_from(self.fix_buf.len()).unwrap_or(u32::MAX);
                self.fix_buf.push(b'{');
                let mut wrote = 0usize;
                let mut j = 0usize;
                while j < count {
                    if let Some(e) = entries.get(j) && e.used {
                        if wrote > 0 {
                            self.fix_buf.extend_from_slice(b", ");
                        }
                        self.fix_buf.extend_from_slice(text_slice(self.text, e.text).as_bytes());
                        wrote += 1;
                    }
                    j += 1;
                }
                self.fix_buf.push(b'}');
                let to = u32::try_from(self.fix_buf.len()).unwrap_or(u32::MAX);
                self.cands.push(Cand {
                    template: Template::UnusedImport,
                    range: report,
                    arg: Some(Arg::Span(report)),
                    plan: Plan::ReplaceBuf {
                        range: Span::new(lbrace_tok.start, rbrace_tok.end),
                        text: Run { from, to },
                    },
                });
            }
        }
    }

    /// Fused single-pass check for [`Rule::UnusedMut`] Case 1 (`let mut <ident> ...;`) at `i`,
    /// called directly from `Pass::on_word` when `!self.frames.is_empty()`.
    pub(crate) fn check_unused_mut_let_at(&mut self, i: usize) using alloc: Alloc<'_> {
        let len = self.toks.len();
        if let (Some(mut_tok), Some(var_tok), Some(after_var)) =
            (self.toks.get(i + 1).copied(), self.toks.get(i + 2).copied(), self.toks.get(i + 3).copied())
        {
            if mut_tok.word() == W_MUT
                && var_tok.k == K::Ident
                && (is_punct(after_var, b'=') || is_punct(after_var, b':'))
            {
                let var_name = tok_str(self.text, var_tok);
                if !var_name.starts_with('_')
                    && var_name != "ref"
                    && !has_leading_attr(self.text, self.toks, self.match_pos, i, &["allow", "expect", "cfg"])
                {
                    let mut k = i + 3;
                    let mut d_b = 0u32;
                    let mut d_p = 0u32;
                    let mut d_k = 0u32;
                    let mut saw_eq = false;
                    let mut semi_idx = None;
                    while k < len {
                        let tk = self.toks[k];
                        match tk.k {
                            K::P(b'{' | b'(' | b'[') if d_b == 0 && d_p == 0 && d_k == 0 => {
                                if let Some(c) = match_delim(self.match_pos, k) {
                                    k = c + 1;
                                    continue;
                                }
                                match tk.k {
                                    K::P(b'{') => d_b = d_b.saturating_add(1),
                                    K::P(b'(') => d_p = d_p.saturating_add(1),
                                    _ => d_k = d_k.saturating_add(1),
                                }
                            }
                            K::P(b'{') => d_b = d_b.saturating_add(1),
                            K::P(b'}') => {
                                if d_b == 0 {
                                    break;
                                }
                                d_b = d_b.saturating_sub(1);
                            }
                            K::P(b'(') => d_p = d_p.saturating_add(1),
                            K::P(b')') => d_p = d_p.saturating_sub(1),
                            K::P(b'[') => d_k = d_k.saturating_add(1),
                            K::P(b']') => d_k = d_k.saturating_sub(1),
                            K::P(b'=') if d_b == 0 && d_p == 0 && d_k == 0 => saw_eq = true,
                            K::P(b';') if d_b == 0 && d_p == 0 && d_k == 0 => {
                                semi_idx = Some(k);
                                break;
                            }
                            _ => {}
                        }
                        k += 1;
                    }
                    if saw_eq && let Some(semi) = semi_idx {
                        if let Some(scope_end) = self.enclosing_brace_end() {
                            self.cost.add(Rule::UnusedMut);
                            if !var_may_be_mutated(
                                self.text,
                                self.toks,
                                self.match_pos,
                                semi + 1,
                                scope_end,
                                var_name,
                            ) {
                                self.cands.push(Cand {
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
                    }
                }
            }
        }
    }

    /// Fused single-pass check for [`Rule::UnusedMut`] Case 2 (`fn f(mut x: T) { ... }`) at `i`,
    /// called directly from `Pass::on_word` on `W_FN` when `SAW_MUT` is set.
    pub(crate) fn check_unused_mut_fn_at(&mut self, i: usize) using alloc: Alloc<'_> {
        let len = self.toks.len();
        if has_leading_attr(self.text, self.toks, self.match_pos, i, &["allow", "expect"]) {
            return;
        }
        let mut p = i + 1;
        while p < len {
            let tk = self.toks[p];
            if is_punct(tk, b'(') || is_punct(tk, b';') || is_punct(tk, b'{') {
                break;
            }
            p += 1;
        }
        if !self.toks.get(p).is_some_and(|t| is_punct(*t, b'(')) {
            return;
        }
        let Some(rparen) = match_delim(self.match_pos, p) else { return };

        // Scan parameters FIRST: >95% of functions have zero `mut x: T` parameters,
        // avoiding any scan for `{` / body bounds!
        let mut q = p + 1;
        let mut pd = 0u32;
        let mut bd = 0u32;
        let mut ad = 0u32;
        let mut at_param_start = true;
        let mut body_bounds: Option<(usize, usize)> = None;
        let mut body_looked_up = false;
        while q < rparen {
            let tk = self.toks[q];
            if pd == 0 && bd == 0 && ad == 0 && at_param_start && tk.word() == W_MUT {
                if let (Some(var_tok), Some(colon)) =
                    (self.toks.get(q + 1).copied(), self.toks.get(q + 2).copied())
                {
                    if var_tok.k == K::Ident && is_punct(colon, b':') && !is_double_colon(self.toks, q + 2) {
                        let var_name = tok_str(self.text, var_tok);
                        if !var_name.starts_with('_') && var_name != "self" {
                            if !body_looked_up {
                                body_looked_up = true;
                                let mut b = rparen + 1;
                                while b < len {
                                    let btk = self.toks[b];
                                    if is_punct(btk, b';') {
                                        break;
                                    }
                                    if is_punct(btk, b'{') {
                                        if let Some(close_b) = match_delim(self.match_pos, b) {
                                            body_bounds = Some((b, close_b));
                                        }
                                        break;
                                    }
                                    b += 1;
                                }
                            }
                            let Some((open_b, close_b)) = body_bounds else { return };
                            self.cost.add(Rule::UnusedMut);
                            if !var_may_be_mutated(
                                self.text,
                                self.toks,
                                self.match_pos,
                                open_b + 1,
                                close_b,
                                var_name,
                            ) {
                                self.cands.push(Cand {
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
                    K::P(b'(') => pd = pd.saturating_add(1),
                    K::P(b')') => pd = pd.saturating_sub(1),
                    K::P(b'[') => bd = bd.saturating_add(1),
                    K::P(b']') => bd = bd.saturating_sub(1),
                    K::P(b'<') => ad = ad.saturating_add(1),
                    K::P(b'>') => ad = ad.saturating_sub(1),
                    K::P(b',') if pd == 0 && bd == 0 && ad == 0 => at_param_start = true,
                    _ => at_param_start = false,
                }
            }
            q += 1;
        }
    }

    /// Fused single-pass check for [`Rule::HeapLeak`] at `i` (called on `W_LEAK` inside `Pass::on_word`).
    #[inline]
    pub(crate) fn check_heap_leak_at(&mut self, i: usize, tok: Tok) using alloc: Alloc<'_> {
        if self.toks.get(i + 1).is_some_and(|n| is_punct(*n, b'(')) && i > 0 {
            let hit_start = if self.toks.get(i - 1).is_some_and(|p| is_punct(*p, b'.')) {
                self.toks.get(i - 1).map(|p| p.start)
            } else if i >= 2 && is_double_colon(self.toks, i - 2) {
                let is_root = i >= 3 && self.toks.get(i - 3).is_some_and(|p| p.word() == W_ROOT);
                if is_root {
                    None
                } else {
                    self.toks.get(i - 3).map_or(Some(tok.start), |p| Some(p.start))
                }
            } else {
                None
            };
            if let Some(start) = hit_start {
                self.cost.add(Rule::HeapLeak);
                self.cands.push(Cand {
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
        let in_attr = i < state.attr_end;
        self.vec_field_event(i, tok, in_attr, state);
        if let Some(stmt) = &mut state.local {
            match tok.k {
                K::P(b';') if stmt.depth == 0 => {
                    let is_vec = stmt.is_vec;
                    let start = stmt.start;
                    state.local = None;
                    self.vec_run_entry(&mut state.local_run, is_vec, start, tok.end);
                }
                K::P(b'(' | b'[' | b'{') => stmt.depth += 1,
                K::P(b')' | b']' | b'}') if stmt.depth > 0 => stmt.depth -= 1,
                K::P(b':') if stmt.depth == 0 && !is_double_colon(self.toks, i) => {
                    stmt.is_vec |= path_is_vec(self.toks, self.text, i + 1);
                }
                K::P(b'=') if stmt.depth == 0
                    && !self.toks.get(i + 1).is_some_and(|t| matches!(t.k, K::P(b'=' | b'>'))) =>
                {
                    stmt.is_vec |= path_is_vec(self.toks, self.text, i + 1);
                }
                _ => {}
            }
        } else if !in_attr {
            if tok.word() == W_LET {
                state.local = Some(VecLocal { start: tok.start, is_vec: false, depth: 0 });
            } else {
                self.finish_vec_run(&mut state.local_run);
            }
        }
    }

    fn vec_field_event(&mut self, i: usize, tok: Tok, in_attr: bool, state: &mut ParallelVecs)
    using alloc: Alloc<'_> {
        if let Some(mut body) = state.body.take() {
            if body.field.is_none() {
                if is_punct(tok, b'}') {
                    self.finish_vec_run(&mut body.run);
                    return;
                } else if !in_attr {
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
                    _ => {}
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
                _ => {}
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
            self.cands.push(Cand {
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
