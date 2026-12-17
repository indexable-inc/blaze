//! The fix offered for a one-segment value name that does not resolve (E0425): ranked by what is
//! left wrong after it.
//!
//! The checker writes the FACTS (this file's [`Suggests`], a side table of `Checked`): for each
//! hole, the bindings in scope there whose type fits the hole's expected type, each with whether
//! the body uses it anywhere and how many scopes out it is declared. The CHOICE ([`pick`]) also
//! reads the names' spelling, which is text: the checker holds no text (a `Name` is a hash), so
//! the choice is a pure function of the record and the item's own text, which is already an
//! input of the body's key (every binding's spelling is its `Name`). A fix is data
//! ([`Fix`]: the hole's item-relative range and the item-relative range of the bytes that
//! replace it), never a formatted string; the words are made where the finding is drawn
//! (blaze-report `frame::words::HELPS`).
//!
//! Cost: nothing runs for a body with no unresolved one-segment value name: the walk only notes a
//! hole when a diagnostic was pushed at a path (`Machine::named_holes`), and [`collect`] returns
//! at once when there is none (`Suggests::steps == 0`). With holes, one pass over the body's
//! expressions builds the parent column and the use marks, then each hole walks its ancestors
//! and the patterns of the scopes it passes, shadowing checked in a hash set: O(exprs + pats)
//! per hole, the floor (`steps` counts every step; suite/suggest.rs: 200 locals, 404 steps).
//!
//! Not in this leg: module items (needs a world question
//! listing a scope's value names), paths of more than one segment, type names, methods, fields.
//! No recursion: every walk is an explicit stack.

use blaze_own::blaze_int::{idx, len32};
use blaze_own::{Alloc, Vec};

use crate::body::{BinOp, BodyView, Expr, Pat, Stmt};
use crate::diag::{Diag, DiagCode};
use crate::error::{CheckError, Limit, Malformed, table_alloc};
use crate::ids::{ExprId, PatId, Range};
use crate::portable::{PNode, PTy, PTys};

/// What a candidate is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Taken {
    /// A local binding or a parameter: its binding pattern.
    Local(PatId),
}

/// One name in scope at a hole whose type fits it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Cand {
    pub taken: Taken,
    /// The declared name, item-relative: a fix inserts the item's own bytes here.
    pub name: Range,
    /// Its type, in the record's type table.
    pub ty: PTy,
    /// The body reads it nowhere (the hole is no use: it did not resolve).
    pub unused: bool,
    /// Scopes between the hole and the declaration: 0 is the innermost.
    pub depth: u32,
}

/// One unresolved one-segment value name.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Hole {
    /// The name as written, item-relative.
    pub at: Range,
    /// The type the context expects there, when one is known.
    pub expected: Option<PTy>,
    /// Its candidates: `Suggests::cands[first..first + len]`, innermost and latest first.
    pub first: u32,
    pub len: u32,
}

/// The side table: every hole of the body and their candidates.
#[derive(Debug, PartialEq, Eq)]
pub struct Suggests<'a> {
    pub holes: Vec<Hole, Alloc<'a>>,
    pub cands: Vec<Cand, Alloc<'a>>,
    /// The steps [`collect`] took: 0 for a body with no hole.
    pub steps: u32,
}

impl<'a> Suggests<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Suggests<'a> {
        Suggests { holes: Vec::new_in(alloc), cands: Vec::new_in(alloc), steps: 0 }
    }

    /// `hole`'s candidates.
    pub fn cands_of(&self, hole: &Hole) -> &[Cand] {
        let start = idx(hole.first);
        self.cands.get(start..).and_then(|tail| tail.get(..idx(hole.len))).unwrap_or(&[])
    }
}

/// A fix: the bytes at `at` replaced by the item's own bytes at `from` (both item-relative).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Fix {
    pub at: Range,
    pub from: Range,
}

/// What the help says about a hole.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pick {
    /// Nothing fits: no help.
    Nothing,
    /// The one candidate of the right type that nothing uses: "`b` is in scope, is a `u32`, and
    /// is never used".
    Unused(Cand),
    /// The one candidate spelled almost the same: "`count` is in scope and is spelled almost
    /// the same".
    Spelled(Cand),
    /// The best two are equal on every count: both are named, no fix is offered (a wrong fix is
    /// worse than none). Declared order.
    Tied(Cand, Cand),
}

impl Pick {
    /// The fix, for a pick of one.
    pub fn fix(self, hole: &Hole) -> Option<Fix> {
        match self {
            Pick::Unused(c) | Pick::Spelled(c) => Some(Fix { at: hole.at, from: c.name }),
            Pick::Nothing | Pick::Tied(..) => None,
        }
    }
}

/// Which rules [`pick`] applies: all of them, except in the control that shows rule (2)'s
/// effect.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rules {
    All,
    WithoutUnused,
}

/// The item's text, as `pick` reads names from it.
pub trait NameText {
    /// The bytes at `r`, item-relative; `None` when `r` is not in the text.
    fn bytes(&self, r: Range) -> Option<&[u8]>;
}

impl NameText for [u8] {
    fn bytes(&self, r: Range) -> Option<&[u8]> {
        self.get(idx(r.start)..idx(r.end))
    }
}

/// Why `pick` could not decide.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PickError {
    /// A record's range is not in the text it was given: the record and the text disagree.
    NotInText(Range),
}

/// The rank of a candidate: lower is better.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Rank {
    /// 0: of the right type and used nowhere; 1 otherwise.
    used: u8,
    distance: u32,
    depth: u32,
}

/// The one candidate to offer for `hole`, or none.
/// (1) type: done by the checker (only fitting candidates are recorded); (2) a candidate nothing
/// uses ranks first (a name with a leading `_` is unused on purpose and never counts); (3)
/// spelling: edit distance with transposition, at most `max(len, 3) / 3` for a candidate that (2)
/// does not rank; (4) nearness of declaration. Two best equal on every count: [`Pick::Tied`].
pub fn pick(s: &Suggests<'_>, hole: &Hole, text: &dyn NameText, rules: Rules, alloc: Alloc<'_>) -> Result<Pick, PickError> {
    let written = text.bytes(hole.at).ok_or(PickError::NotInText(hole.at))?;
    let limit = written.len().max(3) / 3;
    // A partial ranking is unsafe for automatic fixes. Decline the entire pick if the
    // comparison runs out of work or scratch space, even if an earlier candidate fits.
    let mut cells = 1usize << 22;
    let mut best: Option<(Rank, Cand)> = None;
    let mut second: Option<(Rank, Cand)> = None;
    let mut row = crate::scratch_vec::<u32>(alloc);
    for &c in s.cands_of(hole) {
        let pattern = text.bytes(c.name).ok_or(PickError::NotInText(c.name))?;
        // A binding pattern's range covers `ref`, `mut` and an `@ sub`: the name is its first
        // identifier that is not one of those keywords.
        let bad_range = PickError::NotInText(c.name);
        let (from, name) = binding_name(pattern).ok_or(bad_range)?;
        let Ok(from) = len32(from) else { return Err(bad_range) };
        let start = c.name.start.checked_add(from).ok_or(bad_range)?;
        let Ok(len) = len32(name.len()) else { return Err(bad_range) };
        let end = start.checked_add(len).ok_or(bad_range)?;
        let c = Cand { name: Range { start, end }, ..c };
        let on_purpose = name.strip_prefix(b"r#").unwrap_or(name).first() == Some(&b'_');
        let unused = rules == Rules::All && c.unused && !on_purpose;
        let measured = with alloc = alloc { distance(written, name, &mut row, &mut cells) };
        let Ok(distance) = measured else { return Ok(Pick::Nothing) };
        if !unused && idx(distance) > limit {
            continue;
        }
        let rank = Rank { used: u8::from(!unused), distance, depth: c.depth };
        // Candidates come innermost and latest first; a later one wins only when strictly
        // better, so the order of the record breaks nothing but true ties.
        match best {
            Some((b, _)) if rank >= b => {
                if second.map_or(true, |(s2, _)| rank < s2) {
                    second = Some((rank, c));
                }
            }
            Some(_) | None => {
                second = best;
                best = Some((rank, c));
            }
        }
    }
    Ok(match (best, second) {
        (None, _) => Pick::Nothing,
        (Some((b, x)), Some((s2, y))) if b == s2 => {
            if x.name.start <= y.name.start { Pick::Tied(x, y) } else { Pick::Tied(y, x) }
        }
        (Some((b, c)), _) if b.used == 0 => Pick::Unused(c),
        (Some((_, c)), _) => Pick::Spelled(c),
    })
}

/// The binding's own name in a binding pattern's text, and where it starts.
fn binding_name(pattern: &[u8]) -> Option<(usize, &[u8])> {
    let ident = |b: u8| b == b'_' || b.is_ascii_alphanumeric() || b >= 0x80;
    let mut rest = pattern;
    loop {
        let start = rest.iter().position(|&b| ident(b))?;
        rest = rest.get(start..)?;
        // A raw identifier must be copied with its prefix, including raw keywords.
        let spelling = rest.strip_prefix(b"r#").unwrap_or(rest);
        let end = spelling.iter().position(|&b| !ident(b)).unwrap_or(spelling.len());
        if end == 0 {
            return None;
        }
        let len = rest.len() - spelling.len() + end;
        let word = rest.get(..len)?;
        if word != b"ref" && word != b"mut" {
            return Some((pattern.len() - rest.len(), word));
        }
        rest = rest.get(len..)?;
    }
}

/// Edit distance with adjacent transposition (optimal string alignment), over bytes.
/// Three rows of the shorter operand suffice. Charging the full grid first bounds
/// both work and scratch space, including the empty-string case.
fn distance(a: &[u8], b: &[u8], row: &mut blaze_own::cap::Vec<u32>, cells: &mut usize) -> Result<u32, Limit>
using alloc: Alloc<'_> {
    let (a, b) = if a.len() < b.len() { (b, a) } else { (a, b) };
    let w = b.len().checked_add(1).ok_or(Limit::Steps)?;
    let cost = a.len().checked_add(1).and_then(|n| n.checked_mul(w)).ok_or(Limit::Steps)?;
    *cells = cells.checked_sub(cost).ok_or(Limit::Steps)?;
    let size = 3usize.checked_mul(w).ok_or(Limit::Steps)?;
    row.clear();
    row.try_resize(size, 0).map_err(Limit::Allocation)?;
    for (j, cell) in row.iter_mut().take(w).enumerate() {
        *cell = len32(j).map_err(Limit::Narrowed)?;
    }
    for (i, &x) in a.iter().enumerate() {
        let cur = ((i + 1) % 3) * w;
        let prev = (i % 3) * w;
        let before = ((i + 2) % 3) * w;
        *row.get_mut(cur).ok_or(Limit::Table)? = len32(i + 1).map_err(Limit::Narrowed)?;
        for (j, &y) in b.iter().enumerate() {
            let cost = u32::from(x != y);
            let mut d = (*row.get(prev + j + 1).ok_or(Limit::Table)? + 1)
                .min(*row.get(cur + j).ok_or(Limit::Table)? + 1)
                .min(*row.get(prev + j).ok_or(Limit::Table)? + cost);
            if i > 0 && j > 0 && x == *b.get(j - 1).ok_or(Limit::Table)? && *a.get(i - 1).ok_or(Limit::Table)? == y {
                d = d.min(*row.get(before + j - 1).ok_or(Limit::Table)? + 1);
            }
            *row.get_mut(cur + j + 1).ok_or(Limit::Table)? = d;
        }
    }
    row.get((a.len() % 3) * w + b.len()).copied().ok_or(Limit::Table)
}

/// What `collect` reads of the finished check.
pub(crate) struct Facts<'r, 'a> {
    pub body: &'r BodyView<'r>,
    pub types: PTys<'r>,
    pub expr_ty: &'r [PTy],
    pub local_ty: &'r [PTy],
    pub diags: &'r [Diag],
    /// Each noted hole and the type its context expected (exported; `None`: no expectation).
    pub holes: &'r [(ExprId, Option<PTy>)],
    pub alloc: Alloc<'a>,
}

const NONE: u32 = u32::MAX;

/// The names bound so far in a hole's walk (a `Name`'s hash).
type Seen<'x> = blaze_hash::HashSet<u64, Alloc<'x>>;

/// Whether `t` says nothing to filter by (an error, a hole, a variable left).
fn unknown(types: PTys<'_>, t: PTy) -> Result<bool, CheckError> {
    Ok(matches!(types.node(t)?, PNode::Error | PNode::Infer))
}

/// The operator rule: the other operand's scalar type, for an operand of a builtin arithmetic,
/// bitwise or comparison operator (the Reference, "Arithmetic and Logical Binary Operators": both
/// sides of a builtin operator on scalars are one type).
fn operand_type(f: &Facts<'_, '_>, parent: &[u32], e: ExprId) -> Result<Option<PTy>, CheckError> {
    let Some(&p) = parent.get(e.ix()) else { return Ok(None) };
    if p == NONE {
        return Ok(None);
    }
    let Expr::Binary { op, lhs, rhs } = f.body.expr(ExprId(p))? else { return Ok(None) };
    if matches!(op, BinOp::Shl | BinOp::Shr | BinOp::And | BinOp::Or) {
        return Ok(None);
    }
    let other = if lhs == e { rhs } else { lhs };
    let Some(&t) = f.expr_ty.get(other.ix()) else { return Ok(None) };
    Ok(matches!(f.types.node(t)?, PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)).then_some(t))
}

/// Whether a candidate of type `t` fits `expected`: equal, or either side unknown.
fn fits(types: PTys<'_>, t: PTy, expected: Option<PTy>) -> Result<bool, CheckError> {
    Ok(match expected {
        None => true,
        Some(x) => x == t || unknown(types, x)? || unknown(types, t)?,
    })
}

/// The side table for a finished check: nothing at all when no hole was noted.
pub(crate) fn collect<'a>(f: &Facts<'_, 'a>) -> Result<Suggests<'a>, CheckError> {
    let mut out = Suggests::new_in(f.alloc);
    // Only holes whose E0425 survived (a probe rolled back may have noted one).
    if f.holes.is_empty() {
        return Ok(out);
    }
    let mut live = blaze_hash::HashSet::new_in(f.alloc);
    for d in f.diags {
        if d.code == DiagCode::UnresolvedPath {
            live.insert(d.at);
        }
    }
    if !f.holes.iter().any(|&(e, _)| live.contains(&f.body.expr_range(e))) {
        return Ok(out);
    }
    let n = f.body.exprs.len();
    let mut steps: u32 = 0;
    // The parent column and the use marks: one pass.
    let table_limit = CheckError::Limit(Limit::Table);
    let step_limit = CheckError::Limit(Limit::Steps);
    // These dense columns require exactly one slot per input row. No reservation
    // is based on an expression or pattern id from the body.
    let mut parent = crate::scratch_vec::<u32>(f.alloc);
    with alloc = f.alloc { parent.try_resize(n, NONE) }.map_err(table_alloc)?;
    let mut used = crate::scratch_vec::<bool>(f.alloc);
    with alloc = f.alloc { used.try_resize(f.body.pats.len(), false) }.map_err(table_alloc)?;
    let mut kids = crate::scratch_vec::<ExprId>(f.alloc);
    for (i, &e) in f.body.exprs.iter().enumerate() {
        steps = steps.checked_add(1).ok_or(step_limit)?;
        if let Expr::Local(p) = e {
            *used.get_mut(p.ix()).ok_or(CheckError::Malformed(Malformed::Pat(p)))? = true;
        }
        kids.clear();
        f.body.children(e, &mut kids, f.alloc)?;
        for k in kids.iter() {
            let slot = parent.get_mut(k.ix()).ok_or(CheckError::Malformed(Malformed::Expr(*k)))?;
            *slot = crate::table_index(i)?;
        }
    }
    // Names already bound nearer the hole: membership only, never iterated.
    let mut seen: Seen<'_> = Seen::new_in(f.alloc);
    let mut pats = crate::scratch_vec::<PatId>(f.alloc);
    let mut lets = crate::scratch_vec::<ExprId>(f.alloc);
    let mut visited = blaze_hash::HashSet::new_in(f.alloc);
    for &(hole, expected) in f.holes {
        let at = f.body.expr_range(hole);
        // Once per place: a hole noted twice (a re-walk) is one.
        if !live.contains(&at) || !visited.insert(hole) {
            continue;
        }
        let expected = match expected {
            Some(t) if !unknown(f.types, t)? => Some(t),
            Some(_) | None => operand_type(f, &parent, hole)?,
        };
        let first = crate::table_index(out.cands.len())?;
        // An ancestor and a let-chain operand each have one place in a lowered tree.
        let mut remaining = n.saturating_mul(2);
        seen.clear();
        let mut depth = 0u32;
        let mut child = hole;
        let mut locals_end = false;
        // Ancestors, innermost first: each scope's bindings visible at `child`.
        loop {
            remaining = remaining.checked_sub(1).ok_or(step_limit)?;
            steps = steps.checked_add(1).ok_or(step_limit)?;
            let &p = parent.get(child.ix())
                .ok_or(CheckError::Malformed(Malformed::Expr(child)))?;
            if p == NONE {
                break;
            }
            let pe = ExprId(p);
            pats.clear();
            match f.body.expr(pe)? {
                Expr::Block { stmts, .. } | Expr::ConstBlock { stmts, .. } => {
                    let list = f.body.stmt_list(stmts)?;
                    let mut k = list.len();
                    for (j, &s) in list.iter().enumerate() {
                        let holds = match f.body.stmt(s)? {
                            Stmt::Let { init, else_, .. } => init == Some(child) || else_ == Some(child),
                            Stmt::Expr { expr, .. } => expr == child,
                            Stmt::Item => false,
                        };
                        if holds {
                            k = j;
                            break;
                        }
                    }
                    // Latest first.
                    for &s in list.iter().take(k).rev() {
                        if let Stmt::Let { pat, .. } = f.body.stmt(s)? {
                            with alloc = f.alloc { pats.try_push(pat) }.map_err(|r| table_alloc(r.why))?;
                        }
                    }
                    locals_end = matches!(f.body.expr(pe)?, Expr::ConstBlock { .. });
                }
                Expr::Match { arms, .. } => {
                    for arm in f.body.arm_list(arms)? {
                        if arm.body == child || arm.guard == Some(child) {
                            with alloc = f.alloc { pats.try_push(arm.pat) }.map_err(|r| table_alloc(r.why))?;
                        }
                    }
                }
                Expr::Closure { params, body, .. } if body == child => {
                    with alloc = f.alloc { pats.try_extend_from_slice(f.body.pat_list(params)?) }.map_err(table_alloc)?;
                }
                Expr::If { cond, then, .. } if then == child => with alloc = f.alloc { lets.try_push(cond) }.map_err(|r| table_alloc(r.why))?,
                Expr::Binary { op: BinOp::And, lhs, rhs } if rhs == child => with alloc = f.alloc { lets.try_push(lhs) }.map_err(|r| table_alloc(r.why))?,
                Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Path(..) | Expr::Paren(..)
                | Expr::If { .. } | Expr::Let { .. } | Expr::Loop { .. } | Expr::Break { .. }
                | Expr::Continue { .. } | Expr::Return { .. } | Expr::Become { .. } | Expr::Call { .. }
                | Expr::MethodCall { .. } | Expr::Field { .. } | Expr::TupleField { .. } | Expr::Unary { .. }
                | Expr::Binary { .. } | Expr::Assign { .. } | Expr::AssignOp { .. } | Expr::Ref { .. }
                | Expr::Cast { .. } | Expr::Tuple { .. } | Expr::Array { .. } | Expr::Repeat { .. }
                | Expr::Struct { .. } | Expr::Record { .. } | Expr::Index { .. } | Expr::Closure { .. }
                | Expr::FormatArgs { .. } | Expr::Await(..) | Expr::Do(..) | Expr::Defer(..)
                | Expr::AsyncBlock { .. } | Expr::Underscore | Expr::OffsetOf { .. } | Expr::RawRef { .. }
                | Expr::OutRef { .. } | Expr::Asm { .. } => {}
            }
            // `let` operands of a condition (a let chain): their patterns.
            while let Some(c) = lets.pop() {
                remaining = remaining.checked_sub(1).ok_or(step_limit)?;
                steps = steps.checked_add(1).ok_or(step_limit)?;
                match f.body.expr(c)? {
                    Expr::Let { pat, .. } => with alloc = f.alloc { pats.try_push(pat) }.map_err(|r| table_alloc(r.why))?,
                    Expr::Binary { op: BinOp::And, lhs, rhs } => with alloc = f.alloc { lets.try_extend_from_slice(&[rhs, lhs]) }.map_err(table_alloc)?,
                    Expr::Paren(x) => with alloc = f.alloc { lets.try_push(x) }.map_err(|r| table_alloc(r.why))?,
                    Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Path(..) | Expr::Block { .. }
                    | Expr::If { .. } | Expr::Match { .. } | Expr::Loop { .. } | Expr::Break { .. }
                    | Expr::Continue { .. } | Expr::Return { .. } | Expr::Become { .. } | Expr::Call { .. }
                    | Expr::MethodCall { .. } | Expr::Field { .. } | Expr::TupleField { .. } | Expr::Unary { .. }
                    | Expr::Binary { .. } | Expr::Assign { .. } | Expr::AssignOp { .. } | Expr::Ref { .. }
                    | Expr::Cast { .. } | Expr::Tuple { .. } | Expr::Array { .. } | Expr::Repeat { .. }
                    | Expr::Struct { .. } | Expr::Record { .. } | Expr::Index { .. } | Expr::Closure { .. }
                    | Expr::FormatArgs { .. } | Expr::Await(..) | Expr::Do(..) | Expr::Defer(..)
                    | Expr::AsyncBlock { .. } | Expr::Underscore | Expr::OffsetOf { .. } | Expr::RawRef { .. }
                    | Expr::OutRef { .. } | Expr::ConstBlock { .. } | Expr::Asm { .. } => {}
                }
            }
            if !pats.is_empty() {
                add_bindings(f, &pats, depth, expected, &used, &mut seen, &mut out, &mut steps)?;
                depth = depth.checked_add(1).ok_or(step_limit)?;
            }
            if locals_end {
                break;
            }
            child = pe;
        }
        if !locals_end {
            pats.clear();
            with alloc = f.alloc { pats.try_extend_from_slice(f.body.params) }.map_err(table_alloc)?;
            add_bindings(f, &pats, depth, expected, &used, &mut seen, &mut out, &mut steps)?;
        }
        let len = crate::table_index(out.cands.len())?.checked_sub(first).ok_or(table_limit)?;
        out.holes.try_push(Hole { at, expected, first, len }).map_err(|r| table_alloc(r.why))?;
    }
    out.steps = steps;
    Ok(out)
}

/// The bindings of `roots` (in order; within a pattern, as written) not shadowed by a name
/// already seen, as candidates at `depth` when their type fits.
#[expect(clippy::too_many_arguments, reason = "one call site per scope kind; the walk's state")]
fn add_bindings<'a>(
    f: &Facts<'_, 'a>,
    roots: &[PatId],
    depth: u32,
    expected: Option<PTy>,
    used: &[bool],
    seen: &mut Seen<'_>,
    out: &mut Suggests<'a>,
    steps: &mut u32,
) -> Result<(), CheckError> {
    let mut stack = crate::scratch_vec::<PatId>(f.alloc);
    let mut remaining = f.body.pats.len();
    let step_limit = CheckError::Limit(Limit::Steps);
    for &root in roots {
        with alloc = f.alloc { stack.try_push(root) }.map_err(|r| table_alloc(r.why))?;
        while let Some(p) = stack.pop() {
            remaining = remaining.checked_sub(1).ok_or(step_limit)?;
            *steps = steps.checked_add(1).ok_or(step_limit)?;
            match f.body.pat(p)? {
                Pat::Bind { name, sub, .. } => {
                    with alloc = f.alloc { stack.try_extend_from_iter(sub) }.map_err(table_alloc)?;
                    if !seen.insert(name.0) {
                        continue;
                    }
                    let ty = f.local_ty.get(p.ix()).copied().ok_or(CheckError::Malformed(Malformed::Pat(p)))?;
                    if fits(f.types, ty, expected)? {
                        let unused = !*used.get(p.ix()).ok_or(CheckError::Malformed(Malformed::Pat(p)))?;
                        out.cands.try_push(Cand { taken: Taken::Local(p), name: f.body.pat_range(p), ty, unused, depth })
                            .map_err(|r| table_alloc(r.why))?;
                    }
                }
                Pat::Tuple { elems, .. } | Pat::Slice { elems, .. } | Pat::TupleStruct { elems, .. } => {
                    // Reversed, so the stack pops them as written.
                    let children = f.body.pat_list(elems)?;
                    if children.len() > remaining.saturating_sub(stack.len()) {
                        return Err(step_limit);
                    }
                    with alloc = f.alloc { stack.try_extend_from_iter(children.iter().rev().copied()) }.map_err(table_alloc)?;
                }
                Pat::Ref { inner, .. } => with alloc = f.alloc { stack.try_push(inner) }.map_err(|r| table_alloc(r.why))?,
                Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                    let children = f.body.field_pat_list(fields)?;
                    if children.len() > remaining.saturating_sub(stack.len()) {
                        return Err(step_limit);
                    }
                    with alloc = f.alloc { stack.try_extend_from_iter(children.iter().rev().map(|fp| fp.pat)) }
                        .map_err(table_alloc)?;
                }
                // Every alternative binds the same names: the first says them.
                Pat::Or { alts } => with alloc = f.alloc { stack.try_extend_from_iter(f.body.pat_list(alts)?.first().copied()) }
                    .map_err(table_alloc)?,
                Pat::Missing | Pat::Wild | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_) | Pat::Range { .. } | Pat::Regex { .. } => {}
            }
        }
    }
    Ok(())
}
