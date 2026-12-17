//! The linear matcher: an arm's locations run over the call's tokens left to right, with the
//! bindings written once, in the form the transcriber reads.
//!
//! The Reference, "Macros By Example", is the rule. "When matching, no lookahead is performed;
//! if the compiler cannot unambiguously determine how to parse the macro invocation one token
//! at a time, then it is an error": so a place in a matcher is decided by the token under it.
//! A repetition's start and end are the only places with two ways on (stay or leave), and each
//! way is looked at before a position is made for it ([`fit`]): the way whose next location is
//! a fixed token that is not the input's token is never taken. What is left is almost always
//! ONE position, and one position writes its bindings straight into [`Flat`]. Where two ways
//! both take the token (`$($x:ident),* $(,)?` at a `,`), the positions go on side by side, as
//! the rule's "one token at a time" has it, each with the few events it has made since they
//! parted ([`Event`]); the one that survives writes its events and goes on alone.
//!
//! A fragment is parsed once, where exactly one position waits on it, by the grammar's entry
//! for its kind (`matcher::match_meta_var`), and bound as a range of the input's tokens.
//! A repetition of one `tt` that runs to its group's close (`{ $($body:tt)* }`) is taken in
//! one loop over the group's trees.
//!
//! Bindings ([`Flat`]): per binder, its fragments in the order bound; per repetition, for each
//! time it was reached, how many iterations had been made before. "A metavariable must appear
//! in exactly the same number, kind, and nesting order of repetitions in the transcriber as it
//! did in the matcher": so a binder's fragment for the iterations `[i1, i2, ..]` is found by
//! one offset per level, with no tree.
//!
//! What this does not decide is left to the exact mode (`matcher`, the position-set matcher,
//! which also makes a failing call's diagnostic): an arm that binds one name twice (rustc
//! refuses the definition: "duplicate matcher binding"), and a step where a fixed token and a
//! separator of another length take the same token ([`Outcome::Exact`]).

use crate::atoms::wide;
use crate::error::{StreamError, Table};
use crate::frame::Frame;
use blaze_own::{Alloc, DropWith};
use blaze_own::cap::Vec as CapVec;
use crate::guarded::{Guarded, guard};

use super::{
    Arm, Bound as Refused, ConcatElem, DEPTH_BOUND, Def, Engine, Frag, Loc, NONE, Op, Program,
    REP_LIMIT, RepKind, push_match,
    input::{Level, View, same_puncts},
    matcher::{Fragment, Origin, Toks, expect_separator, expect_tt, match_meta_var, same_literal, token_at},
};
use crate::tokens::{Delim, Raw, Spacing, TokenKind};

/// What a node of a match's bindings is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum NodeKind {
    /// A repetition that matched no time.
    Empty,
    Fragment(Fragment),
    /// What a failed match bound (the exact mode's bindings alone).
    Missing(Frag),
    /// A repetition's iterations, this many.
    Nested(u32),
}

/// A match's bindings as the transcriber reads them: the seam between the matchers
/// (`strategy-is-a-type-parameter`).
pub(crate) trait Values {
    type Node: Copy;
    /// The binder's value outside every repetition; `None` for a name no binder declares.
    fn root(&self, binder: u32) -> Option<Self::Node>;
    fn kind(&self, node: Self::Node) -> NodeKind;
    /// Iteration `idx` of a [`NodeKind::Nested`] node.
    fn child(&self, node: Self::Node, idx: u32) -> Self::Node;
}

/// An arm's nesting.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ArmNest {
    /// The arm's repetitions are `Program::reps[rep_lo..rep_lo + reps]`.
    pub(crate) rep_lo: u32,
    pub(crate) reps: u32,
    /// The arm binds one name twice.
    pub(crate) dup: bool,
}

/// The nesting of a definition's matchers, read from its locations once a definition.
pub(crate) struct Nests<'a> {
    tables: Guarded<'a, NestTables>,
}

#[blaze::linear]
struct NestTables {
    /// For each binder (`Arm::names + binder`), the innermost repetition around it, or [`NONE`].
    var_rep: CapVec<u32>,
    /// No template use of this binder needs to address a single iteration.
    direct: CapVec<bool>,
    /// For each repetition, the one around it, or [`NONE`].
    rep_parent: CapVec<u32>,
    /// For each repetition, how many are around it.
    rep_depth: CapVec<u32>,
    arms: CapVec<ArmNest>,
}

impl<'a> DropWith<Alloc<'a>> for NestTables {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { var_rep, direct, rep_parent, rep_depth, arms } = self;
        let _arms = guard(arms, alloc);
        let _rep_depth = guard(rep_depth, alloc);
        let _rep_parent = guard(rep_parent, alloc);
        let _direct = guard(direct, alloc);
        let _var_rep = guard(var_rep, alloc);
    }
}

impl<'a> Nests<'a> {
    /// Declared depth survives even a match with zero iterations.
    pub(super) fn binder_depth(&self, arm: &Arm, binder: u32) -> u32 {
        let tables = &self.tables.0;
        match arm.names.checked_add(binder).and_then(|i| tables.var_rep.get(wide(i))).copied() {
            None | Some(NONE) => 0,
            Some(rep) => tables.rep_depth.get(wide(rep)).map_or(0, |depth| *depth + 1),
        }
    }

    pub(crate) fn new_in(alloc: Alloc<'a>) -> Self {
        Nests {
            tables: guard(NestTables {
                var_rep: CapVec::new(),
                direct: CapVec::new(),
                rep_parent: CapVec::new(),
                rep_depth: CapVec::new(),
                arms: CapVec::new(),
            }, alloc),
        }
    }
}

/// Fills `program.nests` from its arms' locations. A definition with an error has none: no
/// call of it is matched.
pub(crate) fn nest(program: &mut Program<'_>) {
    with alloc = program.nests.tables.1 {
        if nest_in(program).is_none() {
            program.error = Some(super::DefError::Message("invalid macro repetition table"));
        }
    }
}

#[cfg(test)]
pub(super) fn force_exact(program: &mut Program<'_>) {
    for arm in program.nests.tables.0.arms.iter_mut() {
        arm.dup = true;
    }
}

fn nest_in(program: &mut Program<'_>) -> Option<()> using alloc: Alloc<'_> {
    const UNSEEN: u32 = NONE - 1;
    if program.error.is_some() {
        return Some(());
    }
    let Program { columns, binder_count, nests, .. } = program;
    let super::ProgramColumns { arms, locs, reps, ops, concat, .. } = &columns.0;
    let nests = &mut nests.tables.0;
    nests.var_rep.resize(wide(*binder_count), UNSEEN);
    nests.direct.resize(wide(*binder_count), true);
    nests.rep_parent.resize(reps.len(), NONE);
    nests.rep_depth.resize(reps.len(), 0);
    for arm in arms.iter() {
        // Only skip references in top-level, separator-free `$($x)*` runs. A single
        // other use (including a count or concat) requires ordinary bindings.
        let direct = nests.direct.get_mut(wide(arm.names)..wide(arm.names.checked_add(arm.binders)?))?;
        let mut outer_end = arm.ops;
        let mut pc = arm.ops;
        while pc < arm.ops_end {
            match *ops.get(wide(pc))? {
                Op::Repeat { end, sep, .. } if pc >= outer_end => {
                    if sep == NONE && pc.checked_add(2) == Some(end)
                        && matches!(ops.get(wide(pc) + 1), Some(Op::Var { .. })) {
                        pc = end;
                        continue;
                    }
                    outer_end = end;
                }
                Op::Var { binder, .. } | Op::Ignore { binder, .. } | Op::Count { binder, .. }
                    if binder != NONE => *direct.get_mut(wide(binder))? = false,
                Op::Concat { start, len, .. } => {
                    for &elem in concat.get(wide(start)..wide(start.checked_add(len)?))? {
                        if let ConcatElem::Var { binder, .. } = elem {
                            if binder != NONE {
                                *direct.get_mut(wide(binder))? = false;
                            }
                        }
                    }
                }
                Op::Tok(_) | Op::Crate(_) | Op::Puncts { .. } | Op::Var { .. }
                | Op::Group { .. } | Op::Repeat { .. } | Op::Ignore { .. }
                | Op::Index { .. } | Op::Len { .. } | Op::Count { .. } => {}
            }
            pc += 1;
        }
        let (mut cur, mut depth) = (NONE, 0u32);
        let (mut lo, mut hi) = (NONE, 0u32);
        let mut dup = false;
        let mut at = wide(arm.locs);
        loop {
            match *locs.get(at)? {
                Loc::Eof => break,
                Loc::RepStart(rep) => {
                    *nests.rep_parent.get_mut(wide(rep))? = cur;
                    *nests.rep_depth.get_mut(wide(rep))? = depth;
                    cur = rep;
                    depth += 1;
                    lo = lo.min(rep);
                    hi = hi.max(rep + 1);
                }
                Loc::RepEnd(rep) => {
                    cur = *nests.rep_parent.get(wide(rep))?;
                    depth = depth.checked_sub(1)?;
                }
                Loc::Var { binder, .. } => {
                    let slot = nests.var_rep.get_mut(wide(arm.names.checked_add(binder)?))?;
                    dup |= *slot != UNSEEN;
                    *slot = cur;
                }
                Loc::Literal(_) | Loc::Ident(_) | Loc::Crate(_) | Loc::Punct { .. }
                | Loc::Subtree(_) | Loc::Open(_) | Loc::Close(_) => {}
            }
            at += 1;
        }
        let rep_lo = if lo == NONE { 0 } else { lo };
        nests.arms.push(ArmNest { rep_lo, reps: hi.saturating_sub(rep_lo), dup });
    }
    Some(())
}

/// What a position did to the bindings.
#[derive(Clone, Copy, Debug)]
enum Event {
    Bind(u32, Fragment),
    /// The repetition was reached (and may make no iteration).
    Enter(u32),
    /// An iteration of the repetition began.
    Iter(u32),
}

/// The bindings of one match, flat.
#[blaze::linear]
pub(crate) struct Flat<'p> {
    nests: &'p Nests<'p>,
    /// The arm's `Arm::names`, binder count and first repetition.
    names: u32,
    binders: u32,
    rep_lo: u32,
    /// Per binder, its fragments in the order bound: one per iteration of its innermost
    /// repetition, counted over the whole match.
    vals: CapVec<ValuesOfBinder>,
    /// Per repetition, for each time it was reached (once per iteration of the repetition
    /// around it), how many iterations it had made before.
    offs: CapVec<CapVec<u32>>,
    /// Per repetition, its iterations so far.
    total: CapVec<u32>,
}

#[blaze::linear]
struct ValuesOfBinder {
    fragments: CapVec<Fragment>,
    /// A single unseparated run instead of individual fragments. Its count is
    /// already kept in `Flat::total`, as for every other repetition.
    run: Option<Toks>,
}

/// A node of [`Flat`]: `binder` under `level` repetitions, at the iteration `ord` of the
/// innermost of them (counted over the whole match).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct FlatNode {
    binder: u32,
    level: u32,
    ord: u32,
}

impl<'p> Flat<'p> {
    fn begin(&mut self, arm: &Arm, nest: ArmNest) -> Result<(), Refused> using alloc: Alloc<'_> {
        (self.names, self.binders, self.rep_lo) = (arm.names, arm.binders, nest.rep_lo);
        let (binders, reps) = (wide(arm.binders), wide(nest.reps));
        let full = Refused::Stream(StreamError::TooLarge { table: Table::Tokens });
        crate::limit::check_table::<ValuesOfBinder>(0, binders, Table::Tokens).map_err(Refused::Stream)?;
        crate::limit::check_table::<CapVec<u32>>(0, reps, Table::Tokens).map_err(Refused::Stream)?;
        self.vals.try_reserve(binders.saturating_sub(self.vals.len())).map_err(|_| full)?;
        self.offs.try_reserve(reps.saturating_sub(self.offs.len())).map_err(|_| full)?;
        while self.vals.len() < binders {
            self.vals.push(ValuesOfBinder { fragments: CapVec::new(), run: None });
        }
        while self.offs.len() < reps {
            self.offs.push(CapVec::new());
        }
        for vals in self.vals.iter_mut().take(binders) {
            vals.fragments.clear();
            vals.run = None;
        }
        for offs in self.offs.iter_mut().take(reps) {
            offs.clear();
        }
        self.total.clear();
        self.total.try_resize(reps, 0).map_err(|_| full)
    }

    #[inline]
    fn apply(&mut self, event: Event) -> Result<(), Refused> using alloc: Alloc<'_> {
        match event {
            Event::Bind(binder, fragment) => push_match(
                &mut self.vals.get_mut(wide(binder)).ok_or(Refused::Invalid)?.fragments, fragment)?,
            Event::Enter(rep) => {
                let rep = wide(rep.checked_sub(self.rep_lo).ok_or(Refused::Invalid)?);
                let total = *self.total.get(rep).ok_or(Refused::Invalid)?;
                push_match(self.offs.get_mut(rep).ok_or(Refused::Invalid)?, total)?;
            }
            Event::Iter(rep) => {
                let rep = wide(rep.checked_sub(self.rep_lo).ok_or(Refused::Invalid)?);
                *self.total.get_mut(rep).ok_or(Refused::Invalid)? += 1;
            }
        }
        Ok(())
    }

    pub(super) fn run(&self, binder: u32) -> Option<(Toks, u32)> {
        if binder >= self.binders {
            return None;
        }
        let toks = self.vals.get(wide(binder))?.run?;
        let rep = *self.nests.tables.0.var_rep.get(wide(self.names.checked_add(binder)?))?;
        Some((toks, *self.total.get(wide(rep.checked_sub(self.rep_lo)?))?))
    }

    /// The repetition `level` repetitions deep around `binder`, or `None` when the binder is
    /// under only `level` of them.
    fn rep_at(&self, binder: u32, level: u32) -> Option<u32> {
        let mut rep = *self.nests.tables.0.var_rep.get(wide(self.names.checked_add(binder)?))?;
        if rep == NONE {
            return None;
        }
        let depth = *self.nests.tables.0.rep_depth.get(wide(rep))? + 1;
        if level >= depth {
            return None;
        }
        for _ in 0..depth - 1 - level {
            rep = *self.nests.tables.0.rep_parent.get(wide(rep))?;
        }
        Some(rep)
    }

    /// Global iteration ordinals for this occurrence, ending at the next
    /// occurrence's first ordinal or the repetition total.
    fn iterations(&self, rep: u32, ord: u32) -> Option<core::ops::Range<u32>> {
        let rep = wide(rep.checked_sub(self.rep_lo)?);
        let offs = self.offs.get(rep)?;
        let start = *offs.get(wide(ord))?;
        let end = offs.get(wide(ord.checked_add(1)?)).or_else(|| self.total.get(rep))?;
        Some(start..*end)
    }
}

impl Values for Flat<'_> {
    type Node = FlatNode;

    fn root(&self, binder: u32) -> Option<FlatNode> {
        (binder < self.binders).then_some(FlatNode { binder, level: 0, ord: 0 })
    }

    fn kind(&self, node: FlatNode) -> NodeKind {
        match self.rep_at(node.binder, node.level) {
            None => self.vals.get(wide(node.binder))
                .and_then(|vals| vals.fragments.get(wide(node.ord)))
                .copied().map_or(NodeKind::Empty, NodeKind::Fragment),
            Some(rep) => match self.iterations(rep, node.ord) {
                Some(range) if range.start < range.end => NodeKind::Nested(range.end - range.start),
                Some(_) | None => NodeKind::Empty,
            },
        }
    }

    fn child(&self, node: FlatNode, idx: u32) -> FlatNode {
        // An absent iteration has no value. NONE cannot be a stored ordinal.
        let ord = self.rep_at(node.binder, node.level)
            .and_then(|rep| self.iterations(rep, node.ord))
            .and_then(|range| range.start.checked_add(idx).filter(|&ord| ord < range.end))
            .unwrap_or(NONE);
        FlatNode { binder: node.binder, level: node.level + 1, ord }
    }
}

/// Whether two bindings are the same values: every binder's node, and under it every
/// iteration's. The oracle's comparison of the two matchers.
pub(crate) fn same<A: Values>(
    a: &A, b: &Flat<'_>, binders: u32, frame: &Frame, view: &View<'_, '_>,
) -> bool {
    with alloc = Alloc::of(frame) {
        same_in(a, b, binders, view)
    }
}

fn same_in<A: Values>(
    a: &A, b: &Flat<'_>, binders: u32, view: &View<'_, '_>,
) -> bool using alloc: Alloc<'_> {
    let mut storage = guard(CapVec::<(A::Node, FlatNode)>::new(), alloc);
    let work = &mut storage.0;
    for binder in 0..binders {
        match (a.root(binder), b.root(binder)) {
            (Some(x), Some(y)) => {
                if let Some((toks, len)) = b.run(binder) {
                    if a.kind(x) != NodeKind::Nested(len) {
                        return false;
                    }
                    let mut src = Level { at: toks.at, end: toks.end };
                    for idx in 0..len {
                        let at = src.at;
                        if !expect_tt(view, &mut src)
                            || a.kind(a.child(x, idx)) != NodeKind::Fragment(tt_fragment(view, at, src.at))
                        {
                            return false;
                        }
                    }
                    if !src.is_empty() {
                        return false;
                    }
                } else {
                    work.push((x, y));
                }
            }
            (None, None) => {}
            (Some(_), None) | (None, Some(_)) => return false,
        }
    }
    while let Some((x, y)) = work.pop() {
        let (kx, ky) = (a.kind(x), b.kind(y));
        if kx != ky {
            return false;
        }
        if let NodeKind::Nested(len) = kx {
            for idx in 0..len {
                work.push((a.child(x, idx), b.child(y, idx)));
            }
        }
    }
    true
}

fn tt_fragment(view: &View<'_, '_>, at: u32, end: u32) -> Fragment {
    let whole = view.kind(at) == TokenKind::Open(Delim::Invisible) && view.close_of(at) + 1 == end;
    let origin = if whole { Origin::Ast } else { Origin::Raw };
    Fragment::Tokens { toks: Toks { at, end }, origin }
}

/// Can the copy omit `set_last_alone` at this internal tree boundary? A trailing
/// punct written Joint needs the correction. Inside trailing closes even a
/// JointHidden punct might have been rejoined to the first close. These suffixes
/// are disjoint across trees, including empty and invisible groups.
fn needs_boundary(view: &View<'_, '_>, end: u32) -> bool {
    let mut last = end - 1;
    while matches!(view.kind(last), TokenKind::Close(_)) {
        last -= 1;
    }
    match view.kind(last) {
        TokenKind::Punct { spacing: Spacing::Joint, .. } => true,
        TokenKind::Punct { spacing: Spacing::JointHidden, .. } => last + 1 < end,
        TokenKind::Punct { spacing: Spacing::Alone, .. } | TokenKind::Ident { .. }
        | TokenKind::Literal { .. } | TokenKind::Open(_) | TokenKind::Close(_) => false,
    }
}

/// A position: a place in the arm's matcher, and the events it has made since it parted from
/// the other positions (`Linear::events[_]`, newest first).
#[derive(Clone, Copy, Debug)]
struct Thread {
    dot: u32,
    pend: u32,
    /// Where the input goes on once the token this position waits on is taken, when that is
    /// not the next token: glued punctuation, a separator.
    after: u32,
    sep: bool,
}

/// How a location takes the token under it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Fit {
    /// Not a fixed token: a metavariable, a repetition's start or end.
    Later,
    No,
    /// Takes the token; the input goes on at this index, or after the token ([`NONE`]).
    Token(u32),
    /// A group of the pattern over a group of the input: the next location takes its open.
    Inside,
    /// The matcher's end at the input's end.
    End,
}

/// The token under the positions of one step.
#[derive(Clone, Copy)]
struct Under {
    src: Level,
    /// The group's end, where a `Close` is taken.
    closed: bool,
    /// The input's end.
    at_end: bool,
}

/// How `loc` takes the token under it, by the token alone.
fn fit(view: &View<'_, '_>, def: Def<'_>, loc: Loc, under: Under, glued: &mut Option<u8>) -> Fit {
    let src = under.src;
    let token = (!src.is_empty()).then_some(src.at);
    let taken = |yes: bool| if yes { Fit::Token(NONE) } else { Fit::No };
    match loc {
        Loc::Var { .. } | Loc::RepStart(_) | Loc::RepEnd(_) => Fit::Later,
        Loc::Eof => match under.at_end {
            true => Fit::End,
            false => Fit::No,
        },
        Loc::Subtree(delim) => match token {
            Some(at) if view.kind(at) == TokenKind::Open(delim) => Fit::Inside,
            Some(_) | None => Fit::No,
        },
        Loc::Open(_) => taken(token.map_or(false, |at| matches!(view.kind(at), TokenKind::Open(_)))),
        Loc::Close(_) => taken(under.closed),
        Loc::Literal(lhs) => taken(token.map_or(false, |at| same_literal(view, at, def, lhs))),
        Loc::Ident(lhs) => taken(token.map_or(false, |at| super::matcher::same_name(view, at, def, lhs))),
        Loc::Crate(_) => taken(match token.map(|at| view.kind(at)) {
            Some(TokenKind::Ident { raw, .. }) => raw == Raw::No && view.bytes(src.at) == b"$crate",
            Some(TokenKind::Literal { .. } | TokenKind::Punct { .. }
            | TokenKind::Open(_) | TokenKind::Close(_)) | None => false,
        }),
        Loc::Punct { at: lhs, len: lhs_len } => {
            let len = *glued.get_or_insert_with(|| match token {
                Some(at) => view.glued(at, src.end),
                None => 0,
            });
            match len > 0 && same_puncts(view, src.at, len, def, lhs, lhs_len) {
                true => Fit::Token(src.at + u32::from(len)),
                false => Fit::No,
            }
        }
    }
}

/// What either matcher says of an arm.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Outcome {
    /// The arm matches, with bindings in the active matcher's buffer.
    Matched,
    Failed,
    /// Multiple parses compete at this token. No later arm may be tried.
    Ambiguous(super::At),
    /// Not decided here: the exact mode matches the arm (the module's last paragraph).
    Exact,
}

/// Fixed-token alternatives can advance together, but parsing a fragment must
/// commit to one position without looking at the rest of the input.
pub(super) fn ambiguous(fragments: usize, tokens: usize) -> bool {
    fragments > 1 || (fragments == 1 && tokens != 0)
}

/// The linear matcher's lists, kept across the arms of a call.
#[blaze::linear]
pub(crate) struct Linear<'p> {
    work: CapVec<Thread>,
    next: CapVec<Thread>,
    eof: CapVec<Thread>,
    /// The positions waiting on a fragment: the fragment, and the input after it.
    bb: CapVec<(Thread, Fragment, u32)>,
    /// The events of positions not alone: the event, and the one before it or [`NONE`].
    events: CapVec<(Event, u32)>,
    order: CapVec<u32>,
    /// The input after each group the positions are inside.
    stack: CapVec<Level>,
    pub(crate) flat: Flat<'p>,
}

impl<'a> DropWith<Alloc<'a>> for ValuesOfBinder {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.fragments.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for Flat<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let _total = guard(self.total, alloc);
        let _offs = super::Elements(self.offs, alloc);
        let _vals = super::Elements(self.vals, alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for Linear<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let _flat = guard(self.flat, alloc);
        let _stack = guard(self.stack, alloc);
        let _order = guard(self.order, alloc);
        let _events = guard(self.events, alloc);
        let _bb = guard(self.bb, alloc);
        let _eof = guard(self.eof, alloc);
        let _next = guard(self.next, alloc);
        let _work = guard(self.work, alloc);
    }
}

impl<'p> Linear<'p> {
    pub(crate) fn new_in<'f>(program: &'p Program<'p>, frame: &'f Frame) -> Guarded<'f, Self> {
        guard(Linear {
            work: CapVec::new(),
            next: CapVec::new(),
            eof: CapVec::new(),
            bb: CapVec::new(),
            events: CapVec::new(),
            order: CapVec::new(),
            stack: CapVec::new(),
            flat: Flat {
                nests: &program.nests,
                names: 0,
                binders: 0,
                rep_lo: 0,
                vals: CapVec::new(),
                offs: CapVec::new(),
                total: CapVec::new(),
            },
        }, Alloc::of(frame))
    }

    /// Writes the events ending at `pend`, oldest first: the position that made them is the
    /// only one left, so every other event is of a position that ended.
    fn flush(&mut self, mut pend: u32) -> Result<(), Refused> using alloc: Alloc<'_> {
        while pend != NONE {
            push_match(&mut self.order, pend)?;
            pend = self.events.get(wide(pend)).ok_or(Refused::Invalid)?.1;
        }
        while let Some(at) = self.order.pop() {
            self.flat.apply(self.events.get(wide(at)).ok_or(Refused::Invalid)?.0)?;
        }
        self.events.clear();
        Ok(())
    }

    /// An event of `thread`: written now when it is `alone`, else kept with the position.
    #[inline]
    fn emit(&mut self, thread: &mut Thread, event: Event, alone: bool) -> Result<(), Refused> using alloc: Alloc<'_> {
        match alone {
            true => self.flat.apply(event)?,
            false => {
                push_match(&mut self.events, (event, thread.pend))?;
                thread.pend = crate::tokens::index(self.events.len() - 1);
            }
        }
        Ok(())
    }
}

/// Matches arm `arm_idx` against the call's tokens into `m.flat`.
pub(crate) fn match_<'f>(
    engine: &mut Engine<'_, '_, 'f>,
    arm_idx: usize,
    view: &mut View<'_, 'f>,
    m: &mut Guarded<'f, Linear<'_>>,
) -> Result<Outcome, Refused> {
    with alloc = m.1 {
        match_in(engine, arm_idx, view, &mut m.0)
    }
}

fn match_in<'f>(
    engine: &mut Engine<'_, '_, 'f>,
    arm_idx: usize,
    view: &mut View<'_, 'f>,
    m: &mut Linear<'_>,
) -> Result<Outcome, Refused> using alloc: Alloc<'_> {
    let program = engine.program;
    let def = engine.def;
    let arm = *program.arms.get(arm_idx).ok_or(Refused::Invalid)?;
    let nest = *program.nests.tables.0.arms.get(arm_idx).ok_or(Refused::Invalid)?;
    if nest.dup {
        return Ok(Outcome::Exact);
    }
    m.flat.begin(&arm, nest)?;
    m.work.clear();
    m.next.clear();
    m.events.clear();
    m.stack.clear();
    let mut src = view.top();
    push_match(&mut m.work, Thread { dot: arm.locs, pend: NONE, after: NONE, sep: false })?;
    'step: loop {
        let mut failed_starts = 0;
        let mut next_has_after = false;
        m.bb.clear();
        m.eof.clear();
        let under = Under {
            src,
            closed: src.is_empty() && !m.stack.is_empty(),
            at_end: src.is_empty() && m.stack.is_empty(),
        };
        let mut glued: Option<u8> = None;
        while let Some(mut t) = m.work.pop() {
            engine.budget.step()?;
            // The only position there is: what it has made is the match's.
            let solo = failed_starts == 0
                && m.work.is_empty() && m.next.is_empty() && m.bb.is_empty() && m.eof.is_empty();
            if solo && t.pend != NONE {
                m.flush(t.pend)?;
                t.pend = NONE;
            }
            let loc = *program.locs.get(wide(t.dot)).ok_or(Refused::Invalid)?;
            match loc {
                Loc::RepStart(r) => {
                    let rep = *program.reps.get(wide(r)).ok_or(Refused::Invalid)?;
                    m.emit(&mut t, Event::Enter(r), solo)?;
                    let after = *program.locs.get(wide(rep.after)).ok_or(Refused::Invalid)?;
                    let first = *program.locs.get(wide(rep.body)).ok_or(Refused::Invalid)?;
                    // One `tt` a time up to the group's close: every tree of the level, in
                    // one loop. With trees left, the way out (a close, the end) does not
                    // take the token, so the one position is the one in the body.
                    let tt = if let Loc::Var { binder, kind: Some(Frag::Tt), .. } = first {
                        Some(binder)
                    } else {
                        None
                    };
                    if let Some(binder) = tt.filter(|_| {
                        solo
                            && rep.sep == NONE
                            && rep.kind != RepKind::ZeroOrOne
                            && matches!(after, Loc::Close(_) | Loc::Eof)
                            && program.locs.get(wide(rep.body) + 1) == Some(&Loc::RepEnd(r))
                            && !src.is_empty()
                    }) {
                        // One invocation of this repetition in the match, and no use of an
                        // individual iteration. Keep the stack machine for runs reaching
                        // its rollback limit and fragments requiring spacing corrections.
                        let at = src.at;
                        let tables = &program.nests.tables.0;
                        let slot = wide(arm.names.checked_add(binder).ok_or(Refused::Invalid)?);
                        let local = wide(r.checked_sub(nest.rep_lo).ok_or(Refused::Invalid)?);
                        let mut direct = *tables.rep_depth.get(wide(r)).ok_or(Refused::Invalid)? == 0
                            && *tables.direct.get(slot).ok_or(Refused::Invalid)?;
                        while !src.is_empty() {
                            engine.budget.step()?;
                            let start = src.at;
                            if !expect_tt(view, &mut src) {
                                return Ok(Outcome::Failed);
                            }
                            m.flat.apply(Event::Iter(r))?;
                            if direct && (*m.flat.total.get(local).ok_or(Refused::Invalid)? == REP_LIMIT
                                || (!src.is_empty() && needs_boundary(view, src.at)))
                            {
                                // Materialize the preceding prefix once, without charging
                                // again for the trees already matched.
                                let mut prefix = Level { at, end: src.end };
                                while prefix.at < start {
                                    let from = prefix.at;
                                    if !expect_tt(view, &mut prefix) {
                                        return Err(Refused::Invalid);
                                    }
                                    m.flat.apply(Event::Bind(binder, tt_fragment(view, from, prefix.at)))?;
                                }
                                direct = false;
                            }
                            if !direct {
                                m.flat.apply(Event::Bind(binder, tt_fragment(view, start, src.at)))?;
                            }
                        }
                        if direct {
                            m.flat.vals.get_mut(wide(binder)).ok_or(Refused::Invalid)?.run = Some(Toks { at, end: src.at });
                        }
                        // The level is at its end, and nothing of it is taken yet: the one
                        // position goes on after the repetition, with the end under it.
                        push_match(&mut m.work, Thread { dot: rep.after, pend: NONE, after: NONE, sep: false })?;
                        continue 'step;
                    }
                    let skip = matches!(rep.kind, RepKind::ZeroOrMore | RepKind::ZeroOrOne)
                        && fit(view, def, after, under, &mut glued) != Fit::No;
                    let body = fit(view, def, first, under, &mut glued) != Fit::No;
                    if skip {
                        push_match(&mut m.work, Thread { dot: rep.after, ..t })?;
                    }
                    if body {
                        let mut inner = Thread { dot: rep.body, sep: false, ..t };
                        m.emit(&mut inner, Event::Iter(r), solo && !skip)?;
                        push_match(&mut m.work, inner)?;
                    }
                }
                Loc::RepEnd(r) => {
                    let rep = *program.reps.get(wide(r)).ok_or(Refused::Invalid)?;
                    let mut left = false;
                    let after = *program.locs.get(wide(rep.after)).ok_or(Refused::Invalid)?;
                    if !t.sep && fit(view, def, after, under, &mut glued) != Fit::No {
                        left = true;
                        push_match(&mut m.work, Thread { dot: rep.after, sep: false, ..t })?;
                    }
                    if rep.sep != NONE && !t.sep {
                        let sep = *program.seps.get(wide(rep.sep)).ok_or(Refused::Invalid)?;
                        if let Some(after) = expect_separator(view, def, src, sep) {
                            t.after = after;
                            t.sep = true;
                            next_has_after |= after != NONE;
                            push_match(&mut m.next, t)?;
                        }
                    } else if rep.kind != RepKind::ZeroOrOne
                        && fit(view, def, *program.locs.get(wide(rep.body)).ok_or(Refused::Invalid)?, under, &mut glued) != Fit::No
                    {
                        t.dot = rep.body;
                        t.sep = false;
                        m.emit(&mut t, Event::Iter(r), solo && !left)?;
                        push_match(&mut m.work, t)?;
                    }
                }
                Loc::Var { binder, kind, .. } => {
                    // A specifier no edition has matches no input.
                    let Some(kind) = kind else { continue };
                    let mut fork = src;
                    let (value, error) = match_meta_var(engine, view, kind, &mut fork)?;
                    if let Some(error) = error {
                        failed_starts += usize::from(error.started(kind, view, src));
                        continue;
                    }
                    match value.is_empty() {
                        true if super::matcher::pending_vis(kind, view, src) => {
                            push_match(&mut m.bb, (t, Fragment::Empty, src.at))?;
                        }
                        true => {
                            m.emit(&mut t, Event::Bind(binder, Fragment::Empty), solo)?;
                            t.dot += 1;
                            push_match(&mut m.work, t)?;
                        }
                        false => push_match(&mut m.bb, (t, value, fork.at))?,
                    }
                }
                Loc::Literal(_) | Loc::Ident(_) | Loc::Crate(_) | Loc::Punct { .. }
                | Loc::Subtree(_) | Loc::Open(_) | Loc::Close(_) | Loc::Eof => match fit(view, def, loc, under, &mut glued) {
                    Fit::No | Fit::Later => {}
                    Fit::End => push_match(&mut m.eof, t)?,
                    Fit::Inside => {
                        t.dot += 1;
                        push_match(&mut m.work, t)?;
                    }
                    Fit::Token(after) => {
                        t.dot += 1;
                        t.after = after;
                        next_has_after |= after != NONE;
                        push_match(&mut m.next, t)?;
                    }
                },
            }
        }
        if under.at_end {
            // "It transcribes the first successful match": a match is one position at the
            // matcher's end when the input ends.
            return Ok(match m.eof.as_slice() {
                [t] => {
                    m.flush(t.pend)?;
                    Outcome::Matched
                }
                [] => Outcome::Failed,
                [_, _, ..] => Outcome::Ambiguous(super::SITE),
            });
        }
        if ambiguous(m.bb.len() + failed_starts, m.next.len()) {
            return Ok(Outcome::Ambiguous(token_at(view, src)));
        }
        if m.bb.is_empty() && m.next.is_empty() {
            return Ok(Outcome::Failed);
        }
        if let Some(first) = m.next.first() {
            let first = first.after;
            if first != NONE {
                src.at = first;
            } else {
                if next_has_after {
                    return Ok(Outcome::Exact);
                }
                match (!src.is_empty()).then_some(src.at) {
                    Some(at) => match view.kind(at) {
                        TokenKind::Open(_) => {
                            push_match(&mut m.stack, Level { at: view.close_of(at) + 1, end: src.end })?;
                            if m.stack.len() > DEPTH_BOUND {
                                return Err(Refused::Limit(crate::error::RulesLimit::Depth));
                            }
                            src = view.inside(at);
                        }
                        TokenKind::Literal { .. } | TokenKind::Punct { .. }
                        | TokenKind::Ident { .. } | TokenKind::Close(_) => src.at += 1,
                    },
                    None => {
                        if let Some(level) = m.stack.pop() {
                            src = level;
                        }
                    }
                }
            }
            for t in m.next.iter_mut() {
                t.after = NONE;
            }
            blaze_own::swap_linear(&mut m.work, &mut m.next);
        } else {
            let (mut t, value, after) = m.bb.pop().ok_or(Refused::Invalid)?;
            let Loc::Var { binder, .. } = *program.locs.get(wide(t.dot)).ok_or(Refused::Invalid)? else {
                return Err(Refused::Invalid);
            };
            m.flush(t.pend)?;
            t.pend = NONE;
            m.flat.apply(Event::Bind(binder, value))?;
            src.at = after;
            t.dot += 1;
            push_match(&mut m.work, t)?;
        }
    }
}
