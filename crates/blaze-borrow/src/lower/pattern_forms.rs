//! Three pattern forms the binding walk (`Lower::bind_walk`, lib.rs) lowers soundly.
//!
//! # Match guards
//!
//! The Reference, "Match expressions", "Match guards" ([expr.match.guard.value]): "Moreover, by
//! holding a shared reference while evaluating the guard, mutation inside guards is also
//! prevented. [..] a guard expression that tries to move out of [a by-value binding] is an
//! error." rustc's lowering (MIR building, `bind_matched_candidate_for_guard`): before the guard
//! each by-value binding `x` is bound as `ref x` (a shared borrow of its place), the guard reads
//! `*ref_x` wherever it names `x`, and only after the guard holds is `x` bound by value (moved
//! or copied) for the arm's body. The scrutinee is also held by fake borrows over the guard
//! (`Task::FakeBorrow`), so the guard cannot write it.
//!
//! So a guarded arm binding a non-`Copy` value by value lowers as:
//! - [`BindPass::GuardRefs`] before the guard: each by-reference binding is made as usual; each
//!   by-value one gets a temporary `&T` borrowing its place, and the guard's uses of the binding
//!   resolve to `*tmp` (through `upvar_places`, which `Expr::Local` consults first). A move in
//!   the guard is then a move out of a deref: E0507 (`MoveOut::Deref`), as rustc reports.
//! - [`BindPass::GuardMoves`] once the guard held: the redirection is dropped and each by-value
//!   binding is moved or copied from its place, the body's uses naming that local.
//!
//! The control `Plant::GuardBindsByValue` binds by value before the guard (as an arm without a
//! guard is): a guard that moves its binding is then accepted (pattern_forms_tests.rs).
//!
//! # Or-patterns
//!
//! The Reference, "Patterns", "Or-patterns": every alternative binds the same names, at the
//! same types and binding modes, and a name is ONE variable whichever alternative matched. So
//! the alternatives (when any binds) are reached through a switch on the place, each binds in
//! its own block into the locals of its names' FIRST bindings (pre-order, as the code walk's
//! `first_binds`: blaze-build walk/matches/forms.rs), and all meet at one join block where the
//! rest of the pattern goes on. A use of the name after the pattern reads that one local; a
//! move in any alternative's path moves it. In a guarded arm that moves a binding,
//! [`BindPass::GuardRefs`] switches across the alternatives into each name's single shared
//! guard-reference local (`&T`, keyed by its first binding in `upvar_places`) so the guard
//! sees `*tmp` (catching moves in the guard as E0507 and keeping the scrutinee unmoved if the
//! guard fails), and [`BindPass::GuardMoves`] switches across the alternatives after the guard
//! holds to move/copy each alternative's place into the single shared by-value local.
//!
//! # Slice patterns
//!
//! The Reference, "Slice patterns": against `[T; N]` or `[T]`, each element before the `..` is
//! the element at its index from the start, each after it the element at its index from the
//! end, and `rest @ ..` binds the subslice between. Projected as rustc's MIR does
//! (`ProjectionElem::ConstantIndex { offset, min_length, from_end }` and
//! `ProjectionElem::Subslice { from, to, from_end }`), so distinct elements are disjoint places
//! (blaze-flow loans.rs `overlap`, rustc's `place_projection_conflict`): `[a, b]` of a
//! `&mut [T; 2]` holds two loans that do not conflict, while a borrow of the whole slice
//! overlaps each element (a prefix). An element of an unsized `[T]` is projected marked as one
//! (`PlaceMark::SliceElement`, its own row fact `PlaceRow::of_slice`, never the `Drop` field
//! mark), so a move out of it is refused (E0508; blaze-flow moves.rs `move_out`).

use blaze_flow::flow::{Block, BorrowKind, Local, Place, Proj, StmtKind};
use blaze_flow::ScratchVec;
use blaze_own::{Alloc, BTreeSet, cap::Vec};
use blaze_typeck::{ExprId, List, Mutbl, Name, PNode, PTy, Pat, PatId};
use core::alloc::Allocator;

use crate::lower::identity::Identity;
use crate::lower::{Facts, Form, Lower, Plant, Refusal, TyD};

/// One pass of the binding walk over a pattern.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum BindPass {
    /// Every binding, by its mode: a `let`, a parameter, an arm with no moving guard.
    Whole,
    /// A guarded arm before its guard `ExprId`: by-reference bindings made, each by-value one a
    /// shared reference to its place that the guard reads through.
    GuardRefs(ExprId),
    /// The same arm after its guard held: only the by-value bindings, moved or copied.
    GuardMoves,
}

/// An item of the binding walk's work list.
#[derive(Clone, Copy)]
pub(crate) enum BindItem {
    /// A pattern against a place of a type, under a default binding mode (0 move, 1 `ref`,
    /// 2 `ref mut`). A narrowed union retains the original place type for field projections.
    Pat(PatId, Place, TyD, u8, Option<PTy>),
    /// By-value outer `@` binding (`x @ subpat`): executed AFTER `subpat` so `subpat` can read
    /// `Copy` fields or borrow sub-places before `x` moves `place`.
    BindAfterSub { p: PatId, place: Place, ty: TyD },
    /// Start an or-pattern alternative's block, or the alternatives' join.
    Start(Block),
    /// An alternative's end: go to the join (the span is the or-pattern's).
    Goto(Block, PatId),
}

impl<F: Facts, A: Allocator + Copy, R: crate::lower::one_call::CallRule> Lower<'_, '_, F, A, R> {
    /// For every secondary `Pat::Bind` inside a `Pat::Or`, maps that binding's `PatId` to the
    /// first binding `PatId` of the same name within the same enclosing outermost `Pat::Or`
    /// (pre-order, left to right). Bindings outside any `Pat::Or` (such as synthetic
    /// temporaries in a destructuring assignment `(a, b) = expr`) are never aliased.
    /// Returns the subpatterns containing bindings and those proving zero reference
    /// peels in move mode. An immutable by-value binding with local type equal to
    /// its pattern type proves no peel up to the nearest explicit reference pattern,
    /// which resets the default binding mode.
    pub(crate) fn first_binds(
        &self,
        root: PatId,
        out: &mut Vec<(PatId, PatId, usize)>,
    ) -> Result<(BTreeSet<PatId, A>, BTreeSet<PatId, A>), Refusal> using alloc: Alloc<'_> {
        struct Subtree {
            pat: PatId,
            siblings: usize,
            binds: bool,
            no_peel: bool,
            explicit_ref: bool,
        }
        let mut todo: ScratchVec<PatId, A> = ScratchVec::new_in(self.alloc);
        let mut binds = BTreeSet::new_in(self.alloc);
        let mut no_peel = BTreeSet::new_in(self.alloc);
        // A standalone binding has neither alternatives nor projections to index.
        if matches!(self.pattern(root)?, Pat::Bind { sub: None, .. } | Pat::Wild) {
            return Ok((binds, no_peel));
        }
        let mut pending: ScratchVec<Subtree, A> = ScratchVec::new_in(self.alloc);
        let mut firsts: blaze_own::BTreeMap<Name, PatId, A> = blaze_own::BTreeMap::new_in(self.alloc);
        // Pending siblings below this depth are outside the outermost or-pattern.
        let mut outside = None;
        let mut steps = 0usize;
        todo.push(root);
        while let Some(q) = todo.pop() {
            steps += 1;
            if steps > self.body.pats.len() {
                return self.refuse_pat(Form::Bound, root);
            }
            let pat = self.pattern(q)?;
            if outside.is_none() && matches!(pat, Pat::Or { .. }) {
                outside = Some(todo.len());
            }
            let mut subtree = Subtree {
                pat: q,
                siblings: todo.len(),
                binds: false,
                no_peel: false,
                explicit_ref: matches!(pat, Pat::Ref { .. }),
            };
            if let Pat::Bind { name, ann, .. } = pat {
                subtree.binds = true;
                subtree.no_peel = ann.by_ref.is_none() && !ann.mutable
                    && self.binding_ty(q)?.ty == self.pattern_type(q)?;
                if outside.is_some() {
                    if let Some(&first) = firsts.get(&name) {
                        out.push((q, first, steps));
                    } else {
                        firsts.insert(name, q);
                    }
                }
            }
            let start = todo.len();
            self.sub_pats(pat, &mut todo)?;
            todo.as_mut_slice()[start..].reverse();
            pending.push(subtree);
            // When only outside siblings remain, fold each completed subtree
            // into its parent once, even along deeply nested field projections.
            while pending.last().map_or(false, |s| s.siblings == todo.len()) {
                let Some(done) = pending.pop() else { return self.refuse_pat(Form::Malformed, q) };
                if done.binds {
                    binds.insert(done.pat);
                }
                if done.no_peel {
                    no_peel.insert(done.pat);
                }
                if let Some(parent) = pending.last_mut() {
                    parent.binds |= done.binds;
                    parent.no_peel |= done.no_peel && !parent.explicit_ref;
                }
            }
            if outside == Some(todo.len()) {
                firsts.clear();
                outside = None;
            }
        }
        Ok((binds, no_peel))
    }

    /// The local binding `p` (of type `lt`) binds: its name's first binding's in the same
    /// or-pattern when an earlier alternative made it ([`Self::first_binds`]), else a new one.
    pub(crate) fn binding_local(&mut self, p: PatId, lt: TyD, first: PatId) -> Result<Local, Refusal> {
        let root = self.body.root;
        let previous = if first == p { None } else { self.get_pat_local(first) };
        if let Some(l) = previous {
            // The alternatives agree on the type (rules/pat.rs checks each against the scrutinee
            // and unifies a name's bindings); a disagreement here is a malformed table.
            let same = match self.local_ty.get(crate::index32(l)).map(|t| t.ty) {
                Some(pt) if pt == lt.ty => true,
                Some(pt) => self.same_up_to_alias(pt, lt.ty, root)?,
                None => false,
            };
            if !same {
                return self.refuse_pat(Form::OrPatternBinding, p);
            }
            self.set_pat_local(p, l);
            return Ok(Local(l));
        }
        let l = self.new_local_with(lt, false, None, root)?;
        self.name_local(l, Identity::Binding(first));
        self.set_pat_local(p, l.0);
        if first != p {
            self.set_pat_local(first, l.0);
        }
        self.vars.push(l);
        Ok(l)
    }

    /// Before guard `g`: the by-value binding `p` (of type `lt`, its place `place` of type `ty`)
    /// as a temporary `&lt` borrowing the place, and the guard's uses of `p` (by its first
    /// binding `first`) as `*tmp`. For an or-pattern, every alternative borrows into the
    /// same `&lt` temporary created by the first alternative.
    #[expect(clippy::too_many_arguments, reason = "one guard binding's frame")]
    pub(crate) fn guard_ref_binding(
        &mut self,
        p: PatId,
        place: Place,
        ty: TyD,
        lt: TyD,
        g: ExprId,
        first: PatId,
    ) -> Result<(), Refusal> {
        let root = self.body.root;
        if ty.wrap.is_some() || !self.same_up_to_alias(ty.ty, lt.ty, root)? {
            return self.refuse_pat(Form::BindingMode, p);
        }
        if let Some((star, prev_lt)) = self.upvar_places.get(&first).copied() {
            if prev_lt.ty != lt.ty && !self.same_up_to_alias(prev_lt.ty, lt.ty, root)? {
                return self.refuse_pat(Form::OrPatternBinding, p);
            }
            let r = Local(self.info(star).local);
            self.b.stmt(StmtKind::StorageLive(r), self.span(g));
            self.borrow(place, ty, BorrowKind::Shared, r, root)?;
            return Ok(());
        }
        let rt = TyD { wrap: Some(Mutbl::Not), ty: lt.ty };
        let r = self.new_local_with(rt, false, None, root)?;
        // Named as the binding: the reference is dead before the by-value binding is made
        // (`GuardMoves`), so no suspension holds both under one identity (`Form::IdentityTwice`).
        self.name_local(r, Identity::Binding(first));
        // Live for the guard: its span is the guard's.
        self.b.stmt(StmtKind::StorageLive(r), self.span(g));
        self.vars.push(r);
        self.borrow(place, ty, BorrowKind::Shared, r, root)?;
        let rp = self.place_of(r);
        let star = self.project(rp, rt, Proj::Deref, lt, false, root)?;
        self.upvar_places.entry(first).or_insert((star, lt));
        Ok(())
    }

    /// An or-pattern `p` with alternatives `alts` against `place`: when any alternative binds, a
    /// switch on the place to one block per alternative, each binding it and going to a join
    /// where the walk goes on (the module doc).
    pub(crate) fn or_alternatives(
        &mut self,
        p: PatId,
        alts: List,
        place: Place,
        ty: TyD,
        mode: u8,
        source_union: Option<PTy>,
        stack: &mut ScratchVec<BindItem, A>,
        binds: &BTreeSet<PatId, A>,
    ) -> Result<(), Refusal> {
        let body = self.body;
        let Some(list) = Self::indexed_slice(body.pat_lists, alts) else {
            return self.refuse_pat(Form::Malformed, p);
        };
        if !binds.contains(&p) {
            return Ok(());
        }
        let mut blocks: ScratchVec<Block, A> = ScratchVec::with_capacity_in(list.len(), self.alloc);
        for _ in list {
            blocks.push(self.b.block());
        }
        let join = self.b.block();
        let s = self.b.switch(place, &blocks, self.pat_span(p));
        // Edge `i` is alternative `i` matched: the linearity check narrows by it (linear.rs).
        if let Some(h) = self.lin.as_mut() {
            h.or_branch(s, p);
        }
        // The work list pops last first: alternative 1's start, its pattern, its goto, then
        // alternative 2's, .., then the join.
        stack.push(BindItem::Start(join));
        for (&a, &block) in list.iter().zip(blocks.iter()).rev() {
            stack.push(BindItem::Goto(join, p));
            stack.push(BindItem::Pat(a, place, ty, mode, source_union));
            stack.push(BindItem::Start(block));
        }
        Ok(())
    }

    /// A slice pattern `p` (elements `elems`, the `..` at index `rest`) against `place` of the
    /// array or slice type `ty`: each binding element its own constant projection (the module
    /// doc).
    #[expect(clippy::too_many_arguments, reason = "one pattern's frame")]
    pub(crate) fn slice_elements(
        &mut self,
        p: PatId,
        elems: List,
        rest: Option<u32>,
        place: Place,
        ty: TyD,
        mode: u8,
        stack: &mut ScratchVec<BindItem, A>,
        binds: &BTreeSet<PatId, A>,
    ) -> Result<(), Refusal> {
        let root = self.body.root;
        let node = self.node(ty.ty, root)?;
        let (None, PNode::Array(elem, _) | PNode::Slice(elem)) = (ty.wrap, node) else {
            return self.refuse_pat(Form::Malformed, p);
        };
        let unsized_ = matches!(node, PNode::Slice(_));
        let body = self.body;
        let Some(es) = Self::indexed_slice(body.pat_lists, elems) else {
            return self.refuse_pat(Form::Malformed, p);
        };
        let Ok(n) = u32::try_from(es.len()) else {
            return self.refuse_pat(Form::Bound, p);
        };
        if rest.map_or(false, |r| r >= n) {
            return self.refuse_pat(Form::Malformed, p);
        }
        let fixed = n - u32::from(rest.is_some());
        for (j, &sp) in (0..n).zip(es.iter()) {
            if !binds.contains(&sp) {
                continue;
            }
            let (proj, t) = match rest {
                Some(r) if j == r => {
                    // `rest @ ..`: its type is the checker's (`[T; N - k]` or `[T]`).
                    let own = self.pattern_type(sp)?;
                    (Proj::Subslice { from: r, to: n - 1 - r, from_end: true }, TyD::of(own))
                }
                // After the `..`: the last element is 1 from the end.
                Some(r) if j > r => (Proj::ConstantIndex { offset: n - j, min_length: fixed, from_end: true }, TyD::of(elem)),
                Some(_) | None => (Proj::ConstantIndex { offset: j, min_length: fixed, from_end: false }, TyD::of(elem)),
            };
            let proj = if self.plant == Plant::SliceElementsOverlap { Proj::Index } else { proj };
            // An element of an unsized `[T]` is its own fact (blaze-flow `PlaceRow::of_slice`),
            // never the `Drop` field mark.
            let mark = if unsized_ { blaze_flow::flow::PlaceMark::SliceElement } else { blaze_flow::flow::PlaceMark::None };
            let q = self.project_mark(place, ty, proj, t, mark, root)?;
            stack.push(BindItem::Pat(sp, q, t, mode, None));
        }
        Ok(())
    }
}
