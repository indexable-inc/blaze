//! What an async block's future HOLDS, for the code builder and for its auto traits
//! (docs/plan/design/coroutines.md, "Front-end writer 6's notes"). The typing rules of
//! `async` and `.await` are rules/coroutine.rs's, rules/async_fmt.rs's and
//! rules/opaque_def.rs's; this file adds the two facts they left owed.
//!
//! 1. CAPTURE ROWS. The Reference, "Async blocks", "Capture modes": "Async blocks capture
//!    variables from their environment using the same capture modes as closures. Like
//!    closures, when written `async { .. }` the capture mode for each variable will be inferred
//!    from the content of the block. `async move { .. }` blocks however will move all
//!    referenced variables into the resulting future." So an async block's captures are found
//!    by the closure rule's own walk (rules/closure.rs `visit_for_captures`: one concept, one
//!    home) and written to the same table (`Checked::captures`, the block's expression in the
//!    first column): the builder's `coroutine_facts` reads the block's upvars from those rows.
//!    An `async fn`'s parameters are captured by its root `async move` block (the Reference,
//!    "Async functions"), so without these rows no `async fn` with a parameter builds.
//!
//!    At construction the future holds its proven captures and, for an
//!    async closure call, the arguments of the call.
//!
//! 2. An auto trait that fails on a provisional interior needs the flow witness. The
//!    Reference describes a future as storing "the data needed to resume from its
//!    corresponding point". A local moved before every suspension contributes no storage.
//!    The flow layer computes this from the same saved locals it uses for the state layout.

use blaze_own::{Alloc, cap::Vec};

use crate::body::{Capture, Expr};
use crate::diag::At;
use crate::error::{CheckError, Limit, Stop, table_alloc};
use crate::ids::{ExprId, ItemKey, LangItem, Mutbl, PatId};
use crate::machine::{Lower, Machine};
use crate::portable::{PNode, PTy, PTys};
use crate::ty::{Cause, Goal, Obligation, Ty, TyView, TypeCtx};
use crate::world::{TraitFlags, World};

/// The gap of an auto trait of an async block's future that failed on the superset interior
/// (the module doc, 2).
pub const INTERIOR_GAP: &str = "an auto-trait obligation on an async future whose exact capture and suspension witness is unavailable";
pub const EXTERNAL_WITNESS_GAP: &str = "the auto trait of another fn's future needs its witness record";

/// The most type nodes read to find a future inside a type (rule 18).
const MOST_TYPE_NODES: usize = 65_536;

/// Append at most `remaining` children, preserving portable declaration order.
/// Stop the iterator on the first excess child before a large list can reserve scratch.
pub(super) fn bounded_portable_children(
    table: PTys<'_>, node: PNode, out: &mut Vec<PTy>, mut remaining: usize, limit: Limit, alloc: Alloc<'_>,
) -> Result<(), CheckError> {
    struct Children<F>(F);
    impl<F: FnMut(PTy) -> bool> Extend<PTy> for Children<F> {
        fn extend<I: IntoIterator<Item = PTy>>(&mut self, iter: I) {
            for child in iter {
                if !(self.0)(child) {
                    break;
                }
            }
        }
    }
    let mut result = Ok(());
    // children_of may call extend several times. Preserve the first refusal.
    table.children_of(node, &mut Children(|child| {
        if result.is_err() {
            return false;
        }
        if remaining == 0 {
            result = Err(CheckError::Limit(limit));
            return false;
        }
        remaining -= 1;
        result = with alloc = alloc { out.try_push(child) }.map_err(|r| table_alloc(r.why));
        result.is_ok()
    }))?;
    result
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Witness {
    Fixed,
    /// A proven initial capture independently fails the goal.
    FailedCapture,
    LocalFlow,
    External,
    /// Another fn's future whose record holds only its check's superset interior
    /// ([`crate::InteriorIs::Superset`]: its defining body's flow was refused), reached
    /// directly or through a revealed opaque. A goal that failed (or was left open) on it is
    /// the gap [`EXTERNAL_WITNESS_GAP`], never E0277: what the state stores may meet it.
    /// It holds the owner and ordinal of the FIRST such record reached, which the gap names
    /// (`CheckError::ForeignWitness`, rule 19).
    ForeignSuperset(ItemKey, u32),
}

/// Where [`superset_record`] starts: a type of a world record's table (a revealed opaque's
/// hidden type), or one coroutine record by its owner and ordinal.
#[derive(Clone, Copy)]
pub(crate) enum SupersetFrom<'w> {
    Type(crate::portable::PTy, crate::portable::PTys<'w>),
    /// The concrete body records the solver imports to construct this hidden term.
    /// A nested opaque stays opaque and supplies its own facts when selection needs it.
    Import(crate::world::Hidden<'w>),
    Record(ItemKey, u32),
}

/// The first coroutine record reached from `from` whose interior is a superset
/// ([`crate::InteriorIs::Superset`]), with its owner and ordinal: through a revealed opaque's
/// hidden type, an exact foreign coroutine's own interior (an `async fn` that awaits another
/// stores that one's future), and every type's children, generic arguments included (an
/// argument may stand for a stored `Param`). `None`: every coroutine reached is exact, or this
/// reader sees no hidden type behind the opaques reached. Bounded by [`MOST_TYPE_NODES`]
/// (rule 18); each distinct node is walked once. Every type walked is of a world
/// record's table, so a bare block id (`PNode::Future`) is malformed there.
pub(crate) fn superset_record<'w, W: World>(
    reads: &mut crate::world::Reads<'w, '_, W>,
    from: SupersetFrom<'w>,
    alloc: Alloc<'_>,
) -> Result<Option<(ItemKey, u32)>, Stop> {
    let mut work = crate::scratch_vec(alloc);
    let mut kids = crate::scratch_vec::<PTy>(alloc);
    let mut seen = blaze_hash::HashSet::new_in(alloc);
    let importing = matches!(from, SupersetFrom::Import(_));
    match from {
        SupersetFrom::Type(t, types) => with alloc = alloc { work.try_push((t, types)) }.map_err(|r| table_alloc(r.why))?,
        SupersetFrom::Import(h) => with alloc = alloc { work.try_push((h.ty, h.types)) }.map_err(|r| table_alloc(r.why))?,
        SupersetFrom::Record(owner, ordinal) => {
            if let Some(f) = reads.coroutine_record(owner, ordinal)? {
                if f.is == crate::world::InteriorIs::Superset {
                    return Ok(Some((owner, ordinal)));
                }
                with alloc = alloc { work.try_push((f.interior, f.types)) }.map_err(|r| table_alloc(r.why))?;
            }
        }
    }
    while let Some((t, table)) = work.pop() {
        if !seen.insert((table.identity(), t)) {
            continue;
        }
        if seen.len() > MOST_TYPE_NODES {
            return Err(CheckError::Limit(Limit::Steps).into());
        }
        let node = table.node(t)?;
        match node {
            PNode::Opaque(k, _) if !importing => {
                if let Some(h) = reads.opaque_record(k)? {
                    with alloc = alloc { work.try_push((h.ty, h.types)) }.map_err(|r| table_alloc(r.why))?;
                }
            }
            PNode::Coroutine { owner, ordinal, .. } => {
                if let Some(f) = reads.coroutine_record(owner, ordinal)? {
                    if f.is == crate::world::InteriorIs::Superset {
                        return Ok(Some((owner, ordinal)));
                    }
                    with alloc = alloc { work.try_push((f.interior, f.types)) }.map_err(|r| table_alloc(r.why))?;
                    if importing {
                        with alloc = alloc { work.try_push((f.output, f.types)) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
            }
            PNode::Closure { owner, ordinal, .. } => {
                if let Some((f, env)) = reads.closure(owner, ordinal)? {
                    if let Some(env) = env {
                        with alloc = alloc { work.try_push((env, f.types)) }.map_err(|r| table_alloc(r.why))?;
                    }
                    if importing {
                        with alloc = alloc { work.try_push((f.sig, f.types)) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
            }
            // A record's nested future is its owner's coroutine by identity (front2
            // opaque_auto.rs `copy_reached`); a bare block id outside its body names nothing.
            PNode::Future(block, ..) if !importing => {
                return Err(CheckError::Malformed(crate::error::Malformed::FutureOutsideOwner { block, reader: None }).into());
            }
            PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Dynamic(_) if !importing => continue,
            PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
            | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..)
            | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..)
            | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Future(..) | PNode::Param(..)
            | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
            | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. }
            | PNode::ExAuto(..) | PNode::Foreign(..) => {}
        }
        kids.clear();
        let remaining = MOST_TYPE_NODES.checked_sub(work.len()).ok_or(CheckError::Limit(Limit::Steps))?;
        bounded_portable_children(table, node, &mut kids, remaining, Limit::Steps, alloc)?;
        for &c in kids.iter() {
            with alloc = alloc { work.try_push((c, table)) }.map_err(|r| table_alloc(r.why))?;
        }
    }
    Ok(None)
}

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// A direct auto-trait goal can stay ambiguous after the opaque's definition was
    /// supplied. For a returned future, the type that still needs revealing can be the
    /// future of another async fn stored while an await is pending. Follow the actual
    /// instantiated hidden type and the structural auto-trait constituents. Only an
    /// opaque whose own obligation is ambiguous may ask for another defining body.
    pub(crate) fn remaining_opaque_witness(&mut self, gap: CheckError, obligation: Obligation, at: At) -> Result<CheckError, Stop> {
        let CheckError::OpaqueHiddenUnknown { opaque, trait_ } = gap else { return Ok(gap) };
        let Some(hidden) = self.reads.opaque_record(opaque)? else { return Ok(gap) };
        let at = if matches!(at, At::Body) { At::Expr(self.body.root) } else { at };
        let range = self.range_of(at);
        if let Some((item, ordinal)) = superset_record(&mut self.reads, SupersetFrom::Import(hidden), self.alloc)? {
            return Ok(CheckError::ForeignWitness { gap: EXTERNAL_WITNESS_GAP, item, ordinal: Some(ordinal), at: range });
        }
        let Goal::Trait { args, .. } = obligation.goal else { return Ok(gap) };
        let root = self.ty.list_get(args, 0);
        let TyView::Opaque(key, subst) = self.view(root) else { return Ok(gap) };
        if key != opaque {
            return Ok(gap);
        }
        let send = self.lang(LangItem::Send)?;
        let sync = self.lang(LangItem::Sync)?;
        if Some(trait_) != send && Some(trait_) != sync {
            return Ok(CheckError::OpaqueAutoUndecided { opaque, trait_, at: range, constituent: None });
        }
        self.probe(|m| {
            let first = m.lower(hidden.types, hidden.ty, Lower::Args(subst), obligation.cause)?;
            let mut work = crate::scratch_vec(m.alloc);
            let mut seen = blaze_hash::HashSet::new_in(m.alloc);
            let mut unresolved = None;
            with alloc = m.alloc { work.try_push((first, trait_)) }.map_err(|r| table_alloc(r.why))?;
            while let Some((ty, required)) = work.pop() {
                let ty = m.ty.shallow_resolve(ty);
                if !seen.insert((ty, required)) {
                    continue;
                }
                if seen.len() > MOST_TYPE_NODES {
                    return Err(CheckError::Limit(Limit::Steps).into());
                }
                match m.view(ty) {
                    TyView::Opaque(child, args) => {
                        if !m.ambiguous_constituent(ty, required, obligation.cause)? {
                            continue;
                        }
                        let Some(h) = m.reads.opaque_record(child)? else {
                            return Ok(CheckError::OpaqueHiddenUnknown { opaque: child, trait_: required });
                        };
                        if let Some((item, ordinal)) = superset_record(&mut m.reads, SupersetFrom::Import(h), m.alloc)? {
                            return Ok(CheckError::ForeignWitness { gap: EXTERNAL_WITNESS_GAP, item, ordinal: Some(ordinal), at: range });
                        }
                        with alloc = m.alloc { work.try_push((m.lower(h.types, h.ty, Lower::Args(args), obligation.cause)?, required)) }.map_err(|r| table_alloc(r.why))?;
                    }
                    TyView::Future(_, _, interior) | TyView::CoroutineOf { interior, .. } => with alloc = m.alloc { work.try_push((interior, required)) }.map_err(|r| table_alloc(r.why))?,
                    view @ (TyView::Closure(..) | TyView::ClosureOf { .. }) => {
                        if let Some((_, Some(env))) = m.closure_witness(view) {
                            with alloc = m.alloc { work.try_push((env, required)) }.map_err(|r| table_alloc(r.why))?;
                        }
                    }
                    TyView::Tuple(fields) => {
                        if crate::u32_to_usize(m.ty.list_len(fields)) > MOST_TYPE_NODES.saturating_sub(work.len()) {
                            return Err(CheckError::Limit(Limit::Steps).into());
                        }
                        for i in (0..m.ty.list_len(fields)).rev() {
                            with alloc = m.alloc { work.try_push((m.ty.list_get(fields, i), required)) }.map_err(|r| table_alloc(r.why))?;
                        }
                    }
                    TyView::Slice(element) | TyView::Array(element, _) => with alloc = m.alloc { work.try_push((element, required)) }.map_err(|r| table_alloc(r.why))?,
                    TyView::Ref(Mutbl::Not, target) if send == Some(required) => {
                        let sync = sync.ok_or(CheckError::Malformed(crate::error::Malformed::NoRecord(crate::world::Question::Lang(LangItem::Sync))))?;
                        with alloc = m.alloc { work.try_push((target, sync)) }.map_err(|r| table_alloc(r.why))?;
                    }
                    TyView::Ref(_, target) => with alloc = m.alloc { work.try_push((target, required)) }.map_err(|r| table_alloc(r.why))?,
                    TyView::Adt(item, _) | TyView::Alias { trait_: item, .. } => {
                        if unresolved.is_none() && m.ambiguous_constituent(ty, required, obligation.cause)? {
                            unresolved = Some((item, required));
                        }
                    }
                    TyView::Bool | TyView::Char | TyView::Int(..) | TyView::Uint(..) | TyView::Float(..)
                    | TyView::Str | TyView::Never | TyView::Record(..) | TyView::Union(..) | TyView::OutRef(..)
                    | TyView::Ptr(..) | TyView::Pat(..) | TyView::FnDef(..) | TyView::FnPtr(..) | TyView::Param(..)
                    | TyView::Infer(..) | TyView::Error | TyView::ConstValue { .. } | TyView::ConstParam(..)
                    | TyView::ConstInfer(..) | TyView::Dynamic(..) | TyView::ExTrait(..) | TyView::ExProj { .. }
                    | TyView::ExAuto(..) | TyView::Foreign(..) => {}
                }
            }
            Ok(CheckError::OpaqueAutoUndecided { opaque, trait_, at: range, constituent: unresolved })
        })
    }


    /// Probe one stored value, even when the caller is partway through reporting a different
    /// list of errors. Rolling back restores both that list and its reader's position.
    fn ambiguous_constituent(&mut self, ty: Ty, trait_: ItemKey, cause: Cause) -> Result<bool, Stop> {
        let args = self.mk_list(&[ty])?;
        let obligation = Obligation { goal: Goal::Trait { trait_, args }, cause };
        crate::stalled::ambiguous_interior_goal(self.ty, &mut self.reads, obligation)
    }

    /// Whether the closure or async block `e` is written `move`: every place it names is then
    /// captured by value.
    pub(crate) fn captures_by_move(&self, e: ExprId) -> Result<bool, Stop> {
        let expr = self.body.expr(e)?;
        Ok(matches!(expr, Expr::Closure { is_move: true, .. } | Expr::AsyncBlock { capture: Capture::Move, .. }))
    }

    /// Record what the future holds before its first poll. Capture analysis has
    /// already combined the enclosing and nested owners' uses.
    pub(crate) fn analyze_coroutine_captures(&mut self) -> Result<(), Stop> {
        let mut held = crate::scratch_vec(self.alloc);
        for i in 0..self.futures.len() {
            let f = *self.futures.get(i).ok_or(CheckError::Limit(Limit::Table))?;
            let malformed = CheckError::Malformed(crate::error::Malformed::Expr(f.expr));
            held.clear();
            if let Expr::Closure { params, .. } = self.body.expr(f.expr)? {
                // Every argument is moved into the call future, even if unused.
                for &p in self.body.pat_list(params)? {
                    with alloc = self.alloc { held.try_push(self.checked_pat_ty(p)?) }.map_err(|r| table_alloc(r.why))?;
                }
            }
            if let Some(env) = f.initial {
                // The captured places' environment (capture_places.rs), filed by
                // rules/closure.rs `analyze_closures` where the places were decided.
                let TyView::Tuple(env) = self.view(env) else {
                    return Err(CheckError::Malformed(crate::error::Malformed::Expr(f.expr)).into());
                };
                let n = self.ty.list_len(env);
                if crate::u32_to_usize(n) > MOST_TYPE_NODES.saturating_sub(held.len()) {
                    return Err(CheckError::Limit(Limit::Steps).into());
                }
                for k in 0..n {
                    with alloc = self.alloc { held.try_push(self.ty.list_get(env, k)) }.map_err(|r| table_alloc(r.why))?;
                }
            } else if f.witness != crate::CoroutineWitness::NeedsCapturePlaces {
                for row in self.capture_rows(f.expr) {
                    with alloc = self.alloc { held.try_push(self.stored_capture(row)?) }.map_err(|r| table_alloc(r.why))?;
                }
            }
            if f.witness == crate::CoroutineWitness::Complete || !held.is_empty() {
                let initial = self.witness_tuple(&mut held)?;
                self.futures.get_mut(i).ok_or(malformed)?.initial = Some(initial);
                if f.witness == crate::CoroutineWitness::Complete {
                    self.demand_eq(At::Expr(f.expr), f.interior, initial)?;
                }
            }
            if f.witness != crate::CoroutineWitness::Complete {
                // analyze_futures writes the types it found here. Keep the solver's
                // variable open until the precision of that tuple has been established.
                self.pending_witnesses.try_push((i, f.interior)).map_err(|r| table_alloc(r.why))?;
                let interior = self.fresh()?;
                self.futures.get_mut(i).ok_or(malformed)?.interior = interior;
                // Discarding the result of a sole await adds no suspended state.
                // Let the ordinary forwarding proof inspect its operand in either form.
                if let Expr::Block { stmts, tail: None, .. } = self.body.expr(f.body)? {
                    if let &[stmt] = self.body.stmt_list(stmts)? {
                        if let crate::body::Stmt::Expr { expr, .. } = self.body.stmt(stmt)? {
                            if matches!(self.body.expr(expr)?, Expr::Await(_)) {
                                self.futures.get_mut(i).ok_or(malformed)?.body = expr;
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// A by-value use in an async block consumes a place unless it is Copy.
    pub(crate) fn block_moved_out(&mut self, x: ExprId) -> Result<bool, Stop> {
        if self.lang(LangItem::Copy)?.is_none() {
            return Ok(true);
        }
        self.moved_out(x)
    }

    /// Whether the binding `p`'s type may be `Copy`. With no `Copy` lang item nothing is
    /// known `Copy`: a use by value moves (rules/closure.rs `moved_out` decides the same).
    pub(super) fn local_may_be_copy(&mut self, p: PatId) -> Result<bool, Stop> {
        let Some(copy) = self.lang(LangItem::Copy)? else { return Ok(false) };
        let local = self.checked_local_ty(p)?;
        let t = self.ty.resolve(local)?;
        let args = self.mk_list(&[t])?;
        Ok(self.ty.may_hold(Goal::Trait { trait_: copy, args }, &mut self.reads)?)
    }

    /// The ownership of a nested environment depends on a decided Copy goal.
    /// An open goal cannot establish a borrow for a value that might move.
    pub(super) fn copied_into_child(&mut self, p: PatId, child: ExprId) -> Result<bool, Stop> {
        let Some(copy) = self.lang(LangItem::Copy)? else { return Ok(false) };
        let local = self.checked_local_ty(p)?;
        let t = self.ty.resolve(local)?;
        let args = self.mk_list(&[t])?;
        let goal = Goal::Trait { trait_: copy, args };
        if !self.ty.may_hold(goal, &mut self.reads)? {
            return Ok(false);
        }
        if crate::stalled::ambiguous_interior_goal(self.ty, &mut self.reads, Obligation { goal, cause: Cause::Expr(child) })? {
            return Err(CheckError::FutureWitness {
                reason: "the capture mode for a value transferred to a nested closure or async block needs its Copy obligation",
                at: self.body.expr_range(child),
            }.into());
        }
        Ok(true)
    }

    /// For a goal that FAILED: whether it is an auto trait of a type holding an async
    /// block's future and the failure is not known to be the exact interior's (the module doc,
    /// 2).
    pub(crate) fn coroutine_interior_gap(&mut self, goal: Goal) -> Result<Witness, Stop> {
        let Goal::Trait { trait_, args } = goal else { return Ok(Witness::Fixed) };
        if self.ty.list_len(args) == 0 {
            return Ok(Witness::Fixed);
        }
        let auto = match self.reads.trait_def(trait_)? {
            Some(def) => def.flags.0 & TraitFlags::AUTO != 0,
            None => false,
        };
        if !auto {
            return Ok(Witness::Fixed);
        }
        let this = self.ty.resolve(self.ty.list_get(args, 0))?;
        // The solver rejects Unpin for an async coroutine independently of its
        // fields (blaze-solve structural.rs). No liveness information can change it.
        if matches!(self.view(this), TyView::Future(..) | TyView::CoroutineOf { .. })
            && self.lang(LangItem::Unpin)? == Some(trait_)
        {
            return Ok(Witness::Fixed);
        }
        if let TyView::Future(e, _, _) = self.view(this) {
            if (self.lang(LangItem::Send)? == Some(trait_) || self.lang(LangItem::Sync)? == Some(trait_))
                && self.initial_state_fails(e, trait_)?
            {
                return Ok(Witness::FailedCapture);
            }
        }
        let witness = self.witness_source(this)?;
        if witness == Witness::External && !self.reaches_future(this)? {
            return Ok(Witness::Fixed);
        }
        Ok(witness)
    }

    /// Whether `t` is, or holds anywhere inside, an async block's future.
    fn reaches_future(&mut self, t: Ty) -> Result<bool, Stop> {
        let mut work = crate::scratch_vec(self.alloc);
        with alloc = self.alloc { work.try_push(t) }.map_err(|r| table_alloc(r.why))?;
        let mut steps = 0usize;
        while let Some(x) = work.pop() {
            steps += 1;
            if steps > MOST_TYPE_NODES {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            let x = self.ty.shallow_resolve(x);
            let v = self.view(x);
            if matches!(v, TyView::Future(..) | TyView::CoroutineOf { .. }) {
                return Ok(true);
            }
            let remaining = MOST_TYPE_NODES.saturating_sub(steps).saturating_sub(work.len());
            self.bounded_ty_children(v, &mut work, remaining)?;
        }
        Ok(false)
    }

    pub(super) fn closure_witness(&self, view: TyView) -> Option<(Ty, Option<Ty>)> {
        if let TyView::Closure(e, sig) = view {
            Some((sig, self.closure_kinds.iter().find(|r| r.0 == e).and_then(|r| r.2)))
        } else if let TyView::ClosureOf { sig, upvars, .. } = view {
            Some((sig, upvars))
        } else {
            None
        }
    }

    /// Which stored types can change a failed goal when local flow replaces its
    /// provisional tuples, or when another fn's record turns exact: a nominal coroutine (or
    /// an opaque revealed to one) whose record is a superset is [`Witness::ForeignSuperset`].
    /// The strongest wins: `LocalFlow` returns at once, `ForeignSuperset` is never lowered to
    /// `External`, `External` never to `Fixed`.
    pub(super) fn witness_source(&mut self, source: Ty) -> Result<Witness, Stop> {
        self.probe(|m| m.stored_witness_source(source))
    }

    fn stored_witness_source(&mut self, source: Ty) -> Result<Witness, Stop> {
        let mut work = crate::scratch_vec(self.alloc);
        let mut children = crate::scratch_vec(self.alloc);
        let mut seen = blaze_hash::HashSet::new_in(self.alloc);
        let mut witness = Witness::Fixed;
        with alloc = self.alloc { work.try_push((source, false)) }.map_err(|r| table_alloc(r.why))?;
        while let Some((t, may_project)) = work.pop() {
            let t = self.ty.shallow_resolve(t);
            if !seen.insert((t, may_project)) {
                continue;
            }
            if seen.len() > MOST_TYPE_NODES {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            let view = self.view(t);
            if let Some((sig, env)) = self.closure_witness(view) {
                if let Some(env) = env {
                    with alloc = self.alloc { work.try_push((env, false)) }.map_err(|r| table_alloc(r.why))?;
                }
                // Buffered<Map<_, F>> also stores F::Output. Replaying the
                // entire failed ADT goal determines whether this future mattered.
                if may_project {
                    if let TyView::FnPtr(io, _) = self.view(sig) {
                        let last = self.ty.list_len(io).checked_sub(1).ok_or(CheckError::Malformed(
                            crate::error::Malformed::Unreadable { node: sig.0, what: crate::error::Unreadable::ClosureArgs },
                        ))?;
                        with alloc = self.alloc { work.try_push((self.ty.list_get(io, last), false)) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
                continue;
            }
            match view {
                TyView::FnDef(..) | TyView::FnPtr(..) | TyView::Dynamic(_) => continue,
                TyView::Opaque(key, args) => {
                    // Inspect the producer's precision even when selection could only
                    // use the opaque's declared bounds.
                    match self.reads.opaque_record(key)? {
                        Some(hidden) => {
                            if let Some((owner, ordinal)) = superset_record(&mut self.reads, SupersetFrom::Type(hidden.ty, hidden.types), self.alloc)? {
                                if !matches!(witness, Witness::ForeignSuperset(..)) {
                                    witness = Witness::ForeignSuperset(owner, ordinal);
                                }
                            } else {
                                let ty = self.lower(hidden.types, hidden.ty, Lower::Args(args), Cause::Body)?;
                                with alloc = self.alloc { work.try_push((ty, may_project)) }.map_err(|r| table_alloc(r.why))?;
                            }
                        }
                        // Not revealed: an outside witness, unless a superset gap was found already.
                        None => {
                            if witness == Witness::Fixed {
                                witness = Witness::External;
                            }
                        }
                    }
                    continue;
                }
                TyView::CoroutineOf { owner, ordinal, interior, .. } => {
                    // A nominal coroutine imported its producer's record: exact, or the
                    // superset of a producer whose flow was refused (`InteriorIs`).
                    match self.reads.coroutine_record(owner, ordinal)? {
                        Some(f) if f.is == crate::world::InteriorIs::Superset => {
                            if !matches!(witness, Witness::ForeignSuperset(..)) {
                                witness = Witness::ForeignSuperset(owner, ordinal);
                            }
                        }
                        Some(_) | None => with alloc = self.alloc { work.try_push((interior, false)) }.map_err(|r| table_alloc(r.why))?,
                    }
                    continue;
                }
                TyView::Future(e, _, interior) => {
                    match self.futures.iter().find(|f| f.expr == e) {
                        Some(f) if f.witness != crate::CoroutineWitness::Complete => return Ok(Witness::LocalFlow),
                        Some(_) => with alloc = self.alloc { work.try_push((interior, false)) }.map_err(|r| table_alloc(r.why))?,
                        None if witness == Witness::Fixed => witness = Witness::External,
                        None => {}
                    }
                    // Only stored values determine the coroutine's auto traits.
                    continue;
                }
                TyView::Bool | TyView::Char | TyView::Int(..) | TyView::Uint(..) | TyView::Float(..) | TyView::Str
                | TyView::Never | TyView::Tuple(..) | TyView::Record(..) | TyView::Union(..) | TyView::Ref(..)
                | TyView::OutRef(..) | TyView::Ptr(..) | TyView::Array(..) | TyView::Slice(..) | TyView::Pat(..)
                | TyView::Adt(..) | TyView::Closure(..) | TyView::ClosureOf { .. } | TyView::Param(..)
                | TyView::Alias { .. } | TyView::Infer(..) | TyView::Error | TyView::ConstValue { .. }
                | TyView::ConstParam(..) | TyView::ConstInfer(..) | TyView::ExTrait(..) | TyView::ExProj { .. }
                | TyView::ExAuto(..) | TyView::Foreign(..) => {}
            }
            children.clear();
            self.bounded_ty_children(view, &mut children, MOST_TYPE_NODES.saturating_sub(work.len()))?;
            let may_project = may_project || matches!(view, TyView::Adt(..) | TyView::Alias { .. });
            with alloc = self.alloc { work.try_extend_from_iter(children.iter().map(|&child| (child, may_project))) }.map_err(table_alloc)?;
        }
        Ok(witness)
    }
}
