//! Storage for independent analyses. A body may finish, suspend with holes, or
//! unwind. Only a completed callback can put columns back into the idle slot.

use blaze_own::{Alloc, Box, Vec};

use super::{FulfillError, InferCtx, Obligation, Pred, STy, State};

const MAX_BYTES: usize = 16 << 20;
const MAX_ROWS: usize = 1 << 17;

/// Columns with no references into the round allocator. The driver's
/// analysis_with_facts_in / into_facts handoff can keep these even when
/// every round has a different, shorter-lived allocator. Never park live
/// term handles alongside reusable facts.
pub(super) struct BodyBuffers<'f> {
    pub(super) obs: Vec<Obligation, Alloc<'f>>,
    pub(super) preds: Vec<Pred, Alloc<'f>>,
    pub(super) state: Vec<State, Alloc<'f>>,
    /// (obligation, previous state) for rollback.
    pub(super) undo: Vec<(u32, State), Alloc<'f>>,
    pub(super) errors: Vec<FulfillError, Alloc<'f>>,
    pub(super) fulfill_obs: Vec<usize, Alloc<'f>>,
    /// Shared by non-recursive walks, cleared even on a walk-limit error.
    pub(super) visit_work: Vec<(STy, u32), Alloc<'f>>,
}

impl<'f> BodyBuffers<'f> {
    pub(super) fn new_in(alloc: Alloc<'f>) -> Self {
        Self {
            obs: Vec::new_in(alloc),
            preds: Vec::new_in(alloc),
            state: Vec::new_in(alloc),
            undo: Vec::new_in(alloc),
            errors: Vec::new_in(alloc),
            fulfill_obs: Vec::new_in(alloc),
            visit_work: Vec::new_in(alloc),
        }
    }

    pub(super) fn oversized(&self) -> bool {
        self.obs.capacity() > MAX_ROWS || self.preds.capacity() > MAX_ROWS
            || self.state.capacity() > MAX_ROWS || self.undo.capacity() > MAX_ROWS
            || self.errors.capacity() > MAX_ROWS || self.fulfill_obs.capacity() > MAX_ROWS
            || self.visit_work.capacity() > MAX_ROWS
    }

    pub(super) fn clear(&mut self) {
        self.obs.clear();
        self.preds.clear();
        self.state.clear();
        self.undo.clear();
        self.errors.clear();
        self.fulfill_obs.clear();
        self.visit_work.clear();
    }
}

/// Reusable storage for [`crate::check_body_with_scratch`]. The allocator's
/// lifetime covers the stretch of checks, not the borrow of a particular body.
/// A change of allocator drops the previous buffers before checking again.
/// For bounded reuse choose a storage allocator that frees individual blocks.
/// A bump allocator holds discarded interners and solver tables until its
/// owner resets it. Use a separate result frame with [`Self::check_body_in`].
pub struct InferScratch<'a> {
    idle: Option<Box<InferCtx<'a>, Alloc<'a>>>,
    root: Option<blaze_ty::VarSnapshot>,
}

impl Default for InferScratch<'_> {
    fn default() -> Self {
        Self::new()
    }
}

impl<'a> InferScratch<'a> {
    /// No allocations until the first body.
    pub const fn new() -> Self {
        Self { idle: None, root: None }
    }

    /// Retain inference storage in `storage` across calls. The result and
    /// driver temporaries use `output`, which may be a fresh frame per body.
    pub fn check_body_in<'out, W: crate::World>(
        &mut self,
        body: &crate::BodyView<'_>,
        world: &W,
        hints: &crate::Needs<'_>,
        output: Alloc<'out>,
        storage: Alloc<'a>,
    ) -> Result<crate::Outcome<'out>, crate::CheckError> {
        self.with_context(storage, |cx| crate::check(body, world, cx, hints, output))
    }

    /// Discard the last body's state. Idempotent. Called before returning
    /// the result so a suspended or failed check cannot affect its successor.
    pub fn clear_for_next_body(&mut self) {
        let Some(root) = self.root.take() else { return };
        // Remove first so a panic during reset also leaves the slot empty.
        if let Some(mut cx) = self.idle.take() {
            cx.reset_body(root);
            self.idle = Some(cx);
        }
    }

    /// Only the driver may borrow this context. In particular it may not
    /// replace the variable tables underneath the private root snapshot.
    fn with_context<R>(
        &mut self,
        alloc: Alloc<'a>,
        f: impl for<'x> FnOnce(&mut InferCtx<'x>) -> R,
    ) -> R {
        if self.idle.as_ref().is_some_and(|cx| !cx.alloc.same(alloc)) {
            self.idle = None;
            self.root = None;
        }
        let mut cx = self.idle.take().unwrap_or_else(|| Box::new_in(InferCtx::analysis_in(alloc), alloc));
        let root = cx.terms.cx.vars.snapshot();
        let result = f(&mut cx);
        if !cx.oversized() {
            self.root = Some(root);
            self.idle = Some(cx);
            self.clear_for_next_body();
        }
        result
    }
}

impl<'a> super::InferCtxIn<'a, 'a> {
    fn oversized(&self) -> bool {
        self.terms.oversized(MAX_BYTES, MAX_ROWS)
            || self.buffers.oversized()
            || self.env_clauses.capacity() > MAX_ROWS
            || self.obs_2arg_by_trait.capacity() > MAX_ROWS
            || self.closure_obs.by_closure.capacity() > MAX_ROWS
            || self.closure_obs.unresolved.capacity() > MAX_ROWS
            || self.solver_reads.capacity() > MAX_ROWS
            || self.rows.foreign.capacity() > MAX_ROWS
            || self.rows.foreign_coroutines.capacity() > MAX_ROWS
            || self.rows.closures.capacity() > MAX_ROWS
            || self.rows.futures.capacity() > MAX_ROWS
    }

    fn reset_body(&mut self, root: blaze_ty::VarSnapshot) {
        self.terms.reset_body(self.alloc, root);
        // Solver's canonical responses contain world-specific handles. There
        // is no public reset for that cache in blaze-solve.
        self.solver = blaze_solve::Solver::new_in(self.alloc);
        self.facts.clear_for_next_body();
        self.obligations.clear_for_next_body();
        self.shared_obligations = None;
        self.observe_roots = false;
        self.env_clauses.clear();
        self.env = None;
        self.buffers.clear();
        self.obs_floor = 0;
        self.first_pending_ob = 0;
        self.first_active_ob = 0;
        self.obs_2arg_by_trait.clear();
        self.obs_rollback_epoch = 0;
        self.closure_obs.valid = false;
        self.closure_obs.scanned = 0;
        self.closure_obs.by_closure.clear();
        self.closure_obs.unresolved.clear();
        self.error_at = 0;
        self.rows.closures.clear();
        self.rows.foreign.clear();
        self.rows.futures.clear();
        self.rows.foreign_coroutines.clear();
        self.rows.malformed.set(None);
        self.solver_reads.clear();
        // The wake lists can greatly exceed the number of goals. They are
        // private to the solver, so do not retain their unbounded capacity.
        self.fulfill = Some(blaze_solve::fulfill::Fulfill::new_in(self.alloc));
        self.fulfill_env = None;
        self.fulfill_registered = 0;
        self.fulfill_undo = 0;
        self.fulfill_bindings = 0;
        self.fulfill_dirty = true;
        self.need_rounds = 0;
        self.spec_depth = 0;
        self.mode = blaze_solve::term::TypingMode::Analysis;
        self.norm_memo.clear();
        #[cfg(test)]
        {
            self.plant = super::InferPlant::None;
            self.stop_for_facts = false;
        }
    }
}

/// The only configurations that link std here are test and testing. Other
/// callers supply their worker's scratch explicitly or use the caller's frame.
pub(crate) fn with_worker<R>(alloc: Alloc<'_>, f: impl for<'x> FnOnce(&mut InferCtx<'x>) -> R) -> R {
    #[cfg(any(test, feature = "testing"))]
    {
        use core::cell::Cell;
        use blaze_own::HeapArena;
        std::thread_local! {
            static WORKER: Cell<Option<HeapArena>> = const { Cell::new(None) };
        }
        // No TLS borrow spans the callback. A nested check gets a separate
        // frame, and unwinding drops the context before freeing its frame.
        // During TLS teardown the caller's allocator remains available.
        if let Ok(idle) = WORKER.try_with(Cell::take) {
            let mut frame = idle.unwrap_or_else(|| HeapArena::with_chunk(64 << 10));
            let result = {
                let a = frame.alloc();
                let mut cx = Box::new_in(InferCtx::analysis_in(a), a);
                f(&mut cx)
            };
            let used = frame.used();
            frame.reset();
            if frame.held() <= MAX_BYTES {
                if used > frame.held() && used <= MAX_BYTES {
                    frame = HeapArena::with_chunk(used.next_power_of_two());
                }
                WORKER.with(|slot| slot.set(Some(frame)));
            }
            return result;
        }
    }
    let mut cx = Box::new_in(InferCtx::analysis_in(alloc), alloc);
    f(&mut cx)
}

#[cfg(test)]
mod tests {
    use super::{InferCtx, InferScratch, with_worker};
    use crate::fixture::{Bb, Fx};
    use crate::{
        Cause, CheckError, FulfillError, FulfillErrorKind, Goal, LangItem, Needs, Obligation, Outcome,
        PNode, TyView, TypeCtx, VarKind, check, check_body, check_body_with_scratch, checked_record,
    };
    use blaze_solve::facts::Question;
    use blaze_solve::term::Def;

    #[test]
    fn rollback_all_five_tables_and_clear_body_caches() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut scratch = InferScratch::new();
        let pair = (Def(10), Def(11));
        let fact = Question::Specializes(pair.0, pair.1);
        let (first, storage) = scratch.with_context(alloc, |cx| {
            let first = cx.fresh(VarKind::Ty)?;
            let boolean = cx.mk(TyView::Bool)?;
            let probe = cx.snapshot();
            assert!(cx.unify(first, boolean)?);
            cx.rollback_to(probe);
            assert_eq!(cx.shallow_resolve(first), first);
            assert!(cx.unify(first, boolean)?);
            for kind in [VarKind::Int, VarKind::Float, VarKind::Const] {
                cx.fresh(kind)?;
            }
            cx.terms.cx.next_region_var();
            let obligation = Obligation { goal: Goal::WellFormed(first), cause: Cause::Body };
            cx.register(obligation)?;
            cx.buffers.errors.push(FulfillError { obligation, kind: FulfillErrorKind::Unsatisfied, because: None });
            cx.facts.keep_specializes(pair.0, pair.1, true);
            assert!(cx.facts.has(fact));
            cx.need_rounds = 9;
            assert_eq!(cx.var_mark().0, [1; 4]);
            assert_eq!(cx.terms.cx.vars.region_var_count(), 1);
            Ok::<_, CheckError>((first, cx.buffers.obs.as_ptr()))
        })?;
        scratch.clear_for_next_body();
        scratch.clear_for_next_body();
        scratch.with_context(alloc, |cx| {
            assert_eq!(cx.var_mark().0, [0; 4]);
            assert_eq!(cx.terms.cx.vars.region_var_count(), 0);
            assert!(cx.terms.cx.vars.bindings().is_empty());
            assert!(!cx.facts.has(fact));
            assert!(cx.buffers.obs.is_empty() && cx.buffers.preds.is_empty() && cx.buffers.state.is_empty());
            assert_eq!(cx.buffers.obs.as_ptr(), storage);
            assert_eq!(cx.next_error(), None);
            assert_eq!(cx.need_rounds, 0);
            let next = cx.fresh(VarKind::Ty)?;
            assert_eq!(next, first);
            assert_eq!(cx.shallow_resolve(next), next);
            Ok(())
        })
    }

    #[test]
    fn stretch_keeps_empty_columns_across_independent_round_allocators() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut facts = crate::infer::FactCache::new_in(alloc);
        let mut previous = None;
        for owner in [1, 2, 3] {
            facts.begin_body_reuse(crate::ItemKey(owner));
            let frame = blaze_own::HeapArena::new();
            let mut cx = crate::InferCtxIn::analysis_with_facts_in(frame.alloc(), facts);
            assert!(cx.buffers.obs.is_empty());
            assert!(cx.buffers.state.is_empty());
            assert!(cx.buffers.preds.is_empty());
            assert!(cx.buffers.obs.allocator().same(alloc));
            let ty = cx.fresh(VarKind::Ty)?;
            cx.register(Obligation { goal: Goal::WellFormed(ty), cause: Cause::Body })?;
            let storage = cx.buffers.obs.as_ptr();
            if let Some(last) = previous {
                assert_eq!(storage, last);
            }
            previous = Some(storage);
            facts = cx.into_facts();
            facts.end_body_reuse(owner != 1);
        }
        Ok(())
    }

    #[test]
    fn fresh_and_reused_records_match_after_a_diagnostic() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut fx = Fx::new();
        let sized = fx.tr("Sized", 1, Default::default(), &[]);
        fx.lang(LangItem::Sized, sized);
        let boolean = fx.ty(PNode::Bool);
        let owner = fx.func("f", 0, &[], boolean, Default::default());
        fx.finish();
        let hints = Needs::new_in(alloc);
        let mut scratch = InferScratch::new();
        let mut bad = Bb::new();
        let root = bad.int(None);
        let Outcome::Done(failed) = check_body_with_scratch(&bad.view(owner, root), &fx, &hints, alloc, &mut scratch)?
        else { panic!("missing fixture facts") };
        assert!(!failed.diags.is_empty());
        let mut good = Bb::new();
        let root = good.bool();
        let body = good.view(owner, root);
        let mut fresh = InferCtx::analysis_in(alloc);
        let Outcome::Done(expected) = check(&body, &fx, &mut fresh, &hints, alloc)?
        else { panic!("missing fixture facts") };
        let bytes = checked_record::encode(&expected, alloc)
            .unwrap_or_else(|e| panic!("encoding the fresh record failed: {e:?}"));
        let compare = |out: Outcome<'_>| {
            let Outcome::Done(got) = out else { panic!("unexpected suspension") };
            let actual = checked_record::encode(&got, alloc)
                .unwrap_or_else(|e| panic!("encoding the reused record failed: {e:?}"));
            assert_eq!(&actual[..], &bytes[..]);
        };
        let mut frame = blaze_own::HeapArena::new();
        for _ in 0..2 {
            frame.reset();
            compare(check_body_with_scratch(&body, &fx, &hints, alloc, &mut scratch)?);
            compare(scratch.check_body_in(&body, &fx, &hints, frame.alloc(), alloc)?);
            compare(check_body(&body, &fx, &hints, alloc)?);
        }
        assert!(!failed.diags.is_empty());
        Ok(())
    }

    #[test]
    fn nested_worker_cannot_mutate_outer_variables() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        with_worker(alloc, |outer| {
            outer.fresh(VarKind::Ty)?;
            with_worker(alloc, |inner| {
                assert_eq!(inner.var_mark().0, [0; 4]);
                inner.fresh(VarKind::Int)
            })?;
            assert_eq!(outer.var_mark().0, [1, 0, 0, 0]);
            Ok::<_, CheckError>(())
        })?;
        with_worker(alloc, |next| assert_eq!(next.var_mark().0, [0; 4]));
        Ok(())
    }

    #[cfg(panic = "unwind")]
    #[test]
    fn unwind_discards_unfinished_context() {
        use std::panic::{AssertUnwindSafe, catch_unwind};
        let alloc = blaze_own::testing::heap().alloc();
        let mut scratch = InferScratch::new();
        let fail = |cx: &mut InferCtx<'_>| -> () {
            assert!(cx.fresh(VarKind::Float).is_ok());
            panic!("interrupted body")
        };
        assert!(catch_unwind(AssertUnwindSafe(|| scratch.with_context(alloc, fail))).is_err());
        scratch.with_context(alloc, |cx| assert_eq!(cx.var_mark().0, [0; 4]));
        assert!(catch_unwind(AssertUnwindSafe(|| with_worker(alloc, fail))).is_err());
        with_worker(alloc, |cx| assert_eq!(cx.var_mark().0, [0; 4]));
    }
}
