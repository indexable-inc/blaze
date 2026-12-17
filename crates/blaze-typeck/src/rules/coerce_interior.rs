//! An unsizing refused only because a future's SUPERSET interior misses an auto trait is not
//! refused: it is the interior gap (rules/async_fn.rs, 2), never a mismatch.
//!
//! The rule. The Reference, "Type coercions", "Unsized Coercions": "`T` to `dyn U`, when `T`
//! implements `U + Sized`, and `U` is dyn compatible", so `Pin<Box<F>>` to `Pin<Box<dyn
//! Future<Output = ()> + Send>>` asks `F: Send`; "Auto traits": a future is `Send` when what its
//! state holds is; "Impl trait", "Auto trait leakage": an `async fn`'s opaque is `Send` when its
//! hidden future is. The pinned library: core/src/fmt/mod.rs `impl !Send for Arguments<'_> {}`.
//!
//! The class (rung s9-app-03, std census 3, class C). A future's interior is fixed as a
//! SUPERSET of what it holds across an `.await` (rules/coroutine.rs: every type the body
//! names): `async fn worker(..) { for i in 0..n { sleep(p).await; log(format!("{i}")); } }`
//! holds the `fmt::Arguments` temporary of a statement AFTER the `.await` in that superset,
//! though its storage is dead at every `.await`. A caller's `Box::pin(worker(..))` coerced to
//! `Pin<Box<dyn Future<Output = ()> + Send>>` then asked the solver `Pin<Box<O>>:
//! CoerceUnsized<..>` with `O`'s hidden future's superset interior known (the defining body's
//! record), got a definite `No` from `O: Send`, and the site fell to unification: E0308
//! "found Pin<Box<Opaque>>, expected Pin<Box<Dynamic>>" for a program Rust accepts. An async
//! block of the asking body is not affected at the site: its interior is a variable until the
//! end sequence fixes it, so its auto traits are ambiguous there and the goal is registered.
//!
//! The decision here. A `No` to the site's question `a: Unsize<b>` / `a: CoerceUnsized<b>` is
//! taken as the answer unless BOTH: `a` holds a future whose interior was fixed elsewhere (an
//! async block's `Future`, another body's `CoroutineOf`, or an opaque, whose hidden type may be
//! one), and the same question with every auto trait dropped from the target's objects MAY
//! hold. Then the only thing refused is an auto trait the source must meet, of a type holding a
//! superset interior: the coercion is taken, the goal registered as it is, and its failure at
//! the end of the check is the typed gap [`crate::INTERIOR_GAP`] ([`Machine::unsize_interior_gap`]),
//! never E0277 and never E0308. A wrong `Output` (`dyn Future<Output = u16>` from a `u8`
//! future) still fails without the auto traits: the mismatch stands.
//!
//! Flow lowering supplies a local block's saved types. The obligation recorded for a local
//! replay includes the target and every object predicate. A foreign coroutine record can
//! still contain a provisional witness when its defining body's flow lowering was refused.


use super::async_fn::Witness;
use crate::diag::{At, Because, DiagCode, PendingDiag, PendingGoal, UnmetGoal};
use crate::error::{CheckError, Limit, Stop, table_alloc};
use crate::ids::{ItemKey, LangItem};
use crate::infer::InferCtx;
use crate::instance::{ClosureSource, import, import_list};
use crate::machine::Machine;
use crate::portable::PTys;
use crate::ty::{FulfillError, Goal, Ty, TyList, TyView, TypeCtx};
use crate::world::World;

/// The most type nodes one walk here visits (rule 18). Interned types are acyclic, so only a
/// shared subtree met many times reaches it; past it the walk refuses by the limit, never
/// guesses.
const MOST_NODES: u32 = 1 << 16;

/// One step of [`Machine::without_auto_traits`]'s post-order rebuild.
#[derive(Clone, Copy)]
enum Step {
    /// Visit `t`: push its rebuilt form, or its children then its `Exit`.
    Enter(Ty),
    /// Rebuild `t` from its children's rebuilt forms, the last ones on the results stack.
    Exit(Ty),
}

impl crate::stalled::Stalled {
    /// Import the same predicate that failed before flow lowering. Writeback already
    /// exports its complete argument list with the finding. A where-const reason on
    /// a unary auto-trait obligation carries the reason instead of an unmet predicate.
    pub(crate) fn import_witness_goal<S: ClosureSource>(
        &self,
        cx: &mut InferCtx<'_>,
        src: &mut S,
        types: PTys<'_>,
    ) -> Result<Goal, S::Error> {
        match self.diag.because {
            Some(Because::Unmet { goal: UnmetGoal::Trait { trait_, args }, .. })
                if trait_ == self.trait_ && types.list(args)?.first() == Some(&self.ty) =>
            {
                let args = import_list(cx, src, types, args, &[], 0)?;
                Ok(Goal::Trait { trait_: self.trait_, args })
            }
            Some(Because::Unmet { goal: UnmetGoal::Projection { trait_, args, name, term }, leaf: None })
                if trait_ == self.trait_ && types.list(args)?.first() == Some(&self.ty) =>
            {
                let args = import_list(cx, src, types, args, &[], 0)?;
                let term = import(cx, src, types, term, &[], 0)?;
                Ok(Goal::Projection { trait_: self.trait_, args, name, term })
            }
            Some(Because::Unmet { leaf: Some(UnmetGoal::Trait { trait_, args }), .. })
                if trait_ == self.trait_ && types.list(args)?.first() == Some(&self.ty) =>
            {
                let args = import_list(cx, src, types, args, &[], 0)?;
                Ok(Goal::Trait { trait_: self.trait_, args })
            }
            Some(Because::False(_) | Because::Error(_) | Because::Generic(_)) => {
                // Only unary auto goals keep a where-const reason in the stalled row.
                let ty = import(cx, src, types, self.ty, &[], 0)?;
                let args = cx.mk_list(&[ty])?;
                Ok(Goal::Trait { trait_: self.trait_, args })
            }
            None | Some(
                Because::Dyn { .. }
                | Because::NoLangItem(..)
                | Because::Unmet { .. }
                | Because::ArgCount { .. }
                | Because::Reference { .. }
                | Because::Path(..)
                | Because::Count { .. }
                | Because::NoSegment
                | Because::Unsafe(..)
                | Because::DivergentBranch { .. }
                | Because::ConstCall(..)
                | Because::AmbiguousScoped { .. }
            ) => Err(CheckError::Malformed(crate::error::Malformed::StalledGoal {
                trait_: self.trait_, at: self.diag.at,
            }).into()),
        }
    }
}

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// Whether a `No` to `args[0]: tr<args[1]>` (`tr` the `Unsize` or `CoerceUnsized` lang
    /// trait) may rest only on an auto trait of a superset interior (the module doc).
    pub(crate) fn unsize_no_may_rest_on_interior(&mut self, tr: ItemKey, args: TyList) -> Result<bool, Stop> {
        if self.ty.list_len(args) != 2 {
            return Ok(false);
        }
        let (a, b) = (self.ty.list_get(args, 0), self.ty.list_get(args, 1));
        if !self.holds_fixed_interior(a)? {
            return Ok(false);
        }
        let Some(b_free) = self.without_auto_traits(b)? else { return Ok(false) };
        let free = self.mk_list(&[a, b_free])?;
        Ok(self.ty.may_hold(Goal::Trait { trait_: tr, args: free }, &mut self.reads)?)
    }

    /// For a goal that FAILED at the end of the check: the interior gap when it is an
    /// `Unsize` / `CoerceUnsized` goal whose failure may rest only on a superset interior
    /// (the module doc).
    pub(crate) fn unsize_interior_gap(&mut self, goal: Goal) -> Result<Witness, Stop> {
        let Goal::Trait { trait_, args } = goal else { return Ok(Witness::Fixed) };
        let unsize = self.lang(LangItem::Unsize)?;
        let coerce = self.lang(LangItem::CoerceUnsized)?;
        if unsize != Some(trait_) && coerce != Some(trait_) {
            return Ok(Witness::Fixed);
        }
        if self.unsize_no_may_rest_on_interior(trait_, args)? {
            // A missing bound on an arbitrary source capture does not prove that the
            // corresponding object in the target requires that bound of that capture.
            // Keep the solver's No when the full goal already used fixed witnesses.
            return self.witness_source(self.ty.list_get(args, 0));
        }
        Ok(Witness::Fixed)
    }

    /// Keep the entire failed coercion at its site. Replaying just the auto trait would
    /// lose the pointer impl's other bounds and the object's associated-type equalities.
    /// Only the current body's futures get a new witness when its flow is lowered.
    pub(crate) fn defer_local_unsizing(&mut self, err: FulfillError, at: At) -> bool {
        if self.interior != crate::stalled::Interior::Defer || err.because.is_some() {
            return false;
        }
        let Goal::Trait { trait_, args } = err.obligation.goal else { return false };
        if self.ty.list_len(args) != 2 {
            return false;
        }
        let source = self.ty.list_get(args, 0);
        let diag = PendingDiag::unmet(DiagCode::Unsatisfied, at, Some(source), PendingGoal::Trait { trait_, args }, None);
        self.stalled.push(crate::stalled::PendingStalled { trait_, ty: source, diag });
        true
    }

    /// Whether `t` is, or holds anywhere inside, a future whose interior may be a superset: an
    /// async block's `Future`, another body's `CoroutineOf`, or an opaque type (its hidden type
    /// is read by the solver, not here, and may be either).
    fn holds_fixed_interior(&mut self, t: Ty) -> Result<bool, Stop> {
        let mut work = crate::scratch_vec::<Ty>(self.alloc);
        with alloc = self.alloc { work.try_push(t) }.map_err(|r| table_alloc(r.why))?;
        let mut remaining = crate::u32_to_usize(MOST_NODES);
        while let Some(x) = work.pop() {
            remaining = remaining.checked_sub(1).ok_or(CheckError::Limit(Limit::Steps))?;
            let x = self.ty.shallow_resolve(x);
            let v = self.view(x);
            if matches!(v, TyView::Future(..) | TyView::CoroutineOf { .. } | TyView::Opaque(..)) {
                return Ok(true);
            }
            // A closure holds its captures, its environment (the Reference, "Closure types":
            // "a closure is `Send` if all of its captures are `Send`"), which `ty_children`
            // does not reach (it walks the signature): turso sync/engine
            // database_sync_lazy_storage.rs:589, `Box::new(move || generator.resume_with(..))`
            // to `Box<dyn FnMut() -> bool + Send>`, the `Gen` captured holding an async block's
            // `Pin<Box<F>>`, was E0283 on the block's undecided interior, never deferred to
            // its exact one. The same walk as `stored_witness_source` (rules/async_fn.rs).
            let mut available = remaining.checked_sub(work.len()).ok_or(CheckError::Limit(Limit::Steps))?;
            if let Some((_, Some(env))) = self.closure_witness(v) {
                available = available.checked_sub(1).ok_or(CheckError::Limit(Limit::Steps))?;
                with alloc = self.alloc { work.try_push(env) }.map_err(|r| table_alloc(r.why))?;
            }
            self.bounded_ty_children(v, &mut work, available)?;
        }
        Ok(false)
    }

    /// `t` with every `ExAuto` row dropped from each trait object reached through ADT
    /// arguments, references and raw pointers (the paths rules/coerce_nested.rs walks to find
    /// the object); `None` when no object there names an auto trait. A post-order rebuild on
    /// an explicit stack, no recursion.
    fn without_auto_traits(&mut self, t: Ty) -> Result<Option<Ty>, Stop> {
        let mut work = crate::scratch_vec::<Step>(self.alloc);
        let mut done = crate::scratch_vec::<Ty>(self.alloc);
        with alloc = self.alloc { work.try_push(Step::Enter(t)) }.map_err(|r| table_alloc(r.why))?;
        let mut dropped = false;
        // Reserve each entry before pushing it, including exits and object predicates.
        let mut remaining = MOST_NODES - 1;
        while let Some(step) = work.pop() {
            match step {
                Step::Enter(x) => {
                    let x = self.ty.shallow_resolve(x);
                    match self.view(x) {
                        TyView::Dynamic(preds) => {
                            let n = self.ty.list_len(preds);
                            remaining = remaining.checked_sub(n).ok_or(CheckError::Limit(Limit::Steps))?;
                            let mut kept = crate::scratch_vec::<Ty>(self.alloc);
                            for i in 0..n {
                                let row = self.ty.list_get(preds, i);
                                if !matches!(self.view(row), TyView::ExAuto(_)) {
                                    with alloc = self.alloc { kept.try_push(row) }.map_err(|r| table_alloc(r.why))?;
                                }
                            }
                            if kept.len() == crate::u32_to_usize(n) {
                                with alloc = self.alloc { done.try_push(x) }.map_err(|r| table_alloc(r.why))?;
                            } else {
                                dropped = true;
                                let l = self.mk_list(&kept)?;
                                let y = self.ty.rebuild_view(x, TyView::Dynamic(l))?;
                                with alloc = self.alloc { done.try_push(y) }.map_err(|r| table_alloc(r.why))?;
                            }
                        }
                        TyView::Adt(_, args) => {
                            let n = self.ty.list_len(args);
                            remaining = remaining.checked_sub(1).and_then(|r| r.checked_sub(n))
                                .ok_or(CheckError::Limit(Limit::Steps))?;
                            with alloc = self.alloc { work.try_push(Step::Exit(x)) }.map_err(|r| table_alloc(r.why))?;
                            // Reversed, so the first argument is rebuilt first and the results
                            // stack holds them in order.
                            for i in (0..n).rev() {
                                let value = Step::Enter(self.ty.list_get(args, i));
                                with alloc = self.alloc { work.try_push(value) }.map_err(|r| table_alloc(r.why))?;
                            }
                        }
                        TyView::Ref(_, pointee) | TyView::Ptr(_, pointee) => {
                            remaining = remaining.checked_sub(2).ok_or(CheckError::Limit(Limit::Steps))?;
                            with alloc = self.alloc { work.try_push(Step::Exit(x)) }.map_err(|r| table_alloc(r.why))?;
                            with alloc = self.alloc { work.try_push(Step::Enter(pointee)) }.map_err(|r| table_alloc(r.why))?;
                        }
                        TyView::Bool | TyView::Char | TyView::Int(..) | TyView::Uint(..) | TyView::Float(..)
                        | TyView::Str | TyView::Never | TyView::Tuple(..) | TyView::Record(..) | TyView::Union(..)
                        | TyView::OutRef(..) | TyView::Array(..) | TyView::Slice(..) | TyView::Pat(..)
                        | TyView::FnDef(..) | TyView::FnPtr(..) | TyView::Closure(..) | TyView::ClosureOf { .. }
                        | TyView::CoroutineOf { .. } | TyView::Future(..) | TyView::Param(..)
                        | TyView::Alias { .. } | TyView::Opaque(..) | TyView::Infer(..) | TyView::Error
                        | TyView::ConstValue { .. } | TyView::ConstParam(..) | TyView::ConstInfer(..)
                        | TyView::ExTrait(..) | TyView::ExProj { .. } | TyView::ExAuto(..) | TyView::Foreign(..) => {
                            with alloc = self.alloc { done.try_push(x) }.map_err(|r| table_alloc(r.why))?;
                        }
                    }
                }
                Step::Exit(x) => {
                    let y = match self.view(x) {
                        TyView::Adt(k, args) => {
                            let n = self.ty.list_len(args);
                            let count = crate::u32_to_usize(n);
                            let Some(start) = done.len().checked_sub(count) else {
                                return Err(CheckError::Limit(Limit::Steps).into());
                            };
                            let rebuilt = done.get(start..).ok_or(CheckError::Limit(Limit::Steps))?;
                            let changed = rebuilt.iter().zip(0..n).any(|(&ty, i)| ty != self.ty.list_get(args, i));
                            let y = if changed {
                                let l = self.mk_list(rebuilt)?;
                                self.mk(TyView::Adt(k, l))?
                            } else {
                                x
                            };
                            done.truncate(start);
                            y
                        }
                        TyView::Ref(m, pointee) | TyView::Ptr(m, pointee) => {
                            let Some(new) = done.pop() else { return Err(CheckError::Limit(Limit::Steps).into()) };
                            if new == pointee {
                                x
                            } else if matches!(self.view(x), TyView::Ref(..)) {
                                self.ty.rebuild_view(x, TyView::Ref(m, new))?
                            } else {
                                self.mk(TyView::Ptr(m, new))?
                            }
                        }
                        // Only the three shapes above push an `Exit`.
                        TyView::Bool | TyView::Char | TyView::Int(..) | TyView::Uint(..) | TyView::Float(..)
                        | TyView::Str | TyView::Never | TyView::Tuple(..) | TyView::Record(..) | TyView::Union(..)
                        | TyView::OutRef(..) | TyView::Array(..) | TyView::Slice(..) | TyView::Pat(..)
                        | TyView::FnDef(..) | TyView::FnPtr(..) | TyView::Closure(..) | TyView::ClosureOf { .. }
                        | TyView::CoroutineOf { .. } | TyView::Future(..) | TyView::Param(..)
                        | TyView::Alias { .. } | TyView::Opaque(..) | TyView::Infer(..) | TyView::Error
                        | TyView::ConstValue { .. } | TyView::ConstParam(..) | TyView::ConstInfer(..)
                        | TyView::Dynamic(..) | TyView::ExTrait(..) | TyView::ExProj { .. } | TyView::ExAuto(..)
                        | TyView::Foreign(..) => return Err(CheckError::Limit(Limit::Steps).into()),
                    };
                    with alloc = self.alloc { done.try_push(y) }.map_err(|r| table_alloc(r.why))?;
                }
            }
        }
        let [result] = done.as_slice() else { return Err(CheckError::Limit(Limit::Steps).into()) };
        Ok(dropped.then_some(*result))
    }
}
