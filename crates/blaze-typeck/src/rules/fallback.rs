//! Fallback and the end sequence.
//!
//! Follows rustc_hir_typeck/src/lib.rs (`typeck_with_inspect`'s order after the walk) and
//! fallback.rs (`type_inference_fallback`), checked against Relax's port of them @8d1a764
//! (types/src/typeck.rs, the end of the body's check: "diverging fallback (rustc fallback.rs)"
//! and "integer/float literal fallback happens once, at the end").
//!
//! After the walk, in that order: select where possible; the diverging fallback (a variable a
//! `!` value flowed into and nothing else decided is `!`, in every edition: the pinned rustc
//! 1.100 made it so, where earlier ones gave `()` before edition 2024); then every integer
//! variable left is `i32` and every float `f64`; select; the array repeats' `Copy` bounds
//! (rules/adt.rs `check_repeat_exprs`); the deferred casts; select; closure
//! analysis; select all (ambiguity is E0282 when there is no other error); then writeback.
//!
//! Fallback does not look at whether the body has errors: as in Relax's port, a variable left
//! unresolved after it becomes the error type at writeback, which reports E0282 only when the
//! body has no other error.

use crate::error::{CheckError, Limit, Stop};
use crate::machine::Machine;
use crate::ty::{TyView, TypeCtx, Var, VarKind};
use crate::world::World;

impl<W: World, C: TypeCtx> Machine<'_, '_, '_, '_, W, C> {
    /// `type_inference_fallback`. Returns whether anything fell back.
    pub(crate) fn fallback(&mut self) -> Result<bool, Stop> {
        self.select()?;
        // A later runtime use may have fixed an earlier snapshot's type. Propagate
        // those facts before defaulting logical literals, and the rest after fallback.
        self.settle_logical_reads()?;
        let mut any = false;
        for i in 0..self.diverging.len() {
            let &var = self.diverging.get(i).ok_or(CheckError::Limit(Limit::Table))?;
            let t = self.ty.shallow_resolve(var);
            if matches!(self.ty.view(t), TyView::Infer(Var { kind: VarKind::Ty, .. })) {
                self.unify(t, self.common.never)?;
                any = true;
            }
        }
        for i in 0..self.numeric.len() {
            let &var = self.numeric.get(i).ok_or(CheckError::Limit(Limit::Table))?;
            let t = self.ty.shallow_resolve(var);
            let TyView::Infer(var) = self.ty.view(t) else { continue };
            let to = match var.kind {
                VarKind::Int => self.common.i32_,
                VarKind::Float => self.common.f64_,
                VarKind::Ty | VarKind::Const => continue,
            };
            self.unify(t, to)?;
            any = true;
        }
        if any {
            self.select()?;
        }
        Ok(any)
    }

    /// Everything after the walk up to writeback, in rustc's order.
    pub(crate) fn end_sequence(&mut self) -> Result<(), Stop> {
        self.fallback()?;
        self.settle_logical_reads()?;
        // Each `[x; N]`'s `Copy` bound (rules/adt.rs): its length is as known as it will be.
        self.check_repeat_exprs()?;
        self.check_casts()?;
        self.check_asms()?;
        self.select()?;
        // Resolve `using` capabilities and region ownership BEFORE closure capture analysis so
        // closures calling `using`-requiring functions capture needed outer capability bindings.
        self.check_using_and_regions()?;
        self.settle_logical_reads()?;
        self.check_decreases()?;
        self.analyze_closures()?;
        // An async block's captures (rules/async_fn.rs): rows of the same table.
        self.analyze_coroutine_captures()?;
        self.analyze_futures()?;
        // A mutable place through an overloaded deref calls `DerefMut` (rules/mut_places.rs);
        // before `analyze_promotions` (so `index_mut` is populated) and before `select_all`, so
        // the `DerefMut` goals it registers are proven with the rest.
        self.mut_places()?;
        self.check_logical_operations()?;
        // Enforce partial-borrow view boundaries (`&self.{a, mut b}`, `&T.{a, mut b}`, `&self.{.. - b}`)
        // on field accesses, mutations, and call-site narrowing (rules/view_types.rs).
        self.check_view_types()?;
        // Verify row-polymorphism `Lacks` disjointness obligations and detect duplicate fields
        // introduced through resolved open row tails (rules/row_poly.rs).
        self.check_row_lacks()?;
        // Constant promotion (rules/promote.rs): after every type, capture, and mut-index decision
        // the rule reads is fixed.
        self.analyze_promotions()?;
        // Each `.await`'s callee: the `IntoFuture` impl the body's solver selects
        // (rules/await_impl.rs); before `select_all`, which reports an ambiguous operand.
        self.await_impls()?;
        self.select_all()?;
        self.check_try_adjustments()?;
        if self.body.blaze_edition.is_some_and(edition::BlazeEdition::is_blaze_safe_by_default) {
            self.check_named_arguments()?;
            let mut descent = crate::scratch_vec(self.alloc);
            self.check_checked_integer_arithmetic(&mut descent)?;
            self.check_effect_rows(&descent)?;
        }
        Ok(())
    }
}
