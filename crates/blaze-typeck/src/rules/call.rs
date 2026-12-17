//! Calls of fn items, fn pointers and closures.
//!
//! Follows rustc_hir_typeck/src/callee.rs (`check_call`, `try_overloaded_call_step`,
//! `confirm_builtin_call`) and fn_ctxt/checks.rs (`check_argument_types`); Relax maps them in
//! typeck.rs (`check_expr_inner`'s call arm, `check_args_of_wrong_count`) and typeck/call.rs.
//!
//! The callee is checked with no expectation and resolved structurally; then autoderef finds
//! the first callable step: a fn item (its signature instantiated with the item's arguments),
//! a fn pointer, or a closure (its signature directly, as rustc does while the closure's kind
//! is not yet known: a deferred call resolution). Arguments are checked in two passes, closures
//! last after a selection (`Machine::next_arg`). Any other step (a type parameter bounded by
//! `Fn*`, `dyn Fn*`, a reference to either) is an overloaded call through the `Fn*` traits
//! (`Machine::overloaded_call`). The expected-input deduction from the expected output
//! (`expected_inputs_for_expected_output`) is `Machine::expected_inputs`
//! (rules/expect_inputs.rs), for a fn item, a fn pointer and a closure; an overloaded call and
//! a method call do not ask it yet.

use blaze_zir::FnMode;

use crate::columns::AdjustKind;
use crate::diag::{About, At, DiagCode};
use crate::error::{CheckError, Limit, Malformed, Stop, table_alloc};
use crate::ids::{ExprId, ItemKey, LangItem, List, Name};
use crate::machine::{Expectation, Flow, Frame, Lower, Machine, Then};
use crate::ty::{Cause, Goal, Ty, TyList, TyView, TypeCtx};
use crate::world::World;

fn missing_row(column: &'static str, row: usize) -> CheckError {
    match u32::try_from(row) {
        Ok(start) => CheckError::Malformed(Malformed::List { column, start, len: 1 }),
        Err(_) => CheckError::Limit(Limit::Table),
    }
}

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// Calls, including implicit calls, are checked at their use site. A pointer
    /// or closure has no logical signature and can only be invoked at runtime.
    pub(super) fn check_call_mode(&mut self, call: ExprId, target: FnMode) {
        let caller = self.expr_mode(call);
        let permitted = match caller {
            FnMode::Exec => target == FnMode::Exec,
            FnMode::Spec => target == FnMode::Spec,
            FnMode::Proof => target != FnMode::Exec,
        };
        if !permitted {
            let says = match caller {
                FnMode::Exec => "Executable code can call only executable functions.",
                FnMode::Spec => "Specifications can call only spec functions.",
                FnMode::Proof => "Proofs can call only proof and spec functions.",
            };
            self.diag(DiagCode::ModeCall, At::Expr(call), About::Rule { rule: "blaze.verify.call", says });
        }
    }

    /// A confirmed item call and a method pick use the same declared signature.
    pub(super) fn check_item_call(&mut self, call: ExprId, item: ItemKey) -> Result<usize, Stop> {
        let Some(sig) = self.reads.fn_sig(item)? else {
            self.diag(DiagCode::UnresolvedPath, At::Expr(call), About::path(None));
            return Ok(0);
        };
        self.check_call_mode(call, sig.fn_mode);
        Ok(sig.using_params.len())
    }

    /// Only settled operators are known to be method calls. An integer addition,
    /// for example, can have a provisional Add::add row until numeric fallback.
    pub(super) fn check_logical_operations(&mut self) -> Result<(), Stop> {
        for i in 0..self.callees.len() {
            let &(e, item, args) = self.callees.get(i).ok_or_else(|| missing_row("callees", i))?;
            if matches!(self.body.expr(e)?, crate::body::Expr::Binary { .. }
                | crate::body::Expr::Unary { .. } | crate::body::Expr::AssignOp { .. })
                && !self.operator_settled_builtin(e, args)?
            {
                self.check_item_call(e, item)?;
                self.record_operator_effect(e, Some(item))?;
            }
        }
        for i in 0..self.unresolved_operators.len() {
            let &(e, args) = self.unresolved_operators.get(i).ok_or_else(|| missing_row("operators", i))?;
            if !self.operator_settled_builtin(e, args)? {
                self.record_operator_effect(e, None)?;
            }
        }
        // mut_places has now selected Index vs IndexMut and Deref vs DerefMut.
        // Check the actual method even in an ordinary executable body: its
        // trait may come from another file that enables verification.
        for i in 0..self.projected.len() {
            let &(e, tr, name, _) = self.projected.get(i).ok_or_else(|| missing_row("projections", i))?;
            if name == Some(Name::of("Output")) && matches!(self.body.expr(e)?, crate::body::Expr::Index { .. })
                && self.lang(LangItem::Index)? == Some(tr)
            {
                if self.index_mut.binary_search(&e).is_ok() {
                    if let Some(mutable) = self.need_lang(LangItem::IndexMut, At::Expr(e))? {
                        self.check_place_method(e, mutable, Name::of("index_mut"))?;
                    }
                } else {
                    self.check_place_method(e, tr, Name::of("index"))?;
                }
            }
        }
        // Includes automatic receiver borrows and coercion reborrows.
        for i in 0..self.adjust.len() {
            let (&e, &kind, _) = self.adjust.get(i).ok_or_else(|| missing_row("adjustments", i))?;
            if let AdjustKind::Deref { overloaded: Some(mutbl) } = kind {
                let (lang, name) = match mutbl {
                    crate::Mutbl::Not => (LangItem::Deref, "deref"),
                    crate::Mutbl::Mut => (LangItem::DerefMut, "deref_mut"),
                };
                if let Some(tr) = self.need_lang(lang, At::Expr(e))? {
                    self.check_place_method(e, tr, Name::of(name))?;
                }
            }
            if self.has_logical_code() && self.expr_mode(e) != FnMode::Exec
                && matches!(kind, AdjustKind::Borrow { mutbl: crate::Mutbl::Mut, .. })
            {
                self.diag(DiagCode::ModeMutation, At::Expr(e), About::found(self.checked_expr_ty(e)?));
            }
        }
        Ok(())
    }

    /// Overloaded place operations have no ordinary method call node.
    fn check_place_method(&mut self, e: ExprId, tr: ItemKey, name: Name) -> Result<(), Stop> {
        let method = self.reads.assoc_item(tr, name)?.map(|m| m.item);
        if let Some(item) = method {
            self.check_item_call(e, item)?;
        } else if self.expr_mode(e) != FnMode::Exec {
            // A builtin implementation with no associated item has no
            // logical signature and may only run in executable code.
            self.diag(DiagCode::NoMethod, At::Expr(e), About::name(name));
        }
        self.record_operator_effect(e, method)
    }

    // Selection runs after the expression walk, when the closure stack is empty.
    fn record_operator_effect(&mut self, e: ExprId, method: Option<ItemKey>) -> Result<(), Stop> {
        if self.body.blaze_edition.is_some_and(edition::BlazeEdition::is_blaze_safe_by_default) {
            let enclosing = *self.expr_closures.get(e.ix()).ok_or(CheckError::Malformed(Malformed::Expr(e)))?;
            self.indirect_calls.try_push(crate::effect_row::IndirectCall {
                call: e, enclosing_closure: enclosing, receiver: None, method,
            }).map_err(|r| table_alloc(r.why))?;
        }
        Ok(())
    }

    /// A fn item's inputs and output, instantiated with `args`.
    /// `cause` is the place that instantiates it: a projection in the signature that fails is
    /// reported there.
    pub(crate) fn fn_def_sig(&mut self, k: ItemKey, args: TyList, cause: Cause) -> Result<Option<(TyList, Ty)>, Stop> {
        let Some(sig) = self.reads.fn_sig(k)? else { return Ok(None) };
        let first_row = self.projected.len();
        let mut inputs = crate::scratch_vec::<Ty>(self.alloc);
        with alloc = self.alloc { inputs.try_reserve(sig.inputs.len().min(super::MAX_INITIAL_CAPACITY)) }.map_err(table_alloc)?;
        for &t in sig.inputs {
            let value = self.lower(sig.types, t, Lower::Args(args), cause)?;
            with alloc = self.alloc { inputs.try_push(value) }.map_err(|r| table_alloc(r.why))?;
        }
        if k == self.body.owner && self.inferred_output_ty.is_some() {
            self.diag(DiagCode::InferredErrorSetCycle, At::of(cause), About::found(self.common.err));
            let inputs = self.mk_list(&inputs)?;
            return Ok(Some((inputs, self.common.err)));
        }
        // A trait fn's `impl Trait` at a concrete `Self` is the impl's type (rules/rpitit_use.rs).
        let output = self.with_rpitit_rows(
            super::rpitit_use::RpititSite::Call { method: k, args }, sig.types, sig.output,
            |m| m.lower(sig.types, sig.output, Lower::Args(args), cause),
        )?;
        if let Cause::Expr(call) = cause {
            if self.ty.list_len(args) != 0
                && matches!(self.body.expr(call)?, crate::body::Expr::Call { .. } | crate::body::Expr::MethodCall { .. })
            {
                self.record_lifetime_impls(call, k, args, first_row)?;
            }
        }
        let inputs = self.mk_list(&inputs)?;
        Ok(Some((inputs, output)))
    }

    /// Every trait bound of the callee, instantiated at this call (`[Self, trait args..]`), for
    /// the same selection that resolves projections (src/selected.rs, "Bound rows"): any
    /// subject, any trait, any arity. A bound proves a lifetime relation whether or not its
    /// trait names a lifetime (`T: Marker` at `T = &'x u8` with `impl Marker for &'static u8`
    /// makes `'x: 'static`), and `T: Deserialize<'de>` consumes `'de` though the callee
    /// returns plain `T`. Which bounds are kept is decided at writeback, where the instance is
    /// resolved (writeback/selected_rows.rs); where the caller's own where-clause may answer a
    /// ground row instead of an impl is decided there too. A clause whose written arguments
    /// hold a projection is not noted ([`crate::selected::holds_alias`]).
    pub(crate) fn record_lifetime_impls(&mut self, call: ExprId, item: ItemKey, args: TyList, first: usize) -> Result<(), Stop> {
        let preds = self.reads.predicates(item)?;
        for &clause in preds.clauses {
            let (trait_, name, formal) = match clause {
                crate::world::PClause::Trait { trait_, args: formal } => (trait_, None, formal),
                crate::world::PClause::Projection { trait_, args: formal, name, .. } => (trait_, Some(name), formal),
                crate::world::PClause::Const { .. } | crate::world::PClause::TypeOutlives { .. }
                | crate::world::PClause::RegionOutlives { .. } | crate::world::PClause::ForFields { .. }
                | crate::world::PClause::RowLacks { .. } => continue,
            };
            let actual = self.lower_list(preds.types, formal, args, Cause::Expr(call))?;
            // One row per trait reference (or projection) at a call: a projection row of the
            // same trait at the same arguments (`T: Tr` beside `T::Out`) is this bound's row too,
            // since a projection is proven through its trait reference's source.
            let projections = self.projected.get(first..)
                .ok_or(crate::CheckError::Malformed(crate::error::Malformed::Expr(call)))?;
            let dup = match name {
                None => projections.iter().any(|&(e, tr, _, a)| e == call && tr == trait_ && a == actual),
                Some(n) => projections.iter().any(|&(e, tr, m, a)| e == call && tr == trait_ && m == Some(n) && a == actual),
            };
            if !dup {
                self.projected.push((call, trait_, name, actual));
            }
        }
        Ok(())
    }

    /// A fn pointer's (or a closure signature's) inputs and output.
    pub(crate) fn fn_ptr_sig(&mut self, l: TyList) -> Result<(TyList, Ty), Stop> {
        let mut all = self.list(l)?;
        let output = all.value_mut().pop().ok_or_else(|| missing_row("function pointer output", 0))?;
        Ok((self.mk_list(&all)?, output))
    }

    /// A bare function pointer has no environment. Coercion (including a branch LUB)
    /// runs before lexical resolution, so validate committed adjustments against the
    /// final capture rows. The source may be a local holding the closure.
    pub(super) fn check_closure_pointer_captures(&mut self) -> Result<(), Stop> {
        // Unified callables are checked alongside their written effect row once
        // the argument plans and all captures have settled.
        if self.body.package_edition().unifies_callable_effects() {
            return Ok(());
        }
        self.check_committed_captures(&[])
    }

    pub(super) fn check_committed_captures(
        &mut self, targets: &[(ExprId, crate::effect_row::Callable)],
    ) -> Result<(), Stop> {
        if self.captures.is_empty() {
            return Ok(());
        }
        for i in 0..self.adjust.len() {
            let (&expr, &kind, &target) = self.adjust.get(i).ok_or_else(|| missing_row("adjustments", i))?;
            if kind != AdjustKind::ClosureFnPointer {
                continue;
            }
            let (source, owner) = self.closure_pointer_source(i, expr)?;
            if self.is_err(source) {
                continue;
            }
            let permitted = crate::effect_row::contract(targets, expr)
                .map_or(blaze_ty::CallableCapture::None, |(capture, _)| capture);
            if !owner.is_some_and(|id| self.captures_fit(id, permitted)) {
                self.diag(DiagCode::Mismatch, At::Expr(expr), About::types(target, source));
            }
        }
        Ok(())
    }

    pub(super) fn closure_pointer_source(
        &mut self, i: usize, expr: ExprId,
    ) -> Result<(Ty, Option<ExprId>), Stop> {
        let source = match self.adjust.rows_rev(expr).find(|&row| row < i) {
            Some(row) => *self.adjust.column::<2>().get(row).ok_or_else(|| missing_row("adjustments", row))?,
            None => self.checked_expr_ty(expr)?,
        };
        // Coercion can see a closure behind an associated type while expr_ty
        // still records the projection. Replay only that normalization in a
        // probe: keep the expression id, never a speculative type or obligation.
        let view = self.view(source);
        let owner = if let TyView::Closure(owner, _) = view {
            Some(owner)
        } else if matches!(view, TyView::Alias { .. }) {
            self.probe(|m| -> Result<Option<ExprId>, Stop> {
                let normalized = m.try_structurally_resolve(source)?;
                let TyView::Closure(owner, _) = m.view(normalized) else { return Ok(None) };
                Ok(Some(owner))
            })?
        } else {
            None
        };
        Ok((source, owner))
    }

    /// Weakest expected `ClosureKind` among any unsettled local closures inside `t` (e.g.
    /// `Box<Closure, A>` where the closure received an `FnMut` or `FnOnce` bound from a helper
    /// like `fn_mut(...)` / `fn_once(...)`). Prevents `overloaded_call` from prematurely picking
    /// `Fn` while the closure's own kind inference variable is still unconstrained.
    fn overloaded_call_min_kind(&mut self, root: Ty) -> Result<Option<crate::ty::ClosureKind>, Stop> {
        const MAX_EDGES: u32 = 65_536;
        let mut stack = crate::scratch_vec::<Ty>(self.alloc);
        with alloc = self.alloc { stack.try_push(root) }.map_err(|r| table_alloc(r.why))?;
        let mut seen = blaze_hash::HashSet::new_in(self.alloc);
        let mut min_kind: Option<crate::ty::ClosureKind> = None;
        let mut remaining = MAX_EDGES;
        while let Some(ty) = stack.pop() {
            let ty = self.ty.shallow_resolve(ty);
            if !seen.insert(ty) {
                continue;
            }
            match self.view(ty) {
                TyView::Closure(ce, _) => {
                    if let Some(k) = self.closure_expected_kind_of(ce) {
                        min_kind = Some(match min_kind {
                            Some(prev) => prev.max(k),
                            None => k,
                        });
                    }
                }
                TyView::Ref(_, inner) | TyView::Ptr(_, inner) => {
                    remaining = remaining.checked_sub(1).ok_or(crate::CheckError::Limit(crate::Limit::Steps))?;
                    with alloc = self.alloc { stack.try_push(inner) }.map_err(|r| table_alloc(r.why))?;
                }
                TyView::Adt(_, args) | TyView::Tuple(args) => {
                    let n = self.ty.list_len(args);
                    remaining = remaining.checked_sub(n).ok_or(crate::CheckError::Limit(crate::Limit::Steps))?;
                    for i in 0..n {
                        with alloc = self.alloc { stack.try_push(self.ty.list_get(args, i)) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
                TyView::Bool | TyView::Char | TyView::Int(_) | TyView::Uint(_) | TyView::Float(_)
                | TyView::Str | TyView::Never | TyView::Record(..) | TyView::Union(_) | TyView::OutRef(_)
                | TyView::Array(..) | TyView::Slice(_) | TyView::Pat(..) | TyView::FnDef(..)
                | TyView::FnPtr(..) | TyView::ClosureOf { .. } | TyView::CoroutineOf { .. }
                | TyView::Future(..) | TyView::Param(_) | TyView::Alias { .. } | TyView::Opaque(..)
                | TyView::Infer(_) | TyView::Error | TyView::ConstValue { .. } | TyView::ConstParam(_)
                | TyView::ConstInfer(_) | TyView::Dynamic(_) | TyView::ExTrait(..) | TyView::ExProj { .. }
                | TyView::ExAuto(_) | TyView::Foreign(_) => {}
            }
        }
        Ok(min_kind)
    }

    /// Probe each callable trait with a fresh argument tuple. The selected method determines
    /// the receiver adjustment and the result projection. For an async call the expression
    /// produces the call future. Awaiting that future yields the declared output.
    fn overloaded_call(&mut self, e: ExprId, callee: ExprId, t: Ty, n: usize) -> Result<Option<(TyList, Ty)>, Stop> {
        let min_kind = self.overloaded_call_min_kind(t)?;
        let mut missing = None;
        for method in super::closure::CALL_METHODS {
            let method_kind = match method.borrow {
                Some(crate::Mutbl::Not) => crate::ty::ClosureKind::Fn,
                Some(crate::Mutbl::Mut) => crate::ty::ClosureKind::FnMut,
                None => crate::ty::ClosureKind::FnOnce,
            };
            if min_kind.is_some_and(|min_k| method_kind < min_k) {
                continue;
            }
            let Some(tr) = self.lang(method.trait_)? else {
                if missing.is_none() && matches!(method.trait_, LangItem::Fn | LangItem::FnMut | LangItem::FnOnce) {
                    missing = Some(method.trait_);
                }
                continue;
            };
            let tuple = self.fresh()?;
            let args = self.mk_list(&[t, tuple])?;
            if !self.ty.may_hold(Goal::Trait { trait_: tr, args }, &mut self.reads)? {
                continue;
            }
            self.register_trait(tr, args, Cause::Expr(e))?;
            let Some(owner) = self.need_lang(method.owner, At::Expr(e))? else {
                return Ok(Some((self.err_list(n)?, self.common.err)));
            };
            let output = self.project(owner, args, Name::of(method.result), Cause::Expr(e))?;
            let selected = self.reads.assoc_item(tr, Name::of(method.method))?.map(|m| m.item);
            if let Some(item) = selected {
                self.record_callee(e, item, args);
                self.check_item_call(e, item)?;
            } else {
                self.check_call_mode(e, FnMode::Exec);
            }
            self.record_callable_effect(e, callee, t, selected)?;
            if let Some(mutbl) = method.borrow {
                let borrowed = self.mk(TyView::Ref(mutbl, t))?;
                self.adjust.push((callee, AdjustKind::Borrow { mutbl, two_phase: false, raw: false }, borrowed));
            }
            self.select()?;
            let tuple = self.structurally_resolve(tuple, At::Expr(callee))?;
            let TyView::Tuple(inputs) = self.view(tuple) else {
                if !self.is_err(tuple) {
                    self.diag(DiagCode::CallArgsNotTuple, At::Expr(callee), About::found(tuple));
                }
                return Ok(Some((self.err_list(n)?, self.common.err)));
            };
            // The count is checked here, as E0057 (the caller passes no count check on).
            if crate::u32_to_usize(self.ty.list_len(inputs)) != n {
                self.diag(DiagCode::FnTraitArgCount, At::Expr(e), About::Count {
                    expected: self.ty.list_len(inputs), got: crate::table_index(n)?, found: Some(t),
                });
                return Ok(Some((self.err_list(n)?, self.common.err)));
            }
            return Ok(Some((inputs, output)));
        }
        if let Some(item) = missing {
            self.missing_lang(item, At::Expr(e));
            return Ok(Some((self.err_list(n)?, self.common.err)));
        }
        Ok(None)
    }

    /// Returns whether `e` (peeling parentheses) is a leading-dot inferred enum variant path
    /// (`.Variant` as the callee of `.Variant(args...)`).
    fn is_inferred_variant_callee(&self, e: ExprId) -> Result<bool, Stop> {
        let node = self.body.expr(self.unparen(e)?)?;
        Ok(matches!(node, crate::body::Expr::Path(p) if self.body.path(p)?.inferred_enum))
    }

    /// Keep the selected autoderef step. The operand itself may still have a
    /// reference type when the effect pass runs after inference.
    fn record_indirect_call(
        &mut self, call: ExprId, callee: ExprId, args: List, ty: Ty,
    ) -> Result<(), Stop> {
        self.reject_arg_labels(call, args)?;
        self.check_call_mode(call, FnMode::Exec);
        self.record_callable_effect(call, callee, ty, None)
    }

    fn record_callable_effect(
        &mut self, call: ExprId, callee: ExprId, ty: Ty, method: Option<ItemKey>,
    ) -> Result<(), Stop> {
        if self.body.blaze_edition.is_some_and(edition::BlazeEdition::is_blaze_safe_by_default) {
            self.indirect_calls.try_push(crate::effect_row::IndirectCall {
                call, enclosing_closure: self.closure_stack.last().copied(), receiver: Some((callee, ty)), method,
            }).map_err(|r| table_alloc(r.why))?;
        }
        Ok(())
    }

    pub(crate) fn expr_call(&mut self, f: Frame, e: ExprId, callee: ExprId, args: List) -> Result<Flow, Stop> {
        let arg_ids = self.body.expr_list(args)?;
        match f.state {
            0 => {
                let callee_expect = if self.is_inferred_variant_callee(callee)? {
                    f.expect
                } else {
                    Expectation::None
                };
                self.resume(f, 1)?;
                self.push_expr(callee, callee_expect, Then::Nothing)?;
                Ok(Flow::Wait)
            }
            1 => {
                let callee_ty = self.structurally_resolve(self.ret, At::Expr(callee))?;
                let (steps, limit) = self.autoderef(callee_ty, false)?;
                for (i, step) in steps.iter().enumerate() {
                    let sig = match self.view(step.ty) {
                        TyView::FnDef(k, fargs) => match self.fn_def_sig(k, fargs, Cause::Expr(e))? {
                            Some((inputs, output)) => {
                                self.record_callee(e, k, fargs);
                                self.check_convergent_callee(e, k)?;
                                // Strip trailing `using` capability parameters from explicit call
                                // inputs; they are resolved lexically in `check_using_and_regions`.
                                let using_len = self.check_item_call(e, k)?;
                                let inputs = if using_len > 0 {
                                    let all = self.list(inputs)?;
                                    let explicit_end = all.len().checked_sub(using_len)
                                        .ok_or_else(|| missing_row("using inputs", all.len()))?;
                                    let (explicit, using) = all.split_at_checked(explicit_end)
                                        .ok_or_else(|| missing_row("using inputs", all.len()))?;
                                    let using_tys = self.mk_list(using)?;
                                    self.record_pending_using_call(e, k, using_tys);
                                    self.mk_list(explicit)?
                                } else {
                                    inputs
                                };
                                // A C-variadic `k`: one fresh input per argument past the
                                // declared ones (rules/c_variadic.rs).
                                let inputs = self.c_variadic_inputs(k, inputs, arg_ids.len())?;
                                // `#[rustc_legacy_const_generics]`: the const parameters' types at
                                // the listed positions (rules/legacy_const.rs).
                                let inputs = self.legacy_const_inputs(callee, k, inputs, arg_ids.len())?;
                                let inputs = self.bind_call_site(e, k, args, false, inputs)?;
                                Some((inputs, output))
                            }
                            None => None,
                        },
                        // Calling through `unsafe extern "C" fn(A, ...)`: extend the formal inputs
                        // with one fresh variable per extra argument; `check_c_variadic_args` enforces
                        // C's default argument promotions (E0617) after all arguments are typed.
                        TyView::FnPtr(l, h) => {
                            self.record_indirect_call(e, callee, args, step.ty)?;
                            let (inputs, output) = self.fn_ptr_sig(l)?;
                            let inputs = if h.c_variadic {
                                self.c_variadic_extra_inputs(inputs, arg_ids.len())?
                            } else {
                                inputs
                            };
                            Some((inputs, output))
                        }
                        TyView::Closure(_, sig) | TyView::ClosureOf { sig, .. } => {
                            if let TyView::FnPtr(l, _) = self.view(sig) {
                                self.record_indirect_call(e, callee, args, step.ty)?;
                                let (inputs, output) = self.fn_ptr_sig(l)?;
                                // A closure is called through its `Fn*` impl (the Reference,
                                // "Call expressions": a closure operand's call is
                                // `Fn::call(&f, (args..))`, its arguments one `Args` tuple), so a
                                // wrong count is the Fn-trait call's E0057, not a fn item's E0061.
                                if crate::u32_to_usize(self.ty.list_len(inputs)) != arg_ids.len() {
                                    self.adjust_autoderef(callee, &steps, i);
                                    let count = About::Count { expected: self.ty.list_len(inputs), got: args.len, found: Some(callee_ty) };
                                    self.diag(DiagCode::FnTraitArgCount, At::Expr(e), count);
                                    return self.start_args(f, e, arg_ids, inputs, output, 2, false);
                                }
                                Some((inputs, output))
                            } else {
                                None
                            }
                        },
                        TyView::Error => {
                            let errs = self.err_list(arg_ids.len())?;
                            return self.start_args(f, e, arg_ids, errs, self.common.err, 2, false);
                        }
                        TyView::Infer(var) if var.kind == crate::ty::VarKind::Ty => None,
                        TyView::Bool | TyView::Char | TyView::Int(_) | TyView::Uint(_) | TyView::Float(_)
                        | TyView::Str | TyView::Never | TyView::Tuple(_) | TyView::Record(..) | TyView::Union(_)
                        | TyView::Ref(..) | TyView::Ptr(..) | TyView::OutRef(_) | TyView::Array(..)
                        | TyView::Slice(_) | TyView::Pat(..) | TyView::Adt(..) | TyView::CoroutineOf { .. }
                        | TyView::Future(..) | TyView::Param(_) | TyView::Alias { .. } | TyView::Opaque(..)
                        | TyView::Infer(_) | TyView::ConstValue { .. } | TyView::ConstParam(_) | TyView::ConstInfer(_)
                        | TyView::Dynamic(_) | TyView::ExTrait(..) | TyView::ExProj { .. }
                        | TyView::ExAuto(_) | TyView::Foreign(_) => {
                            let before = self.adjust.len();
                            self.adjust_autoderef(callee, &steps, i);
                            match self.overloaded_call(e, callee, step.ty, arg_ids.len())? {
                                Some((inputs, output)) => {
                                    self.reject_arg_labels(e, args)?;
                                    return self.start_args(f, e, arg_ids, inputs, output, 2, false);
                                }
                                None => {
                                    self.adjust.truncate(before);
                                    None
                                }
                            }
                        }
                    };
                    if let Some((inputs, output)) = sig {
                        self.adjust_autoderef(callee, &steps, i);
                        // The call's expected type decides what it can of the formal inputs
                        // before an argument is typed (rules/expect_inputs.rs).
                        self.expected_inputs(f.expect, inputs, output, arg_ids)?;
                        return self.start_args(f, e, arg_ids, inputs, output, 2, true);
                    }
                }
                let code = if limit { DiagCode::RecursionLimit } else { DiagCode::NotCallable };
                self.diag(code, At::Expr(callee), About::found(callee_ty));
                let errs = self.err_list(arg_ids.len())?;
                self.start_args(f, e, arg_ids, errs, self.common.err, 2, false)
            }
            2..=u8::MAX => {
                if self.next_arg(f, arg_ids, 2)? {
                    return Ok(Flow::Wait);
                }
                // Every argument is typed: the `...` ones are held to C's promotions (E0617).
                self.check_c_variadic_args(e, callee, arg_ids)?;
                // The arguments at legacy const generic positions give the callee's constants.
                self.bind_legacy_consts(e, callee, arg_ids)?;
                Ok(Flow::Done(f.u))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::fixture::{Bb, Fx};
    use crate::ids::FnPtrHeader;
    use crate::portable::PNode;
    use crate::{BodyView, Def, DiagCode, Edition, InferCtx, LangItem, Needs, Outcome, check};
    use edition::PackageEdition;

    #[test]
    fn direct_defaults_require_every_unfilled_slot_to_have_a_default() -> Result<(), crate::CheckError> {
        use blaze_own::DropWith;
        use crate::body::IntSuffix;
        use crate::ids::{IntTy, Name};
        use crate::{CallArgSpec, CheckError, Malformed, check_with_named_args};

        let alloc = blaze_own::testing::heap().alloc();
        let mut world = Fx::new();
        let i32_ty = world.ty(PNode::Int(IntTy::I32));
        let boolean = world.ty(PNode::Bool);
        let unit = world.unit();
        let f = world.func("f", 0, &[i32_ty, i32_ty], unit, [].into());
        world.set_param_name_texts(f, &[Some("a"), Some("b")]);
        world.set_param_defaults(f, &[false, true]);
        let g = world.func("g", 0, &[boolean, i32_ty], unit, [].into());
        world.set_param_name_texts(g, &[Some("flag"), Some("value")]);
        world.set_param_defaults(g, &[true, false]);
        let owner = world.func("caller", 0, &[], unit, [].into());
        world.finish();
        for (function, blaze, supplied, label, missing) in [
            ("f", true, true, None, false),
            ("f", true, false, None, true),
            ("f", false, true, None, true),
            ("f", true, true, Some("b"), true),
            ("g", true, true, Some("value"), false),
        ] {
            let mut body = Bb::new();
            body.blaze_edition(blaze.then_some(edition::BlazeEdition::Blaze2026_11));
            let callee = body.path(&[function]);
            let argument = supplied.then(|| body.int_valued(Some(IntSuffix::Int(IntTy::I32)), 1));
            let call = body.call(callee, argument.as_slice());
            let spec = argument.zip(label).map(|(expr, name)| CallArgSpec {
                expr, label: Some(Name::of(name)), span_start: None,
            });
            let mut cx = InferCtx::analysis_in(alloc);
            let (outcome, report) = check_with_named_args(
                &body.view(owner, call), &world, &mut cx, &Needs::new_in(alloc), spec.as_slice(), alloc,
            )?;
            report.drop_with(alloc);
            let Outcome::Done(result) = outcome else {
                return Err(CheckError::Malformed(Malformed::HoleInAnswer));
            };
            assert_eq!(result.diags.iter().any(|d| d.code == DiagCode::ArgCount), missing,
                "{function} {blaze} {label:?} {:?}", result.diags);
            if !missing {
                assert!(result.diags.is_empty(), "{:?}", result.diags);
            }
        }
        Ok(())
    }

    #[test]
    fn labels_require_declared_parameters() -> Result<(), crate::CheckError> {
        use blaze_own::DropWith;
        use crate::ids::Name;
        use crate::{CallArgSpec, CheckError, Malformed, check_with_named_args};

        let alloc = blaze_own::testing::heap().alloc();
        let mut world = Fx::new();
        let boolean = world.ty(PNode::Bool);
        let sig = world.list(&[boolean, boolean]);
        let ptr = world.ty(PNode::FnPtr(sig, FnPtrHeader::RUST));
        let pointer = world.func("pointer", 0, &[ptr], boolean, [].into());
        let closure = world.func("closure", 0, &[], boolean, [].into());
        let legacy = world.func("legacy", 0, &[], boolean, [].into());
        let item = world.func("item", 0, &[boolean], boolean, [].into());
        let name = Name::of("value");
        world.set_param_names(item, &[Some(name)]);
        let once = world.tr("FnOnce", 2, Default::default(), &["Output"]);
        world.lang(LangItem::FnOnce, once);
        let param = world.param(0);
        let tuple = world.tuple(&[boolean]);
        let bound = world.bound(once, &[param, tuple]);
        let output = world.proj(once, &[param, tuple], "Output", boolean);
        let overloaded = world.func("overloaded", 1, &[param], boolean, [bound, output].into());
        world.finish();
        for owner in [pointer, closure, overloaded, legacy] {
            let mut body = Bb::new();
            body.body_edition(Edition::E2024);
            body.blaze_edition((owner != legacy).then_some(edition::BlazeEdition::Blaze2026_11));
            let callee = if owner == closure {
                let value = body.bind("value");
                let result = body.local(value);
                body.closure(&[value], result)
            } else if owner == legacy {
                body.path(&["item"])
            } else {
                let f = body.param("f");
                body.local(f)
            };
            let arg = body.bool();
            let root = body.call(callee, &[arg]);
            let specs = [CallArgSpec { expr: arg, label: Some(name), span_start: Some(4) }];
            let mut cx = InferCtx::analysis_in(alloc);
            let (outcome, report) = check_with_named_args(
                &body.view(owner, root), &world, &mut cx, &Needs::new_in(alloc), &specs, alloc,
            )?;
            report.drop_with(alloc);
            let Outcome::Done(result) = outcome else {
                return Err(CheckError::Malformed(Malformed::HoleInAnswer));
            };
            let mut unknown = result.diags.iter().filter(|d| d.code == DiagCode::UnknownArgLabel);
            assert_eq!(unknown.next().and_then(|d| d.name), Some(name), "{owner:?}");
            assert!(unknown.next().is_none());
            if owner == overloaded {
                assert!(result.diags.iter().any(|d| d.code == DiagCode::EffectRowViolation));
            }
        }
        Ok(())
    }

    #[test]
    fn comparison_uses_the_selected_method_row() -> Result<(), crate::CheckError> {
        use blaze_ty::effect_ty::{EffectRow, EffectSet};
        use crate::body::{BinOp, Expr};
        use crate::{CheckError, Malformed, Mutbl};

        let alloc = blaze_own::testing::heap().alloc();
        for allowed in [EffectSet::PURE, EffectSet::STATE] {
            let mut world = Fx::new();
            let boolean = world.ty(PNode::Bool);
            let eq = world.tr("PartialEq", 2, Default::default(), &[]);
            world.lang(LangItem::PartialEq, eq);
            let (a, b) = (world.param(0), world.param(1));
            let inputs = [world.r(Mutbl::Not, a), world.r(Mutbl::Not, b)];
            let method = world.trait_fn(eq, "eq", true, &inputs, boolean);
            world.set_effect_row(method, EffectRow::concrete(EffectSet::STATE));
            let bound = world.bound(eq, &[a, a]);
            let owner = world.func("compare", 1, &[a, a], boolean, [bound].into());
            world.set_effect_row(owner, EffectRow::concrete(allowed));
            world.finish();
            let mut body = Bb::new();
            body.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
            let (x, y) = (body.param("x"), body.param("y"));
            let (lhs, rhs) = (body.local(x), body.local(y));
            let root = body.e(Expr::Binary { op: BinOp::Eq, lhs, rhs });
            let mut cx = InferCtx::analysis_in(alloc);
            let result = check(&body.view(owner, root), &world, &mut cx, &Needs::new_in(alloc), alloc)?;
            let Outcome::Done(checked) = result else { return Err(CheckError::Malformed(Malformed::HoleInAnswer)) };
            assert_eq!(checked.diags.len(), usize::from(allowed == EffectSet::PURE), "{:?}", checked.diags);
            assert!(checked.diags.iter().all(|d| d.code == DiagCode::EffectRowViolation));
        }
        Ok(())
    }

    #[test]
    fn callable_kind_reaches_the_first_field_of_a_wide_tuple() -> Result<(), crate::Stop> {
        use crate::columns::SigFrom;
        use crate::ids::ItemKey;
        use crate::machine::{Machine, PendingClosure, Plant};
        use crate::ty::{ClosureKind, TyView, TypeCtx};
        use crate::world::Reads;

        let alloc = blaze_own::testing::heap().alloc();
        let mut body = Bb::new();
        let result = body.bool();
        let expr = body.closure(&[], result);
        let world = Fx::new();
        let mut cx = InferCtx::new_in(alloc);
        let reads = Reads::new_in(&world, alloc);
        let mut m = Machine::new_in(body.view(ItemKey(42), expr), reads, &mut cx, Plant::None, alloc)?;
        m.record_closure(PendingClosure {
            expr,
            return_site: None,
            sig_from: SigFrom::Inferred,
            expected_kind: Some(ClosureKind::FnOnce),
        });
        let mut elements = [m.common.bool_; 65];
        let io = m.mk_list(&[m.common.bool_])?;
        let signature = m.ty.mk(TyView::FnPtr(io, FnPtrHeader::RUST))?;
        let [first, ..] = &mut elements;
        *first = m.ty.mk(TyView::Closure(expr, signature))?;
        let fields = m.mk_list(&elements)?;
        let tuple = m.ty.mk(TyView::Tuple(fields))?;
        assert_eq!(m.overloaded_call_min_kind(tuple)?, Some(ClosureKind::FnOnce));
        Ok(())
    }

    #[test]
    fn blaze_edition_refuses_the_resolved_forget_even_under_another_name() -> Result<(), crate::CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut world = Fx::new();
        let unit = world.unit();
        let signature = world.list(&[unit, unit]);
        let pointer = world.ty(PNode::FnPtr(signature, FnPtrHeader::RUST));
        world.func("take_pointer", 0, &[pointer], unit, [].into());
        let forget = world.func("core_mem_forget", 0, &[unit], unit, [].into());
        world.use_path("alias", Def::Fn(forget));
        world.func("forget", 0, &[unit], unit, [].into());
        let owner = world.func("caller", 0, &[], unit, [].into());
        world.lang(LangItem::MemForget, forget);
        world.finish();

        for (written, manifest_edition, as_value, refused) in [
            ("alias", "blaze-2026.11", false, true),
            ("alias", "blaze-2027", false, true),
            ("alias", "2024", false, false),
            ("forget", "blaze-2026.11", false, false),
            ("alias", "blaze-2026.11", true, true),
            ("alias", "2024", true, false),
        ] {
            let edition = match PackageEdition::of_manifest(manifest_edition) {
                Ok(edition) => edition,
                Err(error) => panic!("invalid fixture edition {manifest_edition}: {error:?}"),
            };
            let mut body = Bb::new();
            body.body_edition(Edition::E2024);
            let callee = body.path(&[written]);
            let root = if as_value {
                let take_pointer = body.path(&["take_pointer"]);
                body.call(take_pointer, &[callee])
            } else {
                let argument = body.tuple(&[]);
                body.call(callee, &[argument])
            };
            let view = BodyView { blaze_edition: edition.blaze, ..body.view(owner, root) };
            let mut types = InferCtx::new_in(alloc);
            let Outcome::Done(checked) = check(&view, &world, &mut types, &Needs::new_in(alloc), alloc)? else {
                return Err(crate::CheckError::Malformed(crate::Malformed::HoleInAnswer));
            };
            assert_eq!(checked.diags.len(), usize::from(refused), "{written}, {manifest_edition}, as value: {as_value}");
            if refused {
                assert_eq!(checked.diags.first().map(|d| d.code), Some(DiagCode::BlazeEditionForget));
            }
        }
        Ok(())
    }
}
