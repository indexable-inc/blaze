//! Control flow and divergence: the body itself, `if`, `match`, `loop`, `break`, `return`.
//!
//! Follows rustc_hir_typeck/src/check.rs (`check_fn`: parameters, then the body as a return
//! site), _match.rs (`check_match`), expr.rs (`check_then_else`, `if_fallback_coercion`,
//! `check_expr_loop`, `check_expr_break`, `check_expr_return`, `check_return_or_body_tail`) and
//! diverges.rs; Relax maps them in typeck.rs (`check_body`, `check_if`, `check_match`,
//! `check_loop`, `check_break`, `check_return`).
//!
//! The orders are rustc's. `if`: the condition must be `bool`; the then-branch is checked with
//! the expectation adjusted for branches, the coercion target is computed after it, then the
//! else-branch; without `else`, a forced `()` (E0317). The `if` diverges when the condition
//! does, or both branches do. `match`: the scrutinee with no expectation, every arm's pattern,
//! then each arm's guard (`bool`) and body, coerced into one site aimed at the expected type
//! unless that is `()` (a fresh variable then). It diverges when the scrutinee or every arm
//! does; no arms is `!`. `loop`: its body is `()`; its type is what its breaks coerce to, `!`
//! when none; it diverges unless something breaks it. `break` and `return` check their value
//! with the site's expected type as a hint, push it (or a forced `()`) into the site, and are
//! `!`.

use blaze_air::const_eval_seam::{ConstTryDischarge, ConstTryKind};
use blaze_own::Alloc;
use blaze_own::blaze_int::idx;

use crate::body::{CoroutineKind, Pat};
use crate::columns::UnionPat;
use crate::diag::{About, At, DiagCode};
use crate::error::{CheckError, Limit, Malformed, Stop, table_alloc};
use crate::ids::{ExprId, LangItem, List, Mutbl, PatId};
use crate::machine::{BreakCtx, Expectation, Flow, Frame, Lower, Machine, MatchNarrow, Source, Then};
use crate::selected::TypeStack;
use crate::ty::{Cause, Goal, Ty, TyView, TypeCtx};
use crate::world::{Def, ImplPolarity, PClause, Shape, World};

use super::MAX_INITIAL_CAPACITY;

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// `check_fn`'s start: the owner's where-clauses become assumptions, the return site is
    /// opened, and the body and then the parameter patterns are pushed (so the patterns run
    /// first). Returns the declared output.
    pub(crate) fn start_body(&mut self) -> Result<Ty, Stop> {
        if self.body.coroutine.is_some() {
            self.deny_edition_async(At::Body);
        }
        // Verify trait-impl method signature and where-clauses against the trait BEFORE assuming
        // `owner`'s own method clauses into `self.ty` (rules/impl_sig.rs, E0053 / E0276).
        self.check_trait_impl_sig()?;
        let owner = self.body.owner;
        self.in_device_body = self.reads.attrs(owner)?.is_device();
        let preds = self.reads.predicates(owner)?;
        for clause in preds.clauses {
            let goal = match *clause {
                PClause::Trait { trait_, args } => {
                    let args = self.lower_body_list(preds.types, args)?;
                    Goal::Trait { trait_, args }
                }
                PClause::Projection { trait_, args, name, term } => {
                    let args = self.lower_body_list(preds.types, args)?;
                    let term = self.lower(preds.types, term, Lower::Assumed, Cause::Body)?;
                    Goal::Projection { trait_, args, name, term }
                }
                // The body's own `where const` condition is assumed, as its other clauses are.
                PClause::Const { cond, args } => Goal::ConstHolds { cond, args: self.lower_body_list(preds.types, args)? },
                PClause::ForFields { container, trait_, args } => Goal::ForFields {
                    container: self.lower(preds.types, container, Lower::Assumed, Cause::Body)?,
                    trait_,
                    args: self.lower_body_list(preds.types, args)?,
                },
                PClause::RowLacks { row, field } => {
                    let row_ty = self.lower(preds.types, row, Lower::Assumed, Cause::Body)?;
                    self.assumed_row_lacks.try_push((row_ty, field)).map_err(|r| table_alloc(r.why))?;
                    Goal::ConstHolds { cond: crate::world::row_condition(field), args: self.mk_list(&[row_ty])? }
                }
                // Outlives clauses are the borrow checker's (D148); the checker takes them as true.
                PClause::TypeOutlives { .. } | PClause::RegionOutlives { .. } => continue,
            };
            #[cfg(test)]
            if self.plant == crate::machine::Plant::IgnoreWhereClauses {
                continue;
            }
            self.ty.assume(goal)?;
        }
        let (inputs, output, rust_call) = match self.reads.fn_sig(owner)? {
            Some(sig) => {
                self.own_params = sig.parent_count.checked_add(sig.own_count).ok_or(CheckError::Limit(Limit::Table))?;
                // A projection's well-formedness at each signature type that mentions one: the
                // type AS WRITTEN (an alias kept, not normalized: `Lower::Assumed`) is a
                // `WellFormed` obligation of the body, its where-clauses assumed above. What it
                // proves: a generic associated type's own clauses at each use (D89 (b);
                // blaze-solve structural.rs, the `Projection` arm): `x: <u8 as Tr>::Out<NotClone>`
                // under `type Out<T: Clone>` is E0277. OPEN: rustc's wfcheck asks every signature
                // type (an ADT's where-clauses at `S<NotClone>`); the rebuilt layer has no
                // item-level check yet, and this asks only types with a projection.
                // Each obligation is filed at the type's place in the body (`sig_place`: the
                // parameter, or the body for the output), so a failure is a finding with a place.
                let n_inputs = sig.inputs.len();
                for (k, &t) in sig.inputs.iter().chain(core::iter::once(&sig.output)).enumerate() {
                    // Whether `t` mentions an alias: a work list over its nodes, bounded (rule 18).
                    let mut todo = TypeStack::new(&[t], self.alloc)?;
                    let mut alias = false;
                    while let Some(current) = todo.pop() {
                        let n = sig.types.node(current)?;
                        if matches!(n, crate::PNode::Alias { .. }) {
                            alias = true;
                            break;
                        }
                        if !matches!(n, crate::PNode::Future(..)) {
                            todo.children(sig.types, current, n)?;
                        }
                    }
                    if !alias {
                        continue;
                    }
                    let cause = self.sig_place(k, n_inputs);
                    #[cfg(test)]
                    let cause = if self.plant == crate::machine::Plant::ObligationsWithoutPlace { Cause::Body } else { cause };
                    let w = self.lower(sig.types, t, Lower::Assumed, cause)?;
                    self.ty.register(crate::ty::Obligation { goal: Goal::WellFormed(w), cause })?;
                }
                let mut inputs = crate::scratch_vec::<Ty>(self.alloc);
                with alloc = self.alloc { inputs.try_reserve(n_inputs.min(MAX_INITIAL_CAPACITY)) }.map_err(table_alloc)?;
                // The signature's projections are rows at the body's root while it is lowered
                // (machine.rs `sig_rows`); an early return stops the whole check.
                self.sig_rows = true;
                for (k, &t) in sig.inputs.iter().enumerate() {
                    let cause = self.sig_place(k, n_inputs);
                    with alloc = self.alloc { inputs.try_push(self.lower_sig_ty(sig.types, t, cause)?) }.map_err(|r| table_alloc(r.why))?;
                }
                let has_output_infer = Self::ptys_has_infer(sig.types, sig.output, self.alloc)?;
                let output_kind = sig.types.node(sig.output)?;
                let is_result_err_infer = if let crate::PNode::Adt(k, args) = output_kind {
                    matches!(sig.types.list(args)?, [_, err] if matches!(sig.types.node(*err)?, crate::PNode::Infer))
                        && self.try_kind(k)? == Some(ConstTryKind::ResultErr)
                } else if let crate::PNode::Union(args) = output_kind {
                    matches!(sig.types.list(args)?, [_, err] if matches!(sig.types.node(*err)?, crate::PNode::Infer))
                } else {
                    false
                };
                let out_cause = self.sig_place(n_inputs, n_inputs);
                // Each opaque the output names is this body's to define (rules/opaque_def.rs).
                // An async fn whose root is its `async move` block (the Reference, "Async
                // functions": `fn f() -> impl Future<Output = T> { async move { .. } }`, what
                // blaze-zir's `async_fn` makes) defines its `impl Future` the same way: the
                // hidden type is the block's future. A body marked async whose root is NOT an
                // async block (the hand-built fixtures' older form) is checked against the
                // written type, below.
                let output = if self.body.coroutine.is_none() || self.async_root()? {
                    let t = self.lower_defining_output(sig.types, sig.output, out_cause)?;
                    // rustc's order (`replace_opaque_types_with_inference_vars`): the
                    // bounds are obligations from the start, so a returned closure is
                    // typed from its `Fn` bound.
                    self.close_opaques()?;
                    t
                } else {
                    self.lower_sig_ty(sig.types, sig.output, out_cause)?
                };
                if has_output_infer {
                    self.inferred_output_ty = Some(output);
                }
                if is_result_err_infer {
                    if let TyView::Adt(_, args) | TyView::Union(args) = self.view(output) {
                        if self.ty.list_len(args) == 2 {
                            let ev = self.ty.list_get(args, 1);
                            if self.is_ty_var(ev) {
                                self.inferred_err_var = Some(ev);
                            }
                        }
                    }
                }
                self.sig_rows = false;
                // The declared signature, before a C-variadic body's `VaList` parameter: what a
                // `become`'s callee must match (rules/tail_call.rs).
                let own_inputs = self.mk_list(&inputs)?;
                self.own_sig = Some((own_inputs, output));
                // A C-variadic fn definition (`unsafe extern "C" fn f(x: c_int, mut args: ...)`):
                // its external signature carries only the fixed parameters (`sig.c_variadic`),
                // while inside the body the trailing `...` parameter has type `core::ffi::VaList<'_>`.
                if sig.c_variadic && self.body.params.len().checked_sub(1) == Some(inputs.len()) {
                    let &va_pat = self.body.params.last().ok_or(CheckError::Limit(Limit::Table))?;
                    let va_ty = match self.need_lang(LangItem::VaList, At::Pat(va_pat))? {
                        Some(va) => {
                            let none = self.mk_list(&[])?;
                            self.mk(TyView::Adt(va, none))?
                        }
                        None => self.common.err,
                    };
                    with alloc = self.alloc { inputs.try_push(va_ty) }.map_err(|r| table_alloc(r.why))?;
                }
                (inputs, output, sig.header.abi == crate::ids::Abi::RustCall)
            }
            None => (crate::scratch_vec::<Ty>(self.alloc), self.fresh()?, false),
        };
        // `extern "rust-call"` (the `unboxed_closures` feature; core's `Fn*::call*` are the
        // form: `extern "rust-call" fn call(&self, args: Args)` with `Args: Tuple`): the
        // arguments come as one tuple, so the last parameter's type must be `Tuple` (E0277 at
        // that parameter, the bound core's `Tuple` reports as "functions with the \"rust-call\"
        // ABI must take a single non-self tuple argument"); a type parameter passes by its bound.
        // OWED (typeck.md): a "rust-call" fn with no parameter has no place in the body to
        // report at; its finding belongs to the fn head's reader.
        if rust_call {
            if let (Some(&p), Some(&last)) = (self.body.params.last(), inputs.last()) {
                if let Some(tuple) = self.need_lang(LangItem::Tuple, At::Pat(p))? {
                    let args = self.mk_list(&[last])?;
                    self.register_trait(tuple, args, Cause::Pat(p))?;
                }
            }
        }
        // An `async fn`'s body returns the written type; its signature's output is the future.
        // With the `async move` block as the root, the fn returns the future (the signature's
        // output, above) and the BLOCK returns the written type (`async_fn_output`, read by
        // rules/coroutine.rs `expr_async_block`); the fn's own body is then not an async site.
        let async_root = self.async_root()?;
        let output = match self.body.coroutine {
            Some(CoroutineKind::Async { output }) if !async_root => self.lower_body_ty(output, At::Body)?,
            Some(CoroutineKind::Async { .. }) | None => output,
        };
        // The signature's projections are settled in the param env before the body runs
        // (rustc's `check_fn` takes the signature normalized): lowering `X::A` gave a variable
        // and an obligation of the signature, with no place in the body. Selected only later, a
        // body value would bind the variable first and the obligation would fail with no place
        // (`DiagWithoutPlace`); selected now, `X: Tr<A = u8>` makes it `u8` and a value that does
        // not fit is a mismatch at that value. What stays ambiguous (an opaque's bounds on its
        // hidden type) stays pending.
        #[cfg(test)]
        let settle = self.plant != crate::machine::Plant::SignatureUnsettled;
        #[cfg(not(test))]
        let settle = true;
        if settle {
            self.select()?;
        }
        let site = self.new_coerce_many(output)?;
        self.ret_sites.try_push(site).map_err(|r| table_alloc(r.why))?;
        self.async_sites.try_push(self.body.coroutine.is_some() && !async_root).map_err(|r| table_alloc(r.why))?;
        let ensures = self.body.ensures;
        for &ens in ensures.iter().rev() {
            self.push_clause(ens, true)?;
        }
        if let Some(ret_pat) = self.body.ensures_ret {
            let result = self.logical_type(output)?;
            self.mode = blaze_zir::FnMode::Spec;
            self.push_pat(ret_pat, result, 0)?;
            self.mode = self.body.fn_mode;
        }
        let root = self.body.root;
        self.push_expr(root, Expectation::HasType(output), Then::CoerceMany(site))?;
        for &measure in self.body.decreases.iter().rev() {
            self.push_clause(measure, false)?;
        }
        for &predicate in self.body.requires.iter().chain(self.body.recommends.iter()).rev() {
            self.push_clause(predicate, true)?;
        }
        let params = self.body.params;
        for (i, &p) in params.iter().enumerate() {
            let t = match inputs.get(i) {
                Some(&t) => t,
                None => self.common.err,
            };
            self.register_soa_binding(p, t, None)?;
        }
        for (i, &p) in params.iter().enumerate().rev() {
            let t = match inputs.get(i) {
                Some(&t) => t,
                None => self.common.err,
            };
            if self.in_device_body {
                self.record_pat_uniformity(p, t, None)?;
            }
            self.push_pat(p, t, 0)?;
        }
        Ok(output)
    }

    /// Type checking a clause supplies no evidence of progress. The effect
    /// pass must still verify the parameter order against every recursive edge.
    pub(crate) fn check_decreases(&mut self) -> Result<(), Stop> {
        for &e in self.body.decreases {
            let expr_ty = self.checked_expr_ty(e)?;
            let ty = self.ty.resolve(expr_ty)?;
            let view = self.ty.view(ty);
            let integer = |component| {
                let base = if let TyView::Pat(inner, _) = component { self.ty.view(inner) } else { component };
                matches!(base, TyView::Int(_) | TyView::Uint(_))
            };
            let valid = if let TyView::Tuple(parts) = view {
                let len = self.ty.list_len(parts);
                len != 0 && (0..len).all(|i| integer(self.ty.view(self.ty.list_get(parts, i))))
            } else {
                integer(view) || matches!(view, TyView::Error)
            };
            if !valid {
                self.diag(DiagCode::InvalidDecreases, At::Expr(e), About::found(ty));
            }
        }
        Ok(())
    }

    /// `check_fn`'s end: the return site's type must be the declared output, `!` excepted.
    pub(crate) fn finish_body(&mut self, output: Ty) -> Result<(), Stop> {
        self.resolve_inferred_err()?;
        self.async_sites.pop();
        let Some(site) = self.ret_sites.pop() else { return Ok(()) };
        let actual = self.coerce_many_complete(site)?;
        if !self.is_never(actual) && !self.is_err(actual) {
            // The body's value against the declared output: reported at the body's block.
            let root = self.body.root;
            self.demand_eq(At::Expr(root), output, actual)?;
        }
        Ok(())
    }

    /// Whether any node reachable from `root` in `types` is `PNode::Infer`.
    pub(crate) fn ptys_has_infer(types: crate::portable::PTys<'_>, root: crate::PTy, alloc: Alloc<'a>) -> Result<bool, Stop> {
        let mut todo = TypeStack::new(&[root], alloc)?;
        while let Some(current) = todo.pop() {
            let n = types.node(current)?;
            if matches!(n, crate::PNode::Infer) {
                return Ok(true);
            }
            if !matches!(n, crate::PNode::Future(..)) {
                todo.children(types, current, n)?;
            }
        }
        Ok(false)
    }

    /// A registered constructor identifies its parent even if its spelling changes.
    fn try_kind(&mut self, k: crate::ids::ItemKey) -> Result<Option<ConstTryKind>, Stop> {
        let some = self.reads.lang_path(LangItem::OptionSome)?;
        let none = self.reads.lang_path(LangItem::OptionNone)?;
        let option_known = some.is_some() || none.is_some();
        if option_known && [some, none].into_iter().flatten().all(|def| {
            matches!(def, Def::Ctor { adt, .. } if adt == k)
        }) {
            return Ok(Some(ConstTryKind::OptionNone));
        }
        let Some(adt) = self.reads.adt_header(k)? else { return Ok(None) };
        if adt.kind != crate::world::AdtKind::Enum {
            return Ok(None);
        }
        let count = match adt.variants {
            crate::world::AdtVariantNames::Names(names) => names.len(),
            crate::world::AdtVariantNames::Variants(variants) => variants.len(),
        };
        let has = |name| adt.variants.contains(crate::ids::Name::of(name));
        let kind = if count == 2 && has("Ok") && has("Err") {
            ConstTryKind::ResultErr
        } else if !option_known && count == 2 && has("Some") && has("None") {
            ConstTryKind::OptionNone
        } else {
            return Ok(None);
        };
        // There is no Result constructor lang item. Require the resolved Try trait's
        // own nominal impl, never a blanket candidate or just matching variant names.
        let Some(branch) = self.reads.lang_path(LangItem::TryTraitBranch)? else {
            return Ok((!option_known).then_some(kind));
        };
        let Def::Fn(branch) = branch else { return Ok(None) };
        let Some(parent) = self.reads.assoc_parent(branch)? else { return Ok(None) };
        let tr = parent.container;
        for &imp in self.reads.impls_of(tr, Shape::Adt(k))? {
            if let Some(header) = self.reads.impl_header(imp)? {
                if header.trait_ == Some(tr) && header.polarity == ImplPolarity::Positive
                    && matches!(header.types.node(header.self_ty)?, crate::PNode::Adt(key, _) if key == k)
                {
                    return Ok(Some(kind));
                }
            }
        }
        Ok(None)
    }

    /// A const function still has a normal return site, even at arity zero.
    pub(crate) fn owner_discharges_const_try(&mut self) -> Result<bool, Stop> {
        if !self.reads.attrs(self.body.owner)?.is_const_initializer() {
            return Ok(false);
        }
        if let Some((_, output)) = self.own_sig {
            if let TyView::Adt(key, _) = self.view(output) {
                return Ok(self.try_kind(key)?.is_none());
            }
        }
        Ok(true)
    }

    /// Finalizes `inferred_err_var` for `Result<T, _>` / `T ! _` functions from all collected
    /// `Err(...)` coercions and deferred `?` (`FromResidual`) obligations, then replays them so
    /// union injection/widening adjustments and `From`/`FromResidual` selections are recorded.
    fn resolve_inferred_err(&mut self) -> Result<(), Stop> {
        let Some(ev) = self.inferred_err_var.take() else { return Ok(()) };
        let mut coercions = crate::scratch_vec(self.alloc);
        blaze_own::swap_linear(&mut *coercions, &mut self.deferred.value_mut().inferred_err_coercions);
        let mut try_obs = crate::scratch_vec(self.alloc);
        blaze_own::swap_linear(&mut *try_obs, &mut self.deferred.value_mut().try_obs);
        self.select()?;
        let ev_res = self.ty.shallow_resolve(ev);
        let final_err_ty = if self.is_ty_var(ev_res) {
            let mut members = crate::scratch_vec::<Ty>(self.alloc);
            for &(_, src_ty) in coercions.iter() {
                self.collect_inferred_err_members(src_ty, &mut members)?;
            }
            for &(_, fargs, _) in try_obs.iter() {
                if self.ty.list_len(fargs) >= 2 {
                    let self_ty = self.ty.resolve(self.ty.list_get(fargs, 0))?;
                    let matches_owner = matches!(
                        self.view(self_ty),
                        TyView::Adt(_, a) | TyView::Union(a)
                            if self.ty.list_len(a) == 2 && self.ty.shallow_resolve(self.ty.list_get(a, 1)) == ev_res
                    );
                    if matches_owner {
                        let res_ty = self.ty.resolve(self.ty.list_get(fargs, 1))?;
                        if let TyView::Adt(_, rargs) | TyView::Union(rargs) = self.view(res_ty) {
                            if self.ty.list_len(rargs) == 2 {
                                let e_ty = self.ty.list_get(rargs, 1);
                                self.collect_inferred_err_members(e_ty, &mut members)?;
                            }
                        }
                    }
                }
            }
            let ty = match members.as_slice() {
                [] => self.common.never,
                [only] => *only,
                [_, _, ..] => {
                    let list = self.mk_list(&members)?;
                    self.mk(TyView::Union(list))?
                }
            };
            self.demand_eq(At::Expr(self.body.root), ev_res, ty)?;
            ty
        } else {
            ev_res
        };
        for &(expr_opt, src_ty) in coercions.iter() {
            if !self.coerce(expr_opt, src_ty, final_err_ty, false)? {
                self.diag(DiagCode::Mismatch, expr_opt.map_or(At::Body, At::Expr), About::types(final_err_ty, src_ty));
            }
        }
        for &(item, fargs, cause) in try_obs.iter() {
            self.register_predicates(item, fargs, cause)?;
        }
        Ok(())
    }

    fn collect_inferred_err_members(&mut self, root: Ty, out: &mut blaze_own::cap::Vec<Ty>) -> Result<(), Stop> {
        let mut stack = crate::scratch_vec::<Ty>(self.alloc);
        with alloc = self.alloc { stack.try_push(root) }.map_err(|r| table_alloc(r.why))?;
        let mut steps = 0u32;
        while let Some(cur) = stack.pop() {
            steps += 1;
            if steps > 1024 {
                return Err(CheckError::Limit(crate::error::Limit::Table).into());
            }
            let resolved = self.ty.resolve(cur)?;
            let view = self.view(resolved);
            let resolved = if matches!(view, TyView::Infer(crate::ty::Var { kind: crate::ty::VarKind::Int, .. })) {
                self.common.i32_
            } else if matches!(view, TyView::Infer(crate::ty::Var { kind: crate::ty::VarKind::Float, .. })) {
                self.common.f64_
            } else {
                resolved
            };
            match self.view(resolved) {
                TyView::Never | TyView::Error | TyView::Infer(_) | TyView::ConstInfer(_) => {}
                TyView::Union(list) => {
                    let n = self.ty.list_len(list);
                    if stack.len().saturating_add(idx(n)) > idx(1024 - steps) {
                        return Err(CheckError::Limit(Limit::Steps).into());
                    }
                    for i in (0..n).rev() {
                        with alloc = self.alloc { stack.try_push(self.ty.list_get(list, i)) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
                TyView::Bool | TyView::Char | TyView::Int(..) | TyView::Uint(..) | TyView::Float(..) | TyView::Str
                | TyView::Tuple(..) | TyView::Record(..) | TyView::Ref(..) | TyView::OutRef(..) | TyView::Ptr(..)
                | TyView::Array(..) | TyView::Slice(..) | TyView::Pat(..) | TyView::Adt(..) | TyView::FnDef(..)
                | TyView::FnPtr(..) | TyView::Closure(..) | TyView::ClosureOf { .. } | TyView::CoroutineOf { .. }
                | TyView::Future(..) | TyView::Param(..) | TyView::Alias { .. } | TyView::Opaque(..)
                | TyView::ConstValue { .. } | TyView::ConstParam(..) | TyView::Dynamic(..) | TyView::ExTrait(..)
                | TyView::ExProj { .. } | TyView::ExAuto(..) | TyView::Foreign(..) => {
                    let mut dup = false;
                    for &seen in out.iter() {
                        if seen == resolved || self.probe(|m| m.unify(seen, resolved))? {
                            dup = true;
                            break;
                        }
                    }
                    if !dup {
                        with alloc = self.alloc { out.try_push(resolved) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
            }
        }
        Ok(())
    }

    fn lower_body_list(&mut self, types: crate::portable::PTys<'_>, l: List) -> Result<crate::ty::TyList, Stop> {
        let src = types.list(l)?;
        let mut v = crate::scratch_vec::<Ty>(self.alloc);
        with alloc = self.alloc { v.try_reserve(src.len().min(MAX_INITIAL_CAPACITY)) }.map_err(table_alloc)?;
        for &t in src {
            with alloc = self.alloc { v.try_push(self.lower(types, t, Lower::Assumed, Cause::Body)?) }.map_err(|r| table_alloc(r.why))?;
        }
        self.mk_list(&v)
    }

    /// `check_then_else`. `f.a` is the site, `f.b` bit 0 the condition's divergence and bit 1
    /// the then-branch's.
    /// `let pat = init` as a condition (`check_expr_let`, through `check_decl`): the binding
    /// type a fresh variable, `init` coercible to it, `pat` checked against it as a `let`
    /// statement's is; the expression is `bool`.
    pub(crate) fn expr_let(&mut self, mut f: Frame, pat: PatId, init: ExprId) -> Result<Flow, Stop> {
        match f.state {
            0 => {
                f.t = self.fresh()?;
                self.resume(f, 1)?;
                self.push_coercible(init, f.t)?;
                Ok(Flow::Wait)
            }
            1 => {
                self.resume(f, 2)?;
                self.push_pat(pat, f.t, 0)?;
                Ok(Flow::Wait)
            }
            _ => Ok(Flow::Done(self.common.bool_)),
        }
    }

    pub(crate) fn expr_if(&mut self, mut f: Frame, e: ExprId, cond: ExprId, then: ExprId, else_: Option<ExprId>) -> Result<Flow, Stop> {
        match f.state {
            0 => {
                self.smartcast_begin_cond()?;
                self.resume(f, 1)?;
                self.push_has_type(cond, self.common.bool_)?;
                Ok(Flow::Wait)
            }
            1 => {
                f.b = u32::from(self.diverges);
                self.diverges = false;
                if self.in_device_body {
                    let cond_u = self.uniformity.expr_uniformity(cond);
                    self.uniformity.enter_branch(cond_u, cond);
                }
                let soa_scope = self.soa_len_env.push_scope();
                self.soa_if_scopes.try_push(soa_scope).map_err(|r| table_alloc(r.why))?;
                self.narrow_if_cond_for_soa(cond)?;
                self.smartcast_enter_if_then(cond)?;
                f.expect = self.adjust_for_branches(f.expect);
                self.resume(f, 2)?;
                self.push_expr(then, f.expect, Then::Nothing)?;
                Ok(Flow::Wait)
            }
            2 => {
                if let Some(soa_scope) = self.soa_if_scopes.pop() {
                    self.soa_len_env.value_mut().pop_scope(soa_scope);
                }
                let then_ty = self.ret;
                let then_div = self.diverges;
                f.b |= u32::from(then_div) << 1;
                self.diverges = false;
                let target = self.coercion_target(f.expect)?;
                f.a = self.new_coerce_many(target)?;
                self.coerce_many_push(f.a, Source::Expr(then), then_ty)?;
                match else_ {
                    Some(els) => {
                        self.smartcast_switch_to_else(then_div);
                        self.resume(f, 3)?;
                        self.push_expr(els, f.expect, Then::CoerceMany(f.a))?;
                        Ok(Flow::Wait)
                    }
                    None => {
                        self.smartcast_finish_if_no_else(then_div)?;
                        if self.in_device_body {
                            self.uniformity.leave_scope();
                        }
                        self.if_fallback(e, f.a)?;
                        self.diverges = f.b & 1 != 0;
                        Ok(Flow::Done(self.coerce_many_complete(f.a)?))
                    }
                }
            }
            _ => {
                if self.in_device_body {
                    self.uniformity.leave_scope();
                }
                let else_div = self.diverges;
                self.smartcast_finish_if_with_else(else_div)?;
                self.diverges = (f.b & 1 != 0) || ((f.b & 2 != 0) && else_div);
                Ok(Flow::Done(self.coerce_many_complete(f.a)?))
            }
        }
    }

    /// `if_fallback_coercion`: an `if` without `else` is `()`; otherwise E0317.
    fn if_fallback(&mut self, e: ExprId, site: u32) -> Result<(), Stop> {
        let cm = self.checked_coerce_site(site)?;
        let merged = cm.final_ty.unwrap_or(cm.expected);
        if self.is_err(merged) {
            return Ok(());
        }
        let unit = self.common.unit;
        let matches = self.unify(merged, unit)?;
        if !matches {
            self.diag(DiagCode::IfWithoutElse, At::Expr(e), About::types(merged, unit));
        }
        let entry = self.coerce_many.get_mut(idx(site)).ok_or(CheckError::Malformed(Malformed::List {
            column: "coerce_many", start: site, len: 1,
        }))?;
        if matches {
            entry.pushed = entry.pushed.checked_add(1).ok_or(CheckError::Limit(Limit::Table))?;
            entry.final_ty = Some(unit);
        } else {
            entry.final_ty = Some(self.common.err);
        }
        Ok(())
    }

    /// Only the residual local remains to check. The synthetic conversion has
    /// no runtime callee and contributes nothing to either coercion site.
    fn const_residual(&mut self, e: ExprId, arm: u32) -> Result<Option<ExprId>, Stop> {
        let Some(site) = super::const_try::detect_desugared_try_match(&self.body, e) else {
            return Ok(None);
        };
        // Nested closures and async blocks have their own return sites.
        if arm != site.break_arm
            || (self.const_block_depth == 0 && (self.ret_sites.len() != 1 || !self.owner_discharges_const_try()?))
        {
            return Ok(None);
        }
        let malformed = CheckError::Malformed(Malformed::Expr(site.residual_call));
        let crate::body::Expr::Call { callee, .. } = self.body.expr(site.residual_call)? else {
            return Err(malformed.into());
        };
        let residual = site.residual_operand(&self.body).ok_or(malformed)?;
        let operand = self.checked_expr_ty(site.operand)?;
        let is_option = if let TyView::Adt(k, _) = self.view(operand) {
            self.try_kind(k)? == Some(ConstTryKind::OptionNone)
        } else {
            false
        };
        let span = self.body.expr_range(e);
        self.record_const_try_discharge(ConstTryDischarge {
            expr_index: e.0, is_option, span_start: span.start, span_end: span.end,
        })?;
        for skipped in [callee, site.residual_call, site.break_body] {
            self.finish_const_residual(skipped)?;
        }
        Ok(Some(residual))
    }

    /// `check_match`. `f.t` is the scrutinee's type, `f.a` the arm, `f.b` the site, `f.c` bit 0
    /// the scrutinee's divergence and bit 1 "every arm so far diverges".
    pub(crate) fn expr_match(&mut self, mut f: Frame, e: ExprId, scrutinee: ExprId, arms: List) -> Result<Flow, Stop> {
        let arm_list = self.body.arm_list(arms)?;
        match f.state {
            0 => {
                self.resume(f, 1)?;
                self.push_expr(scrutinee, Expectation::None, Then::Nothing)?;
                Ok(Flow::Wait)
            }
            1 => {
                f.t = self.ret;
                if arm_list.is_empty() {
                    return Ok(Flow::Done(self.common.never));
                }
                f.c = u32::from(self.diverges) | 2;
                self.diverges = false;
                if self.in_device_body {
                    let scr_u = self.uniformity.expr_uniformity(scrutinee);
                    self.uniformity.enter_branch(scr_u, scrutinee);
                }
                f.a = 0;
                if self.push_match_narrow(f.t)? {
                    f.c |= 4;
                }
                self.match_pats(f, e, arm_list)
            }
            2 => {
                if f.c & 4 != 0 {
                    let prev_arm = f.a.checked_sub(1).and_then(|i| arm_list.get(idx(i)))
                        .ok_or(CheckError::Malformed(Malformed::List { column: "arms", start: arms.start, len: arms.len }))?;
                    let unguarded = prev_arm.guard.is_none();
                    let pat = self.body.pat(prev_arm.pat)?;
                    match pat {
                        Pat::Wild | Pat::Bind { sub: None, ty: None, .. } => {
                            if unguarded {
                                if let Some(narrow) = self.match_narrow.last_mut() {
                                    narrow.remaining.clear();
                                }
                            }
                        }
                        Pat::Or { alts } => {
                            let alt_pats = self.body.pat_list(alts)?;
                            let mut all_typed = !alt_pats.is_empty();
                            let mut has_catchall = false;
                            let mut matched_vs = crate::scratch_vec::<u32>(self.alloc);
                            with alloc = self.alloc { matched_vs.try_reserve(alt_pats.len().min(MAX_INITIAL_CAPACITY)) }.map_err(table_alloc)?;
                            for &ap in alt_pats {
                                let alt_kind = self.body.pat(ap)?;
                                if matches!(alt_kind, Pat::Wild | Pat::Bind { sub: None, ty: None, .. }) {
                                    has_catchall = true;
                                    all_typed = false;
                                } else if matches!(alt_kind, Pat::Bind { sub: None, ty: Some(_), .. }) {
                                    let m = self
                                        .union_pats
                                        .iter()
                                        .rev()
                                        .find(|&&(p, _)| p == ap)
                                        .map(|&(_, kind)| kind);
                                    match m {
                                        Some(UnionPat::Variant(v)) => {
                                            with alloc = self.alloc { matched_vs.try_push(v) }.map_err(|r| table_alloc(r.why))?;
                                        }
                                        Some(UnionPat::Residual) | None => all_typed = false,
                                    }
                                } else {
                                    all_typed = false;
                                }
                            }
                            if !matched_vs.is_empty() {
                                let mut redundant_ty: Option<Ty> = None;
                                if let Some(narrow) = self.match_narrow.last_mut() {
                                    let orig_members = narrow.orig_members;
                                    for &v in matched_vs.iter() {
                                        let present = narrow.remaining.iter().any(|&idx| idx == v);
                                        if all_typed && !present && redundant_ty.is_none() {
                                            redundant_ty = Some(self.ty.list_get(orig_members, v));
                                        }
                                        if unguarded {
                                            narrow.remaining.retain(|&idx| idx != v);
                                        }
                                    }
                                }
                                if let Some(ty) = redundant_ty {
                                    self.diag(DiagCode::RedundantPattern, At::Pat(prev_arm.pat), About::found(ty));
                                }
                            }
                            if has_catchall && unguarded {
                                if let Some(narrow) = self.match_narrow.last_mut() {
                                    narrow.remaining.clear();
                                }
                            }
                        }
                        Pat::Bind { sub: None, ty: Some(_), .. } => {
                            let matched = self
                                .union_pats
                                .iter()
                                .rev()
                                .find(|&&(p, _)| p == prev_arm.pat)
                                .map(|&(_, kind)| kind);
                            if let Some(UnionPat::Variant(v)) = matched {
                                let mut redundant_ty: Option<Ty> = None;
                                if let Some(narrow) = self.match_narrow.last_mut() {
                                    let present = narrow.remaining.iter().any(|&idx| idx == v);
                                    if !present {
                                        redundant_ty = Some(self.ty.list_get(narrow.orig_members, v));
                                    }
                                    if unguarded {
                                        narrow.remaining.retain(|&idx| idx != v);
                                    }
                                }
                                if let Some(ty) = redundant_ty {
                                    self.diag(DiagCode::RedundantPattern, At::Pat(prev_arm.pat), About::found(ty));
                                }
                            }
                        }
                        Pat::Missing
                        | Pat::Bind { sub: Some(_), .. }
                        | Pat::Tuple { .. }
                        | Pat::Ref { .. }
                        | Pat::Lit(_)
                        | Pat::NegLit(_)
                        | Pat::Path(_)
                        | Pat::TupleStruct { .. }
                        | Pat::Struct { .. }
                        | Pat::Record { .. }
                        | Pat::Slice { .. }
                        | Pat::Range { .. }
                        | Pat::Regex { .. } => {}
                    }
                }
                self.match_pats(f, e, arm_list)
            }
            3 => {
                // The arm's guard is done (or there was none): its body.
                let &arm = arm_list.get(idx(f.a)).ok_or(CheckError::Malformed(Malformed::List {
                    column: "arms", start: arms.start, len: arms.len,
                }))?;
                self.diverges = false;
                self.resume(f, 4)?;
                if matches!(self.body.expr(arm.body)?, crate::body::Expr::Return { .. }) {
                    if let Some(residual) = self.const_residual(e, f.a)? {
                        self.push_expr(residual, Expectation::None, Then::Nothing)?;
                        return Ok(Flow::Wait);
                    }
                }
                self.push_expr(arm.body, f.expect, Then::CoerceMany(f.b))?;
                Ok(Flow::Wait)
            }
            _ => {
                // A failed pattern skips both guard and body. Retain kills from either,
                // but never facts established only along this arm.
                self.smartcast_exit_block(true)?;
                if !self.diverges {
                    f.c &= !2;
                }
                f.a += 1;
                self.match_arm(f, arm_list)
            }
        }
    }

    /// Pushes per-match union narrowing state if `scrutinee_ty` (after optional ref-peeling)
    /// resolves to a structural union.
    fn push_match_narrow(&mut self, scrutinee_ty: Ty) -> Result<bool, Stop> {
        let mut cur = scrutinee_ty;
        let mut peeled_mode = 0u32;
        for _ in 0..crate::machine::RECURSION_LIMIT {
            let r = self.try_structurally_resolve(cur)?;
            match self.view(r) {
                TyView::Ref(m, inner) => {
                    peeled_mode = match (m, peeled_mode) {
                        (Mutbl::Not, _) => 1,
                        (Mutbl::Mut, 0) => 2,
                        (Mutbl::Mut, other) => other,
                    };
                    cur = inner;
                }
                TyView::Union(orig_members) => {
                    let n = self.ty.list_len(orig_members);
                    // Structural union tags are u16, including tag 65535.
                    if n > u32::from(u16::MAX) + 1 {
                        return Err(CheckError::Limit(Limit::Table).into());
                    }
                    let mut remaining = blaze_own::Vec::try_with_capacity_in(idx(n).min(MAX_INITIAL_CAPACITY), self.alloc).map_err(table_alloc)?;
                    for i in 0..n {
                        remaining.try_push(i).map_err(|r| table_alloc(r.why))?;
                    }
                    self.match_narrow.try_push(MatchNarrow { orig_members, remaining, peeled_mode }).map_err(|r| table_alloc(r.why))?;
                    return Ok(true);
                }
                TyView::Bool | TyView::Char | TyView::Int(..) | TyView::Uint(..) | TyView::Float(..) | TyView::Str
                | TyView::Never | TyView::Tuple(..) | TyView::Record(..) | TyView::OutRef(..) | TyView::Ptr(..)
                | TyView::Array(..) | TyView::Slice(..) | TyView::Pat(..) | TyView::Adt(..) | TyView::FnDef(..)
                | TyView::FnPtr(..) | TyView::Closure(..) | TyView::ClosureOf { .. } | TyView::CoroutineOf { .. }
                | TyView::Future(..) | TyView::Param(..) | TyView::Alias { .. } | TyView::Opaque(..)
                | TyView::Infer(..) | TyView::Error | TyView::ConstValue { .. } | TyView::ConstParam(..)
                | TyView::ConstInfer(..) | TyView::Dynamic(..) | TyView::ExTrait(..) | TyView::ExProj { .. }
                | TyView::ExAuto(..) | TyView::Foreign(..) => return Ok(false),
            }
        }
        Err(CheckError::Limit(Limit::Steps).into())
    }

    /// The patterns of every arm, in order, then the first arm.
    fn match_pats(&mut self, mut f: Frame, e: ExprId, arms: &[crate::body::Arm]) -> Result<Flow, Stop> {
        if let Some(arm) = arms.get(idx(f.a)) {
            f.a += 1;
            self.resume(f, 2)?;
            let narrowing = f.c & 4 != 0 && matches!(self.body.pat(arm.pat)?, Pat::Bind { ty: None, .. });
            if let (true, Some(narrow)) = (narrowing, self.match_narrow.last()) {
                let orig_members = narrow.orig_members;
                let orig_len = idx(self.ty.list_len(orig_members));
                let rem_len = narrow.remaining.len();
                let mode = narrow.peeled_mode;
                if rem_len < orig_len {
                    if rem_len == 0 {
                        self.push_pat(arm.pat, self.common.never, mode)?;
                        return Ok(Flow::Wait);
                    } else if let [rem_v] = narrow.remaining.as_slice() {
                        let rem_v = *rem_v;
                        let member_ty = self.ty.list_get(orig_members, rem_v);
                        self.union_pats.try_push((arm.pat, UnionPat::Variant(rem_v))).map_err(|r| table_alloc(r.why))?;
                        self.push_pat(arm.pat, member_ty, mode)?;
                        return Ok(Flow::Wait);
                    } else {
                        let mut rem_tys = crate::scratch_vec::<Ty>(self.alloc);
                        with alloc = self.alloc { rem_tys.try_reserve(rem_len.min(MAX_INITIAL_CAPACITY)) }.map_err(table_alloc)?;
                        for &idx in narrow.remaining.iter() {
                            with alloc = self.alloc { rem_tys.try_push(self.ty.list_get(orig_members, idx)) }.map_err(|r| table_alloc(r.why))?;
                        }
                        let rem_list = self.mk_list(&rem_tys)?;
                        let sub_union = self.mk(TyView::Union(rem_list))?;
                        self.union_pats.try_push((arm.pat, UnionPat::Residual)).map_err(|r| table_alloc(r.why))?;
                        self.push_pat(arm.pat, sub_union, mode)?;
                        return Ok(Flow::Wait);
                    }
                }
            }
            self.push_pat(arm.pat, f.t, 0)?;
            return Ok(Flow::Wait);
        }
        if f.c & 4 != 0 {
            self.match_narrow.pop();
            f.c &= !4;
        }
        f.expect = self.adjust_for_branches(f.expect);
        let first = match f.expect {
            Expectation::HasType(t) if t != self.common.unit => t,
            Expectation::HasType(_) | Expectation::None | Expectation::Castable(_) | Expectation::RvalueLikeUnsized(_) => self.fresh()?,
        };
        f.b = self.new_coerce_many(first)?;
        f.a = 0;
        self.match_arm(f, arms)
    }

    /// Arm `f.a`'s guard, or the end of the match.
    fn match_arm(&mut self, f: Frame, arms: &[crate::body::Arm]) -> Result<Flow, Stop> {
        let Some(arm) = arms.get(idx(f.a)) else {
            if self.in_device_body {
                self.uniformity.leave_scope();
            }
            self.diverges = f.c != 0;
            return Ok(Flow::Done(self.coerce_many_complete(f.b)?));
        };
        self.smartcast_enter_block()?;
        self.resume(f, 3)?;
        if let Some(g) = arm.guard {
            self.diverges = false;
            self.push_has_type(g, self.common.bool_)?;
        }
        Ok(Flow::Wait)
    }

    /// `check_expr_loop` for `loop`. `f.a` is the site.
    pub(crate) fn expr_loop(&mut self, mut f: Frame, e: ExprId, body: ExprId) -> Result<Flow, Stop> {
        if f.state == 0 {
            let target = self.coercion_target(f.expect)?;
            f.a = self.new_coerce_many(target)?;
            self.breaks.try_push(BreakCtx { target: e, coerce: Some(f.a), may_break: false }).map_err(|r| table_alloc(r.why))?;
            if self.in_device_body {
                self.uniformity.enter_loop();
            }
            self.enter_for_indices_loop(e)?;
            self.smartcast_enter_loop()?;
            self.resume(f, 1)?;
            self.push_has_type(body, self.common.unit)?;
            return Ok(Flow::Wait);
        }
        self.exit_for_indices_loop(e);
        if self.in_device_body {
            self.uniformity.leave_scope();
        }
        let ctx = self.breaks.pop();
        let may_break = ctx.is_some_and(|c| c.may_break);
        self.smartcast_exit_loop(may_break)?;
        self.diverges = !may_break;
        Ok(Flow::Done(self.coerce_many_complete(f.a)?))
    }

    fn find_break(&self, target: ExprId) -> Result<usize, Stop> {
        match self.breaks.iter().rposition(|b| b.target == target) {
            Some(i) => Ok(i),
            None => Err(CheckError::Malformed(Malformed::BreakTarget(target)).into()),
        }
    }

    /// `check_expr_break`. `f.a` is the break context's index.
    pub(crate) fn expr_break(&mut self, mut f: Frame, e: ExprId, value: Option<ExprId>, target: ExprId) -> Result<Flow, Stop> {
        if f.state == 0 {
            let i = self.find_break(target)?;
            f.a = crate::table_index(i)?;
            let Some(site) = self.breaks.get(i).and_then(|ctx| ctx.coerce) else {
                return Err(CheckError::Malformed(Malformed::BreakTarget(target)).into());
            };
            match value {
                Some(v) => {
                    let hint = self.coerce_many_hint(site);
                    self.resume(f, 1)?;
                    self.push_expr(v, Expectation::HasType(hint), Then::CoerceMany(site))?;
                    return Ok(Flow::Wait);
                }
                None => self.coerce_many_push(site, Source::Unit(e), self.common.unit)?,
            }
        }
        if self.in_device_body {
            self.uniformity.taint_enclosing_on_early_exit(e, false);
        }
        if !self.diverges {
            let context = self.breaks.get_mut(idx(f.a)).ok_or(CheckError::Malformed(Malformed::BreakTarget(target)))?;
            context.may_break = true;
        }
        Ok(Flow::Done(self.common.never))
    }

    /// `check_expr_return`.
    pub(crate) fn expr_return(&mut self, f: Frame, e: ExprId, value: Option<ExprId>) -> Result<Flow, Stop> {
        if f.state == 0 {
            let Some(&site) = self.ret_sites.last() else {
                return Err(CheckError::Malformed(Malformed::BreakTarget(e)).into());
            };
            match value {
                Some(v) => {
                    let hint = self.coerce_many_hint(site);
                    self.resume(f, 1)?;
                    self.push_expr(v, Expectation::HasType(hint), Then::CoerceMany(site))?;
                    return Ok(Flow::Wait);
                }
                None => self.coerce_many_push(site, Source::Unit(e), self.common.unit)?,
            }
        }
        if self.in_device_body {
            self.uniformity.taint_enclosing_on_early_exit(e, true);
        }
        Ok(Flow::Done(self.common.never))
    }
}

#[test]
fn const_try_distinguishes_registered_types_from_variant_lookalikes() -> Result<(), Stop> {
    use crate::fixture::{Bb, rung_7c};
    use crate::infer::InferCtx;
    use crate::machine::Plant;
    use crate::world::{CtorKind, Reads};

    for (item, variant, kind) in [
        (LangItem::OptionSome, 0, CtorKind::Tuple),
        (LangItem::OptionNone, 1, CtorKind::Unit),
    ] {
        let (mut world, items) = rung_7c();
        let fx = &mut world;
        fx.lang_def(item, Def::Ctor { adt: items.option, variant, kind });
        let t = fx.param(0);
        let e = fx.param(1);
        let (maybe, _) = fx.enum_("Maybe", 1, &[("Some", &[t]), ("None", &[])]);
        let (status, _) = fx.enum_("Status", 2, &[("Ok", &[t]), ("Err", &[e])]);
        let n = fx.u32();
        let result = fx.adt(items.result, &[n, n]);
        let option = fx.adt(items.option, &[n]);
        let custom_result = fx.adt(status, &[n, n]);
        let custom_option = fx.adt(maybe, &[n]);
        let owners = [
            ("RESULT", result, false),
            ("OPTION", option, false),
            ("STATUS", custom_result, true),
            ("MAYBE", custom_option, true),
        ].map(|(name, output, discharge)| {
            let owner = fx.func(name, 0, &[], output, Default::default());
            fx.set_const_initializer(owner);
            (name, owner, discharge)
        });
        fx.finish();
        for (name, owner, discharge) in owners {
            let mut b = Bb::new();
            let empty = b.block(&[], None);
            let root = b.loop_(empty);
            let alloc = blaze_own::testing::heap().alloc();
            let mut ctx = InferCtx::new_in(alloc);
            let reads = Reads::new_in(&*fx, alloc);
            let mut machine = crate::machine_boxed(b.view(owner, root), reads, &mut ctx, Plant::None, alloc)?;
            crate::walk(&mut *machine, None)?;
            assert_eq!(machine.owner_discharges_const_try()?, discharge, "{item:?} {name}");
        }
    }
    Ok(())
}
