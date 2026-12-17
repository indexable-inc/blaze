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

use blaze_air::const_eval_seam::ConstTryDischarge;
use blaze_own::Alloc;
use blaze_own::blaze_int::idx;

use crate::body::{CoroutineKind, Pat};
use crate::columns::UnionPat;
use crate::diag::{About, At, DiagCode};
use crate::error::{CheckError, Limit, Malformed, Stop, table_alloc};
use crate::ids::{ExprId, LangItem, List, Mutbl, PatId};
use crate::machine::{BreakCtx, Expectation, Flow, Frame, Lower, Machine, MatchNarrow, PendingTry, Source, Then};
use crate::selected::TypeStack;
use crate::ty::{Cause, Goal, Ty, TyFlags, TyView, TypeCtx};
use crate::world::{AssocKind, Def, PClause, Shape, World};

use super::MAX_INITIAL_CAPACITY;

enum TryFamily {
    Option,
    CoreResult,
    LocalResult,
}

impl crate::BodyView<'_> {
    /// Check a body together with its owner's original signature. Visibility
    /// and the distinction between a written hole and an explicit union are
    /// still available here, before the world erases the syntax.
    pub fn check_with_zir_signature<'a, W: World>(
        &self,
        signature: &blaze_zir::ZirBodyView<'_>,
        world: &W,
        hints: &crate::Needs<'_>,
        alloc: Alloc<'a>,
    ) -> Result<crate::Outcome<'a>, crate::zir::ZirTypeckError<'a>> {
        use crate::zir::{Refused, ZirTypeckError, check_lowering};
        check_lowering(signature)?;
        let verified_private_sig = self.check_result_signature(signature).map_err(ZirTypeckError::Typeck)?;
        crate::infer::with_worker(alloc, |cx| {
            crate::run_with_reports(
                self, crate::Reads::new_in(world, alloc), cx, hints, crate::Plant::None,
                crate::stalled::Interior::Gap, None, crate::CheckExtras::default(), None, verified_private_sig, alloc,
            ).map(|(outcome, _)| outcome)
        }).map_err(|e| ZirTypeckError::Typeck(Refused::Check(e)))
    }

    fn check_result_signature(&self, signature: &blaze_zir::ZirBodyView<'_>) -> Result<bool, crate::zir::Refused> {
        use blaze_zir::body::form::BadRow;
        use blaze_zir::body::view::head;
        use blaze_zir::body::{FnResultError, Vis};
        if signature.head_opt(head::MODE) != Some(0) || signature.fn_param_rows().is_none() {
            return Err(BadRow { column: "function signature", tag: u16::MAX }.into());
        }
        // vis() defaults to Private on unreadable rows. Validate it before
        // granting inference, even when only name resolution recognizes Result.
        signature.vis_is_pkg().ok_or(BadRow { column: "function visibility", tag: u16::MAX })?;
        let verified_private_sig = signature.vis() != Vis::Pub;
        match signature.fn_result_error()? {
            FnResultError::Inferred { err, .. } => {
                if !verified_private_sig && !self.package_edition().allows_pub_signature_inference() {
                    return Err(crate::zir::Refused::Form {
                        what: "public Result error inference in this edition",
                        range: signature.site(signature.type_range(err)?)?,
                    });
                }
            }
            FnResultError::ExplicitUnion { err, .. } => {
                // Literal alternatives are a separate column from type ids.
                for literal in signature.union_literal_members(err)? {
                    signature.text_at(literal?.range)?;
                }
            }
            FnResultError::Explicit { .. } | FnResultError::NotResult => {}
        }
        Ok(verified_private_sig)
    }
}

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// Parameters have already been substituted by lower_node. Flatten
    /// direct union edges only, keeping the first occurrence's source tag.
    /// A handle can also come from outside this lowering (a generic argument).
    pub(crate) fn lower_union_members(&mut self, members: crate::TyList) -> Result<Ty, Stop> {
        let mut stack = crate::scratch_vec(self.alloc);
        let mut flat = crate::scratch_vec(self.alloc);
        let mut seen = blaze_hash::HashSet::new_in(self.alloc);
        let mut fuel = crate::machine::MAX_TYPE_STEPS;
        with alloc = self.alloc { stack.try_push((members, 0u32)) }.map_err(|r| table_alloc(r.why))?;
        while let Some((list, index)) = stack.last_mut() {
            if *index == self.ty.list_len(*list) {
                stack.pop();
                continue;
            }
            fuel = fuel.checked_sub(1).ok_or(CheckError::Limit(Limit::Steps))?;
            // Canonicalize bound variables even inside a member like (T,).
            // Only a union at the member's root contributes new alternatives.
            let ty = self.ty.resolve(self.ty.list_get(*list, *index))?;
            *index += 1;
            if ty == self.common.never || seen.contains(&ty) {
                continue;
            }
            seen.try_get_or_insert_with(&ty, |&key| key).map_err(table_alloc)?;
            if let TyView::Union(nested) = self.view(ty) {
                with alloc = self.alloc { stack.try_push((nested, 0)) }.map_err(|r| table_alloc(r.why))?;
            } else {
                with alloc = self.alloc { flat.try_push(ty) }.map_err(|r| table_alloc(r.why))?;
            }
        }
        match flat.as_slice() {
            [] => Ok(self.common.never),
            [only] => Ok(*only),
            many => {
                let list = self.mk_list(many)?;
                self.mk(TyView::Union(list))
            }
        }
    }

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
        let (inputs, output, rust_call) = match (self.body.types.param_default(), self.reads.fn_sig(owner)?) {
            // Defaults have the item's generic environment, but no value parameters.
            // An input type is assumed here, never a return-position opaque to define.
            (Some(slot), Some(sig)) => {
                self.own_params = sig.parent_count.checked_add(sig.own_count).ok_or(CheckError::Limit(Limit::Table))?;
                let input = sig.inputs.get(slot).filter(|_| slot < sig.explicit_input_count())
                    .ok_or(CheckError::Malformed(Malformed::List {
                        column: "default parameter", start: u32::try_from(slot).map_err(|_| CheckError::Limit(Limit::Table))?, len: 1,
                    }))?;
                let expected = self.lower_sig_ty(sig.types, *input, Cause::Body)?;
                (crate::scratch_vec::<Ty>(self.alloc), expected, false)
            }
            (Some(_), None) => return Err(CheckError::Malformed(Malformed::NoRecord(crate::Question::FnSig(owner))).into()),
            (None, Some(sig)) => {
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
                        && matches!(self.try_candidate(k)?, Some(TryFamily::CoreResult | TryFamily::LocalResult))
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
                // FnSig and BodyView erase visibility. Only the original signature
                // can authorize a non-public hole in a legacy edition.
                if is_result_err_infer
                    && !(self.body.package_edition().allows_pub_signature_inference() || self.verified_private_sig)
                {
                    let code = DiagCode::AnnotationsNeeded;
                    self.diag(code, At::Body, About::Rule {
                        rule: code.code(),
                        says: "Write an explicit Result error type in this edition.",
                    });
                } else if has_output_infer {
                    self.inferred_output_ty = Some(output);
                    if is_result_err_infer && let TyView::Adt(_, args) = self.view(output)
                        && self.ty.list_len(args) == 2
                    {
                        let ev = self.ty.list_get(args, 1);
                        if self.is_ty_var(ev) {
                            self.inferred_err_var = Some(ev);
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
            (None, None) => (crate::scratch_vec::<Ty>(self.alloc), self.fresh()?, false),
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

    /// Only ask for paths known to exist. A missing lang path is a front-end
    /// gap, whereas the lang index records absence as a normal dependency.
    fn try_kind(&mut self, k: crate::ids::ItemKey) -> Result<Option<TryFamily>, Stop> {
        let Some(family) = self.try_candidate(k)? else { return Ok(None) };
        // Even a registered Option or its ok_or output must implement the
        // nominal trait resolved through the same branch method as `?`.
        if self.reads.lang_item(LangItem::TryTraitBranch)?.is_none() {
            return Ok(None);
        }
        let Some(Def::Fn(branch)) = self.reads.lang_path(LangItem::TryTraitBranch)? else { return Ok(None) };
        let Some(parent) = self.reads.assoc_parent(branch)? else { return Ok(None) };
        let marker = super::AdtMarker::Try(parent.container);
        Ok(super::has_adt_marker(&mut self.reads, k, marker, super::HeaderPolicy::Exact)?.then_some(family))
    }

    fn try_candidate(&mut self, k: crate::ids::ItemKey) -> Result<Option<TryFamily>, Stop> {
        let mut option = None;
        for item in [LangItem::OptionSome, LangItem::OptionNone] {
            if self.reads.lang_item(item)?.is_some() {
                let Some(Def::Ctor { adt, .. }) = self.reads.lang_path(item)? else { return Ok(None) };
                if option.is_some_and(|other| other != adt) {
                    return Ok(None);
                }
                option = Some(adt);
            }
        }
        if let Some(adt) = option {
            if k == adt {
                return Ok(Some(TryFamily::Option));
            }
            let methods = self.reads.inherent(Shape::Adt(adt), crate::ids::Name::of("ok_or"))?;
            if methods.is_empty() {
                // Option is known, but there is no core Result identity.
                return Ok(self.try_adt_shape(k, false)?.filter(|family| matches!(family, TryFamily::LocalResult)));
            }
            let [method] = methods else { return Ok(None) };
            if !matches!(method.kind, AssocKind::Fn { self_param: true }) {
                return Ok(None);
            }
            let Some(sig) = self.reads.fn_sig(method.item)? else { return Ok(None) };
            if !matches!(sig.types.node(sig.output)?, crate::PNode::Adt(result, _) if result == k) {
                return Ok(None);
            }
            return self.try_adt_shape(k, true);
        }
        self.try_adt_shape(k, false)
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

    /// Finalizes `inferred_err_var` for `Result<T, _>` functions from all collected
    /// `Err(...)` coercions and deferred `?` (`FromResidual`) obligations. Register the predicates
    /// before numeric fallback so trait selection can constrain the error types.
    fn resolve_inferred_err(&mut self) -> Result<(), Stop> {
        let inferred = self.inferred_err_var.take();
        if inferred.is_none() && self.deferred.try_obs.is_empty() {
            return Ok(());
        }
        let mut coercions = crate::scratch_vec(self.alloc);
        blaze_own::swap_linear(&mut *coercions, &mut self.deferred.value_mut().inferred_err_coercions);
        self.select()?;
        if let Some(ev) = inferred {
            self.finalize_error_type(ev, &coercions)?;
        }
        for i in 0..self.deferred.try_obs.len() {
            let &(item, fargs, cause, _) = self.deferred.try_obs.get(i).ok_or(CheckError::Limit(Limit::Table))?;
            self.register_item_clauses(item, fargs, cause)?;
        }
        Ok(())
    }

    /// Once selection and numeric fallback have settled, plan each payload conversion
    /// using the resolved error types. An unsuffixed `Err(1)` can now inject `i32`.
    pub(crate) fn check_try_adjustments(&mut self) -> Result<(), Stop> {
        use blaze_hash::{HashMap, HashSet};
        use blaze_ty::union_ty::UnionError;

        let mut batches = HashMap::new_in(self.alloc);
        let mut order = blaze_own::Vec::new_in(self.alloc);
        for i in 0..self.deferred.try_obs.len() {
            let &(_, args, cause, site) = self.deferred.try_obs.get(i).ok_or(CheckError::Limit(Limit::Table))?;
            let Some(pending) = site else { continue };
            let Some((members, dst, src)) = self.try_error_types(pending, args)? else { continue };
            let (sites, _) = batches.try_get_or_insert_with(&members, |&key| {
                (key, (blaze_own::Vec::new_in(self.alloc), None))
            }).map_err(table_alloc)?;
            let ok = self.checked_expr_ty(pending.expr)?;
            order.try_push((members, sites.len(), dst, At::of(cause), i)).map_err(|r| table_alloc(r.why))?;
            sites.try_push((pending.expr, ok, src)).map_err(|r| table_alloc(r.why))?;
        }
        if order.is_empty() {
            return Ok(());
        }
        let mut unsatisfied = HashSet::new_in(self.alloc);
        for diag in self.diags.iter().filter(|diag| diag.code == DiagCode::Unsatisfied) {
            unsatisfied.try_get_or_insert_with(&diag.at, |&at| at).map_err(table_alloc)?;
        }
        // Compute each destination once, replaying interleaved sites in obligation order.
        for &(members, index, dst, callee, obligation) in order.iter() {
            let (sites, batch) = batches.get_mut(&members).ok_or(CheckError::Limit(Limit::Table))?;
            let results = match batch {
                Some(results) => results,
                None => batch.insert(self.ty.union_try_adjustments(members, sites.as_slice(), self.alloc)?),
            };
            let &(expr, _, src) = sites.get(index).ok_or(CheckError::Limit(Limit::Table))?;
            match *results.get(index).ok_or(CheckError::Limit(Limit::Table))? {
                Ok(Some(kind)) => {
                    let &(item, args, _, _) = self.deferred.try_obs.get(obligation).ok_or(CheckError::Limit(Limit::Table))?;
                    if !unsatisfied.contains(&callee) && self.matches_core_residual_impl(item, args)? {
                        self.try_adjusts.try_push((expr, kind, dst)).map_err(|r| table_alloc(r.why))?;
                    }
                }
                Ok(None) => {}
                // An explicit From or FromResidual can convert a non-member. Explain
                // failure only when selection failed at this generated callee.
                Err(UnionError::NotSubset { .. } | UnionError::RefCannotWiden)
                    if !unsatisfied.contains(&callee) => {}
                Err(error) => self.diagnose_union_try(expr, dst, src, error)?,
            }
        }
        Ok(())
    }

    /// After identifying core Result, require its blanket impl. A concrete
    /// conversion can have the same bounds after substitution.
    fn matches_core_residual_impl(
        &mut self, item: crate::ids::ItemKey, args: crate::TyList,
    ) -> Result<bool, Stop> {
        use super::await_impl::Holding;
        use crate::PNode;
        use crate::world::AdtKind;

        let Some(parent) = self.reads.assoc_parent(item)? else { return Ok(false) };
        let Some(from) = self.lang(LangItem::From)? else { return Ok(false) };
        let target = self.ty.resolve(self.ty.list_get(args, 0))?;
        let TyView::Adt(key, _) = self.view(target) else { return Ok(false) };
        let Holding::Unique(imp) = self.holding_impl(parent.container, Shape::Adt(key), args)? else {
            return Ok(false);
        };
        let Some(header) = self.reads.impl_header(imp)? else { return Ok(false) };
        let types = header.types;
        let [residual] = types.list(header.trait_args.list())? else { return Ok(false) };
        let (PNode::Adt(receiver, to), PNode::Adt(family, source)) =
            (types.node(header.self_ty)?, types.node(*residual)?) else { return Ok(false) };
        if header.generics != 3 || receiver != key || family != key {
            return Ok(false);
        }
        let ([value, dst], [never, src]) = (types.list(to)?, types.list(source)?) else { return Ok(false) };
        let (PNode::Param(t), PNode::Param(f), PNode::Param(e), PNode::Adt(empty, params)) =
            (types.node(*value)?, types.node(*dst)?, types.node(*src)?, types.node(*never)?)
        else { return Ok(false) };
        if [t, e, f].iter().any(|&index| index >= header.generics)
            || t == f || t == e || e == f || params.len != 0
        {
            return Ok(false);
        }
        let Some(infallible) = self.reads.adt(empty)? else { return Ok(false) };
        if infallible.kind != AdtKind::Enum || infallible.generics != 0 {
            return Ok(false);
        }
        if !infallible.variants.is_empty() {
            return Ok(false);
        }
        let predicates = self.reads.predicates(imp)?;
        for &clause in predicates.clauses {
            let PClause::Trait { trait_, args: bound } = clause else { continue };
            if trait_ == from
                && let [target, input] = predicates.types.list(bound)?
                && predicates.types.node(*target)? == PNode::Param(f)
                && predicates.types.node(*input)? == PNode::Param(e)
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn finalize_error_type(&mut self, ev: Ty, coercions: &[(Option<ExprId>, Ty)]) -> Result<(), Stop> {
        let ev_res = self.ty.shallow_resolve(ev);
        let final_err_ty = if self.is_ty_var(ev_res) {
            let mut members = crate::scratch_vec::<Ty>(self.alloc);
            for &(_, src_ty) in coercions.iter() {
                self.collect_inferred_err_members(src_ty, &mut members)?;
            }
            for i in 0..self.deferred.try_obs.len() {
                let &(_, fargs, _, _) = self.deferred.try_obs.get(i).ok_or(CheckError::Limit(Limit::Table))?;
                if self.ty.list_len(fargs) >= 2 {
                    let self_ty = self.ty.resolve(self.ty.list_get(fargs, 0))?;
                    if let TyView::Adt(owner, a) = self.view(self_ty)
                        && self.ty.list_len(a) == 2
                        && self.ty.shallow_resolve(self.ty.list_get(a, 1)) == ev_res
                    {
                        let res_ty = self.ty.resolve(self.ty.list_get(fargs, 1))?;
                        if let TyView::Adt(residual, rargs) = self.view(res_ty) {
                            if residual == owner && self.ty.list_len(rargs) == 2 {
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
        Ok(())
    }

    /// Check the canonical variant names and parameter positions on the definition.
    fn try_adt_shape(&mut self, key: crate::ids::ItemKey, core_result: bool) -> Result<Option<TryFamily>, Stop> {
        use crate::ids::Name;
        use crate::world::{AdtKind, CtorKind};

        let Some(adt) = self.reads.adt(key)? else { return Ok(None) };
        let [first, second] = adt.variants else { return Ok(None) };
        if adt.kind != AdtKind::Enum {
            return Ok(None);
        }
        if !core_result && adt.generics == 1 {
            let (some, none) = if first.name == Name::of("Some") { (first, second) } else { (second, first) };
            if some.name != Name::of("Some") || none.name != Name::of("None")
                || some.ctor != CtorKind::Tuple || none.ctor != CtorKind::Unit
            {
                return Ok(None);
            }
            let ([value], []) = (adt.checked_fields(some)?, adt.checked_fields(none)?) else {
                return Ok(None);
            };
            return Ok(matches!(adt.types.node(value.ty)?, crate::PNode::Param(0)).then_some(TryFamily::Option));
        }
        let (ok, err) = if first.name == Name::of("Ok") { (first, second) } else { (second, first) };
        if adt.generics != 2
            || ok.name != Name::of("Ok") || err.name != Name::of("Err")
            || ok.ctor != CtorKind::Tuple || err.ctor != CtorKind::Tuple
        {
            return Ok(None);
        }
        let ([value], [error]) = (adt.checked_fields(ok)?, adt.checked_fields(err)?) else {
            return Ok(None);
        };
        let canonical = matches!(adt.types.node(value.ty)?, crate::PNode::Param(0))
            && matches!(adt.types.node(error.ty)?, crate::PNode::Param(1));
        Ok(canonical.then_some(if core_result { TryFamily::CoreResult } else { TryFamily::LocalResult }))
    }

    /// Membership keys erase lifetimes and tag order. Only trait selection
    /// can authorize the residual call independently of the payload adjustment.
    fn try_error_types(
        &mut self, PendingTry { operand, output, .. }: PendingTry, args: crate::TyList,
    ) -> Result<Option<(crate::TyList, Ty, Ty)>, Stop> {
        let target = self.ty.resolve(output)?;
        let source_ty = self.ty.resolve(operand)?;
        let (TyView::Adt(key, to), TyView::Adt(source, from)) = (self.view(target), self.view(source_ty)) else {
            return Ok(None);
        };
        if key != source || self.ty.list_len(to) != 2 || self.ty.list_len(from) != 2 {
            return Ok(None);
        }
        let dst = self.ty.list_get(to, 1);
        let src = self.ty.list_get(from, 1);
        // A nominal destination may implement From<SrcUnion> itself.
        let TyView::Union(members) = self.view(dst) else { return Ok(None) };
        // register_predicates deferred the lang method FromResidual<R> for Self.
        // Its R must carry the operand's error in the same Result family.
        if self.ty.list_len(args) != 2 || self.ty.resolve(self.ty.list_get(args, 0))? != target {
            return Ok(None);
        }
        // Local Result shapes support error inference, but their FromResidual
        // owns the conversion. Even an identical From bound can go unused.
        if !matches!(self.try_kind(key)?, Some(TryFamily::CoreResult)) {
            return Ok(None);
        }
        let residual = self.ty.resolve(self.ty.list_get(args, 1))?;
        let TyView::Adt(family, params) = self.view(residual) else { return Ok(None) };
        if family != key || self.ty.list_len(params) != 2 || self.ty.list_get(params, 1) != src {
            return Ok(None);
        }
        // Unresolved type, numeric or const variables anywhere in either payload
        // leave membership undecided. Writeback reports any remaining ambiguity.
        if self.is_err(src)
            || self.ty.ty_flags(src).has(TyFlags::HAS_INFER)
            || self.ty.ty_flags(dst).has(TyFlags::HAS_INFER)
        {
            return Ok(None);
        }
        Ok(Some((members, dst, src)))
    }

    fn diagnose_union_try(
        &mut self, expr: ExprId, dst: Ty, src: Ty, error: blaze_ty::union_ty::UnionError,
    ) -> Result<(), Stop> {
        use blaze_ty::union_ty::UnionError;
        use crate::diag::Because;

        let member = |ty: blaze_ty::Ty| Ty(ty.node().bits());
        let rule = |rule, says| Because::Reference { rule, says };
        let (expected, found, because) = match error {
            UnionError::AllocationRefused(cause) => return Err(table_alloc(cause).into()),
            UnionError::StepLimitExceeded => return Err(CheckError::Limit(Limit::Steps).into()),
            UnionError::TooManyMembers { count } => (
                dst, src, Because::Count { expected: u32::from(u16::MAX) + 1, got: crate::table_index(count)? },
            ),
            UnionError::DuplicateMember { key } => (
                dst, member(key), rule("union.duplicate-member", "Two union members are identical after lifetime erasure."),
            ),
            UnionError::ParamOverlap { lhs, rhs } => (
                member(lhs), member(rhs), rule("union.param-overlap", "These union members may instantiate to the same type."),
            ),
            UnionError::NotSubset { missing_member } => (
                dst, member(missing_member), rule("union.not-subset", "The destination error union lacks this source member."),
            ),
            UnionError::RefCannotWiden => (
                dst, src, rule("union.ref-cannot-widen", "A union cannot be widened through a reference."),
            ),
            UnionError::UnknownMember { key } => (
                dst, member(key), rule("union.unknown-member", "This type is not a member of the union."),
            ),
            UnionError::RedundantArm { key } => (
                dst, member(key), rule("union.redundant-arm", "An earlier arm already covers this union member."),
            ),
            UnionError::ImplForbidden => (
                dst, src, rule("union.impl-forbidden", "User-defined implementations on union types are forbidden."),
            ),
            UnionError::NoImplicitUnion { lhs, rhs } => (
                member(lhs), member(rhs), rule("union.no-implicit-union", "Branches of different types require an explicit union."),
            ),
        };
        self.diag(DiagCode::Mismatch, At::Expr(expr), About::types(expected, found));
        if let Some(diag) = self.diags.last_mut() {
            diag.because = Some(because);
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
            2.. => Ok(Flow::Done(self.common.bool_)),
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
            3.. => {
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

    /// Mark generated union conversions before checking the return expression.
    /// Only const discharge skips the call and checks just its residual local.
    fn prepare_residual(&mut self, e: ExprId, arm: u32) -> Result<Option<ExprId>, Stop> {
        let Some(site) = super::const_try::detect_desugared_try_match(&self.body, e) else {
            return Ok(None);
        };
        // Nested closures and async blocks have their own return sites.
        if arm != site.break_arm {
            return Ok(None);
        }
        let malformed = CheckError::Malformed(Malformed::Expr(site.residual_call));
        let crate::body::Expr::Call { callee, .. } = self.body.expr(site.residual_call)? else {
            return Err(malformed.into());
        };
        let residual = site.residual_operand(&self.body).ok_or(malformed)?;
        let operand = self.checked_expr_ty(site.operand)?;
        let discharge = self.body.package_edition().is_blaze()
            && (self.const_block_depth != 0 || (self.ret_sites.len() == 1 && self.owner_discharges_const_try()?));
        if !discharge {
            let Some(&ret) = self.ret_sites.last() else { return Ok(None) };
            // The closure tail can determine the output after the generated return.
            // Keep its inference variable even if an earlier arm provides a hint.
            let output = self.checked_coerce_site(ret)?.expected;
            let target = self.ty.shallow_resolve(output);
            let operand = self.ty.shallow_resolve(operand);
            let mut pending = self.is_ty_var(operand) || self.is_ty_var(target);
            if let TyView::Adt(_, to) = self.view(target) {
                if self.ty.list_len(to) == 2 {
                    let dst = self.ty.shallow_resolve(self.ty.list_get(to, 1));
                    pending |= self.is_ty_var(dst) || matches!(self.view(dst), TyView::Union(_));
                }
            }
            if pending {
                self.pending_union_try = Some((callee, PendingTry { expr: e, operand, output }));
            }
            return Ok(None);
        }
        let is_option = if let TyView::Adt(k, _) = self.view(operand) {
            matches!(self.try_kind(k)?, Some(TryFamily::Option))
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
                    let mut narrow = self.match_narrow.pop().ok_or(CheckError::Malformed(Malformed::Pat(prev_arm.pat)))?;
                    // An untyped binding preserves the union column. Once only one
                    // member remains its subpattern instead describes that payload.
                    let mut root = prev_arm.pat;
                    if narrow.remaining.len() > 1 {
                        let mut fuel = self.body.pats.len();
                        while let Pat::Bind { ty: None, sub: Some(inner), .. } = self.body.pat(root)? {
                            fuel = fuel.checked_sub(1).ok_or(CheckError::Malformed(Malformed::Pat(root)))?;
                            root = inner;
                        }
                    }
                    let alternatives = if let Pat::Or { alts } = self.body.pat(root)? {
                        self.body.pat_list(alts)?
                    } else {
                        core::slice::from_ref(&root)
                    };
                    let guarded = prev_arm.guard.is_some();
                    let mut redundant = None;
                    let mut all_typed = true;
                    for &p in alternatives {
                        let pat = self.body.pat(p)?;
                        let pattern = match pat {
                            Pat::Bind { ty: None, sub: Some(sub), .. } if !self.irrefutable_payload(sub, &mut narrow.steps)? => None,
                            Pat::Wild | Pat::Bind { ty: None, .. } => {
                                all_typed = false;
                                Some(UnionPat::Residual)
                            }
                            Pat::Bind { ty: Some(_), .. } => self.indexed_union_pat(p, Some(narrow.orig_members))?,
                            Pat::Missing | Pat::Or { .. }
                            | Pat::Tuple { .. } | Pat::Ref { .. } | Pat::Lit(_) | Pat::NegLit(_)
                            | Pat::Path(_) | Pat::TupleStruct { .. } | Pat::Struct { .. }
                            | Pat::Record { .. } | Pat::Slice { .. } | Pat::Range { .. }
                            | Pat::Regex { .. } => None,
                        };
                        let Some(pattern) = pattern else {
                            all_typed = false;
                            continue;
                        };
                        if let (UnionPat::Variant(tag), Pat::Bind { sub: Some(sub), .. }) = (pattern, pat) {
                            if !guarded && narrow.remaining.contains(tag)
                                // Check a range together with the previous rows, even if it
                                // might cover the domain by itself.
                                && (matches!(self.body.pat(sub)?, Pat::Range { .. })
                                    || !self.irrefutable_payload(sub, &mut narrow.steps)?)
                            {
                                // Alternatives and separate arms contribute rows to the same
                                // member's matrix. A guard can fail even for a matching row.
                                let (roots, coverage) = narrow.payloads.try_get_or_insert_with(&tag, |&key| {
                                    (key, (blaze_own::Vec::new_in(self.alloc), super::match_exhaust::PayloadCoverage::new(self.alloc)))
                                }).map_err(table_alloc)?;
                                roots.try_push(sub).map_err(|r| table_alloc(r.why))?;
                                let member = self.ty.list_get(narrow.orig_members, tag);
                                if !self.payloads_may_cover(sub, member, coverage, roots.len())?
                                    || !self.payloads_cover_type(roots.as_slice(), member, &mut narrow.steps)?
                                {
                                    all_typed = false;
                                    continue;
                                }
                            }
                        }
                        let bound = super::union_try::check_union_match_narrowing(&mut narrow.remaining, pattern, guarded);
                        if bound.is_none() && redundant.is_none() {
                            redundant = Some(match pattern {
                                UnionPat::Variant(tag) => self.ty.list_get(narrow.orig_members, tag),
                                UnionPat::Residual => f.t,
                            });
                        }
                    }
                    self.match_narrow.try_push(narrow).map_err(|r| table_alloc(r.why))?;
                    if let Some(ty) = redundant {
                        if all_typed || alternatives.len() == 1 {
                            self.diag(DiagCode::RedundantPattern, At::Pat(prev_arm.pat), About::found(ty));
                        }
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
                    if let Some(residual) = self.prepare_residual(e, f.a)? {
                        self.push_expr(residual, Expectation::None, Then::Nothing)?;
                        return Ok(Flow::Wait);
                    }
                }
                self.push_expr(arm.body, f.expect, Then::CoerceMany(f.b))?;
                Ok(Flow::Wait)
            }
            4.. => {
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
                    let remaining = super::union_try::UnionRemaining::new(n, self.alloc).map_err(table_alloc)?;
                    let payloads = blaze_hash::HashMap::new_in(self.alloc);
                    self.match_narrow.try_push(MatchNarrow { orig_members, remaining, payloads, steps: 0, peeled_mode })
                        .map_err(|r| table_alloc(r.why))?;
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
            let narrowing = f.c & 4 != 0 && matches!(self.body.pat(arm.pat)?, Pat::Wild | Pat::Bind { ty: None, .. });
            if let (true, Some(narrow)) = (narrowing, self.match_narrow.last()) {
                let orig_members = narrow.orig_members;
                let rem_len = narrow.remaining.len();
                let mode = narrow.peeled_mode;
                if rem_len < idx(self.ty.list_len(orig_members)) {
                    let pattern = narrow.remaining.residual_pattern();
                    let bound = match pattern {
                        None => self.common.never,
                        Some(UnionPat::Variant(tag)) => self.ty.list_get(orig_members, tag),
                        Some(UnionPat::Residual) => {
                            let mut rem_tys = crate::scratch_vec::<Ty>(self.alloc);
                            with alloc = self.alloc { rem_tys.try_reserve(rem_len.min(MAX_INITIAL_CAPACITY)) }.map_err(table_alloc)?;
                            for tag in narrow.remaining.tags() {
                                with alloc = self.alloc { rem_tys.try_push(self.ty.list_get(orig_members, tag)) }.map_err(|r| table_alloc(r.why))?;
                            }
                            let list = self.mk_list(&rem_tys)?;
                            self.mk(TyView::Union(list))?
                        }
                    };
                    if let Some(kind) = pattern {
                        self.union_pats.try_push((arm.pat, kind)).map_err(|r| table_alloc(r.why))?;
                    }
                    self.push_pat(arm.pat, bound, mode)?;
                    return Ok(Flow::Wait);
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
fn ok_or_and_option_require_their_own_try_impl_in_either_result_order() -> Result<(), Stop> {
    use crate::fixture::{Bb, Fx};
    use crate::infer::InferCtx;
    use crate::machine::Plant;
    use crate::world::Reads;

    for reversed in [false, true] {
        for result_has_try in [false, true] {
            let mut world = Fx::new();
            let fx = &mut world;
            let (t, e) = (fx.param(0), fx.param(1));
            let (result, _) = if reversed {
                fx.enum_("Result", 2, &[("Err", &[e]), ("Ok", &[t])])
            } else {
                fx.enum_("Result", 2, &[("Ok", &[t]), ("Err", &[e])])
            };
            let option = fx.option_with_ok_or(result, None);
            let tr = fx.tr("Try", 1, Default::default(), &[]);
            let branch = fx.trait_fn(tr, "branch", true, &[t], t);
            fx.lang_def(LangItem::TryTraitBranch, Def::Fn(branch));
            // Only one of the two registered types implements Try.
            if result_has_try {
                let res = fx.adt(result, &[t, e]);
                fx.imp("impl<T, E> Try for Result<T, E>", 2, res, Some((tr, &[])), &[], Default::default());
            } else {
                let opt = fx.adt(option, &[t]);
                fx.imp("impl<T> Try for Option<T>", 1, opt, Some((tr, &[])), &[], Default::default());
            }
            fx.finish();
            let mut b = Bb::new();
            let root = b.block(&[], None);
            let alloc = blaze_own::testing::heap().alloc();
            let mut ctx = InferCtx::new_in(alloc);
            let reads = Reads::new_in(&*fx, alloc);
            let mut machine = crate::machine_boxed(b.view(branch, root), reads, &mut ctx, Plant::None, alloc)?;
            let carriers = (machine.try_kind(result)?, machine.try_kind(option)?);
            if result_has_try {
                assert!(matches!(carriers, (Some(TryFamily::CoreResult), None)));
            } else {
                assert!(matches!(carriers, (None, Some(TryFamily::Option))));
            }
        }
    }
    Ok(())
}

#[test]
fn const_try_distinguishes_registered_types_from_variant_lookalikes() -> Result<(), Stop> {
    use crate::fixture::{Bb, rung_7c_without};
    use crate::infer::InferCtx;
    use crate::machine::Plant;
    use crate::world::Reads;

    for item in [LangItem::OptionSome, LangItem::OptionNone] {
        let (mut world, items) = rung_7c_without(Some(item));
        let fx = &mut world;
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

#[cfg(test)]
mod union_tests {
    use blaze_zir::body::{Cfg, CfgAnswer, lower_signature_with_extensions};
    use crate::fixture::{Bb, Fx, rung_7c};
    use crate::{IntTy, Needs, Outcome, PNode, UintTy};

    struct Config;
    impl Cfg for Config {
        fn atom(&mut self, _: &str, _: Option<&str>) -> CfgAnswer {
            CfgAnswer::Need
        }
    }

    #[test]
    fn explicit_error_union_keeps_literal_positions() -> Result<(), &'static str> {
        use blaze_zir::body::FnResultError;
        let alloc = blaze_own::testing::heap().alloc();
        let edition = edition::PackageEdition {
            syntax: edition::Edition::Edition2024,
            blaze: Some(edition::BlazeEdition::Blaze2026_11),
        };
        let sig = lower_signature_with_extensions(
            "pub fn f() -> Result<i32, bool | 1u8 | char> {}",
            blaze_surface::Edition::E2024, edition.default_extensions(), &mut Config, alloc,
        ).map_err(|_| "signature")?;
        let view = sig.view();
        let FnResultError::ExplicitUnion { err, .. } = view.fn_result_error().map_err(|_| "result")?
            else { return Err("expected explicit union") };
        let mut types = crate::PortableTys::new_in(alloc);
        let union = types.lower_zir_union(
            &view,
            err,
            |types, id| {
                let name = view.text_at(view.type_range(id)?)?;
                assert!(matches!(name, "bool" | "char"));
                Ok(types.intern(if name == "bool" { PNode::Bool } else { PNode::Char })?)
            },
            |types, literal| {
                assert_eq!(literal.position, 1);
                assert_eq!(view.text_at(literal.range)?, "1u8");
                let byte = types.intern(PNode::Uint(UintTy::U8))?;
                Ok(types.pattern(byte, byte, 8, &[(1, 1)])?)
            },
        ).map_err(|_| "lower union")?;
        let types = types.view();
        let PNode::Union(list) = types.node(union).map_err(|_| "union")?
            else { return Err("expected portable union") };
        let [a, one, c] = types.list(list).map_err(|_| "members")?
            else { return Err("missing member") };
        assert_eq!(types.node(*a), Ok(PNode::Bool));
        assert!(matches!(types.node(*one), Ok(PNode::Pat(..))));
        assert_eq!(types.node(*c), Ok(PNode::Char));
        Ok(())
    }

    #[test]
    fn public_and_private_result_holes_collect_both_question_marks() -> Result<(), &'static str> {
        check_result_holes(Some(edition::BlazeEdition::Blaze2026_11), RESULT_SIGNATURES)
    }

    #[test]
    fn legacy_result_holes_require_a_verified_private_signature() -> Result<(), &'static str> {
        check_result_holes(None, RESULT_SIGNATURES)
    }

    enum Legacy {
        Infer,
        RefuseSignature,
        RequireAnnotations,
    }

    const RESULT_SIGNATURES: &[(&str, Legacy)] = &[
        ("fn f() -> Result<i32, _> {}", Legacy::Infer),
        ("pub fn f() -> Result<i32, _> {}", Legacy::RefuseSignature),
    ];

    // ZIR lowers one item. The fixture's resolved output models `use Result as R;`.
    #[test]
    fn legacy_private_renamed_result_infers_union() -> Result<(), &'static str> {
        check_result_holes(None, &[("fn f() -> R<i32, _> {}", Legacy::Infer)])
    }

    #[test]
    fn legacy_public_renamed_result_requires_annotations() -> Result<(), &'static str> {
        check_result_holes(None, &[("pub fn f() -> R<i32, _> {}", Legacy::RequireAnnotations)])
    }

    fn check_result_holes(
        blaze: Option<edition::BlazeEdition>,
        signatures: &[(&str, Legacy)],
    ) -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let (mut fx, items) = rung_7c();
        let i = fx.ty(PNode::Int(IntTy::I32));
        let a_key = fx.tuple_strukt("ErrA", 0, &[i]);
        let b_key = fx.tuple_strukt("ErrB", 0, &[i]);
        let a = fx.adt(a_key, &[]);
        let b = fx.adt(b_key, &[]);
        for (name, error) in [("first", a), ("second", b)] {
            let output = fx.adt(items.result, &[i, error]);
            fx.func(name, 0, &[], output, Default::default());
        }
        let hole = fx.ty(PNode::Infer);
        let output = fx.adt(items.result, &[i, hole]);
        let owner = fx.func("f", 0, &[], output, Default::default());
        fx.finish();

        let mut builder = Bb::new();
        builder.body_edition(crate::Edition::E2024);
        builder.blaze_edition(blaze);
        let first = builder.path(&["first"]);
        let lhs = builder.call(first, &[]);
        let first_site = builder.try_op(lhs);
        let stmt = builder.semi(first_site);
        let second = builder.path(&["second"]);
        let rhs = builder.call(second, &[]);
        let second_site = builder.try_op(rhs);
        let ok = builder.path(&["Ok"]);
        let tail = builder.call(ok, &[second_site]);
        let root = builder.block(&[stmt], Some(tail));
        let body = builder.view(owner, root);
        let hints = Needs::new_in(alloc);
        for (source, legacy) in signatures {
            let signature = lower_signature_with_extensions(
                source, blaze_surface::Edition::E2024, body.package_edition().default_extensions(),
                &mut Config, alloc,
            ).map_err(|_| "signature lowering")?;
            let view = signature.view();
            if blaze.is_none() && matches!(legacy, Legacy::RefuseSignature) {
                assert!(matches!(body.check_with_zir_signature(&view, &fx, &hints, alloc),
                    Err(crate::zir::ZirTypeckError::Typeck(crate::zir::Refused::Form { .. }))));
                let mut ctx = crate::InferCtx::new_in(alloc);
                let (outcome, report) = crate::check_with_extras(
                    &body, &fx, &mut ctx, &hints, crate::CheckExtras::default(), alloc,
                ).map_err(|_| "legacy check")?;
                let _report = crate::zir::Guarded::new(report, alloc);
                let Outcome::Done(legacy) = outcome else { return Err("missing legacy facts") };
                assert!(legacy.diags.iter().any(|d| d.code == crate::diag::DiagCode::AnnotationsNeeded));
                assert!(legacy.inferred_output.is_none());
                continue;
            }
            let Outcome::Done(checked) = body.check_with_zir_signature(&view, &fx, &hints, alloc)
                .map_err(|_| "signature check")? else { return Err("missing facts") };
            if blaze.is_none() && matches!(legacy, Legacy::RequireAnnotations) {
                assert!(checked.diags.iter().any(|d| d.code == crate::diag::DiagCode::AnnotationsNeeded));
                assert!(checked.inferred_output.is_none());
                continue;
            }
            assert!(checked.diags.is_empty(), "{:?}", checked.diags);
            let types = checked.types.view();
            let output = checked.inferred_output.ok_or("missing inferred output")?;
            let PNode::Adt(key, args) = types.node(output).map_err(|_| "output")? else {
                return Err("expected Result");
            };
            assert_eq!(key, items.result);
            let [ok, err] = types.list(args).map_err(|_| "arguments")? else { return Err("arity") };
            assert_eq!(types.node(*ok), Ok(PNode::Int(IntTy::I32)));
            let PNode::Union(list) = types.node(*err).map_err(|_| "error")? else {
                return Err("expected inferred union");
            };
            let members = types.list(list).map_err(|_| "error alternatives")?;
            assert_eq!(members.len(), 2);
            for expected in [a_key, b_key] {
                assert!(members.iter().any(|&m| matches!(types.node(m), Ok(PNode::Adt(k, _)) if k == expected)));
            }
        }
        Ok(())
    }

    #[test]
    fn machine_flattens_substituted_error_parameters() -> Result<(), crate::Stop> {
        use crate::machine::{Lower, Plant};
        use crate::{Cause, ItemKey, Reads, TyView};
        let alloc = blaze_own::testing::heap().alloc();
        let fx = Fx::new();
        let mut builder = Bb::new();
        let root = builder.bool();
        let mut cx = crate::InferCtx::new_in(alloc);
        let mut machine = crate::machine_boxed(
            builder.view(ItemKey(42), root), Reads::new_in(&fx, alloc), &mut cx, Plant::None, alloc,
        )?;
        let mut types = crate::PortableTys::new_in(alloc);
        let e = types.intern(PNode::Param(0))?;
        let c = types.intern(PNode::Char)?;
        let list = types.intern_list(&[e, c])?;
        let template = types.intern(PNode::Union(list))?;
        let (byte, character) = (machine.common.u8_, machine.common.char_);
        let pair = machine.mk_list(&[byte, character])?;
        let union = machine.mk(TyView::Union(pair))?;
        for (argument, expected) in [(byte, union), (union, union), (character, character)] {
            let args = machine.mk_list(&[argument])?;
            assert_eq!(machine.lower(types.view(), template, Lower::Args(args), Cause::Body)?, expected);
        }

        // Both tuples exist before inference binds their differing element.
        let variable = machine.fresh()?;
        let inferred = machine.mk_list(&[variable])?;
        let concrete = machine.mk_list(&[character])?;
        let pending = machine.mk(TyView::Tuple(inferred))?;
        let resolved = machine.mk(TyView::Tuple(concrete))?;
        let alternatives = machine.mk_list(&[pending, resolved])?;
        assert!(machine.unify(variable, character)?);
        assert_eq!(machine.lower_union_members(alternatives)?, resolved);
        Ok(())
    }

    #[test]
    fn union_local_field_and_return_share_one_value_type() -> Result<(), crate::CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut fx = Fx::new();
        let a = fx.ty(PNode::Bool);
        let b = fx.ty(PNode::Char);
        let c = fx.u8();
        let list = fx.list(&[a, b, c]);
        let union = fx.ty(PNode::Union(list));
        fx.strukt("Holder", 0, &[("value", union)]);
        let owner = fx.func("f", 0, &[a], union, Default::default());
        fx.finish();

        let mut builder = Bb::new();
        let members = [builder.ty(PNode::Bool), builder.ty(PNode::Char), builder.ty(PNode::Uint(UintTy::U8))];
        let list = builder.t.intern_list(&members)?;
        let annotation = builder.ty(PNode::Union(list));
        let input = builder.param("input");
        let init = builder.local(input);
        let binding = builder.bind("value");
        let stmt = builder.let_(binding, Some(annotation), init);
        let value = builder.local(binding);
        let holder = builder.struct_lit(&["Holder"], &[("value", value)], None);
        let field = builder.field_expr(holder, "value");
        let root = builder.block(&[stmt], Some(field));
        let checked = crate::check_body(&builder.view(owner, root), &fx, &Needs::new_in(alloc), alloc)?;
        let Outcome::Done(checked) = checked else { panic!("missing fixture facts") };
        assert!(checked.diags.is_empty(), "{:?}", checked.diags);
        assert!(checked.inferred_output.is_none());
        for expr in [value, field, root] {
            let ty = checked.expr_ty.get(crate::u32_to_usize(expr.0)).copied();
            assert!(matches!(ty.map(|t| checked.types.view().node(t)), Some(Ok(PNode::Union(l))) if l.len == 3));
        }
        Ok(())
    }
}
