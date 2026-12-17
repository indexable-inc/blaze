//! Closures: the signature from the expectation, the body checked in place, captures after.
//!
//! Follows rustc_hir_typeck/src/closure.rs (`check_expr_closure`, `deduce_closure_signature`,
//! `deduce_sig_from_projection`, `sig_of_closure_with_expectation`,
//! `sig_of_closure_no_expectation`) and upvar.rs (`closure_analyze`, the capture kinds); Relax
//! maps them in typeck/closure.rs.
//!
//! The expected signature comes from an expected fn pointer, or, when the expected type is a
//! variable, from the pending `Fn*` obligation on it and its `FnOnce::Output` projection (the
//! reason a call checks its closure arguments last, after a selection). A parameter's type is
//! the written one (unified with the expected one when the arity matches), else the expected
//! one, else a fresh variable; likewise the return type. The body is checked at once, in the
//! same inference context, as its own return site; its divergence does not leak out. After the
//! selection that follows the walk (`closure_analyze` in rustc's end sequence), each closure's
//! captures are found: every local it uses that it does not bind, by mutable reference when
//! assigned or mutably borrowed, by shared reference otherwise.
//!
//! What is captured is the captured PLACES (capture_places.rs, RFC 2229): each owner's places
//! decide its whole-binding rows (`Checked::captures`, one per captured binding in its
//! strongest mode, what the layout still holds), its kind, and the environment tuple the
//! solver reads (`closure_upvars`). Where the places are a gap, the walk below
//! (`visit_for_captures`, `whole_capture_witness`) still files the rows and proves what it can
//! from whole-binding uses alone.
//!
//! An `async` closure returns a future of its body per call (`open_async_closure`; the future
//! itself is rules/coroutine.rs's).

use blaze_own::{Alloc, cap::Vec};

use crate::body::{BinOp, Capture, Expr, Pat, Stmt, UnOp};
use crate::columns::{CaptureKind, SigFrom, SupertraitOrigin, UsingPassMode};
use crate::diag::At;
use crate::error::{CheckError, Limit, Malformed, Stop, table_alloc};
use crate::ids::{ExprId, FnPtrHeader, ItemKey, LangItem, List, Mutbl, Name, PatId};
use crate::machine::{Expectation, Flow, Frame, Lower, Machine, PendingClosure, Then};
use crate::portable::{PNode, PTy, PTys};
use crate::ty::{Cause, ClosureKind, Goal, Obligation, Ty, TyList, TyView, TypeCtx, Var, VarKind};
use crate::world::{PClause, World};

/// A capture walk's usage: the expression's value is taken (moved, or copied when `Copy`).
pub(super) const USE_MOVE: u8 = 2;

/// Generation-stamped `PatId` set with `O(1)` clear across closures/owners (eliminating
/// `O(C * P)` per-closure `Vec<bool>` resets in closure capture analysis and coroutine witnesses).
pub(crate) struct PatEpochSet<'a> {
    epochs: blaze_hash::HashMap<PatId, u32, Alloc<'a>>,
    len: usize,
    epoch: u32,
}

impl<'a> PatEpochSet<'a> {
    pub(crate) fn new_in(len: usize, alloc: Alloc<'a>) -> Self {
        Self { epochs: blaze_hash::HashMap::new_in(alloc), len, epoch: 1 }
    }

    #[inline]
    pub(crate) fn clear(&mut self) {
        if self.epoch == u32::MAX {
            self.epochs.clear();
            self.epoch = 1;
        } else {
            self.epoch += 1;
        }
    }

    #[inline]
    pub(crate) fn insert(&mut self, p: PatId) {
        let _ = self.insert_checked(p);
    }

    #[inline]
    pub(crate) fn insert_checked(&mut self, p: PatId) -> bool {
        if p.ix() < self.len {
            let _ = self.epochs.insert(p, self.epoch);
            true
        } else {
            false
        }
    }

    #[inline]
    pub(crate) fn contains(&self, p: PatId) -> bool {
        self.epochs.get(&p) == Some(&self.epoch)
    }

    #[inline]
    pub(crate) fn contains_or_oob(&self, p: PatId) -> bool {
        p.ix() >= self.len || self.contains(p)
    }
}

/// Rows already computed for an inner owner. Only a proven whole-place
/// capture can establish a whole-place capture in its parent.
struct InnerCaptures {
    rows: core::ops::Range<usize>,
    whole: bool,
}

/// A callable trait's method and return projection. A synchronous call projects
/// `FnOnce::Output`. An async call returns the future for its receiver's capture mode.
pub(super) struct CallMethod {
    pub(super) trait_: LangItem,
    pub(super) method: &'static str,
    pub(super) borrow: Option<Mutbl>,
    pub(super) owner: LangItem,
    pub(super) result: &'static str,
}

pub(super) const CALL_METHODS: [CallMethod; 6] = {
    use LangItem::{AsyncFn, AsyncFnMut, AsyncFnOnce, Fn, FnMut, FnOnce};
    [
        CallMethod { trait_: Fn, method: "call", borrow: Some(Mutbl::Not), owner: FnOnce, result: "Output" },
        CallMethod { trait_: FnMut, method: "call_mut", borrow: Some(Mutbl::Mut), owner: FnOnce, result: "Output" },
        CallMethod { trait_: FnOnce, method: "call_once", borrow: None, owner: FnOnce, result: "Output" },
        CallMethod { trait_: AsyncFn, method: "async_call", borrow: Some(Mutbl::Not), owner: AsyncFnMut, result: "CallRefFuture" },
        CallMethod { trait_: AsyncFnMut, method: "async_call_mut", borrow: Some(Mutbl::Mut), owner: AsyncFnMut, result: "CallRefFuture" },
        CallMethod { trait_: AsyncFnOnce, method: "async_call_once", borrow: None, owner: AsyncFnOnce, result: "CallOnceFuture" },
    ]
};

/// Where a pending obligation's expectation came from (D148, [`SigFrom`]): a clause of a use
/// when a declared bound filed it (`Cause::Clause`), with the output's clause when the output's
/// projection was filed by the same use; any other cause is an obligation the body made itself
/// (a call of a value of unknown type), which no head's column describes: every region is the
/// maker's (`Inferred`).
fn sig_from_causes(inputs: Cause, output: Option<Cause>) -> SigFrom {
    match inputs {
        Cause::Clause { expr, nth } if nth != u32::MAX => SigFrom::Clause {
            expr,
            nth,
            output: match output {
                Some(Cause::Clause { expr: at, nth: k }) if at == expr && k != u32::MAX => Some(k),
                Some(_) | None => None,
            },
            output_trait: None,
        },
        Cause::Expr(_) | Cause::Pat(_) | Cause::Body | Cause::Clause { .. } | Cause::Written(_) => SigFrom::Inferred,
    }
}

/// A `Fn*` supertrait found during closure-hint elaboration, with its declaring trait, substituted
/// args, raw argument tuple node, origin, and occurrence index among `Self`-bounded clauses for
/// that `Fn*` trait (for resolving its `nth` clause column in `Predicates(owner)` /
/// `HeadRegions::clauses(owner)`).
#[derive(Clone, Copy)]
struct SupertraitFn {
    inputs: TyList,
    kind: ClosureKind,
    origin: SupertraitOrigin,
    owner: ItemKey,
    owner_args: TyList,
    fn_trait: ItemKey,
    occ: u32,
    arg_pt: PTy,
}

/// An `<Self as FnOnce<Args>>::Output = term` projection found during supertrait elaboration.
#[derive(Clone, Copy)]
struct SupertraitOut {
    ty: Ty,
    owner: ItemKey,
    owner_args: TyList,
    occ: u32,
    term_pt: PTy,
}

/// Which `Self`-bounded clause of a trait's `Predicates` to locate by occurrence index.
#[derive(Clone, Copy)]
enum TraitClauseTarget {
    Trait { super_trait: ItemKey, occ: u32 },
    Projection { proj_trait: ItemKey, name: Name, occ: u32 },
}

/// An expected closure signature: the inputs, the output if known, where it came from, and
/// any callable kind hinted by an enclosing trait bound.
#[derive(Clone, Copy)]
struct Expected {
    inputs: TyList,
    output: Option<Ty>,
    from: SigFrom,
    kind: Option<crate::ty::ClosureKind>,
}

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// The expected signature: inputs, and the output if known, and where it came from.
    fn deduce_sig(&mut self, closure_expr: ExprId, ex: Expectation) -> Result<Option<Expected>, Stop> {
        let Some(t) = ex.to_option() else { return Ok(None) };
        let t = self.ty.shallow_resolve(t);
        let expected = self.view(t);
        if let TyView::FnPtr(l, _) = expected {
            let (inputs, output) = self.fn_ptr_sig(l)?;
            return Ok(Some(Expected { inputs, output: Some(output), from: SigFrom::FnPtr, kind: None }));
        }
        if !matches!(expected, TyView::Infer(Var { kind: VarKind::Ty, .. }) | TyView::Dynamic(_)) {
            return Ok(None);
        }
        let (Some(fn_), Some(fn_mut), Some(fn_once)) =
            (self.lang(LangItem::Fn)?, self.lang(LangItem::FnMut)?, self.lang(LangItem::FnOnce)?)
        else {
            return Ok(None);
        };
        let traits = [fn_, fn_mut, fn_once];
        if let TyView::Dynamic(rows) = expected {
            self.object_closure_sig(closure_expr, t, rows, traits, fn_once)
        } else {
            self.infer_closure_hint(t, traits, Name::of("Output"))
        }
    }

    /// `AsyncFnOnce<Args>::Output` is the output of the *future* returned by
    /// the call. Its arguments still describe the closure's own parameters.
    fn async_callable_hint(&mut self, ex: Expectation) -> Result<Option<Expected>, Stop> {
        let Some(t) = ex.to_option() else { return Ok(None) };
        let t = self.ty.shallow_resolve(t);
        if !matches!(self.view(t), TyView::Infer(Var { kind: VarKind::Ty, .. })) {
            return Ok(None);
        }
        let Some(once) = self.lang(LangItem::AsyncFnOnce)? else { return Ok(None) };
        let shared = self.lang(LangItem::AsyncFn)?;
        let mutable = self.lang(LangItem::AsyncFnMut)?;
        // Absent lang items cannot have a matching obligation. Include the
        // available members even in a world declaring just AsyncFnOnce.
        let fn_traits = [shared.unwrap_or(once), mutable.unwrap_or(once), once];
        Ok(self.infer_closure_hint(t, fn_traits, Name::of("Output"))?.map(|mut exp| {
            exp.kind = exp.kind.map(|raw_kind| match raw_kind {
                ClosureKind::Fn if shared.is_some() => ClosureKind::Fn,
                ClosureKind::FnMut if mutable.is_some() => ClosureKind::FnMut,
                ClosureKind::Fn | ClosureKind::FnMut | ClosureKind::FnOnce => ClosureKind::FnOnce,
            });
            exp
        }))
    }

    /// Deduces a closure signature for inference variable `var` from pending obligations: first
    /// direct `Fn*` / `AsyncFn*` obligations (`TypeCtx::closure_hint`), then supertraits of
    /// other pending trait obligations on `var` (rustc `deduce_closure_signature_from_predicates`:
    /// e.g. `trait ReadinessCheck: Fn() -> Pin<Box<dyn Future<Output = bool> + Send>>`).
    fn infer_closure_hint(
        &mut self,
        var: Ty,
        fn_traits: [ItemKey; 3],
        output: Name,
    ) -> Result<Option<Expected>, Stop> {
        let [_, _, once_trait] = fn_traits;
        match self.ty.closure_hint(var, fn_traits, output)? {
            Some(((inputs, ic, kind), Some((o, oc)))) => Ok(Some(Expected {
                inputs,
                output: Some(o),
                from: sig_from_causes(ic, Some(oc)),
                kind: Some(kind),
            })),
            Some(((inputs, ic, kind), None)) => {
                let mut seeds = crate::scratch_vec(self.alloc);
                let mut direct_projs = crate::scratch_vec(self.alloc);
                self.pending_var_goals(var, fn_traits, output, &mut seeds, &mut direct_projs)?;
                let (_, elab_out) = if seeds.is_empty() {
                    (None, None)
                } else {
                    self.elaborate_fn_supertraits(&seeds, fn_traits, output, Some(inputs))?
                };
                let from = match (sig_from_causes(ic, None), elab_out) {
                    (SigFrom::Clause { expr, nth, .. }, Some(o)) => {
                        let out_nth = self.trait_clause_nth(
                            o.owner,
                            TraitClauseTarget::Projection { proj_trait: once_trait, name: output, occ: o.occ },
                        )?;
                        if out_nth.is_some() {
                            self.record_supertrait_selections(expr, o.owner, o.owner_args, o.term_pt)?;
                        }
                        SigFrom::Clause {
                            expr,
                            nth,
                            output: out_nth,
                            output_trait: out_nth.map(|_| o.owner),
                        }
                    }
                    (other, _) => other,
                };
                Ok(Some(Expected {
                    inputs,
                    output: elab_out.map(|o| o.ty),
                    from,
                    kind: Some(kind),
                }))
            }
            None => {
                let mut seeds = crate::scratch_vec(self.alloc);
                let mut direct_projs = crate::scratch_vec(self.alloc);
                self.pending_var_goals(var, fn_traits, output, &mut seeds, &mut direct_projs)?;
                if seeds.is_empty() {
                    return Ok(None);
                }
                let (found_fn, elab_out) = self.elaborate_fn_supertraits(&seeds, fn_traits, output, None)?;
                let Some(sfn) = found_fn else {
                    return Ok(None);
                };
                let (out, out_prov) = match elab_out {
                    Some(o) => (Some(o.ty), Some(o)),
                    None => (self.matching_proj_output(&direct_projs, sfn.inputs)?, None),
                };
                let from = self.supertrait_sig_from(sfn, out_prov, once_trait, output, SigFrom::Inferred)?;
                Ok(Some(Expected {
                    inputs: sfn.inputs,
                    output: out,
                    from,
                    kind: Some(sfn.kind),
                }))
            }
        }
    }

    /// Resolves `SigFrom::Supertrait` provenance (the declaring trait's clause indices in
    /// `Predicates(owner)` / `HeadRegions::clauses(owner)`) so flow lowering preserves higher-ranked
    /// `for<'a>` lifetimes from supertrait bounds (e.g. `trait ForAll: for<'a> Fn(&'a T) -> &'a T`).
    /// Falls back to `fallback` when the trait's predicates do not list the clause (e.g. synthetic
    /// unit-test fixtures).
    fn supertrait_sig_from(
        &mut self,
        sfn: SupertraitFn,
        out_prov: Option<SupertraitOut>,
        once_trait: ItemKey,
        output_name: Name,
        fallback: SigFrom,
    ) -> Result<SigFrom, Stop> {
        let Some(nth) = self.trait_clause_nth(
            sfn.owner,
            TraitClauseTarget::Trait { super_trait: sfn.fn_trait, occ: sfn.occ },
        )? else {
            return Ok(fallback);
        };
        let output = match out_prov {
            Some(o) => self
                .trait_clause_nth(
                    o.owner,
                    TraitClauseTarget::Projection { proj_trait: once_trait, name: output_name, occ: o.occ },
                )?
                .map(|on| (o.owner, on)),
            None => None,
        };
        match sfn.origin {
            SupertraitOrigin::Clause { expr, .. } | SupertraitOrigin::Object { expr } => {
                self.record_supertrait_selections(expr, sfn.owner, sfn.owner_args, sfn.arg_pt)?;
                if let Some(o) = out_prov {
                    self.record_supertrait_selections(expr, o.owner, o.owner_args, o.term_pt)?;
                }
            }
            SupertraitOrigin::Other => {}
        }
        Ok(SigFrom::Supertrait { origin: sfn.origin, trait_: sfn.owner, nth, output })
    }

    /// Records the declaring supertrait's substituted arguments and any `PNode::Alias` projections
    /// inside its signature type `root` at `expr` into `self.projected`, so writeback's
    /// `Checked::selected` carries both the supertrait's type-parameter substitution and the
    /// selected impl for any GAT / associated-type projection (e.g. `A::Item<'a>`).
    fn record_supertrait_selections(
        &mut self,
        expr: ExprId,
        owner: ItemKey,
        owner_args: TyList,
        root: PTy,
    ) -> Result<(), Stop> {
        self.projected.try_push((expr, owner, None, owner_args)).map_err(|r| table_alloc(r.why))?;
        let Some(def) = self.reads.trait_def(owner)? else {
            return Ok(());
        };
        self.record_aliases_in(expr, def.types, root, owner_args)
    }

    /// Walks `root` in `types` and records each `PNode::Alias { trait_, name, args }` lowered
    /// under `cur_args` into `self.projected` at `expr`. Deduplicates DAG-shared nodes and returns
    /// `Limit::Supertraits` if the walk exceeds `MAX_NODES`, never silently omitting selections.
    fn record_aliases_in(
        &mut self,
        expr: ExprId,
        types: PTys<'_>,
        root: PTy,
        cur_args: TyList,
    ) -> Result<(), Stop> {
        const MAX_NODES: usize = 256;
        let mut stack = crate::scratch_vec::<PTy>(self.alloc);
        let mut visited: blaze_hash::HashSet<PTy, Alloc<'a>> = blaze_hash::HashSet::new_in(self.alloc);
        with alloc = self.alloc { stack.try_push(root) }.map_err(|r| table_alloc(r.why))?;
        let mut steps = 0usize;
        while let Some(pt) = stack.pop() {
            if !visited.insert(pt) {
                continue;
            }
            steps += 1;
            if steps > MAX_NODES {
                return Err(CheckError::Limit(Limit::Supertraits).into());
            }
            let node = types.node(pt)?;
            // Bound pending edges separately: many arguments can share one type.
            let remaining = (MAX_NODES * MAX_NODES).saturating_sub(stack.len());
            super::async_fn::bounded_portable_children(types, node, &mut stack, remaining, Limit::Supertraits, self.alloc)?;
            if let PNode::Alias { trait_, name, args } = node {
                let mut lowered = crate::scratch_vec::<Ty>(self.alloc);
                for &a in types.list(args)? {
                    let value = self.lower(types, a, Lower::NormalizedArgs(cur_args), Cause::Body)?;
                    with alloc = self.alloc { lowered.try_push(value) }.map_err(|r| table_alloc(r.why))?;
                }
                let list = self.mk_list(&lowered)?;
                self.projected.try_push((expr, trait_, Some(name), list)).map_err(|r| table_alloc(r.why))?;
            }
        }
        Ok(())
    }

    /// Maps the `occ`-th `Self`-bounded (`Param(0)`) supertrait clause matching `target` to its
    /// index `nth` in `Predicates(owner)` (which matches `HeadRegions::clauses(owner)`).
    fn trait_clause_nth(&mut self, owner: ItemKey, target: TraitClauseTarget) -> Result<Option<u32>, Stop> {
        let preds = self.reads.predicates(owner)?;
        let mut seen = 0u32;
        for (nth, &clause) in preds.clauses.iter().enumerate() {
            let matches = match (target, clause) {
                (TraitClauseTarget::Trait { super_trait, .. }, PClause::Trait { trait_, args })
                    if trait_ == super_trait =>
                {
                    match preds.types.list(args)?.first() {
                        Some(&first) => preds.types.node(first)? == PNode::Param(0),
                        None => false,
                    }
                }
                (TraitClauseTarget::Projection { proj_trait, name, .. }, PClause::Projection { trait_, args, name: n, .. })
                    if trait_ == proj_trait && n == name =>
                {
                    match preds.types.list(args)?.first() {
                        Some(&first) => preds.types.node(first)? == PNode::Param(0),
                        None => false,
                    }
                }
                (TraitClauseTarget::Trait { .. } | TraitClauseTarget::Projection { .. },
                    PClause::Trait { .. } | PClause::Projection { .. } | PClause::Const { .. }
                    | PClause::TypeOutlives { .. } | PClause::RegionOutlives { .. }
                    | PClause::ForFields { .. } | PClause::RowLacks { .. }) => false,
            };
            if !matches {
                continue;
            }
            let want_occ = match target {
                TraitClauseTarget::Trait { occ, .. } | TraitClauseTarget::Projection { occ, .. } => occ,
            };
            if seen == want_occ {
                return Ok(Some(crate::table_index(nth)?));
            }
            seen = seen.checked_add(1).ok_or(CheckError::Limit(Limit::Table))?;
        }
        Ok(None)
    }

    /// Pending non-`Fn*`, non-`Sized` trait obligations whose self type resolves to `var`, plus
    /// any pending `<var as Once<..>>::Output` projection obligations (for bounds like
    /// `F: Sub<T, Output = R>` where `Sub<T>: Fn(T)`).
    fn pending_var_goals(
        &mut self,
        var: Ty,
        fn_traits: [ItemKey; 3],
        output: Name,
        seeds: &mut Vec<(ItemKey, TyList, SupertraitOrigin)>,
        projs: &mut Vec<(TyList, Ty)>,
    ) -> Result<(), Stop> {
        let sized = self.lang(LangItem::Sized)?;
        let [_, _, once_trait] = fn_traits;
        let mut obs = crate::scratch_vec::<Obligation>(self.alloc);
        self.ty.pending_obligations(&mut obs, self.alloc)?;
        for &ob in obs.iter() {
            match ob.goal {
                Goal::Trait { trait_, args }
                    if sized != Some(trait_)
                        && !fn_traits.contains(&trait_)
                        && self.ty.list_len(args) > 0
                        && self.ty.shallow_resolve(self.ty.list_get(args, 0)) == var =>
                {
                    let origin = match ob.cause {
                        Cause::Clause { expr, nth } if nth != u32::MAX => SupertraitOrigin::Clause { expr, nth },
                        Cause::Expr(_) | Cause::Pat(_) | Cause::Body | Cause::Clause { .. }
                        | Cause::Written(_) => SupertraitOrigin::Other,
                    };
                    with alloc = self.alloc { seeds.try_push((trait_, args, origin)) }.map_err(|r| table_alloc(r.why))?;
                }
                Goal::Projection { trait_, args, name, term }
                    if trait_ == once_trait
                        && name == output
                        && self.ty.list_len(args) == 2
                        && self.ty.shallow_resolve(self.ty.list_get(args, 0)) == var =>
                {
                    let tuple = self.ty.shallow_resolve(self.ty.list_get(args, 1));
                    if let TyView::Tuple(inputs) = self.view(tuple) {
                        with alloc = self.alloc { projs.try_push((inputs, term)) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
                Goal::Trait { .. } | Goal::Projection { .. } | Goal::WellFormed(_)
                | Goal::ConstHolds { .. } | Goal::ForFields { .. } => {}
            }
        }
        Ok(())
    }

    /// Transitive BFS elaboration of supertrait bounds on `Self` (`Param(0)`) starting from
    /// `seeds` (`(trait_, full_args_with_self, origin)`), bounded (`Limit::Supertraits`) and
    /// cycle-guarded. Substitutes generic arguments through each hop and collects both
    /// `Fn*<(inputs..)>` trait bounds and `<Self as Once<(inputs..)>>::Output = term` projection
    /// bounds.
    ///
    /// When `want_inputs` is `Some(inputs)`, skips recording new `Fn*` input tuples and only
    /// searches for an `Output` projection whose `Args` can unify with `inputs`.
    fn elaborate_fn_supertraits(
        &mut self,
        seeds: &[(ItemKey, TyList, SupertraitOrigin)],
        fn_traits: [ItemKey; 3],
        output_name: Name,
        want_inputs: Option<TyList>,
    ) -> Result<(Option<SupertraitFn>, Option<SupertraitOut>), Stop> {
        const MAX_SUPERTRAITS: usize = 64;
        let sized = self.lang(LangItem::Sized)?;
        let [_, _, once_trait] = fn_traits;
        let mut work = crate::scratch_vec::<(ItemKey, TyList, SupertraitOrigin)>(self.alloc);
        let mut seen = blaze_hash::HashSet::new_in(self.alloc);
        for &(tr, args, origin) in seeds {
            if sized == Some(tr) || fn_traits.contains(&tr) {
                continue;
            }
            if !seen.insert((tr, args)) {
                continue;
            }
            if work.len() >= MAX_SUPERTRAITS {
                return Err(CheckError::Limit(Limit::Supertraits).into());
            }
            with alloc = self.alloc { work.try_push((tr, args, origin)) }.map_err(|r| table_alloc(r.why))?;
        }
        let mut found_fn: Option<SupertraitFn> = None;
        let mut projs = crate::scratch_vec::<(TyList, SupertraitOut)>(self.alloc);
        let mut at = 0;
        while let Some(&(cur_trait, cur_args, cur_origin)) = work.get(at) {
            at += 1;
            let Some(def) = self.reads.trait_def(cur_trait)? else { continue };
            if def.supertraits.is_empty() || self.ty.list_len(cur_args) < def.generics {
                continue;
            }
            let mut fn_occs = [0u32; 3];
            let mut proj_occ = 0u32;
            for &clause in def.supertraits {
                match clause {
                    PClause::Trait { trait_: st, args: sa } => {
                        let raw = def.types.list(sa)?;
                        let Some(&first) = raw.first() else { continue };
                        if def.types.node(first)? != PNode::Param(0) {
                            continue;
                        }
                        if let Some(ti) = fn_traits.iter().position(|&k| k == st) {
                            let slot = fn_occs.get_mut(ti).ok_or(CheckError::Limit(Limit::Supertraits))?;
                            let occ = *slot;
                            *slot = occ.checked_add(1).ok_or(CheckError::Limit(Limit::Supertraits))?;
                            if let (&[_, arg_pt], None) = (raw, want_inputs) {
                                let arg_ty = self.lower(def.types, arg_pt, Lower::NormalizedArgs(cur_args), Cause::Body)?;
                                let arg_ty = self.ty.shallow_resolve(arg_ty);
                                if let TyView::Tuple(inputs) = self.view(arg_ty) {
                                    let kind = match ti {
                                        0 => ClosureKind::Fn,
                                        1 => ClosureKind::FnMut,
                                        _ => ClosureKind::FnOnce,
                                    };
                                    let cand = SupertraitFn {
                                        inputs,
                                        kind,
                                        origin: cur_origin,
                                        owner: cur_trait,
                                        owner_args: cur_args,
                                        fn_trait: st,
                                        occ,
                                        arg_pt,
                                    };
                                    match found_fn {
                                        None => found_fn = Some(cand),
                                        Some(prev) if prev.inputs == inputs && kind < prev.kind => {
                                            found_fn = Some(cand);
                                        }
                                        Some(_) => {}
                                    }
                                }
                            }
                            continue;
                        }
                        if sized == Some(st) {
                            continue;
                        }
                        let mut lowered = crate::scratch_vec::<Ty>(self.alloc);
                        for &pt in raw {
                            let value = self.lower(def.types, pt, Lower::NormalizedArgs(cur_args), Cause::Body)?;
                            with alloc = self.alloc { lowered.try_push(value) }.map_err(|r| table_alloc(r.why))?;
                        }
                        let next_args = self.mk_list(&lowered)?;
                        if seen.insert((st, next_args)) {
                            if work.len() >= MAX_SUPERTRAITS {
                                return Err(CheckError::Limit(Limit::Supertraits).into());
                            }
                            with alloc = self.alloc { work.try_push((st, next_args, cur_origin)) }.map_err(|r| table_alloc(r.why))?;
                        }
                    }
                    PClause::Projection { trait_: pt, args: pa, name, term }
                        if pt == once_trait && name == output_name =>
                    {
                        let raw = def.types.list(pa)?;
                        let Some(&first) = raw.first() else { continue };
                        if def.types.node(first)? != PNode::Param(0) {
                            continue;
                        }
                        let occ = proj_occ;
                        proj_occ = proj_occ.checked_add(1).ok_or(CheckError::Limit(Limit::Supertraits))?;
                        let &[_, arg_pt] = raw else { continue };
                        let arg_ty = self.lower(def.types, arg_pt, Lower::NormalizedArgs(cur_args), Cause::Body)?;
                        let arg_ty = self.ty.shallow_resolve(arg_ty);
                        if let TyView::Tuple(proj_inputs) = self.view(arg_ty) {
                            let out_ty = self.lower(def.types, term, Lower::NormalizedArgs(cur_args), Cause::Body)?;
                            with alloc = self.alloc { projs.try_push((
                                proj_inputs,
                                SupertraitOut { ty: out_ty, owner: cur_trait, owner_args: cur_args, occ, term_pt: term },
                            )) }.map_err(|r| table_alloc(r.why))?;
                        }
                    }
                    PClause::Projection { .. } | PClause::Const { .. } | PClause::TypeOutlives { .. }
                    | PClause::RegionOutlives { .. } | PClause::ForFields { .. } | PClause::RowLacks { .. } => {}
                }
            }
        }
        let target_inputs = match want_inputs {
            Some(i) => Some(i),
            None => found_fn.map(|s| s.inputs),
        };
        let mut out: Option<SupertraitOut> = None;
        if let Some(inputs) = target_inputs {
            for &(proj_in, proj_out) in projs.iter() {
                if self.args_can_eq(proj_in, inputs)? {
                    out = Some(proj_out);
                    break;
                }
            }
        }
        Ok((found_fn, out))
    }

    /// The first `(proj_inputs, term)` whose `proj_inputs` can unify with `inputs`.
    fn matching_proj_output(&mut self, projs: &[(TyList, Ty)], inputs: TyList) -> Result<Option<Ty>, Stop> {
        for &(proj_in, out_ty) in projs {
            if self.args_can_eq(proj_in, inputs)? {
                return Ok(Some(out_ty));
            }
        }
        Ok(None)
    }

    /// Whether two argument-tuple lists can unify (rolled-back probe, matching `closure_hint`).
    fn args_can_eq(&mut self, a: TyList, b: TyList) -> Result<bool, Stop> {
        if a == b {
            return Ok(true);
        }
        if self.ty.list_len(a) != self.ty.list_len(b) {
            return Ok(false);
        }
        let ta = self.mk(TyView::Tuple(a))?;
        let tb = self.mk(TyView::Tuple(b))?;
        self.probe(|m| m.unify(ta, tb))
    }

    /// Where closure `e`'s signature came from ([`SigFrom`]): the expectation it took, else
    /// `Written` when every parameter's type and the return type are written, else `Inferred`.
    fn sig_from(&self, expected: Option<Expected>, param_tys: List, n: usize, ret: Option<PTy>) -> Result<SigFrom, Stop> {
        if let Some(x) = expected {
            return Ok(x.from);
        }
        let written = self.body.opt_type_list(param_tys)?;
        let all = ret.is_some() && written.len() == n && written.iter().all(|w| w.is_some());
        Ok(if all { SigFrom::Written } else { SigFrom::Inferred })
    }

    /// The signature a trait object (its predicate rows `rows`: an `ExTrait` principal, then
    /// `ExProj`s, then `ExAuto`s) gives a closure expected as it. rustc's
    /// `deduce_sig_from_projection` on the object's projection bounds: the `FnOnce<Args>::Output
    /// = R` row (library/core/src/ops/function.rs: `trait FnOnce<Args: Tuple> { type Output; }`)
    /// gives the inputs `Args` (a tuple) and the output `R`. With no such row, an `Fn*`
    /// principal's `Args` gives the inputs alone, as a variable's pending `Fn*` goal does
    /// (`closure_hint`); when the principal is a subtrait of `Fn*` (e.g. `dyn SubTrait` where
    /// `trait SubTrait: Fn(i32) -> Box<dyn Trait>`), elaborates its supertraits. `None` when no
    /// row or supertrait names an `Fn*` trait at a tuple.
    fn object_closure_sig(
        &mut self,
        closure_expr: ExprId,
        dyn_ty: Ty,
        rows: TyList,
        fn_traits: [ItemKey; 3],
        fn_once: ItemKey,
    ) -> Result<Option<Expected>, Stop> {
        let output_name = Name::of("Output");
        let mut from_principal: Option<(TyList, ClosureKind)> = None;
        let mut other_principal: Option<(ItemKey, TyList)> = None;
        let mut from_proj: Option<(TyList, Ty)> = None;
        // Bounded by the object's rows.
        for i in 0..self.ty.list_len(rows) {
            let row = self.ty.list_get(rows, i);
            let predicate = self.view(row);
            if let TyView::ExProj { trait_, name, args_term } = predicate {
                if trait_ == fn_once && name == output_name && self.ty.list_len(args_term) == 2 {
                    let args = self.ty.shallow_resolve(self.ty.list_get(args_term, 0));
                    if let TyView::Tuple(inputs) = self.view(args) {
                        from_proj = Some((inputs, self.ty.list_get(args_term, 1)));
                    }
                }
            } else if let TyView::ExTrait(k, args) = predicate {
                if let (Some(ti), 1) = (fn_traits.iter().position(|&f| f == k), self.ty.list_len(args)) {
                    let a = self.ty.shallow_resolve(self.ty.list_get(args, 0));
                    if let TyView::Tuple(inputs) = self.view(a) {
                        let kind = match ti {
                            0 => ClosureKind::Fn,
                            1 => ClosureKind::FnMut,
                            _ => ClosureKind::FnOnce,
                        };
                        from_principal = Some((inputs, kind));
                    }
                } else if other_principal.is_none() {
                    other_principal = Some((k, args));
                }
            }
        }
        if let Some((inputs, kind)) = from_principal {
            let out = match from_proj {
                Some((proj_in, proj_out)) if self.args_can_eq(proj_in, inputs)? => Some(proj_out),
                Some(_) | None => None,
            };
            return Ok(Some(Expected { inputs, output: out, from: SigFrom::Object, kind: Some(kind) }));
        }
        if let Some((principal, args_after_self)) = other_principal {
            let self_list = self.mk_list(&[dyn_ty])?;
            let full_args = self.concat(self_list, args_after_self)?;
            let (found_fn, elab_out) = self.elaborate_fn_supertraits(
                &[(principal, full_args, SupertraitOrigin::Object { expr: closure_expr })],
                fn_traits,
                output_name,
                None,
            )?;
            if let Some(sfn) = found_fn {
                let (out, out_prov) = match elab_out {
                    Some(o) => (Some(o.ty), Some(o)),
                    None => match from_proj {
                        Some((proj_in, proj_out)) if self.args_can_eq(proj_in, sfn.inputs)? => (Some(proj_out), None),
                        Some(_) | None => (None, None),
                    },
                };
                let from = self.supertrait_sig_from(sfn, out_prov, fn_once, output_name, SigFrom::Object)?;
                return Ok(Some(Expected { inputs: sfn.inputs, output: out, from, kind: Some(sfn.kind) }));
            }
        }
        if let Some((inputs, out)) = from_proj {
            return Ok(Some(Expected { inputs, output: Some(out), from: SigFrom::Object, kind: None }));
        }
        Ok(None)
    }

    /// `f.t` is the closure's type, `f.u` its output, `f.a` its return site, `f.b` the
    /// divergence before it.
    pub(crate) fn expr_closure(
        &mut self,
        mut f: Frame,
        e: ExprId,
        params: List,
        param_tys: List,
        ret: Option<PTy>,
        body: ExprId,
        is_async: bool,
    ) -> Result<Flow, Stop> {
        if f.state == 0 {
            if is_async {
                return self.open_async_closure(f, e, params, param_tys, ret, body);
            }
            let pats = self.body.pat_list(params)?;
            let expected = match self.deduce_sig(e, f.expect)? {
                some @ Some(_) => some,
                // A regular closure may implement AsyncFnOnce by returning a future.
                // Its body produces the future, so only the input hint applies here.
                // Its output clause is the FUTURE's output, not the closure's return type: the
                // clause names its inputs only.
                None => self.async_callable_hint(f.expect)?.map(|x| Expected {
                    output: None,
                    from: match x.from {
                        SigFrom::Clause { expr, nth, .. } => SigFrom::Clause { expr, nth, output: None, output_trait: None },
                        SigFrom::Supertrait { origin, trait_, nth, .. } => SigFrom::Supertrait { origin, trait_, nth, output: None },
                        SigFrom::Written | SigFrom::Inferred | SigFrom::Object | SigFrom::FnPtr => x.from,
                    },
                    ..x
                }),
            };
            let sig_from = self.sig_from(expected, param_tys, pats.len(), ret)?;
            let expected_kind = expected.and_then(|x| x.kind);
            let expected = expected.map(|x| (x.inputs, x.output));
            let mut inputs = crate::scratch_vec::<Ty>(self.alloc);
            self.closure_inputs(e, pats, param_tys, expected, &mut inputs)?;
            // A sized rvalue hint (an async block's destination output: rules/coroutine.rs) is
            // non-reporting: the output stays free and is equated after the body. An expected
            // trait object (`Box::new(|_| ..)` expected as `Box<dyn Fn(&E) -> Box<dyn H>>`) is
            // rustc's `deduce_closure_signature` on `ty::Dynamic`, whose output IS the closure's
            // return type (`sig_of_closure_with_expectation` equates the supplied return type
            // with the expected one), so the body is a coercion site to it (the Reference,
            // "Coercion sites": a closure's body is a function body): `Box::new(Handler)`
            // there unsizes to `Box<dyn H>`. Free, it was `Box<Handler>`, then a false
            // "found `Box<Handler>`, expected `Box<dyn H>`" (tempo's crates/eyre lib.rs:42,
            // `eyre::set_hook(Box::new(|_| Box::new(ErrorHandler)))`).
            let hinted_output = match f.expect {
                Expectation::RvalueLikeUnsized(t) if ret.is_none() => {
                    let t = self.ty.shallow_resolve(t);
                    if matches!(self.view(t), TyView::Dynamic(_)) { None } else { expected.and_then(|(_, o)| o) }
                }
                Expectation::None | Expectation::HasType(_) | Expectation::Castable(_)
                | Expectation::RvalueLikeUnsized(_) => None,
            };
            let output = match (ret, expected.and_then(|(_, o)| o), hinted_output) {
                (Some(r), _, _) => self.lower_body_ty(r, At::Expr(e))?,
                (None, Some(o), None) => o,
                (None, _, Some(_)) | (None, None, None) => self.fresh_from(crate::diag::VarOrigin::ClosureReturn { closure: e })?,
            };
            with alloc = self.alloc { inputs.try_push(output) }.map_err(|r| table_alloc(r.why))?;
            let sig_list = self.mk_list(&inputs)?;
            let sig = self.mk(TyView::FnPtr(sig_list, FnPtrHeader::RUST))?;
            f.t = self.mk(TyView::Closure(e, sig))?;
            f.u = output;
            f.a = self.new_coerce_many(output)?;
            f.b = u32::from(self.diverges);
            self.ret_sites.try_push(f.a).map_err(|r| table_alloc(r.why))?;
            self.closure_stack.try_push(e).map_err(|r| table_alloc(r.why))?;
            self.async_sites.try_push(false).map_err(|r| table_alloc(r.why))?;
            self.record_closure(PendingClosure { expr: e, return_site: Some(f.a), sig_from, expected_kind });
            f.l = match hinted_output {
                Some(hint) => self.mk_list(&[hint])?,
                None => self.common.empty,
            };
            self.resume(f, 1)?;
            let body_expect = if hinted_output.is_some() { Expectation::None } else { Expectation::HasType(output) };
            self.push_expr(body, body_expect, Then::CoerceMany(f.a))?;
            for (&p, &input) in pats.iter().zip(inputs.iter()).rev() {
                self.push_pat(p, input, 0)?;
            }
            return Ok(Flow::Wait);
        }
        if self.closure_stack.pop() != Some(e) {
            return Err(CheckError::Malformed(Malformed::Expr(e)).into());
        }
        self.ret_sites.pop();
        self.async_sites.pop();
        let actual = self.coerce_many_complete(f.a)?;
        if !self.is_never(actual) && !self.is_err(actual) {
            self.demand_eq(At::Expr(body), f.u, actual)?;
            if self.ty.list_len(f.l) != 0 {
                self.demand_eq(At::Expr(e), self.ty.list_get(f.l, 0), actual)?;
            }
        }
        self.diverges = f.b != 0;
        Ok(Flow::Done(f.t))
    }

    /// A closure's parameter types: the written one (unified with the expected one when the
    /// arity matches), else the expected one, else a fresh variable.
    fn closure_inputs(
        &mut self,
        closure: ExprId,
        pats: &[PatId],
        param_tys: List,
        expected: Option<(TyList, Option<Ty>)>,
        inputs: &mut Vec<Ty>,
    ) -> Result<(), Stop> {
        let written = self.body.opt_type_list(param_tys)?;
        let arity_ok = expected.is_some_and(|(l, _)| crate::u32_to_usize(self.ty.list_len(l)) == pats.len());
        for (i, &pat) in pats.iter().enumerate() {
            let index = crate::table_index(i)?;
            let exp = match expected {
                Some((l, _)) if arity_ok => Some(self.ty.list_get(l, index)),
                Some(_) | None => None,
            };
            let t = match (written.get(i).copied().flatten(), exp) {
                (Some(w), Some(x)) => {
                    let w = self.lower_body_ty(w, At::Pat(pat))?;
                    self.demand_eq(At::Pat(pat), x, w)?;
                    w
                }
                (Some(w), None) => self.lower_body_ty(w, At::Pat(pat))?,
                (None, Some(x)) => x,
                (None, None) => self.fresh_from(crate::diag::VarOrigin::ClosureParam { closure, index })?,
            };
            with alloc = self.alloc { inputs.try_push(t) }.map_err(|r| table_alloc(r.why))?;
        }
        Ok(())
    }

    /// `async |..| body` (the Reference, "Closure expressions": an async closure's call returns
    /// a future of its body): a closure whose output is `Future(e, body_out, interior)`, the
    /// body checked against `body_out` as its own return site and async site. A written `-> T`
    /// is the future's output. Its frame ends in `expr_closure`'s second state: `f.u` is the
    /// body's output there.
    fn open_async_closure(
        &mut self,
        mut f: Frame,
        e: ExprId,
        params: List,
        param_tys: List,
        ret: Option<PTy>,
        body: ExprId,
    ) -> Result<Flow, Stop> {
        let pats = self.body.pat_list(params)?;
        let async_expected = self.async_callable_hint(f.expect)?;
        let call_expected = match async_expected {
            None => self.deduce_sig(e, f.expect)?,
            Some(_) => None,
        };
        let expected_kind = async_expected.or(call_expected).and_then(|x| x.kind);
        let sig_from = self.sig_from(async_expected.or(call_expected), param_tys, pats.len(), ret)?;
        let async_expected = async_expected.map(|x| (x.inputs, x.output));
        let call_expected = call_expected.map(|x| (x.inputs, x.output));
        let expected = async_expected.or(call_expected);
        let mut inputs = crate::scratch_vec::<Ty>(self.alloc);
        self.closure_inputs(e, pats, param_tys, expected, &mut inputs)?;
        let body_out = match (ret, async_expected.and_then(|(_, out)| out)) {
            (Some(r), _) => self.lower_body_ty(r, At::Expr(e))?,
            (None, Some(out)) => out,
            (None, None) => self.fresh_from(crate::diag::VarOrigin::ClosureReturn { closure: e })?,
        };
        // Captures are not told apart by kind here: `Ref` keeps both `T` and `&T` in the interior.
        let fut = self.open_future(e, body, body_out, crate::body::Capture::Ref)?;
        if let Some((_, Some(o))) = call_expected {
            self.demand_eq(At::Expr(e), o, fut)?;
        }
        with alloc = self.alloc { inputs.try_push(fut) }.map_err(|r| table_alloc(r.why))?;
        let sig_list = self.mk_list(&inputs)?;
        let sig = self.mk(TyView::FnPtr(sig_list, FnPtrHeader::RUST))?;
        f.t = self.mk(TyView::Closure(e, sig))?;
        f.u = body_out;
        f.a = self.new_coerce_many(body_out)?;
        f.b = u32::from(self.diverges);
        self.ret_sites.try_push(f.a).map_err(|r| table_alloc(r.why))?;
        self.closure_stack.try_push(e).map_err(|r| table_alloc(r.why))?;
        self.record_closure(PendingClosure { expr: e, return_site: Some(f.a), sig_from, expected_kind });
        self.resume(f, 1)?;
        self.push_expr(body, Expectation::HasType(body_out), Then::CoerceMany(f.a))?;
        for (&p, &input) in pats.iter().zip(inputs.iter()).rev() {
            self.push_pat(p, input, 0)?;
        }
        Ok(Flow::Wait)
    }

    /// Reverse preorder puts every nested owner before its enclosing owner.
    fn capture_order(&self, order: &mut Vec<ExprId>) -> Result<(), Stop> {
        let mut pending = blaze_hash::HashSet::new_in(self.alloc);
        pending.extend(self.closures.iter().map(|c| c.expr));
        pending.extend(self.futures.iter().map(|f| f.expr));
        let mut places = crate::scratch_vec::<ExprId>(self.alloc);
        let mut pats = crate::scratch_vec::<PatId>(self.alloc);
        with alloc = self.alloc { places.try_push(self.body.root) }.map_err(|r| table_alloc(r.why))?;
        // Verification closures have their own captures. Visit every owner here,
        // then cut logical edges when computing its parent's environment.
        with alloc = self.alloc { places.try_extend_from_iter(self.body.requires.iter().copied()) }.map_err(table_alloc)?;
        with alloc = self.alloc { places.try_extend_from_iter(self.body.ensures.iter().copied()) }.map_err(table_alloc)?;
        with alloc = self.alloc { places.try_extend_from_iter(self.body.decreases.iter().copied()) }.map_err(table_alloc)?;
        with alloc = self.alloc { places.try_extend_from_iter(self.body.recommends.iter().copied()) }.map_err(table_alloc)?;
        let mut steps = 0;
        while let Some(e) = places.pop() {
            steps += 1;
            if steps > self.body.exprs.len() || places.len() > self.body.exprs.len().saturating_sub(steps) {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            if pending.remove(&e) {
                with alloc = self.alloc { order.try_push(e) }.map_err(|r| table_alloc(r.why))?;
                if pending.is_empty() {
                    break;
                }
            }
            pats.clear();
            self.collect_expr_children(e, &mut places, &mut pats, true)?;
        }
        if let Some(&missing) = pending.iter().min() {
            return Err(CheckError::Malformed(crate::error::Malformed::Expr(missing)).into());
        }
        order.reverse();
        Ok(())
    }

    /// Reuse the sparse pattern table even when every
    /// expression of an array reifies a different closure to a fn pointer.
    fn take_capture_bound(&mut self) -> PatEpochSet<'a> {
        self.capture_bound.take().unwrap_or_else(|| PatEpochSet::new_in(self.body.pats.len(), self.alloc))
    }

    /// Constructing a nested closure uses its environment. Its body runs later.
    pub(crate) fn analyze_closures(&mut self) -> Result<(), Stop> {
        if self.closures.is_empty() && self.futures.is_empty() {
            return Ok(());
        }
        let mut order = crate::scratch_vec::<ExprId>(self.alloc);
        self.capture_order(&mut order)?;
        let mut places = crate::scratch_vec::<ExprId>(self.alloc);
        let mut pats = crate::scratch_vec::<PatId>(self.alloc);
        let mut bound = self.take_capture_bound();
        let mut exprs = crate::scratch_vec::<(ExprId, u8)>(self.alloc);
        let mut children: blaze_hash::HashMap<ExprId, InnerCaptures, Alloc<'a>> = blaze_hash::HashMap::new_in(self.alloc);
        let mut inherited = crate::scratch_vec(self.alloc);
        let mut fields = crate::scratch_vec(self.alloc);
        // Also sorts call_using_args for capture_using_args_at_call below.
        let mut places_owner = self.capture_places_new()?;
        let places_cx = places_owner.value_mut();
        for &owner in order.iter() {
            let malformed = CheckError::Malformed(Malformed::Expr(owner));
            let node = self.body.expr(owner)?;
            let (body, params) = if let Expr::Closure { body, params, .. } = node {
                (body, Some(params))
            } else if let Expr::AsyncBlock { body, .. } = node {
                (body, None)
            } else {
                return Err(CheckError::Malformed(crate::error::Malformed::Expr(owner)).into());
            };
            let capture = if self.captures_by_move(owner)? { Capture::Move } else { Capture::Ref };
            let async_fn_root = owner == self.body.root && self.body.coroutine.is_some() && params.is_none() && capture == Capture::Move;
            // The place walk already handles hidden operands and caches Copy per type.
            // Only a gap needs the whole-binding walk to resolve their modes independently.
            let result = self.capture_places(places_cx, owner, async_fn_root)?;
            let need_using = result.is_err() && !self.call_using_args.is_empty();
            bound.clear();
            if let Some(params) = params {
                pats.clear();
                with alloc = self.alloc { pats.try_extend_from_slice(self.body.pat_list(params)?) }.map_err(table_alloc)?;
                self.mark_bound(&mut pats, &mut bound)?;
            }
            let first = self.captures.len();
            let first_use = self.capture_uses.len();
            inherited.clear();
            let mut unknown_child = false;
            if async_fn_root {
                // An async fn moves every argument into its unpolled future,
                // including unused arguments. Its lowering gives even a
                // destructured or wildcard parameter a single entry binding.
                for &p in self.body.params {
                    if !matches!(self.body.pat(p)?, Pat::Bind { ann, sub: None, .. } if ann.by_ref.is_none()) {
                        return Err(CheckError::FutureWitness {
                            reason: "the async fn's initial state requires a binding for each moved argument",
                            at: self.body.pat_range(p),
                        }.into());
                    }
                    self.captures.try_push((owner, p, CaptureKind::ByValue)).map_err(|r| table_alloc(r.why))?;
                    with alloc = self.alloc { inherited.try_push((p, CaptureKind::ByValue)) }.map_err(|r| table_alloc(r.why))?;
                }
            } else {
                with alloc = self.alloc { exprs.try_push((body, USE_MOVE)) }.map_err(|r| table_alloc(r.why))?;
            }
            let mut steps = 0;
            while let Some((e, usage)) = exprs.pop() {
                steps += 1;
                if steps > self.body.exprs.len() || exprs.len() > self.body.exprs.len().saturating_sub(steps) {
                    return Err(CheckError::Limit(Limit::Steps).into());
                }
                if let Some(child) = children.get(&e).filter(|child| child.whole) {
                    for i in child.rows.clone() {
                        let &(_, p, child_mode) = self.captures.get(i).ok_or(malformed)?;
                        if bound.contains(p) {
                            continue;
                        }
                        // Moving a Copy value into the child only reads it in
                        // the parent. The parent's own move clause changes
                        // storage independently of the way it can be called.
                        let needs_copy = capture == Capture::Ref || params.is_some();
                        let used = if needs_copy && child_mode == CaptureKind::ByValue && self.copied_into_child(p, e)? {
                            CaptureKind::ByRef
                        } else {
                            child_mode
                        };
                        let mode = if capture == Capture::Move { CaptureKind::ByValue } else { used };
                        let kind = match used {
                            CaptureKind::ByRef => crate::ty::ClosureKind::Fn,
                            CaptureKind::ByMutRef => crate::ty::ClosureKind::FnMut,
                            CaptureKind::ByValue => crate::ty::ClosureKind::FnOnce,
                        };
                        self.captures.try_push((owner, p, mode)).map_err(|r| table_alloc(r.why))?;
                        self.capture_uses.try_push((owner, kind)).map_err(|r| table_alloc(r.why))?;
                        with alloc = self.alloc { inherited.try_push((p, mode)) }.map_err(|r| table_alloc(r.why))?;
                    }
                } else {
                    if let Some(child) = children.get(&e) {
                        let moves_into_child = params.is_none() && capture == Capture::Ref && self.captures_by_move(e)?;
                        for i in child.rows.clone() {
                            let &(_, p, _) = self.captures.get(i).ok_or(malformed)?;
                            if !bound.contains(p) {
                                unknown_child = true;
                                // Keep the block's conservative move row when the
                                // child may move a projection. It cannot certify
                                // an exact witness for the parent.
                                if moves_into_child && !self.local_may_be_copy(p)? {
                                    self.captures.try_push((owner, p, CaptureKind::ByValue)).map_err(|r| table_alloc(r.why))?;
                                }
                            }
                        }
                    }
                    if need_using {
                        self.capture_using_args_at_call(owner, e, &bound, &mut inherited)?;
                    }
                    self.visit_for_captures(owner, e, usage, &mut exprs, &mut pats, &mut bound)?;
                }
            }
            self.captures.get_mut(first..).ok_or(malformed)?.sort_unstable_by_key(|&(_, p, k)| (p, core::cmp::Reverse(k)));
            self.captures.dedup_range_by(first.., |a, b| a.1 == b.1);
            // The captured places (capture_places.rs, RFC 2229) decide the rows, the kind and
            // the environment. Where they are a gap, the whole-binding proof below still
            // decides what it can prove, and the rest stays the solver's witness gap.
            let (rows, suspends, kind, upvars, whole, decided) = match result {
                Ok(precise) => {
                    // A binding the analysis widened (capture_places.rs `widen`, a place the
                    // build does not lower) is filed as one whole-binding place.
                    if cfg!(debug_assertions) && places_cx.widened().iter().filter(|w| w.0 == owner)
                        .any(|w| !places_cx.places(precise).iter().any(|c| c.base == w.1 && c.len == 0))
                    {
                        return Err(CheckError::Malformed(crate::error::Malformed::Expr(owner)).into());
                    }
                    let whole = self.rows_from_places(places_cx, owner, first, precise)?;
                    let tuple = self.places_tuple(places_cx, first, precise)?;
                    // The places themselves, one row per environment field (stage 2): beside
                    // the whole-binding rows until every reader takes them.
                    self.file_places(places_cx, owner, precise)?;
                    (first..self.captures.len(), Some(precise.suspends), precise.kind, Some(tuple), whole, true)
                }
                Err(_gap) => {
                    let rows = first..self.captures.len();
                    let suspends = if unknown_child {
                        None
                    } else {
                        self.whole_capture_witness(body, capture, &rows, &inherited, &mut places, &mut pats, &mut bound)?
                    };
                    let kind = self.capture_uses.get(first_use..).ok_or(malformed)?
                        .iter().map(|r| r.1).max().unwrap_or(crate::ty::ClosureKind::Fn);
                    let upvars = if suspends.is_some() {
                        fields.clear();
                        for i in rows.clone() {
                            with alloc = self.alloc { fields.try_push(self.stored_capture(i)?) }.map_err(|r| table_alloc(r.why))?;
                        }
                        let list = self.mk_list(&fields)?;
                        Some(self.mk(TyView::Tuple(list))?)
                    } else {
                        None
                    };
                    (rows, suspends, kind, upvars, suspends.is_some(), false)
                }
            };
            children.insert(owner, InnerCaptures { rows: rows.clone(), whole });
            if params.is_some() {
                self.ty.settle_closure(owner, kind, upvars)?;
                self.record_closure_kind(owner, kind, upvars);
            }
            self.capture_uses.truncate(first_use);
            if let Some(fi) = self.futures.iter().position(|f| f.expr == owner) {
                // An AsyncFnOnce-only closure — or one whose obligations in this body are
                // exclusively by-value `FnOnce` / `AsyncFnOnce` (e.g. `spawn(async move |s| ..)`)
                // — consumes its environment; there is no borrowing `CallRefFuture` variant with
                // a different stored type.
                let once_only = if params.is_some() {
                    let once_traits = [self.lang(LangItem::FnOnce)?, self.lang(LangItem::AsyncFnOnce)?];
                    let ref_traits = [
                        self.lang(LangItem::Fn)?,
                        self.lang(LangItem::FnMut)?,
                        self.lang(LangItem::AsyncFn)?,
                        self.lang(LangItem::AsyncFnMut)?,
                    ];
                    self.ty.closure_used_only_once(owner, once_traits, ref_traits)
                } else {
                    false
                };
                let owns_environment = params.is_none() || rows.is_empty() || kind == crate::ty::ClosureKind::FnOnce || once_only;
                // RFC 3668 ("Async closures"), rustc `CoroutineClosureSignature::
                // tupled_upvars_by_closure_kind`: an `Fn`/`FnMut` async closure has two call
                // futures. `async_call_once(self)`'s (the by-move body) stores the closure's own
                // captures; `async_call(&self)`/`async_call_mut(&mut self)`'s stores each place
                // the body uses by reference (`&P` or `&mut P` by its use) and, where the
                // closure holds the place BY VALUE, borrows it from the closure's environment.
                // The checker has ONE future term for both (blaze-solve async_fn.rs, "Deviation,
                // stated"). Where every decided place is held by reference (no `move`, no
                // by-value capture), the two store the same types up to regions, which no auto
                // trait reads: `&P` (or `&mut P`) per place in capture order, the places' tuple.
                // So that future is decided as the owning case is. A closure holding a place by
                // value (`async move || *r`) stores `P` in one and `&P` in the other (`Send`
                // differs: `Rc<u8>` versus `&Rc<u8>`, `MutexGuard` versus `&MutexGuard`): one
                // term cannot be both, so it stays `NeedsCapturePlaces` (opaque_auto.rs
                // `CapturesUnknown`, a named gap) until each call future has its own identity.
                let borrows_alike = decided
                    && params.is_some()
                    && self.captures.get(rows.clone()).ok_or(malformed)?.iter().all(|&(_, _, mode)| mode != CaptureKind::ByValue);
                if let Some(suspends) = suspends.filter(|_| owns_environment || borrows_alike) {
                    // The exact interior's readers take the captures from the PLACES
                    // (borrow lowering coroutine.rs `parts_with`, blaze-ladder front2
                    // stalled_goals.rs `storage_tuple`: `env_fields_by::<Places>`), each typed
                    // by how its field holds it, and only the saved locals from the flow, which
                    // are the same under either layout. A decided owner's places are known, an
                    // undecided one's are its whole-binding rows: the flow's saved locals are
                    // all that is missing either way.
                    let future = self.futures.get_mut(fi).ok_or(malformed)?;
                    future.witness = if !suspends {
                        crate::CoroutineWitness::Complete
                    } else {
                        crate::CoroutineWitness::NeedsSavedLocals
                    };
                    // The places' environment: async_fn.rs `analyze_coroutine_captures` holds it
                    // in the unpolled state in place of the whole-binding rows.
                    if decided {
                        future.initial = upvars;
                    }
                }
            }
        }
        self.captures.sort_unstable_by_key(|&(c, p, _)| (c, p));
        self.check_closure_pointer_captures()?;
        Ok(())
    }

    /// Pushes onto `captures` one row per use of a local of an enclosing body in `closure`'s
    /// body: a walk of its syntax alone (rustc's `upvars_mentioned`), so it can run before
    /// the closure's types are known.
    fn walk_captures(
        &mut self,
        closure: ExprId,
        bound: &mut PatEpochSet<'a>,
        exprs: &mut Vec<(ExprId, u8)>,
        pats: &mut Vec<PatId>,
    ) -> Result<(), Stop> {
        let Expr::Closure { params, body, .. } = self.body.expr(closure)? else { return Ok(()) };
        bound.clear();
        pats.clear();
        with alloc = self.alloc { pats.try_extend_from_slice(self.body.pat_list(params)?) }.map_err(table_alloc)?;
        self.mark_bound(pats, bound)?;
        exprs.clear();
        // The u8 is how the expression is used: 0 read, 1 assigned or mutably borrowed,
        // `USE_MOVE` taken by value (the closure's result is returned: by value).
        with alloc = self.alloc { exprs.try_push((body, USE_MOVE)) }.map_err(|r| table_alloc(r.why))?;
        let mut steps = 0usize;
        let bound_steps = self.body.exprs.len().saturating_add(self.body.stmts.len()).saturating_add(1);
        while let Some((x, usage)) = exprs.pop() {
            steps += 1;
            if steps > bound_steps || exprs.len() > bound_steps.saturating_sub(steps) {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            self.visit_for_captures(closure, x, usage, exprs, pats, bound)?;
        }
        Ok(())
    }

    /// Records closure captures for any outer `using` capability bindings implicitly threaded
    /// into call or method-call expression `call`.
    fn capture_using_args_at_call(
        &mut self,
        closure: ExprId,
        call: ExprId,
        bound: &PatEpochSet<'a>,
        inherited: &mut Vec<(PatId, CaptureKind)>,
    ) -> Result<(), Stop> {
        if !matches!(self.body.expr(call)?, Expr::Call { .. } | Expr::MethodCall { .. }) {
            return Ok(());
        }
        let first = self.call_using_args.partition_point(|row| row.0 < call);
        let is_move = self.captures_by_move(closure)?;
        for i in first..self.call_using_args.len() {
            let &(c, _, binding, pass, _) = self.call_using_args.get(i).ok_or(CheckError::Malformed(Malformed::Expr(call)))?;
            if c != call {
                break;
            }
            if !matches!(pass, UsingPassMode::CanonicalDefault { .. }) {
                self.body.pat(binding)?;
            }
            if bound.contains(binding) {
                continue;
            }
            let needs = match pass {
                UsingPassMode::CopyLocal => {
                    // A whole-binding witness must not certify a shared capture merely
                    // because Copy is still possible. Probe this goal in isolation from
                    // the pending Fn obligations whose answer depends on these captures.
                    let copied = if let Some(copy) = self.lang(LangItem::Copy)? {
                        let local = self.checked_local_ty(binding)?;
                        let ty = self.ty.resolve(local)?;
                        let args = self.mk_list(&[ty])?;
                        let goal = Goal::Trait { trait_: copy, args };
                        self.ty.probe_answer(goal, &|_| false, &mut self.reads)?.0 == blaze_solve::Answer::Yes
                    } else {
                        false
                    };
                    if copied { ClosureKind::Fn } else { ClosureKind::FnOnce }
                }
                UsingPassMode::Borrow { mutbl: Mutbl::Mut }
                | UsingPassMode::Reborrow { mutbl: Mutbl::Mut } => ClosureKind::FnMut,
                UsingPassMode::Borrow { mutbl: Mutbl::Not }
                | UsingPassMode::Reborrow { mutbl: Mutbl::Not }
                | UsingPassMode::Convert { .. }
                | UsingPassMode::Unsize { .. } => ClosureKind::Fn,
                UsingPassMode::CanonicalDefault { .. } => continue,
            };
            let kind = match (is_move, needs) {
                (true, _) | (false, ClosureKind::FnOnce) => CaptureKind::ByValue,
                (false, ClosureKind::FnMut) => CaptureKind::ByMutRef,
                (false, ClosureKind::Fn) => CaptureKind::ByRef,
            };
            self.captures.try_push((closure, binding, kind)).map_err(|r| table_alloc(r.why))?;
            self.capture_uses.try_push((closure, needs)).map_err(|r| table_alloc(r.why))?;
            // Like an inherited child field, an implicit operand has no Expr::Local
            // for whole_capture_witness to visit. It uses the provider itself, even
            // when the argument passed to the callee is a conversion or reborrow.
            with alloc = self.alloc { inherited.try_push((binding, kind)) }.map_err(|r| table_alloc(r.why))?;
        }
        Ok(())
    }

    /// Whether `closure` captures no variable (the Reference, "Type coercions", "Coercion
    /// types": "Non capturing closures to `fn` pointers"): its body names no local of an
    /// enclosing body. The rows the walk finds are dropped: `analyze_closures` records them.
    pub(crate) fn captures_nothing(&mut self, closure: ExprId) -> Result<bool, Stop> {
        let mut bound = self.take_capture_bound();
        let mut exprs = crate::scratch_vec::<(ExprId, u8)>(self.alloc);
        let mut pats = crate::scratch_vec::<PatId>(self.alloc);
        let before = self.captures.len();
        let uses_before = self.capture_uses.len();
        let result = self.walk_captures(closure, &mut bound, &mut exprs, &mut pats);
        self.capture_bound = Some(bound);
        let none = self.captures.len() == before;
        self.captures.truncate(before);
        self.capture_uses.truncate(uses_before);
        result?;
        // This answer is provisional for hidden operands. Only lexical resolution can
        // distinguish an outer provider from a local one or a canonical default.
        Ok(none)
    }

    pub(super) fn visit_for_captures(
        &mut self,
        closure: ExprId,
        x: ExprId,
        usage: u8,
        exprs: &mut Vec<(ExprId, u8)>,
        pats: &mut Vec<PatId>,
        bound: &mut PatEpochSet<'a>,
    ) -> Result<(), Stop> {
        if self.body.verification_block(x) {
            return Ok(());
        }
        let bv = self.body;
        let el = |l: List| bv.expr_list(l);
        match self.body.expr(x)? {
            Expr::Local(p) => {
                self.body.pat(p)?;
                if !bound.contains(p) {
                    // The Reference, "Closure types", "Capture modes": a `move` closure captures
                    // every place by value; otherwise by the least mode its uses need, a value
                    // moved out (not `Copy`) by value.
                    // The closure's kind follows the use, not the mode ("Closure types": a
                    // `move` closure that only reads its captures is still `Fn`).
                    // An async block's rows are found by this walk too (rules/async_fn.rs).
                    let is_move = self.captures_by_move(closure)?;
                    // A block's rows ask `Copy` only where the answer changes the mode, and
                    // never as a finding (`block_moved_out`): a body that was clean stays so.
                    let of_block = matches!(self.body.expr(closure)?, Expr::AsyncBlock { .. });
                    let moved = usage == USE_MOVE
                        && if of_block { !is_move && self.block_moved_out(x)? } else { self.moved_out(x)? };
                    let kind = if is_move || moved {
                        CaptureKind::ByValue
                    } else if usage == 1 {
                        CaptureKind::ByMutRef
                    } else {
                        CaptureKind::ByRef
                    };
                    let needs = if moved {
                        crate::ty::ClosureKind::FnOnce
                    } else if usage == 1 {
                        crate::ty::ClosureKind::FnMut
                    } else {
                        crate::ty::ClosureKind::Fn
                    };
                    self.captures.try_push((closure, p, kind)).map_err(|r| table_alloc(r.why))?;
                    self.capture_uses.try_push((closure, needs)).map_err(|r| table_alloc(r.why))?;
                }
            }
            Expr::Missing | Expr::Lit(_) | Expr::Path(_) | Expr::Continue { .. } => {}
            Expr::Paren(i) => with alloc = self.alloc { exprs.try_push((i, usage)) }.map_err(|r| table_alloc(r.why))?,
            Expr::Block { stmts, tail, .. } => {
                if let Some(t) = tail {
                    with alloc = self.alloc { exprs.try_push((t, if usage == USE_MOVE { USE_MOVE } else { 0 })) }.map_err(|r| table_alloc(r.why))?;
                }
                for &s in self.body.stmt_list(stmts)? {
                    if self.body.ghost_let(s) {
                        continue;
                    }
                    match self.body.stmt(s)? {
                        Stmt::Let { pat, init, else_, .. } => {
                            pats.clear();
                            with alloc = self.alloc { pats.try_push(pat) }.map_err(|r| table_alloc(r.why))?;
                            self.mark_bound(pats, bound)?;
                            if let Some(i) = init {
                                if !(matches!(self.body.pat(pat)?, Pat::Wild) && self.discarded_local(i)?) {
                                    with alloc = self.alloc { exprs.try_push((i, USE_MOVE)) }.map_err(|r| table_alloc(r.why))?;
                                }
                            }
                            if let Some(e) = else_ {
                                with alloc = self.alloc { exprs.try_push((e, 0)) }.map_err(|r| table_alloc(r.why))?;
                            }
                        }
                        // A value statement evaluates and discards its result.
                        // A captured non-Copy place in `x;` is moved out.
                        Stmt::Expr { expr, .. } => with alloc = self.alloc { exprs.try_push((expr, USE_MOVE)) }.map_err(|r| table_alloc(r.why))?,
                        Stmt::Item => {}
                    }
                }
            }
            // The stack pops last-pushed first: `cond` is pushed last so its `let` marks its
            // bindings bound before `then` (which uses them) is visited.
            // A branch's value is the `if`'s or the `match`'s: taken by value when it is (as a
            // block's tail).
            Expr::If { cond, then, else_ } => {
                let branch = if usage == USE_MOVE { USE_MOVE } else { 0 };
                if let Some(e) = else_ {
                    with alloc = self.alloc { exprs.try_push((e, branch)) }.map_err(|r| table_alloc(r.why))?;
                }
                with alloc = self.alloc { exprs.try_push((then, branch)) }.map_err(|r| table_alloc(r.why))?;
                with alloc = self.alloc { exprs.try_push((cond, 0)) }.map_err(|r| table_alloc(r.why))?;
            }
            Expr::Let { pat, init } => {
                pats.clear();
                with alloc = self.alloc { pats.try_push(pat) }.map_err(|r| table_alloc(r.why))?;
                self.mark_bound(pats, bound)?;
                with alloc = self.alloc { exprs.try_push((init, 0)) }.map_err(|r| table_alloc(r.why))?;
            }
            Expr::Match { scrutinee, arms } => {
                with alloc = self.alloc { exprs.try_push((scrutinee, 0)) }.map_err(|r| table_alloc(r.why))?;
                for arm in self.body.arm_list(arms)? {
                    pats.clear();
                    with alloc = self.alloc { pats.try_push(arm.pat) }.map_err(|r| table_alloc(r.why))?;
                    self.mark_bound(pats, bound)?;
                    if let Some(g) = arm.guard {
                        with alloc = self.alloc { exprs.try_push((g, 0)) }.map_err(|r| table_alloc(r.why))?;
                    }
                    with alloc = self.alloc { exprs.try_push((arm.body, if usage == USE_MOVE { USE_MOVE } else { 0 })) }.map_err(|r| table_alloc(r.why))?;
                }
            }
            Expr::Loop { body } => with alloc = self.alloc { exprs.try_push((body, 0)) }.map_err(|r| table_alloc(r.why))?,
            Expr::Break { value, .. } | Expr::Return { value } => {
                if let Some(v) = value {
                    with alloc = self.alloc { exprs.try_push((v, USE_MOVE)) }.map_err(|r| table_alloc(r.why))?;
                }
            }
            Expr::Become { value } => with alloc = self.alloc { exprs.try_push((value, USE_MOVE)) }.map_err(|r| table_alloc(r.why))?,
            Expr::Call { callee, args } => {
                // An overloaded call has a checked receiver just like a method call.
                // FnOnce consumes it. Fn and FnMut leave a borrow adjustment.
                let usage = self.callee_capture_use(x, callee).unwrap_or(0);
                with alloc = self.alloc { exprs.try_push((callee, usage)) }.map_err(|r| table_alloc(r.why))?;
                for &a in el(args)? {
                    with alloc = self.alloc { exprs.try_push((a, USE_MOVE)) }.map_err(|r| table_alloc(r.why))?;
                }
            }
            Expr::MethodCall { receiver, args, .. } => {
                with alloc = self.alloc { exprs.try_push((receiver, self.receiver_usage(receiver))) }.map_err(|r| table_alloc(r.why))?;
                for &a in el(args)? {
                    with alloc = self.alloc { exprs.try_push((a, USE_MOVE)) }.map_err(|r| table_alloc(r.why))?;
                }
            }
            // A field use is a place use of its base. A non-`Copy` field moved out of a base
            // held by value moves out of the base's place (the Reference, "Capture modes": a
            // moved non-`Copy` place is captured by value, and the closure is `FnOnce`): the
            // base is captured by value. rustc captures the field's place (`a.b`, "Capture
            // precision"); the whole binding is a superset, so a later use of the rest of the
            // base is refused by the borrow check, never miscompiled. A field through a
            // reference cannot be moved out (only reborrowed or copied): a read of its base.
            Expr::Field { base, .. } | Expr::TupleField { base, .. } => {
                let base_ty = self.checked_expr_ty(base)?;
                let held = self.ty.resolve(base_ty)?;
                let by_value = !matches!(self.view(held), TyView::Ref(..) | TyView::Ptr(..));
                let of_block = matches!(self.body.expr(closure)?, Expr::AsyncBlock { .. });
                let moves = usage == USE_MOVE && by_value && if of_block { self.block_moved_out(x)? } else { self.moved_out(x)? };
                with alloc = self.alloc { exprs.try_push((base, if moves { USE_MOVE } else if usage == USE_MOVE { 0 } else { usage })) }.map_err(|r| table_alloc(r.why))?
            }
            Expr::Unary { op: UnOp::Deref, operand } => {
                // Copying the target of an owned pointer leaves the pointer
                // in the environment for the next call.
                let usage = if usage == USE_MOVE && !self.block_moved_out(x)? { 0 } else { usage };
                with alloc = self.alloc { exprs.try_push((operand, usage)) }.map_err(|r| table_alloc(r.why))?;
            }
            Expr::Unary { operand, .. } => with alloc = self.alloc { exprs.try_push((operand, USE_MOVE)) }.map_err(|r| table_alloc(r.why))?,
            // `lhs` pushed last, visited first: a let chain's `let` binds before `rhs` uses it.
            Expr::Binary { op, lhs, rhs } => {
                let usage = match op {
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or => 0,
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::BitAnd
                    | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr => USE_MOVE,
                };
                with alloc = self.alloc { exprs.try_push((rhs, usage)) }.map_err(|r| table_alloc(r.why))?;
                with alloc = self.alloc { exprs.try_push((lhs, usage)) }.map_err(|r| table_alloc(r.why))?;
            }
            Expr::Assign { lhs, rhs } if matches!(bv.expr(lhs)?, Expr::Underscore) && self.discarded_local(rhs)? => {}
            Expr::Assign { lhs, rhs } | Expr::AssignOp { lhs, rhs, .. } => {
                with alloc = self.alloc { exprs.try_push((lhs, 1)) }.map_err(|r| table_alloc(r.why))?;
                with alloc = self.alloc { exprs.try_push((rhs, USE_MOVE)) }.map_err(|r| table_alloc(r.why))?;
            }
            Expr::Ref { mutbl, operand } | Expr::RawRef { mutbl, operand } => {
                with alloc = self.alloc { exprs.try_push((operand, u8::from(mutbl == Mutbl::Mut))) }.map_err(|r| table_alloc(r.why))?;
            }
            Expr::OutRef { operand } => {
                with alloc = self.alloc { exprs.try_push((operand, 1)) }.map_err(|r| table_alloc(r.why))?;
            }
            // An inline constant sees no local of the body: it captures nothing.
            Expr::ConstBlock { .. } => {}
            Expr::Cast { operand, .. } => with alloc = self.alloc { exprs.try_push((operand, 0)) }.map_err(|r| table_alloc(r.why))?,
            // The Reference, "Place expressions and value expressions": the operands of a tuple
            // or array expression and a struct expression's field initializers are value
            // expressions, so a place there is moved (copied when `Copy`) into the aggregate,
            // whatever the aggregate's own context (`&(s, 1)` moves `s` too). Walked as reads,
            // `move || (1u8, s)` was not `FnOnce` and its body moved out of `&mut self`
            // (tempo vsock-proxy main.rs:210, a false E0507).
            Expr::Tuple { elems } | Expr::Array { elems } => {
                for &a in el(elems)? {
                    with alloc = self.alloc { exprs.try_push((a, USE_MOVE)) }.map_err(|r| table_alloc(r.why))?;
                }
            }
            Expr::Repeat { elem, .. } => with alloc = self.alloc { exprs.try_push((elem, 0)) }.map_err(|r| table_alloc(r.why))?,
            Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                for fi in self.body.field_init_list(fields)? {
                    with alloc = self.alloc { exprs.try_push((fi.expr, USE_MOVE)) }.map_err(|r| table_alloc(r.why))?;
                }
                if let Some(b) = base.expr() {
                    with alloc = self.alloc { exprs.try_push((b, 0)) }.map_err(|r| table_alloc(r.why))?;
                }
            }
            Expr::Index { base, index } => {
                with alloc = self.alloc { exprs.try_push((base, if usage == USE_MOVE { 0 } else { usage })) }.map_err(|r| table_alloc(r.why))?;
                with alloc = self.alloc { exprs.try_push((index, 0)) }.map_err(|r| table_alloc(r.why))?;
            }
            Expr::Closure { params, body, .. } => {
                // A nested closure's own bindings are bound; what it captures from outside is
                // captured by this one too.
                pats.clear();
                with alloc = self.alloc { pats.try_extend_from_slice(self.body.pat_list(params)?) }.map_err(table_alloc)?;
                self.mark_bound(pats, bound)?;
                with alloc = self.alloc { exprs.try_push((body, 0)) }.map_err(|r| table_alloc(r.why))?;
            }
            // Each argument is borrowed shared: a read.
            Expr::FormatArgs { args, .. } => {
                for &a in self.body.expr_list(args)? {
                    with alloc = self.alloc { exprs.try_push((a, 0)) }.map_err(|r| table_alloc(r.why))?;
                }
            }
            // `.await` and `.do` take their operand by value.
            Expr::Await(operand) | Expr::Do(operand) => with alloc = self.alloc { exprs.try_push((operand, USE_MOVE)) }.map_err(|r| table_alloc(r.why))?,
            Expr::Defer(body) => with alloc = self.alloc { exprs.try_push((body, 0)) }.map_err(|r| table_alloc(r.why))?,
            Expr::AsyncBlock { body, .. } => with alloc = self.alloc { exprs.try_push((body, 0)) }.map_err(|r| table_alloc(r.why))?,
            Expr::Underscore | Expr::OffsetOf { .. } => {}
            // An output writes its place (as an assignment's left side does); the rest read.
            Expr::Asm { operands, .. } => {
                for o in self.body.asm_operand_list(operands)? {
                    with alloc = self.alloc { exprs.try_push((o.expr, u8::from(o.kind.is_output() && o.out_expr.is_none()))) }.map_err(|r| table_alloc(r.why))?;
                    if let Some(x) = o.out_expr {
                        with alloc = self.alloc { exprs.try_push((x, 1)) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
            }
        }
        Ok(())
    }

    /// Whether a use of a local taken by value at `x` moves it: no autoref borrows it there
    /// and its type is not `Copy` (the Reference, "Capture modes": a moved non-`Copy` value is
    /// captured by value). An unknown type (`Copy` may hold) is not a move; with no `Copy`
    /// lang item in the world no type is known `Copy`-free, so nothing moves.
    pub(super) fn moved_out(&mut self, x: ExprId) -> Result<bool, Stop> {
        let kinds = self.adjust.column::<1>();
        for i in self.adjust.rows_rev(x) {
            let kind = kinds.get(i).ok_or(CheckError::Malformed(Malformed::Expr(x)))?;
            if matches!(kind, crate::columns::AdjustKind::Borrow { .. }) {
                return Ok(false);
            }
        }
        // A by-value method may autoderef to a Copy receiver. The value taken
        // is that adjusted value, while the pointer used to reach it stays put.
        let t = self.adjust.last_ty(x).unwrap_or(self.checked_expr_ty(x)?);
        // Without `Copy` nothing can be told copied: the finding names the lang item (the body
        // is tainted), and the use counts as a move, the Reference's case for a non-`Copy` place.
        let Some(copy) = self.need_lang(LangItem::Copy, At::Expr(x))? else { return Ok(true) };
        let t = self.ty.resolve(t)?;
        let args = self.mk_list(&[t])?;
        Ok(!self.ty.may_hold(crate::ty::Goal::Trait { trait_: copy, args }, &mut self.reads)?)
    }

    /// A wildcard does not read a local place. A call or a coercion in the
    /// discarded expression still evaluates its operands.
    pub(super) fn discarded_local(&self, e: ExprId) -> Result<bool, Stop> {
        Ok(matches!(self.body.expr(e)?, Expr::Local(_)) && !self.adjust.has(e))
    }

    /// Calls on a concrete closure use its inferred kind without an overloaded
    /// method row. For trait calls, the selected method supplied the adjustment.
    pub(crate) fn callee_capture_use(&mut self, call: ExprId, callee: ExprId) -> Option<u8> {
        if self.has_callee(call) {
            return Some(self.receiver_usage(callee));
        }
        let ty = self.ty.shallow_resolve(*self.expr_ty.get(callee.ix())?);
        let callable = self.view(ty);
        let kind = if let TyView::Closure(e, _) = callable {
            self.closure_kind_of(e)?
        } else if let TyView::ClosureOf { kind, .. } = callable {
            kind
        } else {
            return matches!(callable, TyView::FnPtr(..)).then_some(0);
        };
        Some(match kind {
            crate::ty::ClosureKind::Fn => 0,
            crate::ty::ClosureKind::FnMut => 1,
            crate::ty::ClosureKind::FnOnce => USE_MOVE,
        })
    }

    /// An autoref uses its borrow mode. A by-value receiver consumes or copies the place.
    fn receiver_usage(&self, receiver: ExprId) -> u8 {
        let kinds = self.adjust.column::<1>();
        self.adjust
            .rows_rev(receiver)
            .find_map(|i| {
                let &crate::columns::AdjustKind::Borrow { mutbl, .. } = kinds.get(i)? else { return None };
                Some(u8::from(mutbl == Mutbl::Mut))
            })
            .unwrap_or(USE_MOVE)
    }

    /// Marks every binding under the patterns in `stack` as bound (the stack is consumed).
    pub(crate) fn mark_bound(&self, stack: &mut Vec<PatId>, bound: &mut PatEpochSet<'a>) -> Result<(), Stop> {
        let mut steps = 0usize;
        while let Some(p) = stack.pop() {
            steps += 1;
            let budget = self.body.pats.len().saturating_add(1);
            if steps > budget || stack.len() > budget.saturating_sub(steps) {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            if !bound.insert_checked(p) {
                return Err(CheckError::Malformed(Malformed::Pat(p)).into());
            }
            match self.body.pat(p)? {
                Pat::Bind { sub: Some(s), .. } | Pat::Ref { inner: s, .. } => with alloc = self.alloc { stack.try_push(s) }.map_err(|r| table_alloc(r.why))?,
                Pat::Tuple { elems, .. } | Pat::TupleStruct { elems, .. } | Pat::Or { alts: elems } | Pat::Slice { elems, .. } => {
                    with alloc = self.alloc { stack.try_extend_from_slice(self.body.pat_list(elems)?) }.map_err(table_alloc)?;
                }
                Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                    for fp in self.body.field_pat_list(fields)? {
                        with alloc = self.alloc { stack.try_push(fp.pat) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
                Pat::Missing
                | Pat::Wild
                | Pat::Bind { sub: None, .. }
                | Pat::Lit(_)
                | Pat::NegLit(_)
                | Pat::Path(_)
                | Pat::Range { .. }
                | Pat::Regex { .. } => {}
            }
        }
        Ok(())
    }
}

#[cfg(test)]
#[test]
fn capture_probes_reuse_storage_but_clear_outer_bindings() {
    use crate::fixture::{Bb, Fx};
    use crate::infer::InferCtx;
    use crate::machine::Plant;
    use crate::world::Reads;

    let alloc = blaze_own::testing::heap().alloc();
    let mut b = Bb::new();
    let x = b.bind("x");
    let local = b.local(x);
    let borrow = b.borrow(Mutbl::Not, local);
    let inner = b.closure(&[], borrow);
    let outer = b.closure(&[x], inner);
    let fx = Fx::new();
    let mut cx = InferCtx::new_in(alloc);
    let reads = Reads::new_in(&fx, alloc);
    let mut m = Machine::new_in(b.view(ItemKey(42), outer), reads, &mut cx, Plant::None, alloc).expect("checker");
    assert!(m.captures_nothing(outer).expect("outer binds x"));
    let first_epoch = m.capture_bound.as_ref().expect("scratch").epoch;
    assert!(!m.captures_nothing(inner).expect("inner captures x"));
    assert_eq!(m.capture_bound.as_ref().expect("scratch").epoch, first_epoch + 1);
    assert!(m.captures.is_empty() && m.capture_uses.is_empty());
}

#[cfg(test)]
mod capability_lifetimes {
    use crate::fixture::{Bb, Fx};
    use crate::infer::InferPlant;
    use crate::machine::Plant;
    use crate::regions::Region;
    use crate::suite::check_body_by;
    use crate::{
        CaptureKind, ClosureKind, DiagCode, ItemKey, LangItem, Mutbl, Name, PClause, PNode, Places,
        UsingParam, UsingPassMode,
    };

    fn spawn_world() -> (Fx, ItemKey, ItemKey) {
        let mut fx = Fx::new();
        let sized = fx.tr("Sized", 1, [].into(), &[]);
        let copy = fx.tr("Copy", 1, [].into(), &[]);
        fx.lang(LangItem::Sized, sized);
        fx.lang(LangItem::Copy, copy);
        let f = fx.param(0);
        let args = fx.param(1);
        let once = fx.tr("FnOnce", 2, [].into(), &["Output"]);
        let sup = fx.bound(once, &[f, args]);
        let mutable = fx.tr("FnMut", 2, [sup].into(), &[]);
        let sup = fx.bound(mutable, &[f, args]);
        let shared = fx.tr("Fn", 2, [sup].into(), &[]);
        fx.lang(LangItem::FnOnce, once);
        fx.lang(LangItem::FnMut, mutable);
        fx.lang(LangItem::Fn, shared);
        let unit = fx.unit();
        let callable = fx.bound(shared, &[f, unit]);
        let output = fx.proj(once, &[f, unit], "Output", unit);
        let outlives = PClause::TypeOutlives { ty: f, region: Region::Static };
        let bounds = [callable, output, outlives];
        fx.func("spawn", 1, &[f], unit, bounds.into());

        let arena = fx.strukt("Arena", 0, &[]);
        let arena = fx.adt(arena, &[]);
        let borrowed = fx.r(Mutbl::Not, arena);
        fx.imp("impl Copy for &Arena", 0, borrowed, Some((copy, &[])), &[], [].into());
        let cap = UsingParam { name: Name::of("alloc"), param_index: 0, mutbl: Mutbl::Not };
        let use_alloc = fx.func("use_alloc", 0, &[borrowed], unit, [].into());
        fx.set_using_params(use_alloc, &[cap]);
        let caller = fx.func("caller", 0, &[borrowed], unit, [].into());
        fx.set_using_params(caller, &[cap]);
        let signature = fx.list(&[unit]);
        let pointer = fx.ty(PNode::FnPtr(signature, crate::ids::FnPtrHeader::RUST));
        fx.func("bare", 0, &[pointer], unit, [].into());

        fx.func("arena", 0, &[], arena, [].into());
        let actors = fx.strukt("Actors", 0, &[]);
        let actors = fx.adt(actors, &[]);
        let receiver = fx.r(Mutbl::Not, actors);
        let imp = fx.imp("impl Actors", 0, actors, None, &[], [].into());
        fx.impl_fn_own(imp, "spawn", true, 1, &[receiver, f], unit, bounds.into());
        let local = fx.func("local", 0, &[receiver], unit, [].into());
        fx.finish();
        (fx, caller, local)
    }

    #[test]
    fn proof_only_move_does_not_prevent_runtime_fn_pointer_coercion() {
        use crate::body::BodyView;
        use crate::world::Needs;
        use crate::{InferCtx, Outcome, check};

        let (fx, _, owner) = spawn_world();
        let mut b = Bb::new();
        let x = b.param("actors");
        let read = b.local(x);
        let logical = b.move_closure(&[], read);
        let discard = b.semi(logical);
        let proof = b.block(&[discard], None);
        let stmt = b.semi(proof);
        let body = b.block(&[stmt], None);
        let live = b.closure(&[], body);
        let bare = b.path(&["bare"]);
        let root = b.call(bare, &[live]);
        let view = BodyView { proof_blocks: &[proof], ..b.view(owner, root) };
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = InferCtx::new_in(alloc);
        let checked = match check(&view, &fx, &mut cx, &Needs::new_in(alloc), alloc).expect("check") {
            Outcome::Done(c) => c,
            Outcome::Need(n) => panic!("unexpected needs {n:?}"),
        };
        assert!(checked.diags.is_empty(), "{:?}", checked.diags);
        assert_eq!(checked.captures.column::<0>(), &[logical]);
        assert_eq!(checked.captures.column::<1>(), &[x]);
        assert_eq!(checked.capture_places.column::<0>(), &[logical]);
    }

    #[test]
    fn local_holding_a_returned_closure_cannot_erase_its_environment() {
        let (fx, owner, _) = spawn_world();
        let mut b = Bb::new();
        let alloc = b.param("alloc");
        let use_alloc = b.path(&["use_alloc"]);
        let call = b.call(use_alloc, &[]);
        let inner = b.move_closure(&[], call);
        let outer = b.closure(&[], inner);
        let returned = b.call(outer, &[]);
        let saved = b.bind("saved");
        let stmt = b.let_(saved, None, returned);
        let bare = b.path(&["bare"]);
        let arg = b.local(saved);
        let pass = b.call(bare, &[arg]);
        let root = b.block(&[stmt], Some(pass));
        let (ck, _) = check_body_by(&fx, &b, owner, root, Plant::None, InferPlant::None, false);
        let [diag] = ck.diags.as_slice() else { panic!("expected one mismatch, got {:?}", ck.diags) };
        assert_eq!(diag.code, DiagCode::Mismatch);
        assert_eq!(diag.at, b.view(owner, root).expr_range(arg));
        for (expr, mode) in [(inner, CaptureKind::ByValue), (outer, CaptureKind::ByRef)] {
            let mut fields = ck.env_fields_by::<Places>(expr);
            let field = fields.next().expect("missing forwarded reference");
            assert_eq!((field.base, field.how), (alloc, mode));
            assert!(fields.next().is_none());
        }
    }

    // The borrow checker proves F: 'static from the closure's region slots. Moving the
    // capability must retain the reference in those slots, even though the closure is Fn.
    #[test]
    fn move_into_static_bound_preserves_the_borrowed_capability() {
        let (fx, owner, _) = spawn_world();
        let mut b = Bb::new();
        let alloc = b.param("alloc");
        let use_alloc = b.path(&["use_alloc"]);
        let call = b.call(use_alloc, &[]);
        let closure = b.move_closure(&[], call);
        let spawn = b.path(&["spawn"]);
        let root = b.call(spawn, &[closure]);
        let (ck, _) = check_body_by(&fx, &b, owner, root, Plant::None, InferPlant::None, false);
        assert!(ck.diags.is_empty(), "{:?}", ck.diags);
        assert_eq!(ck.closures.column::<1>(), &[ClosureKind::Fn]);
        let [arg] = ck.call_using_args_of(call) else { panic!("expected one implicit argument") };
        assert_eq!((arg.binding, arg.pass), (alloc, UsingPassMode::CopyLocal));
        let mut fields = ck.env_fields_by::<Places>(closure);
        let field = fields.next().expect("the borrow checker needs the captured reference");
        assert!(fields.next().is_none());
        assert!(field.is_whole());
        assert_eq!((field.base, field.how), (alloc, CaptureKind::ByValue));
        assert_eq!(field.stored, Some(arg.target_ty));
        assert!(matches!(ck.types.view().node(arg.target_ty), Ok(PNode::Ref(Mutbl::Not, _))));
    }

    #[test]
    fn actor_spawn_rejects_local_region_used_only_by_a_nested_closure() {
        let (fx, _, owner) = spawn_world();
        let mut b = Bb::new();
        let actors = b.param("actors");
        let tmp = b.bind("tmp");
        let arena = b.path(&["arena"]);
        let init = b.call(arena, &[]);
        let region = b.let_(tmp, None, init);
        b.mark_region(region);
        let use_alloc = b.path(&["use_alloc"]);
        let call = b.call(use_alloc, &[]);
        let inner = b.closure(&[], call);
        let nested = b.bind("nested");
        let bind = b.let_(nested, None, inner);
        let body = b.block(&[bind], None);
        let outer = b.closure(&[], body);
        let receiver = b.local(actors);
        let spawn = b.method(receiver, "spawn", &[outer]);
        let root = b.block(&[region], Some(spawn));
        let (ck, _) = check_body_by(&fx, &b, owner, root, Plant::None, InferPlant::None, false);
        let [diag] = ck.diags.as_slice() else { panic!("expected one escape, got {:?}", ck.diags) };
        assert_eq!(diag.code, DiagCode::RegionEscape);
        assert_eq!(diag.at, b.view(owner, root).expr_range(outer));
        for closure in [inner, outer] {
            let mut fields = ck.env_fields_by::<Places>(closure);
            let field = fields.next().expect("each closure must carry the local region");
            assert_eq!((field.base, field.how), (tmp, CaptureKind::ByRef));
            assert!(fields.next().is_none());
        }
    }
}
