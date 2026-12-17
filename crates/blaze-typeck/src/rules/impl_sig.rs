//! Trait-impl method and associated-const signature & bound compatibility (rustc E0053 / E0276).
//!
//! Follows `rustc_hir_analysis::check::compare_impl_item::compare_impl_method` and
//! `compare_predicate_entailment`:
//! - When checking an item `owner` whose `assoc_parent` is a trait impl (`impl_header.trait_ ==
//!   Some(trait_)`) and the trait declares a matching item `trait_item`, compare:
//!   1. Parameter count, own generic count, const-vs-type generic parameter kinds, safety, ABI,
//!      and C-variadic flag (E0053).
//!   2. Each input type and the output type after substituting the trait's `[Self, trait_args..]`
//!      and mapping the method's own generics `j` to `impl_parent + j` (normalizing projections
//!      and handling RPITIT synthetic associated types in the trait's output) (E0053).
//!   3. Every where-clause of `owner` (including anonymous `impl Trait` argument bounds such as
//!      `deliver: impl FnOnce(Perform<FixedVec<...>>) -> Out`) against the trait-derived
//!      environment (`preds(impl_container)` + substituted `preds(trait_item)`, without assuming
//!      `owner`'s own method clauses) (E0276).
//!
//! Without this check, an impl method whose signature or `impl Trait` bound names a different
//! nominal type with the same identifier (e.g. `blaze_own::FixedVec` vs `blaze_machine::FixedVec`,
//! different `ItemKey`s and field layouts) would type-check internally against its own signature
//! while callers type-check against the trait signature, silently generating mismatched-layout code.

use blaze_own::{Alloc, Vec};

use crate::diag::{About, At, DiagCode, PendingDiag, PendingGoal};
use crate::error::{CheckError, Limit, Stop, table_alloc};
use crate::ids::{ItemKey, Name};
use crate::machine::{Lower, Machine};
use crate::portable::{PNode, PTy, PTys};
use crate::ty::{Cause, Goal, Ty, TyFlags, TyList, TyView, TypeCtx};
use crate::world::{AssocKind, PClause, World};

/// Maximum type nodes visited in one normalization pass.
const MOST_OUTPUT_NODES: usize = 1 << 16;

/// Maximum normalization rounds for nested associated-type projections when comparing signatures.
const MAX_NORM_ROUNDS: usize = 8;

enum ImplSigFinding {
    Types { at: At, expected: Ty, found: Ty },
    Unmet { at: At, found: Option<Ty>, goal: PendingGoal },
    UnmetConst { at: At, cond: ItemKey, found: Option<Ty> },
    UnmetForFields { at: At, container: Ty },
}

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// Checks `self.body.owner`'s signature and where-clauses against the corresponding trait
    /// item when `owner` belongs to a trait impl. Called at the start of [`Self::start_body`]
    /// BEFORE `owner`'s own where-clauses are assumed into `self.ty`.
    pub(crate) fn check_trait_impl_sig(&mut self) -> Result<(), Stop> {
        let owner = self.body.owner;
        let Some(parent) = self.reads.assoc_parent(owner)? else {
            return Ok(());
        };
        if !matches!(parent.kind, AssocKind::Fn { .. } | AssocKind::Const) {
            return Ok(());
        }
        let Some(header) = self.reads.impl_header(parent.container)? else {
            return Ok(());
        };
        let Some(trait_) = header.trait_ else {
            return Ok(());
        };
        let Some(trait_assoc) = self.reads.assoc_item(trait_, parent.name)? else {
            return Ok(());
        };
        let Some(impl_sig) = self.reads.fn_sig(owner)? else {
            return Ok(());
        };
        let Some(trait_sig) = self.reads.fn_sig(trait_assoc.item)? else {
            return Ok(());
        };

        let root_at = At::Expr(self.body.root);
        if impl_sig.inputs.len() != trait_sig.inputs.len() {
            let expected = u32::try_from(trait_sig.inputs.len()).unwrap_or(u32::MAX);
            let got = u32::try_from(impl_sig.inputs.len()).unwrap_or(u32::MAX);
            self.diag(DiagCode::MethodSignatureMismatch, root_at, About::Count { expected, got, found: None });
            return Ok(());
        }
        if impl_sig.own_count != trait_sig.own_count {
            self.diag(
                DiagCode::MethodSignatureMismatch,
                root_at,
                About::Count { expected: trait_sig.own_count, got: impl_sig.own_count, found: None },
            );
            return Ok(());
        }
        if parent.kind != trait_assoc.kind
            || impl_sig.self_param != trait_sig.self_param
            || impl_sig.fn_mode != trait_sig.fn_mode
            || impl_sig.header != trait_sig.header
            || impl_sig.c_variadic != trait_sig.c_variadic
        {
            self.diag(
                DiagCode::MethodSignatureMismatch,
                root_at,
                About::Rule {
                    rule: "items.impl.trait",
                    says: "impl method has incompatible receiver, mode, safety, ABI, or variadic signature for trait",
                },
            );
        }
        // G5: Validate `using` capability clause parity (`using_params` count/positions and
        // `return_region` presence). Pairwise parameter types (including trailing `using` params)
        // are checked in step 5 below.
        if impl_sig.using_params.len() != trait_sig.using_params.len() {
            let expected = u32::try_from(trait_sig.using_params.len()).unwrap_or(u32::MAX);
            let got = u32::try_from(impl_sig.using_params.len()).unwrap_or(u32::MAX);
            self.diag(DiagCode::MethodSignatureMismatch, root_at, About::Count { expected, got, found: None });
            return Ok(());
        }
        for (iu, tu) in impl_sig.using_params.iter().zip(trait_sig.using_params.iter()) {
            if iu.param_index != tu.param_index {
                self.diag(
                    DiagCode::MethodSignatureMismatch,
                    root_at,
                    About::Rule {
                        rule: "items.impl.trait",
                        says: "impl method `using` capability parameter position does not match trait",
                    },
                );
                return Ok(());
            }
        }
        if impl_sig.return_region.is_some() != trait_sig.return_region.is_some() {
            self.diag(
                DiagCode::MethodSignatureMismatch,
                root_at,
                About::Rule {
                    rule: "items.impl.trait",
                    says: "impl method return region annotation (`-> T in r`) does not match trait",
                },
            );
        }

        let impl_total = impl_sig.parent_count.checked_add(impl_sig.own_count)
            .ok_or(CheckError::Limit(Limit::Table))?;
        let trait_total = trait_sig.parent_count.checked_add(trait_sig.own_count)
            .ok_or(CheckError::Limit(Limit::Table))?;
        if impl_total.max(trait_total) > super::lit_path::MAX_PATH_ARGS {
            return Err(CheckError::Limit(Limit::Table).into());
        }
        let impl_consts = self.reads.const_params(owner)?;
        let trait_consts = self.reads.const_params(trait_assoc.item)?;
        for j in 0..trait_sig.own_count {
            let impl_idx = impl_sig.parent_count + j;
            let trait_idx = trait_sig.parent_count + j;
            if impl_consts.type_of(impl_idx).is_some() != trait_consts.type_of(trait_idx).is_some() {
                self.diag(
                    DiagCode::MethodSignatureMismatch,
                    root_at,
                    About::Rule {
                        rule: "items.impl.trait",
                        says: "impl method generic parameter kind (type vs const) does not match trait",
                    },
                );
                return Ok(());
            }
        }

        let impl_preds = self.reads.predicates(parent.container)?;
        let trait_preds = self.reads.predicates(trait_assoc.item)?;
        let owner_preds = self.reads.predicates(owner)?;

        // Collect all findings inside a clean probe so none of the temporary trait-derived
        // assumptions, obligations, or probe-local inference variables leak into the body walk.
        let mut findings: Vec<ImplSigFinding, Alloc<'a>> = Vec::new_in(self.alloc);
        let probe_res: Result<(), Stop> = self.probe(|m| {
            // 1. Assume the impl header's predicates (e.g. `B: DirectFsBackend`).
            for clause in impl_preds.clauses {
                m.assume_pclause(*clause, impl_preds.types, Lower::Assumed)?;
            }

            // 2. Build `trait_subst` mapping `[Self, trait_args.., method_own..]` into `owner`'s
            //    generic parameter indices, and `impl_ident` mapping `owner`'s own indices to
            //    themselves (for `Lower::NormalizedArgs`).
            let header_trait_args = header.types.list(header.trait_args.list())?;
            let header_arg_count = crate::table_index(header_trait_args.len())?;
            if trait_sig.parent_count.checked_sub(1) != Some(header_arg_count) {
                return Err(CheckError::Malformed(crate::error::Malformed::List {
                    column: "trait method parent arguments",
                    start: header.trait_args.list().start,
                    len: header_arg_count,
                }).into());
            }
            let trait_cap = crate::u32_to_usize(trait_total);
            let mut trait_args = crate::scratch_vec::<Ty>(m.alloc);
            with alloc = m.alloc { trait_args.try_reserve(trait_cap) }.map_err(table_alloc)?;
            let value = m.lower(header.types, header.self_ty, Lower::Assumed, Cause::Body)?;
            with alloc = m.alloc { trait_args.try_push(value) }.map_err(|r| table_alloc(r.why))?;
            for &t in header_trait_args {
                let value = m.lower(header.types, t, Lower::Assumed, Cause::Body)?;
                with alloc = m.alloc { trait_args.try_push(value) }.map_err(|r| table_alloc(r.why))?;
            }
            for j in 0..trait_sig.own_count {
                let idx = impl_sig.parent_count + j;
                let view = if impl_consts.type_of(idx).is_some() {
                    TyView::ConstParam(idx)
                } else {
                    TyView::Param(idx)
                };
                with alloc = m.alloc { trait_args.try_push(m.mk(view)?) }.map_err(|r| table_alloc(r.why))?;
            }
            let trait_subst = m.mk_list(&trait_args)?;

            let impl_cap = crate::u32_to_usize(impl_total);
            let mut impl_ident_vec = crate::scratch_vec::<Ty>(m.alloc);
            with alloc = m.alloc { impl_ident_vec.try_reserve(impl_cap) }.map_err(table_alloc)?;
            for idx in 0..impl_total {
                let view = if impl_consts.type_of(idx).is_some() {
                    TyView::ConstParam(idx)
                } else {
                    TyView::Param(idx)
                };
                with alloc = m.alloc { impl_ident_vec.try_push(m.mk(view)?) }.map_err(|r| table_alloc(r.why))?;
            }
            let impl_ident = m.mk_list(&impl_ident_vec)?;

            // 3. Assume the trait method's predicates (substituted into `owner`'s param space),
            //    skipping:
            //    - the exact `Self: Trait<TraitArgs>` self-clause, AND
            //    - any trait bound ALREADY provable with certainty under `impl_preds` + impls
            //      (e.g. `Batch<CAP>: Request` from `trait Handler<R: Request>`).
            //    In the next solver (`blaze-solve/src/alias.rs`), assuming an already-implemented
            //    trait bound into `ParamEnv` causes `NormalizesTo` to take `Via::ParamEnv` and
            //    emit `Rule::Rigid`, shadowing the impl's associated type definition!
            //    Run two passes: first assume non-redundant clauses (normalizing concrete aliases
            //    using `impl_preds` + impls), then re-normalize any clauses whose projections can
            //    now normalize via newly assumed projection bounds.
            let mut assumed_goals = blaze_hash::HashSet::new_in(m.alloc);
            for clause in trait_preds.clauses {
                if Self::is_trait_self_clause(*clause, trait_, trait_sig.parent_count, trait_preds.types)? {
                    continue;
                }
                let Some(goal) = m.lower_pclause_normalized(*clause, trait_preds.types, trait_subst)? else {
                    continue;
                };
                if matches!(goal, Goal::Trait { .. }) && m.goal_holds_certain(goal)? {
                    continue;
                }
                m.ty.assume(goal)?;
                assumed_goals.insert(goal);
            }
            for clause in trait_preds.clauses {
                if Self::is_trait_self_clause(*clause, trait_, trait_sig.parent_count, trait_preds.types)? {
                    continue;
                }
                let Some(norm_goal) = m.lower_pclause_normalized(*clause, trait_preds.types, trait_subst)? else {
                    continue;
                };
                if assumed_goals.contains(&norm_goal) {
                    continue;
                }
                if matches!(norm_goal, Goal::Trait { .. }) && m.goal_holds_certain(norm_goal)? {
                    continue;
                }
                m.ty.assume(norm_goal)?;
                assumed_goals.insert(norm_goal);
            }

            // 4. Check const parameter declared types for matching own const generics.
            for j in 0..trait_sig.own_count {
                let impl_idx = impl_sig.parent_count + j;
                let trait_idx = trait_sig.parent_count + j;
                if let (Some(it), Some(tt)) = (impl_consts.type_of(impl_idx), trait_consts.type_of(trait_idx)) {
                    let expected = m.lower(trait_consts.types, tt, Lower::NormalizedArgs(trait_subst), Cause::Body)?;
                    let found = m.lower(impl_consts.types, it, Lower::NormalizedArgs(impl_ident), Cause::Body)?;
                    if !m.impl_sig_types_equal(expected, found)? {
                        findings.push(ImplSigFinding::Types {
                            at: root_at,
                            expected: m.probe_safe_ty(expected, trait_consts.types, tt, trait_subst)?,
                            found: m.probe_safe_ty(found, impl_consts.types, it, impl_ident)?,
                        });
                    }
                }
            }

            // 5. Compare every input parameter type pairwise (E0053).
            for (i, (&trait_in, &impl_in)) in trait_sig.inputs.iter().zip(impl_sig.inputs.iter()).enumerate() {
                let expected = m.lower_fully_normalized(trait_sig.types, trait_in, trait_subst)?;
                let found = m.lower_fully_normalized(impl_sig.types, impl_in, impl_ident)?;
                if !m.impl_sig_types_equal(expected, found)? {
                    let at = m.body.params.get(i).copied().map_or(root_at, At::Pat);
                    findings.push(ImplSigFinding::Types {
                        at,
                        expected: m.probe_safe_ty(expected, trait_sig.types, trait_in, trait_subst)?,
                        found: m.probe_safe_ty(found, impl_sig.types, impl_in, impl_ident)?,
                    });
                }
            }

            // 6. Compare output type (E0053), respecting RPITIT synthetic opaques in the trait's
            //    output (`-> impl Trait` / `async fn` in traits) and blaze's `-> _` / `-> Result<T, _>`.
            if !Self::ptys_has_infer(impl_sig.types, impl_sig.output, m.alloc)? {
                let rpitit_rows = m.impl_rpitit_rows(trait_, trait_sig.types, trait_sig.output)?;
                let prev_rpitit = core::mem::replace(&mut m.rpitit, rpitit_rows);
                let expected_res = m.lower_fully_normalized(trait_sig.types, trait_sig.output, trait_subst);
                m.rpitit = prev_rpitit;
                let expected = expected_res?;
                let found = m.lower_fully_normalized(impl_sig.types, impl_sig.output, impl_ident)?;
                if !m.impl_sig_types_equal(expected, found)? {
                    findings.push(ImplSigFinding::Types {
                        at: root_at,
                        expected: m.probe_safe_ty(expected, trait_sig.types, trait_sig.output, trait_subst)?,
                        found: m.probe_safe_ty(found, impl_sig.types, impl_sig.output, impl_ident)?,
                    });
                }
            }

            // 7. Check every where-clause of `owner` (including anonymous `impl Trait` parameter
            //    bounds) against the trait-derived environment (E0276).
            for clause in owner_preds.clauses {
                let Some(goal) = m.lower_pclause_normalized(*clause, owner_preds.types, impl_ident)? else {
                    continue;
                };
                if m.goal_has_infer(goal) {
                    continue;
                }
                // An impl-only requirement must follow from the trait environment.
                // Ambiguity can keep a lookup candidate alive but cannot prove entailment.
                if !m.goal_holds_certain(goal)? {
                    let at = m.impl_clause_place(goal, impl_sig, root_at);
                    match goal {
                        Goal::Trait { trait_, args } => {
                            let found = (m.ty.list_len(args) > 0).then(|| m.ty.list_get(args, 0));
                            findings.push(ImplSigFinding::Unmet {
                                at,
                                found,
                                goal: PendingGoal::Trait { trait_, args },
                            });
                        }
                        Goal::Projection { trait_, args, name, term } => {
                            let found = (m.ty.list_len(args) > 0).then(|| m.ty.list_get(args, 0));
                            findings.push(ImplSigFinding::Unmet {
                                at,
                                found,
                                goal: PendingGoal::Projection { trait_, args, name, term },
                            });
                        }
                        Goal::ConstHolds { cond, args } => {
                            let found = (m.ty.list_len(args) > 0).then(|| m.ty.list_get(args, 0));
                            findings.push(ImplSigFinding::UnmetConst { at, cond, found });
                        }
                        Goal::ForFields { container, .. } => {
                            findings.push(ImplSigFinding::UnmetForFields { at, container });
                        }
                        Goal::WellFormed(_) => {}
                    }
                }
            }

            Ok(())
        });
        probe_res?;

        // Emit collected findings outside the rolled-back probe.
        for f in findings {
            match f {
                ImplSigFinding::Types { at, expected, found } => {
                    self.diag(DiagCode::MethodSignatureMismatch, at, About::types(expected, found));
                }
                ImplSigFinding::Unmet { at, found, goal } => {
                    self.errors = self.errors.saturating_add(1);
                    self.diags.push(PendingDiag::unmet(DiagCode::StricterImplRequirement, at, found, goal, None));
                }
                ImplSigFinding::UnmetConst { at, cond, found } => {
                    self.errors = self.errors.saturating_add(1);
                    self.diags.push(PendingDiag::because(
                        DiagCode::StricterImplRequirement,
                        at,
                        crate::diag::Because::False(cond),
                        found,
                        None,
                    ));
                }
                ImplSigFinding::UnmetForFields { at, container } => {
                    self.diag(DiagCode::StricterImplRequirement, at, About::found(container));
                }
            }
        }
        Ok(())
    }

    /// Whether `clause` is the trait's own `Self: trait_<Param(0), Param(1), ..>` self-clause.
    fn is_trait_self_clause(clause: PClause, trait_: ItemKey, parent_count: u32, types: PTys<'_>) -> Result<bool, CheckError> {
        let PClause::Trait { trait_: t, args } = clause else {
            return Ok(false);
        };
        if t != trait_ {
            return Ok(false);
        }
        let list = types.list(args)?;
        if list.len() != crate::u32_to_usize(parent_count) {
            return Ok(false);
        }
        for (i, &pty) in (0..parent_count).zip(list.iter()) {
            if !matches!(types.node(pty)?, PNode::Param(p) | PNode::ConstParam(p) if i == p) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Lowers `clause` under `mode` and assumes it into `self.ty`.
    fn assume_pclause(&mut self, clause: PClause, types: PTys<'_>, mode: Lower) -> Result<(), Stop> {
        let goal = match clause {
            PClause::Trait { trait_, args } => {
                let args = self.lower_list_with(types, args, mode)?;
                Goal::Trait { trait_, args }
            }
            PClause::Projection { trait_, args, name, term } => {
                let args = self.lower_list_with(types, args, mode)?;
                let term = self.lower(types, term, mode, Cause::Body)?;
                Goal::Projection { trait_, args, name, term }
            }
            PClause::Const { cond, args } => {
                let args = self.lower_list_with(types, args, mode)?;
                Goal::ConstHolds { cond, args }
            }
            PClause::ForFields { container, trait_, args } => {
                let container = self.lower(types, container, mode, Cause::Body)?;
                let args = self.lower_list_with(types, args, mode)?;
                Goal::ForFields { container, trait_, args }
            }
            PClause::TypeOutlives { .. } | PClause::RegionOutlives { .. } | PClause::RowLacks { .. } => return Ok(()),
        };
        self.ty.assume(goal)?;
        Ok(())
    }

    /// Lowers `clause` substituted by `subst` with projections normalized.
    fn lower_pclause_normalized(
        &mut self,
        clause: PClause,
        types: PTys<'_>,
        subst: TyList,
    ) -> Result<Option<Goal>, Stop> {
        let lower_list = |m: &mut Self, l: crate::ids::List| -> Result<TyList, Stop> {
            let src = types.list(l)?;
            let mut out = crate::scratch_vec::<Ty>(m.alloc);
            with alloc = m.alloc { out.try_reserve(src.len().min(super::MAX_INITIAL_CAPACITY)) }.map_err(table_alloc)?;
            for &t in src {
                with alloc = m.alloc { out.try_push(m.lower_fully_normalized(types, t, subst)?) }.map_err(|r| table_alloc(r.why))?;
            }
            m.mk_list(&out)
        };
        let goal = match clause {
            PClause::Trait { trait_, args } => Goal::Trait { trait_, args: lower_list(self, args)? },
            PClause::Projection { trait_, args, name, term } => {
                let args = lower_list(self, args)?;
                let term = self.lower_fully_normalized(types, term, subst)?;
                Goal::Projection { trait_, args, name, term }
            }
            PClause::Const { cond, args } => Goal::ConstHolds { cond, args: lower_list(self, args)? },
            PClause::ForFields { container, trait_, args } => {
                let container = self.lower_fully_normalized(types, container, subst)?;
                let args = lower_list(self, args)?;
                Goal::ForFields { container, trait_, args }
            }
            PClause::TypeOutlives { .. } | PClause::RegionOutlives { .. } | PClause::RowLacks { .. } => return Ok(None),
        };
        Ok(Some(goal))
    }

    fn lower_list_with(&mut self, types: PTys<'_>, l: crate::ids::List, mode: Lower) -> Result<TyList, Stop> {
        let src = types.list(l)?;
        let mut out = crate::scratch_vec::<Ty>(self.alloc);
        with alloc = self.alloc { out.try_reserve(src.len().min(super::MAX_INITIAL_CAPACITY)) }.map_err(table_alloc)?;
        for &t in src {
            with alloc = self.alloc { out.try_push(self.lower(types, t, mode, Cause::Body)?) }.map_err(|r| table_alloc(r.why))?;
        }
        self.mk_list(&out)
    }

    /// Lowers `pty` with `Lower::NormalizedArgs(subst)` and repeatedly normalizes any newly exposed
    /// aliases (e.g. `type A = Self::B; type B = u32;`), bounded by [`MAX_NORM_ROUNDS`].
    fn lower_fully_normalized(&mut self, types: PTys<'_>, pty: PTy, subst: TyList) -> Result<Ty, Stop> {
        let mut t = self.lower(types, pty, Lower::NormalizedArgs(subst), Cause::Body)?;
        for _ in 0..MAX_NORM_ROUNDS {
            if !self.ty.ty_flags(t).has(TyFlags::HAS_ALIAS) {
                return Ok(t);
            }
            let next = self.normalize_ty_rigid(t)?;
            if next == t {
                return Ok(t);
            }
            t = next;
        }
        if self.ty.ty_flags(t).has(TyFlags::HAS_ALIAS) {
            return Err(CheckError::Limit(Limit::Steps).into());
        }
        Ok(t)
    }

    /// One bottom-up pass normalizing every `TyView::Alias` via `self.ty.normalize` without
    /// creating fresh inference variables (leaving rigid aliases intact).
    fn normalize_ty_rigid(&mut self, root: Ty) -> Result<Ty, Stop> {
        if !self.ty.ty_flags(root).has(TyFlags::HAS_ALIAS) {
            return Ok(root);
        }
        let mut done: blaze_hash::HashMap<Ty, Ty, Alloc<'a>> = blaze_hash::HashMap::new_in(self.alloc);
        let mut stack = crate::scratch_vec::<(Ty, bool)>(self.alloc);
        let mut kids: Vec<Ty, Alloc<'a>> = Vec::new_in(self.alloc);
        let mut items = crate::scratch_vec::<Ty>(self.alloc);
        with alloc = self.alloc { stack.try_push((root, false)) }.map_err(|r| table_alloc(r.why))?;
        let mut steps = 0usize;
        while let Some((t, expanded)) = stack.pop() {
            let t = self.ty.shallow_resolve(t);
            if done.contains_key(&t) {
                continue;
            }
            steps += 1;
            if steps > MOST_OUTPUT_NODES {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            let view = self.ty.view(t);
            if !expanded {
                with alloc = self.alloc { stack.try_push((t, true)) }.map_err(|r| table_alloc(r.why))?;
                kids.clear();
                let available = (MOST_OUTPUT_NODES - steps).checked_sub(stack.len())
                    .ok_or(CheckError::Limit(Limit::Steps))?;
                self.bounded_ty_children(view, &mut kids, available)?;
                for &c in kids.iter().rev() {
                    if self.ty.ty_flags(c).has(TyFlags::HAS_ALIAS) && !done.contains_key(&c) {
                        with alloc = self.alloc { stack.try_push((c, false)) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
                continue;
            }
            let norm_child = |m: &mut Self, c: Ty, done: &blaze_hash::HashMap<Ty, Ty, Alloc<'a>>| -> Ty {
                let c = m.ty.shallow_resolve(c);
                done.get(&c).copied().unwrap_or(c)
            };
            let norm_list = |m: &mut Self,
                             l: TyList,
                             done: &blaze_hash::HashMap<Ty, Ty, Alloc<'a>>,
                             items: &mut blaze_own::cap::Vec<Ty>|
             -> Result<TyList, Stop> {
                if !m.ty.list_flags(l).has(TyFlags::HAS_ALIAS) {
                    return Ok(l);
                }
                items.clear();
                let n = m.ty.list_len(l);
                let mut changed = false;
                for i in 0..n {
                    let old = m.ty.list_get(l, i);
                    let new = norm_child(m, old, done);
                    changed |= new != old;
                    with alloc = m.alloc { items.try_push(new) }.map_err(|r| table_alloc(r.why))?;
                }
                if changed { m.mk_list(items) } else { Ok(l) }
            };
            let rebuilt = match view {
                TyView::Alias { trait_, name, args } => {
                    let args = norm_list(self, args, &done, &mut items)?;
                    match self.ty.normalize(trait_, args, name, &mut self.reads)? {
                        Some(crate::ty::Normalized::Certain(v) | crate::ty::Normalized::Ambiguous(v)) => {
                            self.ty.resolve(v)?
                        }
                        None => self.mk(TyView::Alias { trait_, name, args })?,
                    }
                }
                TyView::Tuple(l) => {
                    let l = norm_list(self, l, &done, &mut items)?;
                    self.mk(TyView::Tuple(l))?
                }
                TyView::Record(s, l) => {
                    let l = norm_list(self, l, &done, &mut items)?;
                    self.mk(TyView::Record(s, l))?
                }
                TyView::Union(l) => {
                    let l = norm_list(self, l, &done, &mut items)?;
                    self.mk(TyView::Union(l))?
                }
                TyView::Ref(m, c) => {
                    let c = norm_child(self, c, &done);
                    self.ty.rebuild_view(t, TyView::Ref(m, c))?
                }
                TyView::OutRef(c) => {
                    let c = norm_child(self, c, &done);
                    self.ty.rebuild_view(t, TyView::OutRef(c))?
                }
                TyView::Ptr(m, c) => {
                    let c = norm_child(self, c, &done);
                    self.mk(TyView::Ptr(m, c))?
                }
                TyView::Array(e, n) => {
                    let e = norm_child(self, e, &done);
                    let n = norm_child(self, n, &done);
                    self.mk(TyView::Array(e, n))?
                }
                TyView::Slice(c) => {
                    let c = norm_child(self, c, &done);
                    self.mk(TyView::Slice(c))?
                }
                TyView::Pat(b, l) => {
                    let b = norm_child(self, b, &done);
                    let l = norm_list(self, l, &done, &mut items)?;
                    self.mk(TyView::Pat(b, l))?
                }
                TyView::Adt(k, l) => {
                    let l = norm_list(self, l, &done, &mut items)?;
                    self.mk(TyView::Adt(k, l))?
                }
                TyView::FnDef(k, l) => {
                    let l = norm_list(self, l, &done, &mut items)?;
                    self.mk(TyView::FnDef(k, l))?
                }
                TyView::FnPtr(l, h) => {
                    let l = norm_list(self, l, &done, &mut items)?;
                    self.ty.rebuild_view(t, TyView::FnPtr(l, h))?
                }
                TyView::Opaque(k, l) => {
                    let l = norm_list(self, l, &done, &mut items)?;
                    self.mk(TyView::Opaque(k, l))?
                }
                TyView::Dynamic(l) => {
                    let l = norm_list(self, l, &done, &mut items)?;
                    self.ty.rebuild_view(t, TyView::Dynamic(l))?
                }
                TyView::ExTrait(k, l) => {
                    let l = norm_list(self, l, &done, &mut items)?;
                    self.ty.rebuild_view(t, TyView::ExTrait(k, l))?
                }
                TyView::ExProj { trait_, name, args_term } => {
                    let args_term = norm_list(self, args_term, &done, &mut items)?;
                    self.ty.rebuild_view(t, TyView::ExProj { trait_, name, args_term })?
                }
                TyView::Bool | TyView::Char | TyView::Int(_) | TyView::Uint(_) | TyView::Float(_)
                | TyView::Str | TyView::Never | TyView::Closure(..) | TyView::ClosureOf { .. }
                | TyView::CoroutineOf { .. } | TyView::Future(..) | TyView::Param(_) | TyView::Infer(_)
                | TyView::Error | TyView::ConstValue { .. } | TyView::ConstParam(_) | TyView::ConstInfer(_)
                | TyView::ExAuto(_) | TyView::Foreign(_) => t,
            };
            done.insert(t, rebuilt);
        }
        Ok(done.get(&root).copied().unwrap_or(root))
    }

    /// Tests whether `goal` holds with certainty in the current probe env without leaving any
    /// state behind.
    pub(super) fn goal_holds_certain(&mut self, goal: Goal) -> Result<bool, Stop> {
        self.probe(|m| {
            m.ty.register(crate::ty::Obligation { goal, cause: Cause::Body })?;
            m.ty.select_all(&mut m.reads)?;
            Ok(m.ty.next_error().is_none())
        })
    }

    /// Tests whether `expected` and `found` are equal in the current trait-derived probe env.
    fn impl_sig_types_equal(&mut self, expected: Ty, found: Ty) -> Result<bool, Stop> {
        if expected == found {
            return Ok(true);
        }
        self.probe(|m| {
            if !m.unify_at(expected, found, Cause::Body)? {
                return Ok(false);
            }
            m.ty.select_all(&mut m.reads)?;
            Ok(m.ty.next_error().is_none())
        })
    }

    /// Returns a `Ty` safe to store in a diagnostic after the probe rolls back (no probe-local
    /// inference variables).
    fn probe_safe_ty(&mut self, t: Ty, types: PTys<'_>, pty: PTy, subst: TyList) -> Result<Ty, Stop> {
        let t = self.ty.resolve(t)?;
        if !self.ty.ty_flags(t).has(TyFlags::HAS_INFER) {
            return Ok(t);
        }
        let fallback = self.lower(types, pty, Lower::NormalizedArgs(subst), Cause::Body)?;
        if !self.ty.ty_flags(fallback).has(TyFlags::HAS_INFER) {
            return Ok(fallback);
        }
        Ok(self.common.err)
    }

    /// Whether `goal` mentions any inference variable (so it cannot escape a rolled-back probe).
    fn goal_has_infer(&self, goal: Goal) -> bool {
        match goal {
            Goal::Trait { args, .. } | Goal::ConstHolds { args, .. } => {
                self.ty.list_flags(args).has(TyFlags::HAS_INFER)
            }
            Goal::Projection { args, term, .. } => {
                self.ty.list_flags(args).has(TyFlags::HAS_INFER) || self.ty.ty_flags(term).has(TyFlags::HAS_INFER)
            }
            Goal::ForFields { container, args, .. } => {
                self.ty.ty_flags(container).has(TyFlags::HAS_INFER) || self.ty.list_flags(args).has(TyFlags::HAS_INFER)
            }
            Goal::WellFormed(t) => self.ty.ty_flags(t).has(TyFlags::HAS_INFER),
        }
    }

    /// RPITIT rows `(opaque, trait_, synthetic_name)` for any return-position `impl Trait`
    /// opaques in `trait_`'s method output, so `lower_fully_normalized` projects them through
    /// this impl's synthetic associated types (matching concrete or `async fn` return types).
    fn impl_rpitit_rows(
        &mut self,
        trait_: ItemKey,
        types: PTys<'_>,
        output: PTy,
    ) -> Result<Vec<(ItemKey, ItemKey, Name), Alloc<'a>>, Stop> {
        let mut rows: Vec<(ItemKey, ItemKey, Name), Alloc<'a>> = Vec::new_in(self.alloc);
        let mut opaques = blaze_hash::HashSet::new_in(self.alloc);
        let mut work = crate::selected::TypeStack::new(&[output], self.alloc)?;
        while let Some(t) = work.pop() {
            let node = types.node(t)?;
            if let PNode::Opaque(o, _) = node {
                opaques.insert(o);
            }
            work.children(types, t, node)?;
        }
        if opaques.is_empty() {
            return Ok(rows);
        }
        let Some(def) = self.reads.trait_def(trait_)? else {
            return Ok(rows);
        };
        for a in def.assoc_types.iter().filter(|a| opaques.contains(&a.item)) {
            rows.push((a.item, trait_, a.name));
        }
        Ok(rows)
    }

    /// Picks the best diagnostic place for a stricter impl-method predicate: if the clause's
    /// self type is a generic parameter `Param(p)` used directly as input parameter `i` (such as
    /// an anonymous `impl Trait` argument `deliver: impl FnOnce(...)`), point at that parameter's
    /// pattern; otherwise fall back to `root_at`.
    fn impl_clause_place(
        &self,
        goal: Goal,
        impl_sig: crate::world::FnSig<'_>,
        root_at: At,
    ) -> At {
        let self_ty = match goal {
            Goal::Trait { args, .. } | Goal::Projection { args, .. } if self.ty.list_len(args) > 0 => {
                Some(self.ty.list_get(args, 0))
            }
            Goal::Trait { .. } | Goal::Projection { .. } | Goal::WellFormed(_)
            | Goal::ConstHolds { .. } | Goal::ForFields { .. } => None,
        };
        if let Some(TyView::Param(p)) = self_ty.map(|st| self.ty.view(st)) {
            for (i, &in_ty) in impl_sig.inputs.iter().enumerate() {
                if matches!(impl_sig.types.node(in_ty), Ok(PNode::Param(ip)) if ip == p) {
                    if let Some(&pat) = self.body.params.get(i) {
                        return At::Pat(pat);
                    }
                }
            }
        }
        root_at
    }
}
