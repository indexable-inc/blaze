//! Unbounded inductive Verification Condition (VC) generator via weakest-precondition (WP)
//! calculus with frame-preserving loop havoc.
//!
//! For every `while cond invariant(I) { body }` loop, this generator emits **unbounded inductive**
//! Hoare verification conditions — proving properties for ALL `N ∈ 0..usize::MAX` without loop
//! unrolling:
//!
//! 1. **Loop Base Case:** `pre ==> I`
//! 2. **Loop Inductive Step:** `(I[M := v_iter] ∧ cond[M := v_iter]) ==> wp(body, I)[M := v_iter]`
//! 3. **Body Safety Obligations:** every `IndexCheck`, `DisjointCheck`, `NonOverflowCheck`, and
//!    `Assert` inside `body` under `I[M := v_iter] ∧ cond[M := v_iter]`
//! 4. **Post-Loop & Postcondition:** `(I[M := v_exit] ∧ ¬cond[M := v_exit]) ==> Q[M := v_exit]`
//!
//! Variables **not** modified by the loop body (`v ∉ M`) remain un-havoced so facts established
//! before the loop (such as `n == len(xs)`) are automatically preserved across every iteration
//! and after loop exit.

#![blaze::sans_io]

use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{Alloc, BrandedAlloc, DropWith, LinearGuard, UnmanagedVec, Vec as OwnVec};

use crate::ir::{
    Expr, ExprId, FnContract, Pred, PredId, StepBudget, Stmt, StmtId, VarId, VcId, VerifyError,
    VerifyIr,
};
use crate::plant::VerifyPlant;

/// Semantic origin of a generated verification condition.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum VcKind {
    /// Function `ensures` postcondition.
    Postcondition,
    /// Loop invariant established upon entering `loop_stmt` (`pre ==> invariant`).
    LoopBaseCase { loop_stmt: StmtId },
    /// Loop invariant preserved by an arbitrary iteration (`(invariant && cond) ==> wp(body, invariant)`).
    LoopInductiveStep { loop_stmt: StmtId },
    /// Array/slice index safety (`0 <= idx && idx < len`).
    IndexBounds { label: u32 },
    /// Disjoint index safety (`i != j`, enabling zero-cost `get_disjoint_mut`).
    DisjointIndex { label: u32 },
    /// Non-overflow / explicit integer range obligation (`min <= expr && expr <= max`).
    Overflow { label: u32 },
    /// Explicit user `assert` obligation.
    Assertion { label: u32 },
}

impl VcKind {
    /// Human-readable static tag for diagnostics and SMT-LIB2 comments.
    #[inline]
    pub const fn tag(self) -> &'static str {
        match self {
            VcKind::Postcondition => "postcondition",
            VcKind::LoopBaseCase { .. } => "loop_base_case",
            VcKind::LoopInductiveStep { .. } => "loop_inductive_step",
            VcKind::IndexBounds { .. } => "index_bounds",
            VcKind::DisjointIndex { .. } => "disjoint_index",
            VcKind::Overflow { .. } => "overflow",
            VcKind::Assertion { .. } => "assertion",
        }
    }
}

/// One standalone verification obligation produced by [`generate_vcs`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VcObligation {
    pub id: VcId,
    pub kind: VcKind,
    pub pred: PredId,
}

/// Collection of all VCs generated for one [`FnContract`] (zero stored allocators).
pub struct VcSet<'id> {
    obligations: UnmanagedVec<'id, VcObligation>,
    steps_used: u32,
}

impl<'id> VcSet<'id> {
    /// Slice of generated obligations in deterministic order.
    #[inline]
    pub fn obligations(&self) -> &[VcObligation] {
        self.obligations.as_slice()
    }

    /// Number of step-budget units consumed by VC generation.
    #[inline]
    pub const fn steps_used(&self) -> u32 {
        self.steps_used
    }

    /// Releases the backing vector explicitly.
    #[inline]
    pub fn free(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.obligations.free(alloc);
    }
}

impl<'id> DropWith<&BrandedAlloc<'id, Alloc<'_>>> for VcSet<'id> {
    #[inline]
    fn drop_with(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.free(alloc);
    }
}

#[derive(Clone, Copy)]
struct PendingOb {
    kind: VcKind,
    pred: PredId,
}

/// Generates all unbounded inductive verification conditions for `contract`.
pub fn generate_vcs<'id>(
    ir: &mut VerifyIr<'id>,
    contract: &FnContract,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<VcSet<'id>, VerifyError> {
    generate_vcs_planted(ir, contract, alloc, NoPlant)
}

/// Generates VCs with an optional planted-bug seam for `blaze-sim` negative controls.
pub fn generate_vcs_planted<'id>(
    ir: &mut VerifyIr<'id>,
    contract: &FnContract,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
    plant: impl Planted<VerifyPlant>,
) -> Result<VcSet<'id>, VerifyError> {
    let limits = ir.limits();
    let mut budget = StepBudget::new(limits.max_steps);
    let scratch_alloc = *alloc.alloc();

    let mut pending: OwnVec<PendingOb, Alloc<'_>> = OwnVec::new_in(scratch_alloc);
    pending
        .try_push(PendingOb { kind: VcKind::Postcondition, pred: contract.ensures })
        .map_err(|_| VerifyError::AllocFailure)?;

    let mut vc_gen = VcGen {
        ir,
        budget: &mut budget,
        plant_drop_inductive: plant.has(VerifyPlant::DropLoopInductiveStep),
    };

    let after = vc_gen.wp_stmt(contract.body, pending, 0, alloc)?;

    let mut out = LinearGuard::new(UnmanagedVec::new(), move |v: UnmanagedVec<'id, VcObligation>| {
        v.free(alloc);
    });
    if after.len() > limits.max_vcs as usize {
        return Err(VerifyError::TooManyVcs { count: after.len() as u32, limit: limits.max_vcs });
    }
    out.try_reserve(alloc, after.len()).map_err(|_| VerifyError::AllocFailure)?;

    let mut i = 0;
    while i < after.len() {
        let ob = after[i];
        let guarded = vc_gen.ir.implies(contract.requires, ob.pred, alloc)?;
        out.try_push(alloc, VcObligation { id: VcId(i as u32), kind: ob.kind, pred: guarded })
            .map_err(|_| VerifyError::AllocFailure)?;
        i += 1;
    }

    let obligations = LinearGuard::dismiss(out);
    Ok(VcSet { obligations, steps_used: budget.used() })
}

struct VcGen<'a, 'id> {
    ir: &'a mut VerifyIr<'id>,
    budget: &'a mut StepBudget,
    plant_drop_inductive: bool,
}

impl<'a, 'id> VcGen<'a, 'id> {
    fn charge(&mut self, cost: u32) -> Result<(), VerifyError> {
        self.budget
            .charge(cost)
            .map_err(|(used, limit)| VerifyError::StepBudgetExhausted { used, limit })
    }

    fn check_vc_cap(&self, count: usize) -> Result<(), VerifyError> {
        let limit = self.ir.limits().max_vcs;
        if count > limit as usize {
            return Err(VerifyError::TooManyVcs { count: count as u32, limit });
        }
        Ok(())
    }

    fn wp_stmt<'alloc>(
        &mut self,
        stmt_id: StmtId,
        mut obs: OwnVec<PendingOb, Alloc<'alloc>>,
        depth: u32,
        alloc: &BrandedAlloc<'id, Alloc<'alloc>>,
    ) -> Result<OwnVec<PendingOb, Alloc<'alloc>>, VerifyError> {
        let scratch_alloc = *alloc.alloc();
        let max_depth = self.ir.limits().max_depth;
        if depth > max_depth {
            return Err(VerifyError::DepthExceeded { depth, limit: max_depth });
        }
        self.charge(1)?;

        let stmt = self.ir.stmt(stmt_id)?;
        match stmt {
            Stmt::Nop => Ok(obs),
            Stmt::Seq { start, len } => {
                // Copy statement IDs into a local scratch buffer so `self.ir` can be mutated cleanly.
                let mut items: OwnVec<StmtId, Alloc<'alloc>> = OwnVec::new_in(scratch_alloc);
                items
                    .try_extend_from_slice(self.ir.seq_items(start, len))
                    .map_err(|_| VerifyError::AllocFailure)?;
                let mut idx = items.len();
                while idx > 0 {
                    idx -= 1;
                    obs = self.wp_stmt(items[idx], obs, depth + 1, alloc)?;
                }
                Ok(obs)
            }
            Stmt::Assign { var, expr } => {
                let mut i = 0;
                while i < obs.len() {
                    let subst = self.subst_var_in_pred(obs[i].pred, var, expr, 0, alloc)?;
                    obs[i].pred = subst;
                    i += 1;
                }
                Ok(obs)
            }
            Stmt::Assume { pred } => {
                let mut i = 0;
                while i < obs.len() {
                    obs[i].pred = self.ir.implies(pred, obs[i].pred, alloc)?;
                    i += 1;
                }
                Ok(obs)
            }
            Stmt::Assert { pred, label } => {
                let mut i = 0;
                while i < obs.len() {
                    obs[i].pred = self.ir.implies(pred, obs[i].pred, alloc)?;
                    i += 1;
                }
                self.check_vc_cap(obs.len() + 1)?;
                obs.try_push(PendingOb { kind: VcKind::Assertion { label }, pred })
                    .map_err(|_| VerifyError::AllocFailure)?;
                Ok(obs)
            }
            Stmt::IndexCheck { idx, len, label } => {
                let zero = self.ir.const_int(0, alloc)?;
                let ge_zero = self.ir.le(zero, idx, alloc)?;
                let lt_len = self.ir.lt(idx, len, alloc)?;
                let ok = self.ir.and(ge_zero, lt_len, alloc)?;
                let mut i = 0;
                while i < obs.len() {
                    obs[i].pred = self.ir.implies(ok, obs[i].pred, alloc)?;
                    i += 1;
                }
                self.check_vc_cap(obs.len() + 1)?;
                obs.try_push(PendingOb { kind: VcKind::IndexBounds { label }, pred: ok })
                    .map_err(|_| VerifyError::AllocFailure)?;
                Ok(obs)
            }
            Stmt::DisjointCheck { i: lhs, j: rhs, label } => {
                let ok = self.ir.ne(lhs, rhs, alloc)?;
                let mut k = 0;
                while k < obs.len() {
                    obs[k].pred = self.ir.implies(ok, obs[k].pred, alloc)?;
                    k += 1;
                }
                self.check_vc_cap(obs.len() + 1)?;
                obs.try_push(PendingOb { kind: VcKind::DisjointIndex { label }, pred: ok })
                    .map_err(|_| VerifyError::AllocFailure)?;
                Ok(obs)
            }
            Stmt::NonOverflowCheck { expr, min, max, label } => {
                let min_e = self.ir.const_int(min, alloc)?;
                let max_e = self.ir.const_int(max, alloc)?;
                let lo_ok = self.ir.le(min_e, expr, alloc)?;
                let hi_ok = self.ir.le(expr, max_e, alloc)?;
                let ok = self.ir.and(lo_ok, hi_ok, alloc)?;
                let mut k = 0;
                while k < obs.len() {
                    obs[k].pred = self.ir.implies(ok, obs[k].pred, alloc)?;
                    k += 1;
                }
                self.check_vc_cap(obs.len() + 1)?;
                obs.try_push(PendingOb { kind: VcKind::Overflow { label }, pred: ok })
                    .map_err(|_| VerifyError::AllocFailure)?;
                Ok(obs)
            }
            Stmt::If { cond, then_branch, else_branch } => {
                let mut then_in: OwnVec<PendingOb, Alloc<'alloc>> = OwnVec::new_in(scratch_alloc);
                then_in
                    .try_extend_from_slice(obs.as_slice())
                    .map_err(|_| VerifyError::AllocFailure)?;
                let else_in = obs;

                let orig_len = then_in.len();
                let then_out = self.wp_stmt(then_branch, then_in, depth + 1, alloc)?;
                let else_out = self.wp_stmt(else_branch, else_in, depth + 1, alloc)?;
                let not_cond = self.ir.not(cond, alloc)?;

                let mut combined: OwnVec<PendingOb, Alloc<'alloc>> = OwnVec::new_in(scratch_alloc);

                // Merge shared post-branch obligations without doubling VC count.
                let mut i = 0;
                while i < orig_len {
                    let g_then = self.ir.implies(cond, then_out[i].pred, alloc)?;
                    let g_else = self.ir.implies(not_cond, else_out[i].pred, alloc)?;
                    let both = self.ir.and(g_then, g_else, alloc)?;
                    combined
                        .try_push(PendingOb { kind: then_out[i].kind, pred: both })
                        .map_err(|_| VerifyError::AllocFailure)?;
                    i += 1;
                }
                // Branch-local obligations (checks/loops inside then or else).
                let mut j = orig_len;
                while j < then_out.len() {
                    self.check_vc_cap(combined.len() + 1)?;
                    let g = self.ir.implies(cond, then_out[j].pred, alloc)?;
                    combined
                        .try_push(PendingOb { kind: then_out[j].kind, pred: g })
                        .map_err(|_| VerifyError::AllocFailure)?;
                    j += 1;
                }
                let mut k = orig_len;
                while k < else_out.len() {
                    self.check_vc_cap(combined.len() + 1)?;
                    let g = self.ir.implies(not_cond, else_out[k].pred, alloc)?;
                    combined
                        .try_push(PendingOb { kind: else_out[k].kind, pred: g })
                        .map_err(|_| VerifyError::AllocFailure)?;
                    k += 1;
                }
                Ok(combined)
            }
            Stmt::While { invariant, cond, body } => {
                // 1. Collect all variables modified inside the loop body.
                let mut modified: OwnVec<VarId, Alloc<'alloc>> = OwnVec::new_in(scratch_alloc);
                self.collect_modified_vars(body, &mut modified, 0, scratch_alloc)?;

                // 2. Synthesize fresh havoc variables for an arbitrary iteration (`v_iter`)
                //    and for arbitrary loop exit (`v_exit`).
                let mut iter_map: OwnVec<(VarId, ExprId), Alloc<'alloc>> =
                    OwnVec::new_in(scratch_alloc);
                let mut exit_map: OwnVec<(VarId, ExprId), Alloc<'alloc>> =
                    OwnVec::new_in(scratch_alloc);
                let mut m = 0;
                while m < modified.len() {
                    let v = modified[m];
                    let v_iter = self.ir.add_synthetic_var(v, "_iter", alloc)?;
                    let v_iter_e = self.ir.var(v_iter, alloc)?;
                    iter_map.try_push((v, v_iter_e)).map_err(|_| VerifyError::AllocFailure)?;

                    let v_exit = self.ir.add_synthetic_var(v, "_exit", alloc)?;
                    let v_exit_e = self.ir.var(v_exit, alloc)?;
                    exit_map.try_push((v, v_exit_e)).map_err(|_| VerifyError::AllocFailure)?;
                    m += 1;
                }

                // 3. Compute WP of loop body with target invariant (inductive step + body checks).
                let mut body_seed: OwnVec<PendingOb, Alloc<'alloc>> = OwnVec::new_in(scratch_alloc);
                if !self.plant_drop_inductive {
                    body_seed
                        .try_push(PendingOb {
                            kind: VcKind::LoopInductiveStep { loop_stmt: stmt_id },
                            pred: invariant,
                        })
                        .map_err(|_| VerifyError::AllocFailure)?;
                }
                let body_obs = self.wp_stmt(body, body_seed, depth + 1, alloc)?;

                // Build `(invariant && cond)[M := v_iter]`.
                let inv_iter = self.subst_map_in_pred(invariant, iter_map.as_slice(), 0, alloc)?;
                let cond_iter = self.subst_map_in_pred(cond, iter_map.as_slice(), 0, alloc)?;
                let iter_guard = self.ir.and(inv_iter, cond_iter, alloc)?;

                // Build `(invariant && !cond)[M := v_exit]`.
                let inv_exit = self.subst_map_in_pred(invariant, exit_map.as_slice(), 0, alloc)?;
                let cond_exit = self.subst_map_in_pred(cond, exit_map.as_slice(), 0, alloc)?;
                let not_cond_exit = self.ir.not(cond_exit, alloc)?;
                let exit_guard = self.ir.and(inv_exit, not_cond_exit, alloc)?;

                let mut result: OwnVec<PendingOb, Alloc<'alloc>> = OwnVec::new_in(scratch_alloc);

                // (a) Loop Base Case: `pre ==> invariant` (evaluated in pre-loop state).
                self.check_vc_cap(result.len() + 1)?;
                result
                    .try_push(PendingOb {
                        kind: VcKind::LoopBaseCase { loop_stmt: stmt_id },
                        pred: invariant,
                    })
                    .map_err(|_| VerifyError::AllocFailure)?;

                // (b) Inductive Step & Body Safety Obligations (havoced over `M`, preserving unmodified vars).
                let mut b = 0;
                while b < body_obs.len() {
                    self.check_vc_cap(result.len() + 1)?;
                    let havoced =
                        self.subst_map_in_pred(body_obs[b].pred, iter_map.as_slice(), 0, alloc)?;
                    let guarded = self.ir.implies(iter_guard, havoced, alloc)?;
                    result
                        .try_push(PendingOb { kind: body_obs[b].kind, pred: guarded })
                        .map_err(|_| VerifyError::AllocFailure)?;
                    b += 1;
                }

                // (c) Post-Loop Obligations (`(invariant && !cond) ==> Q`, havoced over `M`).
                let mut q = 0;
                while q < obs.len() {
                    self.check_vc_cap(result.len() + 1)?;
                    let havoced =
                        self.subst_map_in_pred(obs[q].pred, exit_map.as_slice(), 0, alloc)?;
                    let guarded = self.ir.implies(exit_guard, havoced, alloc)?;
                    result
                        .try_push(PendingOb { kind: obs[q].kind, pred: guarded })
                        .map_err(|_| VerifyError::AllocFailure)?;
                    q += 1;
                }

                Ok(result)
            }
        }
    }

    fn collect_modified_vars<'alloc>(
        &mut self,
        stmt_id: StmtId,
        out: &mut OwnVec<VarId, Alloc<'alloc>>,
        depth: u32,
        scratch_alloc: Alloc<'alloc>,
    ) -> Result<(), VerifyError> {
        let max_depth = self.ir.limits().max_depth;
        if depth > max_depth {
            return Err(VerifyError::DepthExceeded { depth, limit: max_depth });
        }
        self.charge(1)?;
        match self.ir.stmt(stmt_id)? {
            Stmt::Nop
            | Stmt::IndexCheck { .. }
            | Stmt::DisjointCheck { .. }
            | Stmt::NonOverflowCheck { .. }
            | Stmt::Assert { .. }
            | Stmt::Assume { .. } => Ok(()),
            Stmt::Assign { var, .. } => {
                if !out.as_slice().contains(&var) {
                    out.try_push(var).map_err(|_| VerifyError::AllocFailure)?;
                }
                Ok(())
            }
            Stmt::Seq { start, len } => {
                let mut items: OwnVec<StmtId, Alloc<'alloc>> = OwnVec::new_in(scratch_alloc);
                items
                    .try_extend_from_slice(self.ir.seq_items(start, len))
                    .map_err(|_| VerifyError::AllocFailure)?;
                let mut i = 0;
                while i < items.len() {
                    self.collect_modified_vars(items[i], out, depth + 1, scratch_alloc)?;
                    i += 1;
                }
                Ok(())
            }
            Stmt::If { then_branch, else_branch, .. } => {
                self.collect_modified_vars(then_branch, out, depth + 1, scratch_alloc)?;
                self.collect_modified_vars(else_branch, out, depth + 1, scratch_alloc)
            }
            Stmt::While { body, .. } => self.collect_modified_vars(body, out, depth + 1, scratch_alloc),
        }
    }

    fn subst_var_in_pred(
        &mut self,
        pred: PredId,
        var: VarId,
        replacement: ExprId,
        depth: u32,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<PredId, VerifyError> {
        let pair = [(var, replacement)];
        self.subst_map_in_pred(pred, &pair, depth, alloc)
    }

    fn subst_map_in_pred(
        &mut self,
        pred: PredId,
        map: &[(VarId, ExprId)],
        depth: u32,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<PredId, VerifyError> {
        if map.is_empty() {
            return Ok(pred);
        }
        let max_depth = self.ir.limits().max_depth;
        if depth > max_depth {
            return Err(VerifyError::DepthExceeded { depth, limit: max_depth });
        }
        self.charge(1)?;
        match self.ir.pred(pred)? {
            Pred::True | Pred::False => Ok(pred),
            Pred::Cmp { op, lhs, rhs } => {
                let nl = self.subst_map_in_expr(lhs, map, depth + 1, alloc)?;
                let nr = self.subst_map_in_expr(rhs, map, depth + 1, alloc)?;
                if nl == lhs && nr == rhs { Ok(pred) } else { self.ir.cmp(op, nl, nr, alloc) }
            }
            Pred::Not(p) => {
                let np = self.subst_map_in_pred(p, map, depth + 1, alloc)?;
                if np == p { Ok(pred) } else { self.ir.not(np, alloc) }
            }
            Pred::And(a, b) => {
                let na = self.subst_map_in_pred(a, map, depth + 1, alloc)?;
                let nb = self.subst_map_in_pred(b, map, depth + 1, alloc)?;
                if na == a && nb == b { Ok(pred) } else { self.ir.and(na, nb, alloc) }
            }
            Pred::Or(a, b) => {
                let na = self.subst_map_in_pred(a, map, depth + 1, alloc)?;
                let nb = self.subst_map_in_pred(b, map, depth + 1, alloc)?;
                if na == a && nb == b { Ok(pred) } else { self.ir.or(na, nb, alloc) }
            }
            Pred::Implies(a, b) => {
                let na = self.subst_map_in_pred(a, map, depth + 1, alloc)?;
                let nb = self.subst_map_in_pred(b, map, depth + 1, alloc)?;
                if na == a && nb == b { Ok(pred) } else { self.ir.implies(na, nb, alloc) }
            }
        }
    }

    fn subst_map_in_expr(
        &mut self,
        expr: ExprId,
        map: &[(VarId, ExprId)],
        depth: u32,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<ExprId, VerifyError> {
        let max_depth = self.ir.limits().max_depth;
        if depth > max_depth {
            return Err(VerifyError::DepthExceeded { depth, limit: max_depth });
        }
        self.charge(1)?;
        match self.ir.expr(expr)? {
            Expr::Const(_) => Ok(expr),
            Expr::Var(v) => {
                let mut i = 0;
                while i < map.len() {
                    if map[i].0 == v {
                        return Ok(map[i].1);
                    }
                    i += 1;
                }
                Ok(expr)
            }
            Expr::Len(v) => {
                // If `v` is replaced by another variable `Expr::Var(w)`, rewrite `len(v)` to `len(w)`.
                let mut i = 0;
                while i < map.len() {
                    if map[i].0 == v {
                        if let Expr::Var(w) = self.ir.expr(map[i].1)? {
                            return self.ir.len(w, alloc);
                        }
                    }
                    i += 1;
                }
                Ok(expr)
            }
            Expr::Add(a, b) => {
                let na = self.subst_map_in_expr(a, map, depth + 1, alloc)?;
                let nb = self.subst_map_in_expr(b, map, depth + 1, alloc)?;
                if na == a && nb == b { Ok(expr) } else { self.ir.add(na, nb, alloc) }
            }
            Expr::Sub(a, b) => {
                let na = self.subst_map_in_expr(a, map, depth + 1, alloc)?;
                let nb = self.subst_map_in_expr(b, map, depth + 1, alloc)?;
                if na == a && nb == b { Ok(expr) } else { self.ir.sub(na, nb, alloc) }
            }
            Expr::Neg(a) => {
                let na = self.subst_map_in_expr(a, map, depth + 1, alloc)?;
                if na == a { Ok(expr) } else { self.ir.neg(na, alloc) }
            }
            Expr::Mul(a, b) => {
                let na = self.subst_map_in_expr(a, map, depth + 1, alloc)?;
                let nb = self.subst_map_in_expr(b, map, depth + 1, alloc)?;
                if na == a && nb == b { Ok(expr) } else { self.ir.mul(na, nb, alloc) }
            }
            Expr::App { func, arg } => {
                let na = self.subst_map_in_expr(arg, map, depth + 1, alloc)?;
                if na == arg { Ok(expr) } else { self.ir.app(func, na, alloc) }
            }
            Expr::App2 { func, lhs, rhs } => {
                let nl = self.subst_map_in_expr(lhs, map, depth + 1, alloc)?;
                let nr = self.subst_map_in_expr(rhs, map, depth + 1, alloc)?;
                if nl == lhs && nr == rhs { Ok(expr) } else { self.ir.app2(func, nl, nr, alloc) }
            }
        }
    }
}
