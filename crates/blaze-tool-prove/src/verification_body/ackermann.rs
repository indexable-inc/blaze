//! Homogeneous wrapping bitvectors. This backend requires a fixed-width source
//! obligation, including the arguments and results of every residual symbol.
//! It cannot establish a theorem about unbounded integer arithmetic.

use blaze_cert::bv_lrat::{
    BvBinOp, BvBuilder, BvCmp, BvId, BvUnOp, BvVerdict, PredId as BvPredId, prove_bv,
};
use blaze_own::cap::BTreeMap;
use blaze_own::{Alloc, BrandedAlloc};
use blaze_verify::{
    CmpOp, Expr, ExprId, FuncSymId, IntSort, Pred, PredId, ProveBudget, SpecEnv, StepBudget,
    UnfoldFuel, VarId, VerifyError, VerifyIr, instantiate_spec_definitions,
};

use crate::guarded::{Guarded, Scratch, format_scratch, guard};
use crate::prove_command::{
    ObligationKind, ObligationReport, ProveStatus, bv_budget_report, bv_mask_u64, bv_options,
    format_bv_counterexample, low_u64_of_i128, report_refused, seal_bv_lrat_report,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BvWidth {
    bits: u8,
    signed: bool,
}

impl BvWidth {
    pub fn new(bits: u8, signed: bool) -> Option<Self> {
        (1..=64).contains(&bits).then_some(Self { bits, signed })
    }

    pub(super) fn bounds(self) -> (i128, i128) {
        let modulus = 1i128 << self.bits;
        if self.signed { (-modulus / 2, modulus / 2 - 1) } else { (0, modulus - 1) }
    }

    fn cmp(self, op: CmpOp) -> BvCmp {
        match op {
            CmpOp::Eq => BvCmp::Eq,
            CmpOp::Ne => BvCmp::Ne,
            CmpOp::Lt => if self.signed { BvCmp::Slt } else { BvCmp::Ult },
            CmpOp::Le => if self.signed { BvCmp::Sle } else { BvCmp::Ule },
            CmpOp::Gt => if self.signed { BvCmp::Sgt } else { BvCmp::Ugt },
            CmpOp::Ge => if self.signed { BvCmp::Sge } else { BvCmp::Uge },
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BvLowerError {
    Ir(VerifyError),
    WidthMismatch { var: VarId, sort: IntSort, width: BvWidth },
    LiteralOutOfRange { value: i128, width: BvWidth },
    UnboundedLength(VarId),
    PairLimit { func: FuncSymId, limit: u32 },
}

impl From<VerifyError> for BvLowerError {
    fn from(error: VerifyError) -> Self {
        Self::Ir(error)
    }
}

struct Application<'a> {
    args: Scratch<'a, BvId>,
    result: BvId,
}

struct Lower<'r, 'id, 'a> {
    ir: &'r VerifyIr<'id>,
    width: BvWidth,
    steps: StepBudget,
    builder: BvBuilder<'a>,
    vars: Guarded<'a, BTreeMap<VarId, BvId>>,
    terms: Guarded<'a, BTreeMap<ExprId, BvId>>,
    preds: Guarded<'a, BTreeMap<PredId, BvPredId>>,
    calls: Guarded<'a, BTreeMap<FuncSymId, Scratch<'a, Application<'a>>>>,
}

impl<'a> Lower<'_, '_, 'a> {
    fn visit(&mut self, depth: u32) -> Result<(), BvLowerError> {
        let limit = self.ir.limits().max_depth.min(blaze_verify::VerifyLimits::SHIPPED.max_depth);
        if depth > limit {
            return Err(VerifyError::DepthExceeded { depth, limit }.into());
        }
        self.steps.charge(1)
            .map_err(|(used, limit)| VerifyError::StepBudgetExhausted { used, limit })?;
        Ok(())
    }

    fn literal(&mut self, value: i128) -> Result<BvId, BvLowerError> {
        let (min, max) = self.width.bounds();
        if !(min..=max).contains(&value) {
            return Err(BvLowerError::LiteralOutOfRange { value, width: self.width });
        }
        let bits = self.width.bits;
        Ok(self.builder.bv_const(low_u64_of_i128(value) & bv_mask_u64(bits), bits))
    }

    fn var(&mut self, var: VarId) -> Result<BvId, BvLowerError> using alloc: Alloc<'a> {
        if let Some(&id) = self.vars.0.get(&var) {
            return Ok(id);
        }
        let info = self.ir.var_info(var)?;
        // A loop can invalidate entry refinements. Validate its declared
        // source width, then let the havoced value range over the whole word.
        let havoc = info.havoc_source(var);
        let sort = match havoc {
            Some(source) => self.ir.var_info(source)?.sort,
            None => info.sort,
        };
        let (min, max) = self.width.bounds();
        let (Some(lo), Some(hi)) = sort.bounds() else {
            return Err(BvLowerError::WidthMismatch { var, sort, width: self.width });
        };
        if lo < min || hi > max || lo > hi {
            return Err(BvLowerError::WidthMismatch { var, sort, width: self.width });
        }
        let id = self.builder.add_bv_var(self.ir.var_name(var), self.width.bits);
        for (op, bound, full) in [(CmpOp::Ge, lo, min), (CmpOp::Le, hi, max)] {
            if havoc.is_none() && bound != full {
                let value = self.literal(bound)?;
                let domain = self.builder.cmp(self.width.cmp(op), id, value);
                self.builder.add_assume(domain);
            }
        }
        let _ = self.vars.0.insert(var, id);
        Ok(id)
    }

    fn expr(&mut self, id: ExprId, depth: u32) -> Result<BvId, BvLowerError>
    using alloc: Alloc<'a> {
        self.visit(depth)?;
        if let Some(&term) = self.terms.0.get(&id) {
            return Ok(term);
        }
        let child = depth + 1;
        let term = match self.ir.expr(id)? {
            Expr::Var(var) => self.var(var)?,
            Expr::Len(var) => return Err(BvLowerError::UnboundedLength(var)),
            Expr::Const(value) => self.literal(value)?,
            Expr::Neg(inner) => {
                let inner = self.expr(inner, child)?;
                self.builder.bv_un(BvUnOp::Neg, inner)
            }
            Expr::Add(l, r) => self.binary(BvBinOp::Add, l, r, child)?,
            Expr::Sub(l, r) => self.binary(BvBinOp::Sub, l, r, child)?,
            Expr::Mul(l, r) => self.binary(BvBinOp::Mul, l, r, child)?,
            Expr::Ite { cond, then_expr, else_expr } => {
                let test = self.pred(cond, child)?;
                let yes = self.expr(then_expr, child)?;
                let no = self.expr(else_expr, child)?;
                self.builder.bv_ite(test, yes, no)
            }
            Expr::Bool(pred) => {
                let test = self.pred(pred, child)?;
                let yes = self.literal(1)?;
                let no = self.literal(0)?;
                self.builder.bv_ite(test, yes, no)
            }
            Expr::App { func, args_start, args_len } => {
                let actual = self.ir.app_args(args_start, args_len);
                let expected = usize::from(self.ir.func_info(func)?.arity.0);
                if actual.len() != usize::from(args_len) || actual.len() != expected {
                    return Err(VerifyError::InvalidSpecDef { func }.into());
                }
                let mut args = Scratch::with_capacity(expected.min(4096));
                for &arg in actual {
                    args.push(self.expr(arg, child)?);
                }
                self.application(func, args, u32::from(args_len))?
            }
        };
        let _ = self.terms.0.insert(id, term);
        Ok(term)
    }

    fn binary(&mut self, op: BvBinOp, l: ExprId, r: ExprId, depth: u32)
        -> Result<BvId, BvLowerError> using alloc: Alloc<'a> {
        let lhs = self.expr(l, depth)?;
        let rhs = self.expr(r, depth)?;
        Ok(self.builder.bv_bin(op, lhs, rhs))
    }

    fn pred(&mut self, id: PredId, depth: u32) -> Result<BvPredId, BvLowerError>
    using alloc: Alloc<'a> {
        self.visit(depth)?;
        if let Some(&pred) = self.preds.0.get(&id) {
            return Ok(pred);
        }
        let child = depth + 1;
        let node = self.ir.pred(id)?;
        let pred = match node {
            Pred::True => self.builder.pred_const(true),
            Pred::False => self.builder.pred_const(false),
            Pred::Cmp { op, lhs, rhs } => {
                let l = self.expr(lhs, child)?;
                let r = self.expr(rhs, child)?;
                self.builder.cmp(self.width.cmp(op), l, r)
            }
            Pred::Not(p) => {
                let inner = self.pred(p, child)?;
                self.builder.pred_not(inner)
            }
            Pred::And(l, r) | Pred::Or(l, r) | Pred::Implies(l, r) => {
                let a = self.pred(l, child)?;
                let b = self.pred(r, child)?;
                if matches!(node, Pred::And(..)) {
                    self.builder.pred_and(a, b)
                } else if matches!(node, Pred::Or(..)) {
                    self.builder.pred_or(a, b)
                } else {
                    self.builder.pred_implies(a, b)
                }
            }
        };
        let _ = self.preds.0.insert(id, pred);
        Ok(pred)
    }

    // Each call sees only earlier applications of the same symbol. Precharge
    // the full argument comparison and axiom before doing either. On refusal
    // the caller discards the builder, never solving with a partial axiom set.
    fn application(&mut self, func: FuncSymId, args: Scratch<'a, BvId>, arity: u32)
        -> Result<BvId, BvLowerError> using alloc: Alloc<'a> {
        let mut calls = match self.calls.0.remove(&func) {
            Some(calls) => calls,
            None => Scratch::new(),
        };
        for old in calls.as_slice() {
            self.steps.charge(1 + arity).map_err(|(_, limit)| BvLowerError::PairLimit {
                func, limit,
            })?;
            if args == old.args {
                let result = old.result;
                let _ = self.calls.0.insert(func, calls);
                return Ok(result);
            }
        }
        let name = format_scratch(alloc, format_args!("uf_{}_{}", func.0, calls.len()));
        let result = self.builder.add_bv_var(name.as_str(), self.width.bits);
        for old in calls.as_slice() {
            let mut same = self.builder.pred_const(true);
            for (&a, &b) in args.as_slice().iter().zip(old.args.as_slice()) {
                let eq = self.builder.cmp(BvCmp::Eq, a, b);
                same = self.builder.pred_and(same, eq);
            }
            let equal = self.builder.cmp(BvCmp::Eq, result, old.result);
            let axiom = self.builder.pred_implies(same, equal);
            self.builder.add_assume(axiom);
        }
        calls.push(Application { args, result });
        let _ = self.calls.0.insert(func, calls);
        Ok(result)
    }
}

/// Unfold definitions and eliminate residual applications in one step budget.
/// The resulting builder owns its goal and every required congruence assumption.
pub fn lower_verify_pred_to_bv_ackermann<'id, 'a>(
    ir: &mut VerifyIr<'id>,
    pred: PredId,
    env: &SpecEnv<'id>,
    fuel: UnfoldFuel,
    width: BvWidth,
    budget: ProveBudget,
    branded: &BrandedAlloc<'id, Alloc<'a>>,
) -> Result<BvBuilder<'a>, BvLowerError> {
    lower_with_residual(ir, pred, env, fuel, width, budget, branded).map(|(builder, _)| builder)
}

// The certificate checker only sees the expanded formula. Keep the symbol
// separately so a model of its uninterpreted tail isn't a source refutation.
fn lower_with_residual<'id, 'a>(
    ir: &mut VerifyIr<'id>,
    pred: PredId,
    env: &SpecEnv<'id>,
    fuel: UnfoldFuel,
    width: BvWidth,
    budget: ProveBudget,
    branded: &BrandedAlloc<'id, Alloc<'a>>,
) -> Result<(BvBuilder<'a>, Option<FuncSymId>), BvLowerError> {
    let mut steps = StepBudget::new(ir.limits().with_budget(budget).max_steps);
    let expanded = instantiate_spec_definitions(ir, pred, env, fuel, &mut steps, branded)?;
    let goal = expanded.pred;
    let residual = expanded.residual_spec_sym;
    expanded.free(branded);
    let alloc = *branded.alloc();
    let mut lower = Lower {
        ir,
        width,
        steps,
        builder: BvBuilder::new_in(alloc),
        vars: guard(BTreeMap::new(), alloc),
        terms: guard(BTreeMap::new(), alloc),
        preds: guard(BTreeMap::new(), alloc),
        calls: guard(BTreeMap::new(), alloc),
    };
    let goal = with alloc = alloc { lower.pred(goal, 0) }?;
    lower.builder.set_goal(goal);
    Ok((lower.builder, residual))
}

/// Solve the fixed-width obligation and seal the verified LRAT in BLAZE-PCC-V1.
pub fn prove_verify_pred_bv_lrat<'id, 'a>(
    qual: &str,
    kind: ObligationKind,
    ir: &mut VerifyIr<'id>,
    pred: PredId,
    env: &SpecEnv<'id>,
    fuel: UnfoldFuel,
    width: BvWidth,
    budget: ProveBudget,
    branded: &BrandedAlloc<'id, Alloc<'a>>,
) -> ObligationReport<'a> {
    let alloc = *branded.alloc();
    let (builder, residual) = match lower_with_residual(ir, pred, env, fuel, width, budget, branded) {
        Ok(lowered) => lowered,
        Err(error) => return report_refused(
            qual, kind, format_scratch(alloc, format_args!("BV lowering: {error:?}")), alloc,
        ),
    };
    match prove_bv(&builder, bv_options(budget, true), alloc) {
        BvVerdict::Proved(cert) => seal_bv_lrat_report(
            qual, kind, "bv-verify-spec:", qual, cert, alloc,
        ),
        BvVerdict::Refuted(ce) => {
            if let Some(func) = residual {
                let name = ir.func_name(func);
                return bv_budget_report(
                    qual, kind, budget, 0, name,
                    format_args!("Unfolding {name} exhausted fuel {fuel:?}"), alloc,
                );
            }
            let mut signed = with alloc = alloc { Scratch::with_capacity(ce.bv_values.len().min(4096)) };
            with alloc = alloc {
                for _ in ce.bv_values.as_slice() {
                    signed.push(width.signed);
                }
            }
            ObligationReport {
                counterexample: Some(format_bv_counterexample(&ce, Some(signed.as_slice()), alloc)),
                ..ObligationReport::new(qual, kind, ProveStatus::Refuted, alloc)
            }
        }
        BvVerdict::BudgetExceeded { conflicts } => bv_budget_report(
            qual, kind, budget, conflicts, "BV congruence",
            format_args!("BV conflict budget exhausted after {conflicts} conflicts"), alloc,
        ),
        BvVerdict::Refused { reason } => report_refused(
            qual, kind, format_scratch(alloc, format_args!("{}", reason.as_str())), alloc,
        ),
    }
}

#[cfg(test)]
mod tests {
    use blaze_cert::bv_lrat::{BvVerdict, prove_bv, verify_lrat_text};
    use blaze_cert::pcc::{CertKind, EffectManifest, verify_pcc_wire};
    use blaze_own::BrandedAlloc;
    use blaze_verify::{
        FuncArity, IntSort, ProveBudget, SpecEnv, StepBudget, UnfoldFuel, VerifyIr, VerifyLimits,
        instantiate_spec_definitions,
    };

    use super::{BvLowerError, BvWidth, lower_verify_pred_to_bv_ackermann, prove_verify_pred_bv_lrat};
    use crate::prove_command::{ObligationKind, ProveStatus, bv_options};

    const U8: IntSort = IntSort::Range { min: 0, max: 255 };

    #[test]
    fn equal_arguments_force_equal_results_but_distinct_arguments_need_not() {
        let alloc = blaze_own::testing::heap().alloc();
        BrandedAlloc::scope(alloc, |a| {
            let mut ir = VerifyIr::new(VerifyLimits::SHIPPED);
            let env = SpecEnv::new();
            let Some(width) = BvWidth::new(8, false) else { panic!("u8") };
            let Ok(x) = ir.add_var("x", U8, a) else { panic!("x") };
            let Ok(y) = ir.add_var("y", U8, a) else { panic!("y") };
            let Ok(x) = ir.var(x, a) else { panic!("x reference") };
            let Ok(y) = ir.var(y, a) else { panic!("y reference") };
            let Ok(f) = ir.add_func("f", FuncArity::UNARY, a) else { panic!("f") };
            let Ok(fx) = ir.app(f, x, a) else { panic!("f(x)") };
            let Ok(fy) = ir.app(f, y, a) else { panic!("f(y)") };
            let Ok(same) = ir.eq(x, y, a) else { panic!("x == y") };
            let Ok(equal) = ir.eq(fx, fy, a) else { panic!("f(x) == f(y)") };
            let Ok(goal) = ir.implies(same, equal, a) else { panic!("congruence") };
            let budget = ProveBudget::DEFAULT;
            let Ok(builder) = lower_verify_pred_to_bv_ackermann(
                &mut ir, goal, &env, UnfoldFuel::Zero, width, budget, a,
            ) else {
                panic!("eliminate f");
            };
            assert_eq!(builder.num_bv_vars(), 4);
            let verdict = prove_bv(&builder, bv_options(budget, true), alloc);
            let BvVerdict::Proved(cert) = verdict else {
                panic!("congruence failed: {verdict:?}");
            };
            assert!(cert.fresh_verified);
            with alloc = alloc {
                if let Err(error) = verify_lrat_text(cert.cnf_text.as_str(), cert.lrat_text.as_str()) {
                    panic!("recheck congruence LRAT: {error:?}");
                }
            }
            let control = prove_verify_pred_bv_lrat(
                "control", ObligationKind::Theorem, &mut ir, equal, &env, UnfoldFuel::Zero,
                width, budget, a,
            );
            assert_eq!(control.status, ProveStatus::Refuted);
            // Sharing just one coordinate cannot force a binary UF's results
            // equal. Check both coordinates to detect either dropped premise.
            let Ok(g) = ir.add_func("g", FuncArity::BINARY, a) else { panic!("g") };
            let Ok(gxx) = ir.app2(g, x, x, a) else { panic!("g(x, x)") };
            let Ok(gxy) = ir.app2(g, x, y, a) else { panic!("g(x, y)") };
            let Ok(gyx) = ir.app2(g, y, x, a) else { panic!("g(y, x)") };
            for other in [gxy, gyx] {
                let Ok(eq) = ir.eq(gxx, other, a) else { panic!("binary equality") };
                let control = prove_verify_pred_bv_lrat(
                    "binary_control", ObligationKind::Theorem, &mut ir, eq, &env,
                    UnfoldFuel::Zero, width, budget, a,
                );
                assert_eq!(control.status, ProveStatus::Refuted);
                let Ok(goal) = ir.implies(same, eq, a) else { panic!("binary congruence") };
                let proved = prove_verify_pred_bv_lrat(
                    "binary_congruence", ObligationKind::Theorem, &mut ir, goal, &env,
                    UnfoldFuel::Zero, width, budget, a,
                );
                assert_eq!(proved.status, ProveStatus::Proved);
                assert!(proved.round_trip_verified);
            }
            // Five nodes (equality, two calls, two variables) and only one
            // step left for the two-step unary congruence pair.
            let mut walk = StepBudget::new(ir.limits().max_steps);
            let Ok(instantiation) =
                instantiate_spec_definitions(&mut ir, equal, &env, UnfoldFuel::Zero, &mut walk, a)
            else {
                panic!("count the spec walk");
            };
            instantiation.free(a);
            let limit = walk.used() + 6;
            let tight = ProveBudget { step_fuel: u64::from(limit), ..budget };
            let refused = lower_verify_pred_to_bv_ackermann(
                &mut ir, equal, &env, UnfoldFuel::Zero, width, tight, a,
            );
            assert!(matches!(
                refused, Err(BvLowerError::PairLimit { func, limit: cap }) if func == f && cap == limit
            ));
            let Ok(again) = ir.app(f, x, a) else { panic!("second f(x)") };
            let Ok(repeat) = ir.eq(fx, again, a) else { panic!("f(x) == f(x)") };
            let Ok(builder) = lower_verify_pred_to_bv_ackermann(
                &mut ir, repeat, &env, UnfoldFuel::Zero, width, budget, a,
            ) else {
                panic!("deduplicate f(x)");
            };
            assert_eq!(builder.num_bv_vars(), 2);
            env.free(a);
            ir.free(a);
        });
    }

    #[test]
    fn spec_equation_and_residual_congruence_produce_checked_pcc() {
        let alloc = blaze_own::testing::heap().alloc();
        BrandedAlloc::scope(alloc, |a| {
            let mut ir = VerifyIr::new(VerifyLimits::SHIPPED);
            let mut env = SpecEnv::new();
            let Some(width) = BvWidth::new(8, false) else { panic!("u8") };
            let Ok(param) = ir.add_var("p", U8, a) else { panic!("parameter") };
            let Ok(body) = ir.var(param, a) else { panic!("identity body") };
            let Ok(id) = ir.add_func("id", FuncArity::UNARY, a) else { panic!("id") };
            if let Err(error) = env.add_spec_def(&ir, id, &[param], U8, body, None, a) {
                panic!("identity: {error:?}");
            }
            let Ok(v) = ir.add_var("x", U8, a) else { panic!("x") };
            let Ok(x) = ir.var(v, a) else { panic!("x reference") };
            let Ok(f) = ir.add_func("f", FuncArity::UNARY, a) else { panic!("f") };
            let Ok(inner) = ir.app(id, x, a) else { panic!("id(x)") };
            let Ok(left) = ir.app(f, inner, a) else { panic!("f(id(x))") };
            let Ok(right) = ir.app(f, x, a) else { panic!("f(x)") };
            let Ok(goal) = ir.eq(left, right, a) else { panic!("goal") };
            let open = prove_verify_pred_bv_lrat(
                "opaque_id", ObligationKind::Theorem, &mut ir, goal, &env, UnfoldFuel::Zero,
                width, ProveBudget::DEFAULT, a,
            );
            assert_eq!(open.status, ProveStatus::Open);
            assert!(open.counterexample.is_none());
            assert!(matches!(
                open.hint,
                Some(blaze_verify::ProofHint::FuelExhausted { hotspot_var, .. })
                    if hotspot_var.kept() == "id"
            ));
            let report = prove_verify_pred_bv_lrat(
                "spec_uf", ObligationKind::Theorem, &mut ir, goal, &env, UnfoldFuel::Two,
                width, ProveBudget::DEFAULT, a,
            );
            assert_eq!(report.status, ProveStatus::Proved);
            assert!(report.round_trip_verified);
            let Some(wire) = report.pcc_wire.as_ref() else { panic!("sealed LRAT") };
            let Ok(verified) = verify_pcc_wire(wire.as_str(), &EffectManifest::pure_total(), alloc) else {
                panic!("recheck sealed theorem");
            };
            assert_eq!(verified.kind(), CertKind::BitVecLrat);
            env.free(a);
            ir.free(a);
        });
    }
}
