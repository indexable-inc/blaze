//! 4-Stage Proof-Carrying + Cost-Certified Optimizer PR Verifier (`opt_gate`).
//!
//! Machine-checks declarative bitvector rewrite rules before they can enter Blaze's optimizer:
//! 1. **Gate 1 (Fuzz + Subsumption):** 256 edge-case + deterministic SplitMix64 bitvector tests
//!    under Alive2 `Option<BitVec>` poison-aware refinement (`None` = poison on out-of-range shift),
//!    plus structural pattern-match subsumption against an existing ruleset.
//! 2. **Gate 2 (Zero-TCB Formal Refinement):** Lowers `LHS ⊒ RHS` (`lhs_ok => (rhs_ok && lhs == rhs)`)
//!    into [`crate::bv_lrat::prove_bv`] (CDCL + backward-mark `lrat-trim` + unmodified zero-TCB
//!    [`crate::bv_lrat::verify_lrat_text`]), seals a canonical `BLAZE-PCC-V1` [`PccEnvelope`], and
//!    mints a Rule-74 [`VerifiedArtifact`].
//! 3. **Gate 3 (Termination — Menendez–Nagarakatte 1/2-Step Cycle Detection + Static KBO):**
//!    Detects 1-step & 2-step DAG rewrite cycles (`a -> b -> a` and self-embedding expansions)
//!    across self-composition and existing canonical rules, then verifies static Knuth-Bendix Order
//!    (`LHS ≻_KBO RHS`) for [`RuleKind::Canonical`].
//! 4. **Gate 4 (5-Metric Pareto Cost Dominance):** Rejects any candidate that bloats `fused_uops`,
//!    `peak_regs`, or `code_bytes`, regresses `t_loop_mc` / `l_crit_mc`, or fails to strictly
//!    improve timing.
//!
//! Everything here is `#![no_std]`, `#![forbid(unsafe_code)]`, sans-IO, and explicitly allocated
//! via [`Alloc`].

use core::fmt;

use blaze_int::idx;
use blaze_own::cap::{String, Vec};
use blaze_own::{ABTreeSet, Alloc};

use crate::bv_lrat::{
    width_mask as bv_mask, sign_extend_u64 as bv_sign_extend,
    BvBinOp, BvBuilder, BvCmp, BvCounterexample, BvId, BvOpts, BvUnOp, BvVerdict, LratTrimStats,
    PredId, prove_bv,
};
use crate::guarded::{Guarded, format_into, format_scratch, guard};
use crate::pcc::{
    EffectManifest, PccEnvelope, VerifiedArtifact, seal_bitvec_lrat_with_stats, verify_pcc_envelope,
};

/// Maximum recursion depth allowed when traversing a [`RuleExpr`] DAG.
const MAX_EXPR_DEPTH: u32 = 64;

/// Each expanded occurrence weighs at least one. Matching and substitution may
/// visit every pair of occurrences, even for shallow, heavily shared DAGs.
const MAX_EXPANDED_WEIGHT: u32 = 1024;

/// Number of edge-case + deterministic SplitMix64 concrete bitvector tests executed in Gate 1.
const GATE1_FUZZ_CASES: u32 = 256;

/// Handle to a [`RuleExpr`] node inside a [`RuleArena`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RuleExprId(pub u32);

/// Declarative `#![no_std]` bitvector rewrite-rule expression node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RuleExpr {
    Var(u16),
    Const(u64),
    Add(RuleExprId, RuleExprId),
    Sub(RuleExprId, RuleExprId),
    Mul(RuleExprId, RuleExprId),
    And(RuleExprId, RuleExprId),
    Or(RuleExprId, RuleExprId),
    Xor(RuleExprId, RuleExprId),
    Shl(RuleExprId, RuleExprId),
    Lshr(RuleExprId, RuleExprId),
    Ashr(RuleExprId, RuleExprId),
    Neg(RuleExprId),
    Not(RuleExprId),
    Select { cond: RuleExprId, then_val: RuleExprId, else_val: RuleExprId },
    IcmpEq(RuleExprId, RuleExprId),
    IcmpNe(RuleExprId, RuleExprId),
}

impl RuleExpr {
    // Traversal order also fixes substitution, rewrite enumeration, and KBO order.
    fn child_slots(&mut self) -> [Option<&mut RuleExprId>; 3] {
        match self {
            Self::Var(_) | Self::Const(_) => [None, None, None],
            Self::Neg(a) | Self::Not(a) => [Some(a), None, None],
            Self::Add(a, b)
            | Self::Sub(a, b)
            | Self::Mul(a, b)
            | Self::And(a, b)
            | Self::Or(a, b)
            | Self::Xor(a, b)
            | Self::Shl(a, b)
            | Self::Lshr(a, b)
            | Self::Ashr(a, b)
            | Self::IcmpEq(a, b)
            | Self::IcmpNe(a, b) => [Some(a), Some(b), None],
            Self::Select { cond, then_val, else_val } => [Some(cond), Some(then_val), Some(else_val)],
        }
    }

    fn children(mut self) -> impl Iterator<Item = RuleExprId> {
        self.child_slots().map(|slot| slot.copied()).into_iter().flatten()
    }

    fn same_head(self, other: Self) -> bool {
        match self {
            Self::Var(_) | Self::Const(_) => self == other,
            Self::Neg(_) | Self::Not(_) | Self::Select { .. }
            | Self::Add(_, _) | Self::Sub(_, _) | Self::Mul(_, _)
            | Self::And(_, _) | Self::Or(_, _) | Self::Xor(_, _)
            | Self::Shl(_, _) | Self::Lshr(_, _) | Self::Ashr(_, _)
            | Self::IcmpEq(_, _) | Self::IcmpNe(_, _) => {
                core::mem::discriminant(&self) == core::mem::discriminant(&other)
            }
        }
    }
}

/// Rewrite orientation semantics.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RuleKind {
    /// Directed canonicalizing rewrite (`LHS => RHS`): must terminate (acyclic + `LHS ≻_KBO RHS`).
    Canonical,
    /// Bidirectional e-graph equivalence (`LHS <=> RHS`): must prove bidirectional semantic equality.
    Equiv,
}

/// Declarative bitvector rewrite rule submitted to the 4-stage optimizer PR gate.
#[derive(Debug)]
pub struct RewriteRule<'a> {
    pub name: &'a str,
    pub kind: RuleKind,
    pub width: u8,
    pub lhs: RuleExprId,
    pub rhs: RuleExprId,
}

/// 5-metric microarchitectural cost vector (matching `FacileCostVector`) for Gate 4 Pareto checking.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RuleCost {
    pub t_loop_mc: u32,
    pub l_crit_mc: u32,
    pub fused_uops: u32,
    pub peak_regs: u16,
    pub code_bytes: u32,
}

/// Arena storing [`RuleExpr`] DAG nodes with explicit [`Alloc`].
pub struct RuleArena<'a> {
    exprs: Guarded<'a, Vec<RuleExpr>>,
}

impl fmt::Debug for RuleArena<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RuleArena").field("exprs", &self.exprs.as_slice()).finish()
    }
}

impl<'a> RuleArena<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Self { exprs: guard(Vec::new(), alloc) }
    }

    fn clone_into<'b>(&self) -> RuleArena<'b> using alloc: Alloc<'b> {
        let exprs = guard(Vec::from_slice(self.exprs.as_slice()), alloc);
        RuleArena { exprs }
    }

    #[inline]
    pub fn get(&self, id: RuleExprId) -> Option<RuleExpr> {
        self.exprs.as_slice().get(idx(id.0)).copied()
    }

    #[inline]
    pub fn push(&mut self, expr: RuleExpr) -> RuleExprId {
        // Reserve a permanently invalid handle when the ID space is exhausted.
        let Ok(id) = u32::try_from(self.exprs.len()) else {
            return RuleExprId(u32::MAX);
        };
        if id == u32::MAX {
            return RuleExprId(u32::MAX);
        }
        self.exprs.push(expr);
        RuleExprId(id)
    }

    #[inline]
    pub fn var(&mut self, id: u16) -> RuleExprId {
        self.push(RuleExpr::Var(id))
    }

    #[inline]
    pub fn konst(&mut self, val: u64) -> RuleExprId {
        self.push(RuleExpr::Const(val))
    }

    #[inline]
    pub fn add(&mut self, a: RuleExprId, b: RuleExprId) -> RuleExprId {
        self.push(RuleExpr::Add(a, b))
    }

    #[inline]
    pub fn sub(&mut self, a: RuleExprId, b: RuleExprId) -> RuleExprId {
        self.push(RuleExpr::Sub(a, b))
    }

    #[inline]
    pub fn mul(&mut self, a: RuleExprId, b: RuleExprId) -> RuleExprId {
        self.push(RuleExpr::Mul(a, b))
    }

    #[inline]
    pub fn and(&mut self, a: RuleExprId, b: RuleExprId) -> RuleExprId {
        self.push(RuleExpr::And(a, b))
    }

    #[inline]
    pub fn or(&mut self, a: RuleExprId, b: RuleExprId) -> RuleExprId {
        self.push(RuleExpr::Or(a, b))
    }

    #[inline]
    pub fn xor(&mut self, a: RuleExprId, b: RuleExprId) -> RuleExprId {
        self.push(RuleExpr::Xor(a, b))
    }

    #[inline]
    pub fn shl(&mut self, a: RuleExprId, b: RuleExprId) -> RuleExprId {
        self.push(RuleExpr::Shl(a, b))
    }

    #[inline]
    pub fn lshr(&mut self, a: RuleExprId, b: RuleExprId) -> RuleExprId {
        self.push(RuleExpr::Lshr(a, b))
    }

    #[inline]
    pub fn ashr(&mut self, a: RuleExprId, b: RuleExprId) -> RuleExprId {
        self.push(RuleExpr::Ashr(a, b))
    }

    #[inline]
    pub fn neg(&mut self, a: RuleExprId) -> RuleExprId {
        self.push(RuleExpr::Neg(a))
    }

    #[inline]
    pub fn not(&mut self, a: RuleExprId) -> RuleExprId {
        self.push(RuleExpr::Not(a))
    }

    #[inline]
    pub fn select(&mut self, cond: RuleExprId, then_val: RuleExprId, else_val: RuleExprId) -> RuleExprId {
        self.push(RuleExpr::Select { cond, then_val, else_val })
    }

    #[inline]
    pub fn icmp_eq(&mut self, a: RuleExprId, b: RuleExprId) -> RuleExprId {
        self.push(RuleExpr::IcmpEq(a, b))
    }

    #[inline]
    pub fn icmp_ne(&mut self, a: RuleExprId, b: RuleExprId) -> RuleExprId {
        self.push(RuleExpr::IcmpNe(a, b))
    }

    pub fn rule<'n>(
        &self,
        name: &'n str,
        kind: RuleKind,
        width: u8,
        lhs: RuleExprId,
        rhs: RuleExprId,
    ) -> RewriteRule<'n> {
        RewriteRule { name, kind, width, lhs, rhs }
    }

    /// Formats `id` into deterministic canonical prefix/infix S-expression text.
    pub fn format_expr<'b>(&self, id: RuleExprId) -> Guarded<'b, String> using alloc: Alloc<'b> {
        let mut out = guard(String::new(), alloc);
        self.fmt_into(id, 0, out.get_mut());
        out
    }

    fn cycle_witness<'b>(
        &self,
        rule: &RewriteRule<'_>,
        last: Option<RuleExprId>,
    ) -> Guarded<'b, String> using alloc: Alloc<'b> {
        // Every operator weighs at least one. Large witnesses use scratch IDs instead
        // of printing exponentially many paths through the same shared subgraph.
        let mut out = guard(String::new(), alloc);
        for id in [Some(rule.lhs), Some(rule.rhs), last].into_iter().flatten() {
            if !out.as_str().is_empty() {
                out.get_mut().push_str(" -> ");
            }
            if (1..=MAX_EXPANDED_WEIGHT).contains(&kbo_weight(self, id)) {
                self.fmt_into(id, 0, out.get_mut());
            } else {
                format_into(out.get_mut(), format_args!("#{}", id.0));
            }
        }
        out
    }

    fn fmt_into(&self, id: RuleExprId, depth: u32, out: &mut String) using alloc: Alloc<'_> {
        if depth >= MAX_EXPR_DEPTH {
            out.push_str("<depth>");
            return;
        }
        let Some(expr) = self.get(id) else {
            out.push_str("<oob>");
            return;
        };
        match expr {
            RuleExpr::Var(v) => format_into(out, format_args!("v{v}")),
            RuleExpr::Const(c) => format_into(out, format_args!("{c:#x}")),
            RuleExpr::Add(a, b) => self.fmt_bin("+", a, b, depth, out),
            RuleExpr::Sub(a, b) => self.fmt_bin("-", a, b, depth, out),
            RuleExpr::Mul(a, b) => self.fmt_bin("*", a, b, depth, out),
            RuleExpr::And(a, b) => self.fmt_bin("&", a, b, depth, out),
            RuleExpr::Or(a, b) => self.fmt_bin("|", a, b, depth, out),
            RuleExpr::Xor(a, b) => self.fmt_bin("^", a, b, depth, out),
            RuleExpr::Shl(a, b) => self.fmt_bin("<<", a, b, depth, out),
            RuleExpr::Lshr(a, b) => self.fmt_bin(">>u", a, b, depth, out),
            RuleExpr::Ashr(a, b) => self.fmt_bin(">>s", a, b, depth, out),
            RuleExpr::IcmpEq(a, b) => self.fmt_bin("==", a, b, depth, out),
            RuleExpr::IcmpNe(a, b) => self.fmt_bin("!=", a, b, depth, out),
            RuleExpr::Neg(a) => {
                out.push_str("(-");
                self.fmt_into(a, depth + 1, out);
                out.push(')');
            }
            RuleExpr::Not(a) => {
                out.push_str("(~");
                self.fmt_into(a, depth + 1, out);
                out.push(')');
            }
            RuleExpr::Select { cond, then_val, else_val } => {
                out.push_str("(select ");
                self.fmt_into(cond, depth + 1, out);
                out.push(' ');
                self.fmt_into(then_val, depth + 1, out);
                out.push(' ');
                self.fmt_into(else_val, depth + 1, out);
                out.push(')');
            }
        }
    }

    fn fmt_bin(
        &self,
        op: &str,
        a: RuleExprId,
        b: RuleExprId,
        depth: u32,
        out: &mut String,
    ) using alloc: Alloc<'_> {
        out.push('(');
        self.fmt_into(a, depth + 1, out);
        out.push(' ');
        out.push_str(op);
        out.push(' ');
        self.fmt_into(b, depth + 1, out);
        out.push(')');
    }
}

/// Specific Pareto dominance failure caught by Gate 4.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CostRegressionKind {
    FusedUopsBloat { before: u32, after: u32 },
    PeakRegsBloat { before: u16, after: u16 },
    CodeBytesBloat { before: u32, after: u32 },
    LoopThroughputRegression { before_mc: u32, after_mc: u32 },
    CriticalLatencyRegression { before_mc: u32, after_mc: u32 },
    NoTimingImprovement,
}

/// Rejection verdict explaining which of the 4 PR gates refused a candidate rewrite rule.
#[derive(Debug)]
pub enum OptGateReject<'a> {
    /// Rule width or expression graph is structurally malformed.
    InvalidRule { reason: Guarded<'a, String> },
    /// RHS references a variable not bound on LHS.
    UnboundRhsVar { var: u16 },
    /// Gate 1a: concrete `Option<BitVec>` fuzz counterexample falsified refinement.
    FuzzCounterexample {
        var_values: Guarded<'a, Vec<(u16, u64)>>,
        lhs_val: Option<u64>,
        rhs_val: Option<u64>,
    },
    /// Gate 1b: candidate is structurally subsumed by an existing rule.
    SubsumedBy { existing_rule: &'a str },
    /// Gate 2: zero-TCB `bv_lrat` SAT solver refuted semantic refinement with a concrete model.
    FormalCounterexample { model: BvCounterexample<'a> },
    /// Gate 2: SAT solver exceeded conflict budget.
    FormalBudgetExceeded { conflicts: u32 },
    /// Gate 2: bit-blaster or PCC verifier refused the rule.
    /// Forward the verifier's owned error buffer without copying its text.
    FormalRefused { reason: Guarded<'a, String> },
    /// Gate 3a: Menendez–Nagarakatte 1-step or 2-step DAG cycle detected with looping term witness.
    NonTerminatingCycle { cycle_len: u8, witness: Guarded<'a, String> },
    /// Gate 3b: directed canonical rule violates static Knuth-Bendix Order (`LHS ≻_KBO RHS`).
    KboOrderViolation { lhs_weight: u32, rhs_weight: u32 },
    /// Gate 4: candidate regressed or failed to dominate under the 5-metric Pareto cost rule.
    CostRegression { kind: CostRegressionKind },
}

/// Machine-checked certificate emitted when a rewrite rule passes all 4 PR gates.
#[derive(Debug)]
pub struct OptGateCert<'a> {
    pub rule_name: &'a str,
    pub fuzz_cases_passed: u32,
    pub lhs_kbo_weight: u32,
    pub rhs_kbo_weight: u32,
    pub trim_stats: LratTrimStats,
    pub envelope: PccEnvelope<'a>,
    pub verified: VerifiedArtifact<'a>,
}

// ============================================================================
// Bitvector & Helper Primitives
// ============================================================================

#[inline]
pub(crate) fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

#[derive(Clone, Copy)]
enum Visit {
    Unseen,
    Active,
    Done(u32),
}

// Each reachable ID occurs once after all its children, even for forward references.
// Keep the height of completed subgraphs so a longer second path cannot hide excess depth.
struct RuleDag<'a> {
    order: Guarded<'a, Vec<RuleExprId>>,
    var_slots: usize,
}

fn validate_expr_dag<'a>(
    arena: &RuleArena<'_>,
    roots: &[RuleExprId],
) -> Result<RuleDag<'a>, Guarded<'a, String>> using alloc: Alloc<'a> {
    let mut visits = guard(Vec::from_elem(Visit::Unseen, arena.exprs.len()), alloc);
    let mut dag = RuleDag { order: guard(Vec::new(), alloc), var_slots: 0 };
    for &id in roots {
        visit_expr(arena, id, 0, visits.get_mut().as_mut_slice(), &mut dag)?;
    }
    Ok(dag)
}

fn visit_expr<'a>(
    arena: &RuleArena<'_>,
    id: RuleExprId,
    depth: u32,
    visits: &mut [Visit],
    dag: &mut RuleDag<'a>,
) -> Result<u32, Guarded<'a, String>> using alloc: Alloc<'a> {
    if depth >= MAX_EXPR_DEPTH {
        return Err(format_scratch(alloc, format_args!("rule expression exceeded max depth {MAX_EXPR_DEPTH}")));
    }
    let (Some(expr), Some(visit)) = (arena.get(id), visits.get_mut(idx(id.0))) else {
        return Err(format_scratch(alloc, format_args!("rule expression id {} out of bounds", id.0)));
    };
    match *visit {
        Visit::Unseen => (),
        Visit::Active => {
            return Err(format_scratch(alloc, format_args!("cycle at rule expression {}", id.0)));
        }
        Visit::Done(height) => {
            if depth + height > MAX_EXPR_DEPTH {
                return Err(format_scratch(alloc, format_args!("rule expression exceeded max depth {MAX_EXPR_DEPTH}")));
            }
            return Ok(height);
        }
    }
    *visit = Visit::Active;
    let mut height = 1u32;
    for child in expr.children() {
        height = height.max(1 + visit_expr(arena, child, depth + 1, visits, dag)?);
    }
    if let RuleExpr::Var(v) = expr {
        dag.var_slots = dag.var_slots.max(usize::from(v) + 1);
    }
    let Some(visit) = visits.get_mut(idx(id.0)) else {
        return Err(format_scratch(alloc, format_args!("missing visit for rule expression {}", id.0)));
    };
    *visit = Visit::Done(height);
    dag.order.get_mut().push(id);
    Ok(height)
}

// Preflight the two operations that need trees rather than DAGs: enumerating
// one-step rewrites and serializing the certificate's expression text.
fn validate_rule_dag<'a>(
    arena: &RuleArena<'_>,
    rule: &RewriteRule<'_>,
) -> Result<RuleDag<'a>, OptGateReject<'a>> using alloc: Alloc<'a> {
    let dag = validate_expr_dag(arena, &[rule.lhs, rule.rhs])
        .map_err(|reason| OptGateReject::InvalidRule { reason })?;
    let mut weights = guard(Vec::from_elem(0u64, arena.exprs.len()), alloc);
    let lhs = kbo_weight_inner(arena, &dag, rule.lhs, weights.get_mut().as_mut_slice());
    let rhs = weights.as_slice().get(idx(rule.rhs.0)).copied();
    if let (Some(l), Some(r)) = (lhs, rhs) {
        if l.max(r) <= u64::from(MAX_EXPANDED_WEIGHT) {
            return Ok(dag);
        }
    }
    Err(OptGateReject::InvalidRule {
        reason: format_scratch(
            alloc,
            format_args!("expanded rule weight exceeds {MAX_EXPANDED_WEIGHT}"),
        ),
    })
}

fn collect_vars<'a>(
    arena: &RuleArena<'_>,
    dag: &RuleDag<'_>,
    lhs: RuleExprId,
    out: &mut Vec<u16>,
) -> Result<(), OptGateReject<'a>> using alloc: Alloc<'a> {
    let mut seen = guard(Vec::from_elem(false, dag.var_slots), alloc);
    // The first root's postorder is a prefix. Any new variable after it is unbound.
    let mut in_rhs = false;
    for &id in dag.order.as_slice() {
        let invalid = || OptGateReject::InvalidRule {
            reason: format_scratch(alloc, format_args!("invalid node or variable for expression {}", id.0)),
        };
        if let RuleExpr::Var(v) = arena.get(id).ok_or_else(invalid)? {
            let slot = seen.get_mut().as_mut_slice().get_mut(usize::from(v)).ok_or_else(invalid)?;
            if !*slot {
                if in_rhs {
                    return Err(OptGateReject::UnboundRhsVar { var: v });
                }
                *slot = true;
            }
        }
        if id == lhs {
            in_rhs = true;
        }
    }
    for (v, &present) in (0..=u16::MAX).zip(seen.as_slice()) {
        if present {
            out.push(v);
        }
    }
    Ok(())
}

// ============================================================================
// Gate 1a: Poison-Aware `Option<BitVec>` Concrete Evaluator & 256-Case Fuzzer
// ============================================================================

/// Evaluates `id` under `width`-bit two's-complement bitvector arithmetic with Alive2 poison
/// (`None` = poison, produced by shifts with amount `>= width` and propagated strictly).
pub fn eval_expr_poison(
    arena: &RuleArena<'_>,
    id: RuleExprId,
    width: u8,
    env: &[(u16, u64)],
) -> Option<u64> {
    if width == 0 || width > 64 {
        return None;
    }
    with alloc = arena.exprs.allocator() {
        let dag = match validate_expr_dag(arena, &[id]) {
            Ok(dag) => dag,
            Err(_) => return None,
        };
        let mut vars = guard(Vec::from_elem(0u64, dag.var_slots), alloc);
        let mut values = guard(Vec::from_elem(None, arena.exprs.len()), alloc);
        eval_expr_inner(arena, &dag, width, env, vars.get_mut().as_mut_slice(), values.get_mut().as_mut_slice())?;
        *values.as_slice().get(idx(id.0))?
    }
}

fn eval_expr_inner(
    arena: &RuleArena<'_>,
    dag: &RuleDag<'_>,
    width: u8,
    env: &[(u16, u64)],
    vars: &mut [u64],
    values: &mut [Option<u64>],
) -> Option<()> {
    // Preserve first-binding wins. Unbound variables read as zero.
    vars.fill(0);
    for &(v, val) in env.iter().rev() {
        if let Some(slot) = vars.get_mut(usize::from(v)) {
            *slot = val;
        }
    }
    for &id in dag.order.as_slice() {
        let value = eval_node(arena.get(id)?, width, vars, values);
        *values.get_mut(idx(id.0))? = value;
    }
    Some(())
}

fn eval_node(expr: RuleExpr, width: u8, vars: &[u64], values: &[Option<u64>]) -> Option<u64> {
    let mask = bv_mask(width);
    let value = |id: RuleExprId| values.get(idx(id.0)).copied().flatten();
    match expr {
        RuleExpr::Var(v) => Some(*vars.get(usize::from(v))? & mask),
        RuleExpr::Const(c) => Some(c & mask),
        RuleExpr::Neg(a) => Some(value(a)?.wrapping_neg() & mask),
        RuleExpr::Not(a) => Some(!value(a)? & mask),
        RuleExpr::Add(a, b) => Some(value(a)?.wrapping_add(value(b)?) & mask),
        RuleExpr::Sub(a, b) => Some(value(a)?.wrapping_sub(value(b)?) & mask),
        RuleExpr::Mul(a, b) => Some(value(a)?.wrapping_mul(value(b)?) & mask),
        RuleExpr::And(a, b) => Some(value(a)? & value(b)?),
        RuleExpr::Or(a, b) => Some(value(a)? | value(b)?),
        RuleExpr::Xor(a, b) => Some(value(a)? ^ value(b)?),
        RuleExpr::Shl(a, b) => {
            let av = value(a)?;
            let bv = value(b)?;
            if bv >= u64::from(width) {
                return None;
            }
            let Ok(sh) = u32::try_from(bv) else { return None };
            Some(av.wrapping_shl(sh) & mask)
        }
        RuleExpr::Lshr(a, b) => {
            let av = value(a)?;
            let bv = value(b)?;
            if bv >= u64::from(width) {
                return None;
            }
            let Ok(sh) = u32::try_from(bv) else { return None };
            Some(av.wrapping_shr(sh) & mask)
        }
        RuleExpr::Ashr(a, b) => {
            let av = value(a)?;
            let bv = value(b)?;
            if bv >= u64::from(width) {
                return None;
            }
            let Ok(sh) = u32::try_from(bv) else { return None };
            let signed = bv_sign_extend(av, width);
            Some(u64::from_ne_bytes((signed >> sh).to_ne_bytes()) & mask)
        }
        RuleExpr::IcmpEq(a, b) => Some(u64::from(value(a)? == value(b)?) & mask),
        RuleExpr::IcmpNe(a, b) => Some(u64::from(value(a)? != value(b)?) & mask),
        RuleExpr::Select { cond, then_val, else_val } => {
            value(if value(cond)? != 0 { then_val } else { else_val })
        }
    }
}

fn edge_case_corpus(width: u8) -> [u64; 12] {
    let mask = bv_mask(width);
    let sign_bit = if width == 0 { 0 } else { 1u64 << u32::from(width - 1) };
    let int_max = sign_bit.wrapping_sub(1) & mask;
    let half_bit = 1u64.wrapping_shl(u32::from(width / 2)) & mask;
    [
        0,
        1 & mask,
        mask,
        sign_bit & mask,
        int_max,
        0x5555_5555_5555_5555 & mask,
        0xAAAA_AAAA_AAAA_AAAA & mask,
        2 & mask,
        u64::from(width.saturating_sub(1)) & mask,
        u64::from(width) & mask,
        (mask ^ 1) & mask,
        half_bit,
    ]
}

fn run_gate1_fuzz<'a>(
    arena: &RuleArena<'_>,
    rule: &RewriteRule<'_>,
    dag: &RuleDag<'_>,
    vars: &[u16],
) -> Result<u32, OptGateReject<'a>> using alloc: Alloc<'a> {
    let mask = bv_mask(rule.width);
    let edges = edge_case_corpus(rule.width);
    let mut env = guard(Vec::with_capacity(vars.len()), alloc);
    let mut rng_state = 0xD1B5_4A32_D192_ED03u64
        ^ (u64::from(rule.width) << 40)
        ^ u64::from(rule.lhs.0)
        ^ (u64::from(rule.rhs.0) << 16);

    let mut bindings = guard(Vec::from_elem(0u64, dag.var_slots), alloc);
    let mut values = guard(Vec::from_elem(None, arena.exprs.len()), alloc);
    let mut check_env = |cur_env: Guarded<'a, Vec<(u16, u64)>>| {
        let invalid = || OptGateReject::InvalidRule {
            reason: format_scratch(alloc, format_args!("missing expression during rule evaluation")),
        };
        eval_expr_inner(
            arena,
            dag,
            rule.width,
            cur_env.as_slice(),
            bindings.get_mut().as_mut_slice(),
            values.get_mut().as_mut_slice(),
        ).ok_or_else(invalid)?;
        let lv = *values.as_slice().get(idx(rule.lhs.0)).ok_or_else(invalid)?;
        let rv = *values.as_slice().get(idx(rule.rhs.0)).ok_or_else(invalid)?;
        let ok = match rule.kind {
            RuleKind::Canonical => match lv {
                Some(l) => rv == Some(l),
                None => true,
            },
            RuleKind::Equiv => lv == rv,
        };
        if ok {
            Ok(cur_env)
        } else {
            Err(OptGateReject::FuzzCounterexample {
                var_values: cur_env,
                lhs_val: lv,
                rhs_val: rv,
            })
        }
    };

    let mut cases = 0u32;

    // 1. Uniform edge-case assignments.
    for &e in &edges {
        env.get_mut().clear();
        env.get_mut().extend_from_iter(vars.iter().map(|&v| (v, e)));
        env = check_env(env)?;
        cases += 1;
    }

    // 2. Pairwise edge-case combinations for multi-variable rules (covers `(0, 1)`, `(1, 1)`,
    //    `(INT_MIN, -1)`, `(0x5555.., 0xAAAA..)`, shift-width corners, etc.).
    if vars.len() >= 2 {
        for &ea in edges.iter().take(8) {
            for &eb in edges.iter().take(8) {
                if cases >= GATE1_FUZZ_CASES {
                    break;
                }
                env.get_mut().clear();
                for (pos, &v) in vars.iter().enumerate() {
                    let val = if (pos & 1) == 0 { ea } else { eb };
                    env.get_mut().push((v, val));
                }
                env = check_env(env)?;
                cases += 1;
            }
        }
    }

    // 3. Deterministic SplitMix64 sampling up to 256 total vectors.
    while cases < GATE1_FUZZ_CASES {
        env.get_mut().clear();
        for &v in vars {
            let raw = splitmix64(&mut rng_state);
            env.get_mut().push((v, raw & mask));
        }
        env = check_env(env)?;
        cases += 1;
    }

    Ok(cases)
}

// ============================================================================
// Gate 1b & Gate 3a Helpers: Structural Matching, Substitution, and Rewriting
// ============================================================================

fn expr_structurally_eq(arena: &RuleArena<'_>, a: RuleExprId, b: RuleExprId) -> bool {
    if a == b {
        return arena.get(a).is_some();
    }
    let mut equal = ABTreeSet::new_in(arena.exprs.allocator());
    equal_pair(arena, a, b, 0, &mut equal)
}

fn equal_pair(
    arena: &RuleArena<'_>,
    a: RuleExprId,
    b: RuleExprId,
    depth: u32,
    equal: &mut ABTreeSet<'_, (RuleExprId, RuleExprId)>,
) -> bool {
    if depth >= MAX_EXPR_DEPTH {
        return false;
    }
    let (Some(ea), Some(eb)) = (arena.get(a), arena.get(b)) else {
        return false;
    };
    if a == b || equal.contains(&(a, b)) {
        return true;
    }
    if !ea.same_head(eb) {
        return false;
    }
    for (x, y) in ea.children().zip(eb.children()) {
        if !equal_pair(arena, x, y, depth + 1, equal) {
            return false;
        }
    }
    equal.insert((a, b));
    true
}

fn match_pattern(
    arena: &RuleArena<'_>,
    pat: RuleExprId,
    target: RuleExprId,
    subst: &mut Vec<(u16, RuleExprId)>,
    depth: u32,
) -> bool using alloc: Alloc<'_> {
    if depth >= MAX_EXPR_DEPTH {
        return false;
    }
    let Some(pe) = arena.get(pat) else {
        return false;
    };
    if let RuleExpr::Var(v) = pe {
        for &(bound_v, bound_id) in subst.as_slice() {
            if bound_v == v {
                return expr_structurally_eq(arena, bound_id, target);
            }
        }
        subst.push((v, target));
        return true;
    }
    let Some(te) = arena.get(target) else {
        return false;
    };
    if !pe.same_head(te) {
        return false;
    }
    for (x, y) in pe.children().zip(te.children()) {
        if !match_pattern(arena, x, y, subst, depth + 1) {
            return false;
        }
    }
    true
}

fn instantiate_subst(
    arena: &mut RuleArena<'_>,
    template: RuleExprId,
    subst: &[(u16, RuleExprId)],
    depth: u32,
) -> Option<RuleExprId> {
    if depth >= MAX_EXPR_DEPTH {
        return None;
    }
    let expr = arena.get(template)?;
    if let RuleExpr::Var(v) = expr {
        for &(bv, bid) in subst {
            if bv == v {
                return Some(bid);
            }
        }
        return None;
    }
    if matches!(expr, RuleExpr::Const(_)) {
        return Some(template);
    }
    let mut parent = expr;
    for child in parent.child_slots().into_iter().flatten() {
        *child = instantiate_subst(arena, *child, subst, depth + 1)?;
    }
    let id = arena.push(parent);
    arena.get(id).map(|_| id)
}

/// Collects every single-step rewrite of `term` obtained by applying `rule_lhs => rule_rhs` at the
/// root or any subexpression position.
fn collect_one_step_rewrites<'a>(
    arena: &mut RuleArena<'_>,
    term: RuleExprId,
    rule_lhs: RuleExprId,
    rule_rhs: RuleExprId,
    out: &mut Vec<RuleExprId>,
    depth: u32,
) -> Result<(), OptGateReject<'a>> using alloc: Alloc<'a> {
    let invalid = || OptGateReject::InvalidRule {
        reason: format_scratch(alloc, format_args!("invalid or oversized rewrite at expression {}", term.0)),
    };
    if depth >= MAX_EXPR_DEPTH {
        return Err(invalid());
    }
    let expr = arena.get(term).ok_or_else(invalid)?;

    // 1. Try rewriting at the current node.
    let mut subst = guard(Vec::new(), alloc);
    if match_pattern(arena, rule_lhs, term, subst.get_mut(), 0) {
        let rewritten = instantiate_subst(arena, rule_rhs, subst.as_slice(), 0).ok_or_else(invalid)?;
        out.push(rewritten);
    }

    // 2. Try rewriting inside each immediate child and rebuilding the parent node.
    for (i, child) in expr.children().enumerate() {
        let mut sub = guard(Vec::new(), alloc);
        collect_one_step_rewrites(arena, child, rule_lhs, rule_rhs, sub.get_mut(), depth + 1)?;
        for &replacement in sub.as_slice() {
            let mut parent = expr;
            let slot = parent.child_slots().into_iter().flatten().nth(i).ok_or_else(invalid)?;
            *slot = replacement;
            let id = arena.push(parent);
            arena.get(id).ok_or_else(invalid)?;
            out.push(id);
        }
    }
    Ok(())
}

fn expr_contains_subterm<'a>(
    arena: &RuleArena<'_>,
    haystack: RuleExprId,
    needle: RuleExprId,
) -> Result<bool, OptGateReject<'a>> using alloc: Alloc<'a> {
    let dag = validate_expr_dag(arena, &[haystack])
        .map_err(|reason| OptGateReject::InvalidRule { reason })?;
    Ok(dag.order.as_slice().iter().rev().any(|&id| expr_structurally_eq(arena, id, needle)))
}

/// Gate 1b: checks whether any rule in `existing_rules` already subsumes `candidate`
/// (either directly at root via pattern substitution, or via a single-step subterm rewrite).
fn check_subsumption<'a>(
    arena: &RuleArena<'_>,
    candidate: &RewriteRule<'_>,
    existing_rules: &[RewriteRule<'a>],
) -> Result<(), OptGateReject<'a>> using alloc: Alloc<'a> {
    let mut scratch = arena.clone_into();
    let mut rewrites = guard(Vec::new(), alloc);

    for ex in existing_rules {
        if ex.width != candidate.width {
            continue;
        }
        // Check references in the original arena before scratch insertions can alias them.
        let dag = validate_rule_dag(arena, ex)?;
        let mut vars = guard(Vec::new(), alloc);
        collect_vars(arena, &dag, ex.lhs, vars.get_mut())?;
        rewrites.get_mut().clear();
        collect_one_step_rewrites(&mut scratch, candidate.lhs, ex.lhs, ex.rhs, rewrites.get_mut(), 0)?;
        if !rewrites.is_empty() {
            validate_expr_dag(&scratch, rewrites.as_slice())
                .map_err(|reason| OptGateReject::InvalidRule { reason })?;
        }
        for &rewritten in rewrites.as_slice() {
            if expr_structurally_eq(&scratch, rewritten, candidate.rhs) {
                return Err(OptGateReject::SubsumedBy {
                    existing_rule: ex.name,
                });
            }
        }
    }
    Ok(())
}

// ============================================================================
// Gate 2: Zero-TCB `bv_lrat` + `lrat-trim` + `BLAZE-PCC-V1` Formal Refinement
// ============================================================================

fn lower_expr_bv_poison(
    arena: &RuleArena<'_>,
    dag: &RuleDag<'_>,
    width: u8,
    var_map: &[Option<BvId>],
    b: &mut BvBuilder<'_>,
    memo: &mut [Option<(BvId, PredId)>],
) -> Option<()> {
    for &id in dag.order.as_slice() {
        let lowered = lower_node(arena.get(id)?, width, var_map, b, memo)?;
        *memo.get_mut(idx(id.0))? = Some(lowered);
    }
    Some(())
}

fn lower_node(
    expr: RuleExpr,
    width: u8,
    var_map: &[Option<BvId>],
    b: &mut BvBuilder<'_>,
    memo: &[Option<(BvId, PredId)>],
) -> Option<(BvId, PredId)> {
    let get = |id: RuleExprId| memo.get(idx(id.0)).copied().flatten();
    Some(match expr {
        RuleExpr::Var(v) => {
            (var_map.get(usize::from(v)).copied().flatten()?, b.pred_const(true))
        }
        RuleExpr::Const(c) => (b.bv_const(c & bv_mask(width), width), b.pred_const(true)),
        RuleExpr::Neg(a) => {
            let (av, a_ok) = get(a)?;
            (b.bv_un(BvUnOp::Neg, av), a_ok)
        }
        RuleExpr::Not(a) => {
            let (av, a_ok) = get(a)?;
            (b.bv_un(BvUnOp::Not, av), a_ok)
        }
        RuleExpr::Add(a, c) => lower_total_bin(get(a)?, get(c)?, BvBinOp::Add, b),
        RuleExpr::Sub(a, c) => lower_total_bin(get(a)?, get(c)?, BvBinOp::Sub, b),
        RuleExpr::Mul(a, c) => lower_total_bin(get(a)?, get(c)?, BvBinOp::Mul, b),
        RuleExpr::And(a, c) => lower_total_bin(get(a)?, get(c)?, BvBinOp::BitAnd, b),
        RuleExpr::Or(a, c) => lower_total_bin(get(a)?, get(c)?, BvBinOp::BitOr, b),
        RuleExpr::Xor(a, c) => lower_total_bin(get(a)?, get(c)?, BvBinOp::BitXor, b),
        RuleExpr::Shl(a, c) => lower_shift_poison(get(a)?, get(c)?, BvBinOp::Shl, width, b),
        RuleExpr::Lshr(a, c) => lower_shift_poison(get(a)?, get(c)?, BvBinOp::LShr, width, b),
        RuleExpr::Ashr(a, c) => lower_shift_poison(get(a)?, get(c)?, BvBinOp::AShr, width, b),
        RuleExpr::IcmpEq(a, c) => lower_icmp(get(a)?, get(c)?, BvCmp::Eq, width, b),
        RuleExpr::IcmpNe(a, c) => lower_icmp(get(a)?, get(c)?, BvCmp::Ne, width, b),
        RuleExpr::Select { cond, then_val, else_val } => {
            let (cv, c_ok) = get(cond)?;
            let (tv, t_ok) = get(then_val)?;
            let (ev, e_ok) = get(else_val)?;
            let zero = b.bv_const(0, width);
            let cond_nz = b.cmp(BvCmp::Ne, cv, zero);
            let not_cond = b.pred_not(cond_nz);
            let val = b.bv_ite(cond_nz, tv, ev);
            let t_branch = b.pred_and(cond_nz, t_ok);
            let e_branch = b.pred_and(not_cond, e_ok);
            let branch_ok = b.pred_or(t_branch, e_branch);
            let ok = b.pred_and(c_ok, branch_ok);
            (val, ok)
        }
    })
}

fn lower_total_bin(
    (av, a_ok): (BvId, PredId),
    (cv, c_ok): (BvId, PredId),
    op: BvBinOp,
    b: &mut BvBuilder<'_>,
) -> (BvId, PredId) {
    let val = b.bv_bin(op, av, cv);
    let ok = b.pred_and(a_ok, c_ok);
    (val, ok)
}

fn lower_shift_poison(
    (av, a_ok): (BvId, PredId),
    (cv, c_ok): (BvId, PredId),
    op: BvBinOp,
    width: u8,
    b: &mut BvBuilder<'_>,
) -> (BvId, PredId) {
    let limit = b.bv_const(u64::from(width), width);
    let in_bounds = b.cmp(BvCmp::Ult, cv, limit);
    let val = b.bv_bin(op, av, cv);
    let ab_ok = b.pred_and(a_ok, c_ok);
    let ok = b.pred_and(ab_ok, in_bounds);
    (val, ok)
}

fn lower_icmp(
    (av, a_ok): (BvId, PredId),
    (cv, c_ok): (BvId, PredId),
    cmp: BvCmp,
    width: u8,
    b: &mut BvBuilder<'_>,
) -> (BvId, PredId) {
    let p = b.cmp(cmp, av, cv);
    let one = b.bv_const(1 & bv_mask(width), width);
    let zero = b.bv_const(0, width);
    let val = b.bv_ite(p, one, zero);
    let ok = b.pred_and(a_ok, c_ok);
    (val, ok)
}

fn run_gate2_formal<'a>(
    arena: &RuleArena<'_>,
    rule: &RewriteRule<'_>,
    dag: &RuleDag<'_>,
    vars: &[u16],
    bv_opts: BvOpts,
) -> Result<(LratTrimStats, PccEnvelope<'a>, VerifiedArtifact<'a>), OptGateReject<'a>>
using alloc: Alloc<'a>
{
    let mut builder = BvBuilder::new_in(alloc);
    let invalid = || OptGateReject::InvalidRule {
        reason: format_scratch(alloc, format_args!("missing rule node or variable during BV lowering")),
    };
    let mut var_map = guard(Vec::from_elem(None, dag.var_slots), alloc);
    for &v in vars {
        let name = format_scratch(alloc, format_args!("v{v}"));
        let bvid = builder.add_bv_var(name.as_str(), rule.width);
        *var_map.get_mut().as_mut_slice().get_mut(usize::from(v)).ok_or_else(invalid)? = Some(bvid);
    }

    let mut memo = guard(Vec::from_elem(None, arena.exprs.len()), alloc);
    lower_expr_bv_poison(
        arena,
        dag,
        rule.width,
        var_map.as_slice(),
        &mut builder,
        memo.get_mut().as_mut_slice(),
    ).ok_or_else(invalid)?;
    let root = |id: RuleExprId| memo.as_slice().get(idx(id.0)).copied().flatten().ok_or_else(invalid);
    let (lhs_val, lhs_ok) = root(rule.lhs)?;
    let (rhs_val, rhs_ok) = root(rule.rhs)?;

    let eq_val = builder.cmp(BvCmp::Eq, lhs_val, rhs_val);
    let rhs_refines = builder.pred_and(rhs_ok, eq_val);
    let forward = builder.pred_implies(lhs_ok, rhs_refines);
    let goal = match rule.kind {
        RuleKind::Canonical => forward,
        RuleKind::Equiv => {
            let lhs_refines = builder.pred_and(lhs_ok, eq_val);
            let backward = builder.pred_implies(rhs_ok, lhs_refines);
            builder.pred_and(forward, backward)
        }
    };
    builder.set_goal(goal);

    let opts = BvOpts { verify_fresh: true, ..bv_opts };
    match prove_bv(&builder, opts, alloc) {
        BvVerdict::Proved(cert) => {
            let lhs_fmt = arena.format_expr(rule.lhs);
            let rhs_fmt = arena.format_expr(rule.rhs);
            let spec_text = format_scratch(
                alloc,
                format_args!(
                    "opt-rule:{}:u{}:lhs={}",
                    rule.name,
                    rule.width,
                    lhs_fmt.as_str()
                ),
            );
            let impl_text = format_scratch(
                alloc,
                format_args!(
                    "opt-rule:{}:u{}:rhs={}",
                    rule.name,
                    rule.width,
                    rhs_fmt.as_str()
                ),
            );
            let (envelope, _seal_trim) = seal_bitvec_lrat_with_stats(
                rule.name,
                EffectManifest::pure_total(),
                spec_text.as_bytes(),
                impl_text.as_bytes(),
                cert.cnf_text.as_str(),
                cert.lrat_text.as_str(),
                alloc,
            );
            let verified = match verify_pcc_envelope(&envelope, &EffectManifest::pure_total(), alloc) {
                Ok(v) => v,
                Err(reason) => return Err(OptGateReject::FormalRefused { reason }),
            };
            Ok((cert.trim_stats, envelope, verified))
        }
        BvVerdict::Refuted(model) => Err(OptGateReject::FormalCounterexample { model }),
        BvVerdict::BudgetExceeded { conflicts } => {
            Err(OptGateReject::FormalBudgetExceeded { conflicts })
        }
        BvVerdict::Refused { reason } => Err(OptGateReject::FormalRefused { reason }),
    }
}

// ============================================================================
// Gate 3: Termination — Menendez–Nagarakatte 1/2-Step Cycle Check + Static KBO
// ============================================================================

#[inline]
const fn kbo_op_weight(expr: RuleExpr) -> u32 {
    match expr {
        RuleExpr::Mul(_, _) => 4,
        RuleExpr::Select { .. } => 3,
        RuleExpr::Shl(_, _)
        | RuleExpr::Lshr(_, _)
        | RuleExpr::Ashr(_, _)
        | RuleExpr::Sub(_, _)
        | RuleExpr::Add(_, _)
        | RuleExpr::IcmpEq(_, _)
        | RuleExpr::IcmpNe(_, _)
        | RuleExpr::Neg(_) => 2,
        RuleExpr::Not(_)
        | RuleExpr::Xor(_, _)
        | RuleExpr::Or(_, _)
        | RuleExpr::And(_, _)
        | RuleExpr::Const(_)
        | RuleExpr::Var(_) => 1,
    }
}

#[inline]
const fn kbo_op_precedence(expr: RuleExpr) -> u8 {
    match expr {
        RuleExpr::Mul(_, _) => 15,
        RuleExpr::Select { .. } => 14,
        RuleExpr::Shl(_, _) => 13,
        RuleExpr::Lshr(_, _) => 12,
        RuleExpr::Ashr(_, _) => 11,
        RuleExpr::Sub(_, _) => 10,
        RuleExpr::Add(_, _) => 9,
        RuleExpr::IcmpNe(_, _) => 8,
        RuleExpr::IcmpEq(_, _) => 7,
        RuleExpr::Neg(_) => 6,
        RuleExpr::Not(_) => 5,
        RuleExpr::Xor(_, _) => 4,
        RuleExpr::Or(_, _) => 3,
        RuleExpr::And(_, _) => 2,
        RuleExpr::Const(_) => 1,
        RuleExpr::Var(_) => 0,
    }
}

/// Displays the weight clamped to u32. Ordering always uses checked u64 values.
pub fn kbo_weight(arena: &RuleArena<'_>, id: RuleExprId) -> u32 {
    with alloc = arena.exprs.allocator() {
        let dag = match validate_expr_dag(arena, &[id]) {
            Ok(dag) => dag,
            Err(_) => return 0,
        };
        let mut weights = guard(Vec::from_elem(0u64, arena.exprs.len()), alloc);
        match kbo_weight_inner(arena, &dag, id, weights.get_mut().as_mut_slice()) {
            Some(weight) => u32::try_from(weight).unwrap_or(u32::MAX),
            None => u32::MAX,
        }
    }
}

fn kbo_weight_inner(
    arena: &RuleArena<'_>,
    dag: &RuleDag<'_>,
    root: RuleExprId,
    weights: &mut [u64],
) -> Option<u64> {
    for &id in dag.order.as_slice() {
        let expr = arena.get(id)?;
        let mut weight = u64::from(kbo_op_weight(expr));
        for child in expr.children() {
            weight = weight.checked_add(*weights.get(idx(child.0))?)?;
        }
        *weights.get_mut(idx(id.0))? = weight;
    }
    weights.get(idx(root.0)).copied()
}

// Propagate the number of paths from the root in reverse postorder. Each edge contributes
// once, including repeated operands, so all variable multiplicities take one pass.
fn count_var_occurrences(
    arena: &RuleArena<'_>,
    dag: &RuleDag<'_>,
    root: RuleExprId,
    counts: &mut [u64],
) -> Option<u64> using alloc: Alloc<'_> {
    let mut paths = guard(Vec::from_elem(0u64, arena.exprs.len()), alloc);
    *paths.get_mut().as_mut_slice().get_mut(idx(root.0))? = 1;
    let mut total = 0u64;
    for &id in dag.order.as_slice().iter().rev() {
        let n = *paths.as_slice().get(idx(id.0))?;
        let expr = arena.get(id)?;
        if let RuleExpr::Var(v) = expr {
            let count = counts.get_mut(usize::from(v))?;
            *count = count.checked_add(n)?;
            total = total.checked_add(n)?;
        }
        for child in expr.children() {
            let slot = paths.get_mut().as_mut_slice().get_mut(idx(child.0))?;
            *slot = slot.checked_add(n)?;
        }
    }
    Some(total)
}

/// Checks whether `lhs ≻_KBO rhs` strictly holds under static Knuth-Bendix Order
/// (enforcing the variable-multiplicity condition `|x|_lhs >= |x|_rhs` for every variable `x`).
pub fn kbo_strictly_greater(
    arena: &RuleArena<'_>,
    lhs: RuleExprId,
    rhs: RuleExprId,
) -> bool using alloc: Alloc<'_> {
    let dag = match validate_expr_dag(arena, &[lhs, rhs]) {
        Ok(dag) => dag,
        Err(_) => return false,
    };
    let mut weights = guard(Vec::from_elem(0u64, arena.exprs.len()), alloc);
    if kbo_weight_inner(arena, &dag, lhs, weights.get_mut().as_mut_slice()).is_none() {
        return false;
    }
    kbo_gt_inner(arena, &dag, weights.as_slice(), lhs, rhs, 0)
}

fn kbo_gt_inner(
    arena: &RuleArena<'_>,
    dag: &RuleDag<'_>,
    weights: &[u64],
    lhs: RuleExprId,
    rhs: RuleExprId,
    depth: u32,
) -> bool using alloc: Alloc<'_> {
    if depth >= MAX_EXPR_DEPTH || lhs == rhs {
        return false;
    }

    // 1. Variable-multiplicity admissibility: every variable in `rhs` must appear at least as
    //    many times in `lhs` as in `rhs`.
    let mut left = guard(Vec::from_elem(0u64, dag.var_slots), alloc);
    let mut right = guard(Vec::from_elem(0u64, dag.var_slots), alloc);
    if count_var_occurrences(arena, dag, lhs, left.get_mut().as_mut_slice()).is_none()
        || count_var_occurrences(arena, dag, rhs, right.get_mut().as_mut_slice()).is_none()
    {
        return false;
    }
    for (&l, &r) in left.as_slice().iter().zip(right.as_slice()) {
        if l < r {
            return false;
        }
    }

    // 2. Total KBO weight comparison.
    let (Some(&wl), Some(&wr)) = (weights.get(idx(lhs.0)), weights.get(idx(rhs.0))) else {
        return false;
    };
    if wl > wr {
        return true;
    }
    if wl < wr {
        return false;
    }

    // 3. Equal weights: compare root operator precedence, then lexicographically on children.
    let (Some(el), Some(er)) = (arena.get(lhs), arena.get(rhs)) else {
        return false;
    };
    if matches!(el, RuleExpr::Var(_)) || matches!(er, RuleExpr::Var(_)) {
        return false;
    }
    let pl = kbo_op_precedence(el);
    let pr = kbo_op_precedence(er);
    if pl > pr {
        return true;
    }
    if pl < pr {
        return false;
    }

    if let (RuleExpr::Const(cl), RuleExpr::Const(cr)) = (el, er) {
        return cl > cr;
    }
    if !el.same_head(er) {
        return false;
    }
    let mut pairs = el.children().zip(er.children()).peekable();
    while let Some((a, b)) = pairs.next() {
        if pairs.peek().is_none() || !expr_structurally_eq(arena, a, b) {
            return kbo_gt_inner(arena, dag, weights, a, b, depth + 1);
        }
    }
    false
}

/// Gate 3a + 3b: detects 1-step & 2-step DAG rewrite cycles (self-composition and cross-rule with
/// existing canonical rules) and enforces static `LHS ≻_KBO RHS` for [`RuleKind::Canonical`].
fn run_gate3_termination<'a>(
    arena: &RuleArena<'_>,
    candidate: &RewriteRule<'_>,
    existing_rules: &[RewriteRule<'_>],
) -> Result<(u32, u32), OptGateReject<'a>> using alloc: Alloc<'a> {
    let lhs_w = kbo_weight(arena, candidate.lhs);
    let rhs_w = kbo_weight(arena, candidate.rhs);

    if matches!(candidate.kind, RuleKind::Equiv) {
        return Ok((lhs_w, rhs_w));
    }

    let mut scratch = arena.clone_into();

    // 1. 1-step self-loop (`t0 -> t0`) or 1-step embedding expansion (`t0` embedded inside `t1`).
    if expr_contains_subterm(&scratch, candidate.rhs, candidate.lhs)? {
        let witness = scratch.cycle_witness(candidate, None);
        return Err(OptGateReject::NonTerminatingCycle { cycle_len: 1, witness });
    }

    // 2. 2-step self-composition cycle (`candidate(candidate(t0))` loops back to or embeds `t0`).
    let mut step2 = guard(Vec::new(), alloc);
    collect_one_step_rewrites(
        &mut scratch, candidate.rhs, candidate.lhs, candidate.rhs, step2.get_mut(), 0,
    )?;
    for &t2 in step2.as_slice() {
        if expr_contains_subterm(&scratch, t2, candidate.lhs)? {
            let witness = scratch.cycle_witness(candidate, Some(t2));
            return Err(OptGateReject::NonTerminatingCycle { cycle_len: 2, witness });
        }
    }

    // 3. 2-step cross-rule cycles against existing canonical rules (`cand -> ex -> cand` and
    //    `ex -> cand -> ex`).
    for ex in existing_rules {
        if !matches!(ex.kind, RuleKind::Canonical) || ex.width != candidate.width {
            continue;
        }
        step2.get_mut().clear();
        collect_one_step_rewrites(&mut scratch, candidate.rhs, ex.lhs, ex.rhs, step2.get_mut(), 0)?;
        for &t2 in step2.as_slice() {
            if expr_contains_subterm(&scratch, t2, candidate.lhs)? {
                let witness = scratch.cycle_witness(candidate, Some(t2));
                return Err(OptGateReject::NonTerminatingCycle { cycle_len: 2, witness });
            }
        }

        step2.get_mut().clear();
        collect_one_step_rewrites(
            &mut scratch, ex.rhs, candidate.lhs, candidate.rhs, step2.get_mut(), 0,
        )?;
        for &u2 in step2.as_slice() {
            if expr_contains_subterm(&scratch, u2, ex.lhs)? {
                let witness = scratch.cycle_witness(ex, Some(u2));
                return Err(OptGateReject::NonTerminatingCycle { cycle_len: 2, witness });
            }
        }
    }

    // 4. Static Knuth-Bendix Order (`LHS ≻_KBO RHS`).
    if !kbo_strictly_greater(arena, candidate.lhs, candidate.rhs) {
        return Err(OptGateReject::KboOrderViolation {
            lhs_weight: lhs_w,
            rhs_weight: rhs_w,
        });
    }

    Ok((lhs_w, rhs_w))
}

// ============================================================================
// Gate 4: 5-Metric Pareto Cost Dominance
// ============================================================================

/// Enforces the 5-metric Pareto cost dominance gate:
/// zero regression on `fused_uops`, `peak_regs`, `code_bytes`, and timing, PLUS a strict win on
/// `t_loop_mc` (loops) or `l_crit_mc` / `t_loop_mc` (straight-line).
pub const fn check_pareto_cost_dominance(
    before: RuleCost,
    after: RuleCost,
    is_loop: bool,
) -> Result<(), CostRegressionKind> {
    if after.fused_uops > before.fused_uops {
        return Err(CostRegressionKind::FusedUopsBloat {
            before: before.fused_uops,
            after: after.fused_uops,
        });
    }
    if after.peak_regs > before.peak_regs {
        return Err(CostRegressionKind::PeakRegsBloat {
            before: before.peak_regs,
            after: after.peak_regs,
        });
    }
    if after.code_bytes > before.code_bytes {
        return Err(CostRegressionKind::CodeBytesBloat {
            before: before.code_bytes,
            after: after.code_bytes,
        });
    }

    if is_loop {
        if after.t_loop_mc > before.t_loop_mc {
            return Err(CostRegressionKind::LoopThroughputRegression {
                before_mc: before.t_loop_mc,
                after_mc: after.t_loop_mc,
            });
        }
        if after.l_crit_mc > before.l_crit_mc {
            return Err(CostRegressionKind::CriticalLatencyRegression {
                before_mc: before.l_crit_mc,
                after_mc: after.l_crit_mc,
            });
        }
        if after.t_loop_mc < before.t_loop_mc {
            return Ok(());
        }
    } else {
        if after.l_crit_mc > before.l_crit_mc {
            return Err(CostRegressionKind::CriticalLatencyRegression {
                before_mc: before.l_crit_mc,
                after_mc: after.l_crit_mc,
            });
        }
        if after.t_loop_mc > before.t_loop_mc {
            return Err(CostRegressionKind::LoopThroughputRegression {
                before_mc: before.t_loop_mc,
                after_mc: after.t_loop_mc,
            });
        }
        if after.l_crit_mc < before.l_crit_mc || after.t_loop_mc < before.t_loop_mc {
            return Ok(());
        }
    }

    Err(CostRegressionKind::NoTimingImprovement)
}

// ============================================================================
// Public 4-Stage Automated PR Gate (`verify_rewrite_rule_pr`)
// ============================================================================

/// Runs all 4 automated optimizer PR verification gates on `candidate`:
/// - **Gate 1:** 256 edge-case + deterministic `Option<BitVec>` fuzz tests + structural subsumption
///   against `existing_rules`.
/// - **Gate 2:** Zero-TCB `bv_lrat` + `lrat-trim` formal semantic refinement proof sealed and
///   independently checked as a `BLAZE-PCC-V1` certificate.
/// - **Gate 3:** Menendez–Nagarakatte 1/2-step DAG cycle detection + static KBO termination check.
/// - **Gate 4:** 5-metric Pareto cost dominance check (`cost_before` -> `cost_after`).
pub fn verify_rewrite_rule_pr<'r, 'a>(
    arena: &'r RuleArena<'a>,
    candidate: &'r RewriteRule<'a>,
    existing_rules: &'r [RewriteRule<'a>],
    cost_before: RuleCost,
    cost_after: RuleCost,
    is_loop: bool,
    bv_opts: BvOpts,
) -> Result<OptGateCert<'a>, OptGateReject<'a>> using alloc: Alloc<'a> {
    // Structural pre-validation.
    if candidate.width == 0 || candidate.width > 64 {
        return Err(OptGateReject::InvalidRule {
            reason: format_scratch(
                alloc,
                format_args!(
                    "rule `{}` has invalid width {} (must be 1..=64)",
                    candidate.name,
                    candidate.width
                ),
            ),
        });
    }
    let mut lhs_vars = guard(Vec::new(), alloc);
    let dag = validate_rule_dag(arena, candidate)?;
    collect_vars(arena, &dag, candidate.lhs, lhs_vars.get_mut())?;

    // Gate 1: Edge-case + deterministic fuzzing AND structural subsumption check.
    let fuzz_cases_passed = run_gate1_fuzz(arena, candidate, &dag, lhs_vars.as_slice())?;
    check_subsumption(arena, candidate, existing_rules)?;

    // Gate 2: Zero-TCB `bv_lrat` + `lrat-trim` formal refinement + `BLAZE-PCC-V1` certificate.
    let (trim_stats, envelope, verified) =
        run_gate2_formal(arena, candidate, &dag, lhs_vars.as_slice(), bv_opts)?;

    // Gate 3: Termination (Menendez–Nagarakatte 1/2-step cycle detection + static KBO).
    let (lhs_kbo_weight, rhs_kbo_weight) =
        run_gate3_termination(arena, candidate, existing_rules)?;

    // Gate 4: 5-Metric Pareto Cost Dominance.
    if let Err(kind) = check_pareto_cost_dominance(cost_before, cost_after, is_loop) {
        return Err(OptGateReject::CostRegression { kind });
    }

    Ok(OptGateCert {
        rule_name: candidate.name,
        fuzz_cases_passed,
        lhs_kbo_weight,
        rhs_kbo_weight,
        trim_stats,
        envelope,
        verified,
    })
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use blaze_own::Alloc;

    use crate::bv_lrat::BvOpts;
    use crate::opt_gate::{
        CostRegressionKind, OptGateReject, RuleArena, RuleCost, RuleKind, verify_rewrite_rule_pr,
    };
    use crate::pcc::{CertKind, EffectManifest, serialize_envelope, verify_pcc_wire};

    fn test_alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    #[test]
    fn dag_rejects_cycles_and_overdeep_second_paths() {
        use super::{MAX_EXPR_DEPTH, RuleExprId, validate_expr_dag};
        let alloc = test_alloc();
        let mut arena = RuleArena::new_in(alloc);
        let cycle = arena.not(RuleExprId(0));
        let x = arena.var(0);
        let shared = arena.not(x);
        let mut long = shared;
        for _ in 0..MAX_EXPR_DEPTH - 2 {
            long = arena.not(long);
        }
        let deep = arena.add(shared, long);
        with alloc = alloc {
            assert!(validate_expr_dag(&arena, &[cycle]).is_err());
            assert!(validate_expr_dag(&arena, &[RuleExprId(u32::MAX)]).is_err());
            assert!(!super::expr_structurally_eq(&arena, RuleExprId(u32::MAX), RuleExprId(u32::MAX)));
            assert!(validate_expr_dag(&arena, &[long]).is_ok());
            assert!(validate_expr_dag(&arena, &[deep]).is_err());
            assert!(!super::kbo_strictly_greater(&arena, deep, x));
        }
    }

    #[test]
    fn shared_dag_visits_each_id_once_but_counts_every_path() {
        use super::{
            BvBuilder, Vec, collect_vars, count_var_occurrences, eval_expr_poison,
            guard, kbo_strictly_greater, lower_expr_bv_poison, validate_expr_dag,
        };
        let alloc = test_alloc();
        let mut arena = RuleArena::new_in(alloc);
        let x = arena.var(0);
        let mut term = x;
        for _ in 0..40 {
            term = arena.add(term, term);
        }
        let bigger = arena.add(term, term);
        assert_eq!(eval_expr_poison(&arena, term, 64, &[(0, 3)]), Some(3u64 << 40));
        with alloc = alloc {
            let dag = validate_expr_dag(&arena, &[bigger, term]).expect("validate fixture DAG");
            assert_eq!(dag.order.len(), 42);
            let mut vars = guard(Vec::new(), alloc);
            collect_vars(&arena, &dag, bigger, vars.get_mut()).expect("collect fixture variables");
            assert_eq!(vars.as_slice(), &[0]);
            let mut counts = [0u64];
            assert_eq!(count_var_occurrences(&arena, &dag, term, &mut counts), Some(1u64 << 40));
            assert_eq!(counts, [1u64 << 40]);
            assert!(kbo_strictly_greater(&arena, bigger, term));
            assert!(!kbo_strictly_greater(&arena, term, bigger));

            let mut builder = BvBuilder::new_in(alloc);
            let binding = builder.add_bv_var("x", 64);
            let mut memo = [None; 42];
            assert!(lower_expr_bv_poison(&arena, &dag, 64, &[Some(binding)], &mut builder, &mut memo).is_some());
            assert!(memo.iter().all(Option::is_some));
        }
    }

    #[test]
    fn shared_equality_and_cycle_witness_do_not_expand_the_tree() {
        let alloc = test_alloc();
        let mut arena = RuleArena::new_in(alloc);
        let mut a = arena.var(1);
        let mut b = arena.var(1);
        for _ in 0..40 {
            a = arena.or(a, a);
            b = arena.or(b, b);
        }
        let rule = arena.rule("shared", RuleKind::Canonical, 8, a, b);
        let result = with alloc = alloc { super::run_gate3_termination(&arena, &rule, &[]) };
        assert!(matches!(result, Err(OptGateReject::NonTerminatingCycle { cycle_len: 1, .. })));
    }

    #[test]
    fn variable_counts_still_distinguish_large_multiplicities() {
        let alloc = test_alloc();
        let mut arena = RuleArena::new_in(alloc);
        let mut x = arena.var(1);
        let mut y = arena.var(2);
        for _ in 0..40 {
            x = arena.or(x, x);
            y = arena.mul(y, y);
        }
        let lhs = arena.add(x, y);
        let rhs = arena.or(x, x);
        with alloc = alloc {
            // LHS weighs more but only contains half as many occurrences of x.
            assert!(!super::kbo_strictly_greater(&arena, lhs, rhs));
        }
    }

    #[test]
    fn kbo_rejects_weight_and_occurrence_overflow() {
        use super::{count_var_occurrences, kbo_strictly_greater, kbo_weight_inner, validate_expr_dag};
        let alloc = test_alloc();
        let mut arena = RuleArena::new_in(alloc);
        let x = arena.var(0);
        let mut term = x;
        for _ in 0..40 {
            term = arena.select(term, term, term);
        }
        // 3^40 fits in u64 but the operators already overflow the total weight.
        let bigger = arena.select(term, term, term);
        with alloc = alloc {
            let dag = validate_expr_dag(&arena, &[term]).expect("validate fixture DAG");
            assert_eq!(kbo_weight_inner(&arena, &dag, term, &mut [0u64; 42]), None);
            assert_eq!(count_var_occurrences(&arena, &dag, term, &mut [0]), Some(3u64.pow(40)));
            assert!(!kbo_strictly_greater(&arena, term, x));
            let dag = validate_expr_dag(&arena, &[bigger]).expect("validate fixture DAG");
            assert_eq!(count_var_occurrences(&arena, &dag, bigger, &mut [0]), None);
            assert!(!kbo_strictly_greater(&arena, bigger, x));
        }
    }

    const COST_BEFORE: RuleCost = RuleCost {
        t_loop_mc: 3000,
        l_crit_mc: 2000,
        fused_uops: 3,
        peak_regs: 4,
        code_bytes: 12,
    };

    const COST_WIN: RuleCost = RuleCost {
        t_loop_mc: 1000,
        l_crit_mc: 1000,
        fused_uops: 1,
        peak_regs: 3,
        code_bytes: 4,
    };

    #[test]
    fn gate_accepts_valid_canonical_bit_hack_and_emits_verified_trimmed_pcc() {
        let alloc = test_alloc();
        let mut arena = RuleArena::new_in(alloc);
        let x = arena.var(0);
        let y = arena.var(1);
        let x_and_y = arena.and(x, y);
        let x_xor_y = arena.xor(x, y);
        let lhs = arena.add(x_and_y, x_xor_y);
        let rhs = arena.or(x, y);
        let rule = arena.rule("and_plus_xor_to_or", RuleKind::Canonical, 8, lhs, rhs);

        let cert = with alloc = alloc {
            verify_rewrite_rule_pr(
                &arena,
                &rule,
                &[],
                COST_BEFORE,
                COST_WIN,
                true,
                BvOpts::default_fast(),
            )
        }
        .expect("(x & y) + (x ^ y) => x | y must pass all 4 optimizer PR gates");

        assert_eq!(cert.rule_name, "and_plus_xor_to_or");
        assert_eq!(cert.fuzz_cases_passed, 256);
        assert!(cert.lhs_kbo_weight > cert.rhs_kbo_weight);
        assert_eq!(cert.verified.kind(), CertKind::BitVecLrat);
        assert!(cert.verified.checked_steps() >= 1);
        assert!(cert.trim_stats.trimmed_steps <= cert.trim_stats.original_steps);

        // Round-trip wire verification through unmodified zero-TCB checker.
        let wire = with alloc = alloc { serialize_envelope(&cert.envelope) };
        let re_verified = verify_pcc_wire(wire.as_str(), &EffectManifest::pure_total(), alloc)
            .expect("sealed BLAZE-PCC-V1 envelope must pass independent wire verification");
        assert_eq!(re_verified.envelope_blake3(), cert.verified.envelope_blake3());
    }

    #[test]
    fn gate_rejects_unsound_rule_with_concrete_counterexample() {
        let alloc = test_alloc();
        let mut arena = RuleArena::new_in(alloc);
        let x = arena.var(0);
        let y = arena.var(1);
        let x_and_y = arena.and(x, y);
        let x_xor_y = arena.xor(x, y);
        let lhs = arena.add(x_and_y, x_xor_y);
        let rhs = arena.add(x, y);
        let bad_rule = arena.rule("unsound_and_xor_to_add", RuleKind::Canonical, 8, lhs, rhs);

        let err = with alloc = alloc {
            verify_rewrite_rule_pr(
                &arena,
                &bad_rule,
                &[],
                COST_BEFORE,
                COST_WIN,
                true,
                BvOpts::default_fast(),
            )
        }
        .expect_err("unsound (x & y) + (x ^ y) => x + y must be rejected");

        match err {
            OptGateReject::FuzzCounterexample { var_values, lhs_val, rhs_val } => {
                assert_eq!(var_values.len(), 2);
                assert_ne!(lhs_val, rhs_val);
            }
            other => panic!("expected FuzzCounterexample, got {other:?}"),
        }

        // Also test a needle-in-a-haystack 16-bit bug that escapes Gate 1 fuzz and is caught by Gate 2 SAT!
        let c_needle = arena.konst(0x3A9D);
        let c_one = arena.konst(1);
        let is_needle = arena.icmp_eq(x, c_needle);
        let x_plus_1 = arena.add(x, c_one);
        let sneaky_lhs = arena.select(is_needle, x_plus_1, x);
        let sneaky_rule =
            arena.rule("sneaky_needle_bug", RuleKind::Canonical, 16, sneaky_lhs, x);

        let formal_err = with alloc = alloc {
            verify_rewrite_rule_pr(
                &arena,
                &sneaky_rule,
                &[],
                COST_BEFORE,
                COST_WIN,
                false,
                BvOpts::default_fast(),
            )
        }
        .expect_err("sneaky 16-bit needle bug must be caught by Gate 1 or Gate 2");

        assert!(
            matches!(
                formal_err,
                OptGateReject::FormalCounterexample { .. }
                    | OptGateReject::FuzzCounterexample { .. }
            ),
            "expected concrete counterexample, got {formal_err:?}"
        );
    }

    #[test]
    fn gate_rejects_redundant_rule_as_subsumed() {
        let alloc = test_alloc();
        let mut arena = RuleArena::new_in(alloc);

        // Existing general rule: `(v0 & v1) + (v0 ^ v1) => v0 | v1`.
        let v0 = arena.var(0);
        let v1 = arena.var(1);
        let ex_and = arena.and(v0, v1);
        let ex_xor = arena.xor(v0, v1);
        let ex_lhs = arena.add(ex_and, ex_xor);
        let ex_rhs = arena.or(v0, v1);
        let existing = [arena.rule("canon_and_xor_or", RuleKind::Canonical, 8, ex_lhs, ex_rhs)];

        // Specialized redundant candidate: `((v2 + 1) & v3) + ((v2 + 1) ^ v3) => (v2 + 1) | v3`.
        let v2 = arena.var(2);
        let v3 = arena.var(3);
        let one = arena.konst(1);
        let a = arena.add(v2, one);
        let c_and = arena.and(a, v3);
        let c_xor = arena.xor(a, v3);
        let c_lhs = arena.add(c_and, c_xor);
        let c_rhs = arena.or(a, v3);
        let cand = arena.rule("specialized_redundant", RuleKind::Canonical, 8, c_lhs, c_rhs);

        let err = with alloc = alloc {
            verify_rewrite_rule_pr(
                &arena,
                &cand,
                &existing,
                COST_BEFORE,
                COST_WIN,
                true,
                BvOpts::default_fast(),
            )
        }
        .expect_err("specialized redundant rule must be rejected as SubsumedBy");

        match err {
            OptGateReject::SubsumedBy { existing_rule } => {
                assert_eq!(existing_rule, "canon_and_xor_or");
            }
            other => panic!("expected SubsumedBy, got {other:?}"),
        }
    }

    #[test]
    fn gate_rejects_looping_canonical_commutativity_rule_at_gate3() {
        let alloc = test_alloc();
        let mut arena = RuleArena::new_in(alloc);
        let a = arena.var(0);
        let b = arena.var(1);
        let lhs = arena.add(a, b);
        let rhs = arena.add(b, a);
        let looping = arena.rule("add_comm_loop", RuleKind::Canonical, 8, lhs, rhs);

        let err = with alloc = alloc {
            verify_rewrite_rule_pr(
                &arena,
                &looping,
                &[],
                COST_BEFORE,
                COST_WIN,
                true,
                BvOpts::default_fast(),
            )
        }
        .expect_err("canonical `a + b => b + a` must be rejected at Gate 3");

        match err {
            OptGateReject::NonTerminatingCycle { cycle_len, witness } => {
                assert_eq!(cycle_len, 2);
                assert!(witness.as_str().contains("->"));
            }
            other => panic!("expected NonTerminatingCycle, got {other:?}"),
        }
    }

    #[test]
    fn loop_cost_requires_throughput_gain_without_latency_regression() {
        use super::check_pareto_cost_dominance;

        let slower = RuleCost { l_crit_mc: 2001, ..COST_WIN };
        assert_eq!(
            check_pareto_cost_dominance(COST_BEFORE, slower, true),
            Err(CostRegressionKind::CriticalLatencyRegression { before_mc: 2000, after_mc: 2001 }),
        );
        let latency_only = RuleCost { t_loop_mc: COST_BEFORE.t_loop_mc, ..COST_WIN };
        assert_eq!(
            check_pareto_cost_dominance(COST_BEFORE, latency_only, true),
            Err(CostRegressionKind::NoTimingImprovement),
        );
        assert_eq!(check_pareto_cost_dominance(COST_BEFORE, latency_only, false), Ok(()));
    }

    #[test]
    fn gate_rejects_uop_bloating_rule_at_gate4() {
        let alloc = test_alloc();
        let mut arena = RuleArena::new_in(alloc);
        let x = arena.var(0);
        let y = arena.var(1);
        let x_and_y = arena.and(x, y);
        let x_xor_y = arena.xor(x, y);
        let lhs = arena.add(x_and_y, x_xor_y);
        let rhs = arena.or(x, y);
        let rule = arena.rule("valid_but_bloated", RuleKind::Canonical, 8, lhs, rhs);

        let bloated_cost = RuleCost {
            t_loop_mc: 1000,
            l_crit_mc: 1000,
            fused_uops: 5, // > COST_BEFORE.fused_uops (3) -> MUST reject!
            peak_regs: 3,
            code_bytes: 8,
        };

        let err = with alloc = alloc {
            verify_rewrite_rule_pr(
                &arena,
                &rule,
                &[],
                COST_BEFORE,
                bloated_cost,
                true,
                BvOpts::default_fast(),
            )
        }
        .expect_err("µOp-bloating rewrite must be rejected at Gate 4");

        match err {
            OptGateReject::CostRegression {
                kind: CostRegressionKind::FusedUopsBloat { before, after },
            } => {
                assert_eq!(before, 3);
                assert_eq!(after, 5);
            }
            other => panic!("expected CostRegression(FusedUopsBloat), got {other:?}"),
        }
    }

    #[test]
    fn gate_enforces_poison_aware_shift_refinement() {
        let alloc = test_alloc();
        let mut arena = RuleArena::new_in(alloc);
        let x = arena.var(0);
        let y = arena.var(1);
        let zero = arena.konst(0);

        // `x << 0 => x` is poison-safe (0 < 8) and passes all 4 gates!
        let shl0 = arena.shl(x, zero);
        let good_shift = arena.rule("shl_zero_elim", RuleKind::Canonical, 8, shl0, x);
        let ok = with alloc = alloc {
            verify_rewrite_rule_pr(
                &arena,
                &good_shift,
                &[],
                COST_BEFORE,
                COST_WIN,
                true,
                BvOpts::default_fast(),
            )
        };
        assert!(ok.is_ok(), "x << 0 => x must pass poison-aware refinement: {ok:?}");

        // `x + (y & 0) => x << (y & 8)`: when `y = 8`, LHS is defined (`Some(x)`), RHS is POISON (`None`)!
        let eight = arena.konst(8);
        let y_and_0 = arena.and(y, zero);
        let bad_lhs = arena.add(x, y_and_0);
        let y_and_8 = arena.and(y, eight);
        let bad_rhs = arena.shl(x, y_and_8);
        let poison_intro =
            arena.rule("poison_introducing_shift", RuleKind::Canonical, 8, bad_lhs, bad_rhs);
        let err = with alloc = alloc {
            verify_rewrite_rule_pr(
                &arena,
                &poison_intro,
                &[],
                COST_BEFORE,
                COST_WIN,
                true,
                BvOpts::default_fast(),
            )
        }
        .expect_err("rule that introduces shift poison must be rejected");
        assert!(
            matches!(
                err,
                OptGateReject::FuzzCounterexample { lhs_val: Some(_), rhs_val: None, .. }
                    | OptGateReject::FormalCounterexample { .. }
            ),
            "expected poison counterexample, got {err:?}"
        );
    }
}
