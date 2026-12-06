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

use blaze_int::{Int, idx, len32};
use blaze_own::cap::{String, Vec};
use blaze_own::{AString, AVec, Alloc, format_in};

use crate::bv_lrat::{
    BvBinOp, BvBuilder, BvCmp, BvId, BvOpts, BvUnOp, BvVerdict, LratTrimStats, PredId, prove_bv,
};
use crate::guarded::{Guarded, format_into, format_scratch, guard};
use crate::pcc::{
    EffectManifest, PccEnvelope, VerifiedArtifact, seal_bitvec_lrat_with_stats, verify_pcc_envelope,
};

/// Maximum recursion depth allowed when traversing a [`RuleExpr`] DAG.
const MAX_EXPR_DEPTH: u32 = 64;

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
    pub name: AString<'a>,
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
        f.debug_struct("RuleArena").field("exprs", &self.exprs.0.as_slice()).finish()
    }
}

impl<'a> RuleArena<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Self { exprs: guard(Vec::new(), alloc) }
    }

    fn clone_into<'b>(&self, alloc: Alloc<'b>) -> RuleArena<'b> {
        let exprs = with alloc = alloc {
            guard(Vec::from_slice(self.exprs.0.as_slice()), alloc)
        };
        RuleArena { exprs }
    }

    #[inline]
    pub fn get(&self, id: RuleExprId) -> Option<RuleExpr> {
        self.exprs.0.as_slice().get(idx(id.0)).copied()
    }

    #[inline]
    pub fn push(&mut self, expr: RuleExpr) -> RuleExprId {
        let id = count32(self.exprs.0.len());
        with alloc = self.exprs.1 {
            self.exprs.0.push(expr);
        }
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

    pub fn rule(
        &self,
        name: &str,
        kind: RuleKind,
        width: u8,
        lhs: RuleExprId,
        rhs: RuleExprId,
        alloc: Alloc<'a>,
    ) -> RewriteRule<'a> {
        RewriteRule {
            name: AString::from_str_in(name, alloc),
            kind,
            width,
            lhs,
            rhs,
        }
    }

    /// Formats `id` into deterministic canonical prefix/infix S-expression text.
    pub fn format_expr<'b>(&self, id: RuleExprId, alloc: Alloc<'b>) -> AString<'b> {
        let out = self.render_expr(id, alloc);
        AString::from_str_in(out.0.as_str(), alloc)
    }

    fn render_expr<'b>(&self, id: RuleExprId, alloc: Alloc<'b>) -> Guarded<'b, String> {
        let mut out = guard(String::new(), alloc);
        with alloc = alloc {
            self.fmt_into(id, 0, &mut out.0);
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
    InvalidRule { reason: AString<'a> },
    /// RHS references a variable not bound on LHS.
    UnboundRhsVar { var: u16 },
    /// Gate 1a: concrete `Option<BitVec>` fuzz counterexample falsified refinement.
    FuzzCounterexample {
        var_values: AVec<'a, (u16, u64)>,
        lhs_val: Option<u64>,
        rhs_val: Option<u64>,
    },
    /// Gate 1b: candidate is structurally subsumed by an existing rule.
    SubsumedBy { existing_rule: AString<'a> },
    /// Gate 2: zero-TCB `bv_lrat` SAT solver refuted semantic refinement with a concrete model.
    FormalCounterexample { var_values: AVec<'a, (AString<'a>, u8, u64)> },
    /// Gate 2: SAT solver exceeded conflict budget.
    FormalBudgetExceeded { conflicts: u32 },
    /// Gate 2: bit-blaster or PCC verifier refused the rule.
    FormalRefused { reason: AString<'a> },
    /// Gate 3a: Menendez–Nagarakatte 1-step or 2-step DAG cycle detected with looping term witness.
    NonTerminatingCycle { cycle_len: u8, witness: AString<'a> },
    /// Gate 3b: directed canonical rule violates static Knuth-Bendix Order (`LHS ≻_KBO RHS`).
    KboOrderViolation { lhs_weight: u32, rhs_weight: u32 },
    /// Gate 4: candidate regressed or failed to dominate under the 5-metric Pareto cost rule.
    CostRegression { kind: CostRegressionKind },
}

/// Machine-checked certificate emitted when a rewrite rule passes all 4 PR gates.
#[derive(Debug)]
pub struct OptGateCert<'a> {
    pub rule_name: AString<'a>,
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
fn count32(len: usize) -> u32 {
    match len32(len) {
        Ok(n) => n,
        Err(e) => e.stop(),
    }
}

#[inline]
const fn bv_mask(width: u8) -> u64 {
    if width == 0 {
        0
    } else if width >= 64 {
        u64::MAX
    } else {
        (1u64 << width) - 1
    }
}

#[inline]
const fn bv_sign_extend(val: u64, width: u8) -> i64 {
    let mask = bv_mask(width);
    let masked = val & mask;
    if width == 0 || width >= 64 {
        return masked.cast_signed();
    }
    let sign_bit = 1u64 << (width - 1);
    if (masked & sign_bit) != 0 {
        (masked | !mask).cast_signed()
    } else {
        masked.cast_signed()
    }
}

#[inline]
fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn validate_expr_dag<'a>(
    arena: &RuleArena<'_>,
    id: RuleExprId,
    depth: u32,
    alloc: Alloc<'a>,
) -> Result<(), AString<'a>> {
    if depth >= MAX_EXPR_DEPTH {
        return Err(format_in!(alloc, "rule expression exceeded max depth {MAX_EXPR_DEPTH}"));
    }
    let Some(expr) = arena.get(id) else {
        return Err(format_in!(alloc, "rule expression id {} out of bounds", id.0));
    };
    match expr {
        RuleExpr::Var(_) | RuleExpr::Const(_) => Ok(()),
        RuleExpr::Neg(a) | RuleExpr::Not(a) => validate_expr_dag(arena, a, depth + 1, alloc),
        RuleExpr::Add(a, b)
        | RuleExpr::Sub(a, b)
        | RuleExpr::Mul(a, b)
        | RuleExpr::And(a, b)
        | RuleExpr::Or(a, b)
        | RuleExpr::Xor(a, b)
        | RuleExpr::Shl(a, b)
        | RuleExpr::Lshr(a, b)
        | RuleExpr::Ashr(a, b)
        | RuleExpr::IcmpEq(a, b)
        | RuleExpr::IcmpNe(a, b) => {
            validate_expr_dag(arena, a, depth + 1, alloc)?;
            validate_expr_dag(arena, b, depth + 1, alloc)
        }
        RuleExpr::Select { cond, then_val, else_val } => {
            validate_expr_dag(arena, cond, depth + 1, alloc)?;
            validate_expr_dag(arena, then_val, depth + 1, alloc)?;
            validate_expr_dag(arena, else_val, depth + 1, alloc)
        }
    }
}

fn collect_vars(arena: &RuleArena<'_>, id: RuleExprId, out: &mut Vec<u16>, depth: u32) using alloc: Alloc<'_> {
    if depth >= MAX_EXPR_DEPTH {
        return;
    }
    let Some(expr) = arena.get(id) else {
        return;
    };
    match expr {
        RuleExpr::Var(v) => {
            if !out.as_slice().contains(&v) {
                out.push(v);
            }
        }
        RuleExpr::Const(_) => {}
        RuleExpr::Neg(a) | RuleExpr::Not(a) => collect_vars(arena, a, out, depth + 1),
        RuleExpr::Add(a, b)
        | RuleExpr::Sub(a, b)
        | RuleExpr::Mul(a, b)
        | RuleExpr::And(a, b)
        | RuleExpr::Or(a, b)
        | RuleExpr::Xor(a, b)
        | RuleExpr::Shl(a, b)
        | RuleExpr::Lshr(a, b)
        | RuleExpr::Ashr(a, b)
        | RuleExpr::IcmpEq(a, b)
        | RuleExpr::IcmpNe(a, b) => {
            collect_vars(arena, a, out, depth + 1);
            collect_vars(arena, b, out, depth + 1);
        }
        RuleExpr::Select { cond, then_val, else_val } => {
            collect_vars(arena, cond, out, depth + 1);
            collect_vars(arena, then_val, out, depth + 1);
            collect_vars(arena, else_val, out, depth + 1);
        }
    }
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
    eval_expr_inner(arena, id, width, env, 0)
}

fn eval_expr_inner(
    arena: &RuleArena<'_>,
    id: RuleExprId,
    width: u8,
    env: &[(u16, u64)],
    depth: u32,
) -> Option<u64> {
    if depth >= MAX_EXPR_DEPTH {
        return None;
    }
    let mask = bv_mask(width);
    let expr = arena.get(id)?;
    match expr {
        RuleExpr::Var(v) => {
            for &(k, val) in env {
                if k == v {
                    return Some(val & mask);
                }
            }
            Some(0)
        }
        RuleExpr::Const(c) => Some(c & mask),
        RuleExpr::Neg(a) => {
            let av = eval_expr_inner(arena, a, width, env, depth + 1)?;
            Some(av.wrapping_neg() & mask)
        }
        RuleExpr::Not(a) => {
            let av = eval_expr_inner(arena, a, width, env, depth + 1)?;
            Some((!av) & mask)
        }
        RuleExpr::Add(a, b) => {
            let av = eval_expr_inner(arena, a, width, env, depth + 1)?;
            let bv = eval_expr_inner(arena, b, width, env, depth + 1)?;
            Some(av.wrapping_add(bv) & mask)
        }
        RuleExpr::Sub(a, b) => {
            let av = eval_expr_inner(arena, a, width, env, depth + 1)?;
            let bv = eval_expr_inner(arena, b, width, env, depth + 1)?;
            Some(av.wrapping_sub(bv) & mask)
        }
        RuleExpr::Mul(a, b) => {
            let av = eval_expr_inner(arena, a, width, env, depth + 1)?;
            let bv = eval_expr_inner(arena, b, width, env, depth + 1)?;
            Some(av.wrapping_mul(bv) & mask)
        }
        RuleExpr::And(a, b) => {
            let av = eval_expr_inner(arena, a, width, env, depth + 1)?;
            let bv = eval_expr_inner(arena, b, width, env, depth + 1)?;
            Some((av & bv) & mask)
        }
        RuleExpr::Or(a, b) => {
            let av = eval_expr_inner(arena, a, width, env, depth + 1)?;
            let bv = eval_expr_inner(arena, b, width, env, depth + 1)?;
            Some((av | bv) & mask)
        }
        RuleExpr::Xor(a, b) => {
            let av = eval_expr_inner(arena, a, width, env, depth + 1)?;
            let bv = eval_expr_inner(arena, b, width, env, depth + 1)?;
            Some((av ^ bv) & mask)
        }
        RuleExpr::Shl(a, b) => {
            let av = eval_expr_inner(arena, a, width, env, depth + 1)?;
            let bv = eval_expr_inner(arena, b, width, env, depth + 1)?;
            if bv >= u64::from(width) {
                return None;
            }
            let sh: u32 = bv.truncate_to();
            Some(av.wrapping_shl(sh) & mask)
        }
        RuleExpr::Lshr(a, b) => {
            let av = eval_expr_inner(arena, a, width, env, depth + 1)?;
            let bv = eval_expr_inner(arena, b, width, env, depth + 1)?;
            if bv >= u64::from(width) {
                return None;
            }
            let sh: u32 = bv.truncate_to();
            Some(av.wrapping_shr(sh) & mask)
        }
        RuleExpr::Ashr(a, b) => {
            let av = eval_expr_inner(arena, a, width, env, depth + 1)?;
            let bv = eval_expr_inner(arena, b, width, env, depth + 1)?;
            if bv >= u64::from(width) {
                return None;
            }
            let sh: u32 = bv.truncate_to();
            let signed = bv_sign_extend(av, width);
            Some((signed >> sh).cast_unsigned() & mask)
        }
        RuleExpr::IcmpEq(a, b) => {
            let av = eval_expr_inner(arena, a, width, env, depth + 1)?;
            let bv = eval_expr_inner(arena, b, width, env, depth + 1)?;
            Some(if av == bv { 1 & mask } else { 0 })
        }
        RuleExpr::IcmpNe(a, b) => {
            let av = eval_expr_inner(arena, a, width, env, depth + 1)?;
            let bv = eval_expr_inner(arena, b, width, env, depth + 1)?;
            Some(if av != bv { 1 & mask } else { 0 })
        }
        RuleExpr::Select { cond, then_val, else_val } => {
            let cv = eval_expr_inner(arena, cond, width, env, depth + 1)?;
            if cv != 0 {
                eval_expr_inner(arena, then_val, width, env, depth + 1)
            } else {
                eval_expr_inner(arena, else_val, width, env, depth + 1)
            }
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
    vars: &[u16],
    alloc: Alloc<'a>,
) -> Result<u32, OptGateReject<'a>> {
    let mask = bv_mask(rule.width);
    let edges = edge_case_corpus(rule.width);
    let mut env = with alloc = alloc {
        guard(Vec::with_capacity(vars.len()), alloc)
    };
    let mut rng_state = 0xD1B5_4A32_D192_ED03u64
        ^ (u64::from(rule.width) << 40)
        ^ u64::from(rule.lhs.0)
        ^ (u64::from(rule.rhs.0) << 16);

    let check_env = |cur_env: &[(u16, u64)]| -> Result<(), OptGateReject<'a>> {
        let lv = eval_expr_poison(arena, rule.lhs, rule.width, cur_env);
        let rv = eval_expr_poison(arena, rule.rhs, rule.width, cur_env);
        let ok = match rule.kind {
            RuleKind::Canonical => match lv {
                Some(l) => rv == Some(l),
                None => true,
            },
            RuleKind::Equiv => lv == rv,
        };
        if ok {
            Ok(())
        } else {
            Err(OptGateReject::FuzzCounterexample {
                var_values: AVec::from_slice_in(cur_env, alloc),
                lhs_val: lv,
                rhs_val: rv,
            })
        }
    };

    let mut cases = 0u32;

    // 1. Uniform edge-case assignments.
    for &e in &edges {
        env.0.clear();
        with alloc = alloc {
            env.0.extend_from_iter(vars.iter().map(|&v| (v, e)));
        }
        check_env(env.0.as_slice())?;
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
                env.0.clear();
                with alloc = alloc {
                    for (pos, &v) in vars.iter().enumerate() {
                        let val = if (pos & 1) == 0 { ea } else { eb };
                        env.0.push((v, val));
                    }
                }
                check_env(env.0.as_slice())?;
                cases += 1;
            }
        }
    }

    // 3. Deterministic SplitMix64 sampling up to 256 total vectors.
    while cases < GATE1_FUZZ_CASES {
        env.0.clear();
        with alloc = alloc {
            for &v in vars {
                let raw = splitmix64(&mut rng_state);
                env.0.push((v, raw & mask));
            }
        }
        check_env(env.0.as_slice())?;
        cases += 1;
    }

    Ok(cases)
}

// ============================================================================
// Gate 1b & Gate 3a Helpers: Structural Matching, Substitution, and Rewriting
// ============================================================================

fn expr_structurally_eq(arena: &RuleArena<'_>, a: RuleExprId, b: RuleExprId, depth: u32) -> bool {
    if a == b {
        return true;
    }
    if depth >= MAX_EXPR_DEPTH {
        return false;
    }
    let (Some(ea), Some(eb)) = (arena.get(a), arena.get(b)) else {
        return false;
    };
    match (ea, eb) {
        (RuleExpr::Var(x), RuleExpr::Var(y)) => x == y,
        (RuleExpr::Const(x), RuleExpr::Const(y)) => x == y,
        (RuleExpr::Neg(x), RuleExpr::Neg(y)) | (RuleExpr::Not(x), RuleExpr::Not(y)) => {
            expr_structurally_eq(arena, x, y, depth + 1)
        }
        (RuleExpr::Add(a1, a2), RuleExpr::Add(b1, b2))
        | (RuleExpr::Sub(a1, a2), RuleExpr::Sub(b1, b2))
        | (RuleExpr::Mul(a1, a2), RuleExpr::Mul(b1, b2))
        | (RuleExpr::And(a1, a2), RuleExpr::And(b1, b2))
        | (RuleExpr::Or(a1, a2), RuleExpr::Or(b1, b2))
        | (RuleExpr::Xor(a1, a2), RuleExpr::Xor(b1, b2))
        | (RuleExpr::Shl(a1, a2), RuleExpr::Shl(b1, b2))
        | (RuleExpr::Lshr(a1, a2), RuleExpr::Lshr(b1, b2))
        | (RuleExpr::Ashr(a1, a2), RuleExpr::Ashr(b1, b2))
        | (RuleExpr::IcmpEq(a1, a2), RuleExpr::IcmpEq(b1, b2))
        | (RuleExpr::IcmpNe(a1, a2), RuleExpr::IcmpNe(b1, b2)) => {
            expr_structurally_eq(arena, a1, b1, depth + 1)
                && expr_structurally_eq(arena, a2, b2, depth + 1)
        }
        (
            RuleExpr::Select { cond: c1, then_val: t1, else_val: e1 },
            RuleExpr::Select { cond: c2, then_val: t2, else_val: e2 },
        ) => {
            expr_structurally_eq(arena, c1, c2, depth + 1)
                && expr_structurally_eq(arena, t1, t2, depth + 1)
                && expr_structurally_eq(arena, e1, e2, depth + 1)
        }
        (
            RuleExpr::Var(_)
            | RuleExpr::Const(_)
            | RuleExpr::Add(_, _)
            | RuleExpr::Sub(_, _)
            | RuleExpr::Mul(_, _)
            | RuleExpr::And(_, _)
            | RuleExpr::Or(_, _)
            | RuleExpr::Xor(_, _)
            | RuleExpr::Shl(_, _)
            | RuleExpr::Lshr(_, _)
            | RuleExpr::Ashr(_, _)
            | RuleExpr::Neg(_)
            | RuleExpr::Not(_)
            | RuleExpr::Select { .. }
            | RuleExpr::IcmpEq(_, _)
            | RuleExpr::IcmpNe(_, _),
            _,
        ) => false,
    }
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
                return expr_structurally_eq(arena, bound_id, target, 0);
            }
        }
        subst.push((v, target));
        return true;
    }
    let Some(te) = arena.get(target) else {
        return false;
    };
    match (pe, te) {
        (RuleExpr::Const(a), RuleExpr::Const(b)) => a == b,
        (RuleExpr::Neg(a), RuleExpr::Neg(b)) | (RuleExpr::Not(a), RuleExpr::Not(b)) => {
            match_pattern(arena, a, b, subst, depth + 1)
        }
        (RuleExpr::Add(a1, a2), RuleExpr::Add(b1, b2))
        | (RuleExpr::Sub(a1, a2), RuleExpr::Sub(b1, b2))
        | (RuleExpr::Mul(a1, a2), RuleExpr::Mul(b1, b2))
        | (RuleExpr::And(a1, a2), RuleExpr::And(b1, b2))
        | (RuleExpr::Or(a1, a2), RuleExpr::Or(b1, b2))
        | (RuleExpr::Xor(a1, a2), RuleExpr::Xor(b1, b2))
        | (RuleExpr::Shl(a1, a2), RuleExpr::Shl(b1, b2))
        | (RuleExpr::Lshr(a1, a2), RuleExpr::Lshr(b1, b2))
        | (RuleExpr::Ashr(a1, a2), RuleExpr::Ashr(b1, b2))
        | (RuleExpr::IcmpEq(a1, a2), RuleExpr::IcmpEq(b1, b2))
        | (RuleExpr::IcmpNe(a1, a2), RuleExpr::IcmpNe(b1, b2)) => {
            match_pattern(arena, a1, b1, subst, depth + 1)
                && match_pattern(arena, a2, b2, subst, depth + 1)
        }
        (
            RuleExpr::Select { cond: c1, then_val: t1, else_val: e1 },
            RuleExpr::Select { cond: c2, then_val: t2, else_val: e2 },
        ) => {
            match_pattern(arena, c1, c2, subst, depth + 1)
                && match_pattern(arena, t1, t2, subst, depth + 1)
                && match_pattern(arena, e1, e2, subst, depth + 1)
        }
        (
            RuleExpr::Var(_)
            | RuleExpr::Const(_)
            | RuleExpr::Add(_, _)
            | RuleExpr::Sub(_, _)
            | RuleExpr::Mul(_, _)
            | RuleExpr::And(_, _)
            | RuleExpr::Or(_, _)
            | RuleExpr::Xor(_, _)
            | RuleExpr::Shl(_, _)
            | RuleExpr::Lshr(_, _)
            | RuleExpr::Ashr(_, _)
            | RuleExpr::Neg(_)
            | RuleExpr::Not(_)
            | RuleExpr::Select { .. }
            | RuleExpr::IcmpEq(_, _)
            | RuleExpr::IcmpNe(_, _),
            _,
        ) => false,
    }
}

fn instantiate_subst(
    arena: &mut RuleArena<'_>,
    template: RuleExprId,
    subst: &[(u16, RuleExprId)],
    depth: u32,
) -> RuleExprId {
    if depth >= MAX_EXPR_DEPTH {
        return template;
    }
    let Some(expr) = arena.get(template) else {
        return template;
    };
    match expr {
        RuleExpr::Var(v) => {
            for &(bv, bid) in subst {
                if bv == v {
                    return bid;
                }
            }
            template
        }
        RuleExpr::Const(_) => template,
        RuleExpr::Neg(a) => {
            let na = instantiate_subst(arena, a, subst, depth + 1);
            arena.neg(na)
        }
        RuleExpr::Not(a) => {
            let na = instantiate_subst(arena, a, subst, depth + 1);
            arena.not(na)
        }
        RuleExpr::Add(a, b) => {
            let na = instantiate_subst(arena, a, subst, depth + 1);
            let nb = instantiate_subst(arena, b, subst, depth + 1);
            arena.add(na, nb)
        }
        RuleExpr::Sub(a, b) => {
            let na = instantiate_subst(arena, a, subst, depth + 1);
            let nb = instantiate_subst(arena, b, subst, depth + 1);
            arena.sub(na, nb)
        }
        RuleExpr::Mul(a, b) => {
            let na = instantiate_subst(arena, a, subst, depth + 1);
            let nb = instantiate_subst(arena, b, subst, depth + 1);
            arena.mul(na, nb)
        }
        RuleExpr::And(a, b) => {
            let na = instantiate_subst(arena, a, subst, depth + 1);
            let nb = instantiate_subst(arena, b, subst, depth + 1);
            arena.and(na, nb)
        }
        RuleExpr::Or(a, b) => {
            let na = instantiate_subst(arena, a, subst, depth + 1);
            let nb = instantiate_subst(arena, b, subst, depth + 1);
            arena.or(na, nb)
        }
        RuleExpr::Xor(a, b) => {
            let na = instantiate_subst(arena, a, subst, depth + 1);
            let nb = instantiate_subst(arena, b, subst, depth + 1);
            arena.xor(na, nb)
        }
        RuleExpr::Shl(a, b) => {
            let na = instantiate_subst(arena, a, subst, depth + 1);
            let nb = instantiate_subst(arena, b, subst, depth + 1);
            arena.shl(na, nb)
        }
        RuleExpr::Lshr(a, b) => {
            let na = instantiate_subst(arena, a, subst, depth + 1);
            let nb = instantiate_subst(arena, b, subst, depth + 1);
            arena.lshr(na, nb)
        }
        RuleExpr::Ashr(a, b) => {
            let na = instantiate_subst(arena, a, subst, depth + 1);
            let nb = instantiate_subst(arena, b, subst, depth + 1);
            arena.ashr(na, nb)
        }
        RuleExpr::IcmpEq(a, b) => {
            let na = instantiate_subst(arena, a, subst, depth + 1);
            let nb = instantiate_subst(arena, b, subst, depth + 1);
            arena.icmp_eq(na, nb)
        }
        RuleExpr::IcmpNe(a, b) => {
            let na = instantiate_subst(arena, a, subst, depth + 1);
            let nb = instantiate_subst(arena, b, subst, depth + 1);
            arena.icmp_ne(na, nb)
        }
        RuleExpr::Select { cond, then_val, else_val } => {
            let nc = instantiate_subst(arena, cond, subst, depth + 1);
            let nt = instantiate_subst(arena, then_val, subst, depth + 1);
            let ne = instantiate_subst(arena, else_val, subst, depth + 1);
            arena.select(nc, nt, ne)
        }
    }
}

/// Collects every single-step rewrite of `term` obtained by applying `rule_lhs => rule_rhs` at the
/// root or any subexpression position.
fn collect_one_step_rewrites(
    arena: &mut RuleArena<'_>,
    term: RuleExprId,
    rule_lhs: RuleExprId,
    rule_rhs: RuleExprId,
    out: &mut Vec<RuleExprId>,
    depth: u32,
) using alloc: Alloc<'_> {
    if depth >= MAX_EXPR_DEPTH {
        return;
    }

    // 1. Try rewriting at the current node.
    let mut subst = guard(Vec::new(), alloc);
    if match_pattern(arena, rule_lhs, term, &mut subst.0, 0) {
        let rewritten = instantiate_subst(arena, rule_rhs, subst.0.as_slice(), 0);
        out.push(rewritten);
    }

    // 2. Try rewriting inside each immediate child and rebuilding the parent node.
    let Some(expr) = arena.get(term) else {
        return;
    };
    match expr {
        RuleExpr::Var(_) | RuleExpr::Const(_) => {}
        RuleExpr::Neg(a) => {
            let mut sub = guard(Vec::new(), alloc);
            collect_one_step_rewrites(arena, a, rule_lhs, rule_rhs, &mut sub.0, depth + 1);
            for &na in sub.0.as_slice() {
                out.push(arena.neg(na));
            }
        }
        RuleExpr::Not(a) => {
            let mut sub = guard(Vec::new(), alloc);
            collect_one_step_rewrites(arena, a, rule_lhs, rule_rhs, &mut sub.0, depth + 1);
            for &na in sub.0.as_slice() {
                out.push(arena.not(na));
            }
        }
        RuleExpr::Add(a, b)
        | RuleExpr::Sub(a, b)
        | RuleExpr::Mul(a, b)
        | RuleExpr::And(a, b)
        | RuleExpr::Or(a, b)
        | RuleExpr::Xor(a, b)
        | RuleExpr::Shl(a, b)
        | RuleExpr::Lshr(a, b)
        | RuleExpr::Ashr(a, b)
        | RuleExpr::IcmpEq(a, b)
        | RuleExpr::IcmpNe(a, b) => {
            let mut sub_a = guard(Vec::new(), alloc);
            collect_one_step_rewrites(arena, a, rule_lhs, rule_rhs, &mut sub_a.0, depth + 1);
            for &na in sub_a.0.as_slice() {
                out.push(rebuild_bin(arena, expr, na, b));
            }
            let mut sub_b = guard(Vec::new(), alloc);
            collect_one_step_rewrites(arena, b, rule_lhs, rule_rhs, &mut sub_b.0, depth + 1);
            for &nb in sub_b.0.as_slice() {
                out.push(rebuild_bin(arena, expr, a, nb));
            }
        }
        RuleExpr::Select { cond, then_val, else_val } => {
            let mut sc = guard(Vec::new(), alloc);
            collect_one_step_rewrites(arena, cond, rule_lhs, rule_rhs, &mut sc.0, depth + 1);
            for &nc in sc.0.as_slice() {
                out.push(arena.select(nc, then_val, else_val));
            }
            let mut st = guard(Vec::new(), alloc);
            collect_one_step_rewrites(arena, then_val, rule_lhs, rule_rhs, &mut st.0, depth + 1);
            for &nt in st.0.as_slice() {
                out.push(arena.select(cond, nt, else_val));
            }
            let mut se = guard(Vec::new(), alloc);
            collect_one_step_rewrites(arena, else_val, rule_lhs, rule_rhs, &mut se.0, depth + 1);
            for &ne in se.0.as_slice() {
                out.push(arena.select(cond, then_val, ne));
            }
        }
    }
}

fn rebuild_bin(arena: &mut RuleArena<'_>, proto: RuleExpr, a: RuleExprId, b: RuleExprId) -> RuleExprId {
    match proto {
        RuleExpr::Add(_, _) => arena.add(a, b),
        RuleExpr::Sub(_, _) => arena.sub(a, b),
        RuleExpr::Mul(_, _) => arena.mul(a, b),
        RuleExpr::And(_, _) => arena.and(a, b),
        RuleExpr::Or(_, _) => arena.or(a, b),
        RuleExpr::Xor(_, _) => arena.xor(a, b),
        RuleExpr::Shl(_, _) => arena.shl(a, b),
        RuleExpr::Lshr(_, _) => arena.lshr(a, b),
        RuleExpr::Ashr(_, _) => arena.ashr(a, b),
        RuleExpr::IcmpEq(_, _) => arena.icmp_eq(a, b),
        RuleExpr::IcmpNe(_, _) => arena.icmp_ne(a, b),
        RuleExpr::Var(_)
        | RuleExpr::Const(_)
        | RuleExpr::Neg(_)
        | RuleExpr::Not(_)
        | RuleExpr::Select { .. } => a,
    }
}

fn expr_contains_subterm(
    arena: &RuleArena<'_>,
    haystack: RuleExprId,
    needle: RuleExprId,
    depth: u32,
) -> bool {
    if depth >= MAX_EXPR_DEPTH {
        return false;
    }
    if expr_structurally_eq(arena, haystack, needle, 0) {
        return true;
    }
    let Some(expr) = arena.get(haystack) else {
        return false;
    };
    match expr {
        RuleExpr::Var(_) | RuleExpr::Const(_) => false,
        RuleExpr::Neg(a) | RuleExpr::Not(a) => expr_contains_subterm(arena, a, needle, depth + 1),
        RuleExpr::Add(a, b)
        | RuleExpr::Sub(a, b)
        | RuleExpr::Mul(a, b)
        | RuleExpr::And(a, b)
        | RuleExpr::Or(a, b)
        | RuleExpr::Xor(a, b)
        | RuleExpr::Shl(a, b)
        | RuleExpr::Lshr(a, b)
        | RuleExpr::Ashr(a, b)
        | RuleExpr::IcmpEq(a, b)
        | RuleExpr::IcmpNe(a, b) => {
            expr_contains_subterm(arena, a, needle, depth + 1)
                || expr_contains_subterm(arena, b, needle, depth + 1)
        }
        RuleExpr::Select { cond, then_val, else_val } => {
            expr_contains_subterm(arena, cond, needle, depth + 1)
                || expr_contains_subterm(arena, then_val, needle, depth + 1)
                || expr_contains_subterm(arena, else_val, needle, depth + 1)
        }
    }
}

/// Gate 1b: checks whether any rule in `existing_rules` already subsumes `candidate`
/// (either directly at root via pattern substitution, or via a single-step subterm rewrite).
fn check_subsumption<'a>(
    arena: &RuleArena<'_>,
    candidate: &RewriteRule<'_>,
    existing_rules: &[RewriteRule<'_>],
    alloc: Alloc<'a>,
) -> Result<(), OptGateReject<'a>> {
    let mut scratch = arena.clone_into(alloc);
    let mut rewrites = guard(Vec::new(), alloc);

    for ex in existing_rules {
        if ex.width != candidate.width {
            continue;
        }
        rewrites.0.clear();
        with alloc = alloc {
            collect_one_step_rewrites(&mut scratch, candidate.lhs, ex.lhs, ex.rhs, &mut rewrites.0, 0);
        }
        for &rewritten in rewrites.0.as_slice() {
            if expr_structurally_eq(&scratch, rewritten, candidate.rhs, 0) {
                return Err(OptGateReject::SubsumedBy {
                    existing_rule: ex.name.clone_in(alloc),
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
    id: RuleExprId,
    width: u8,
    var_map: &[(u16, BvId)],
    b: &mut BvBuilder<'_>,
) -> (BvId, PredId) {
    let Some(expr) = arena.get(id) else {
        return (b.bv_const(0, width), b.pred_const(false));
    };
    match expr {
        RuleExpr::Var(v) => {
            for &(k, bvid) in var_map {
                if k == v {
                    return (bvid, b.pred_const(true));
                }
            }
            (b.bv_const(0, width), b.pred_const(true))
        }
        RuleExpr::Const(c) => (b.bv_const(c & bv_mask(width), width), b.pred_const(true)),
        RuleExpr::Neg(a) => {
            let (av, a_ok) = lower_expr_bv_poison(arena, a, width, var_map, b);
            (b.bv_un(BvUnOp::Neg, av), a_ok)
        }
        RuleExpr::Not(a) => {
            let (av, a_ok) = lower_expr_bv_poison(arena, a, width, var_map, b);
            (b.bv_un(BvUnOp::Not, av), a_ok)
        }
        RuleExpr::Add(a, c) => lower_total_bin(arena, a, c, BvBinOp::Add, width, var_map, b),
        RuleExpr::Sub(a, c) => lower_total_bin(arena, a, c, BvBinOp::Sub, width, var_map, b),
        RuleExpr::Mul(a, c) => lower_total_bin(arena, a, c, BvBinOp::Mul, width, var_map, b),
        RuleExpr::And(a, c) => lower_total_bin(arena, a, c, BvBinOp::BitAnd, width, var_map, b),
        RuleExpr::Or(a, c) => lower_total_bin(arena, a, c, BvBinOp::BitOr, width, var_map, b),
        RuleExpr::Xor(a, c) => lower_total_bin(arena, a, c, BvBinOp::BitXor, width, var_map, b),
        RuleExpr::Shl(a, c) => lower_shift_poison(arena, a, c, BvBinOp::Shl, width, var_map, b),
        RuleExpr::Lshr(a, c) => lower_shift_poison(arena, a, c, BvBinOp::LShr, width, var_map, b),
        RuleExpr::Ashr(a, c) => lower_shift_poison(arena, a, c, BvBinOp::AShr, width, var_map, b),
        RuleExpr::IcmpEq(a, c) => lower_icmp(arena, a, c, BvCmp::Eq, width, var_map, b),
        RuleExpr::IcmpNe(a, c) => lower_icmp(arena, a, c, BvCmp::Ne, width, var_map, b),
        RuleExpr::Select { cond, then_val, else_val } => {
            let (cv, c_ok) = lower_expr_bv_poison(arena, cond, width, var_map, b);
            let (tv, t_ok) = lower_expr_bv_poison(arena, then_val, width, var_map, b);
            let (ev, e_ok) = lower_expr_bv_poison(arena, else_val, width, var_map, b);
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
    }
}

fn lower_total_bin(
    arena: &RuleArena<'_>,
    a: RuleExprId,
    c: RuleExprId,
    op: BvBinOp,
    width: u8,
    var_map: &[(u16, BvId)],
    b: &mut BvBuilder<'_>,
) -> (BvId, PredId) {
    let (av, a_ok) = lower_expr_bv_poison(arena, a, width, var_map, b);
    let (cv, c_ok) = lower_expr_bv_poison(arena, c, width, var_map, b);
    let val = b.bv_bin(op, av, cv);
    let ok = b.pred_and(a_ok, c_ok);
    (val, ok)
}

fn lower_shift_poison(
    arena: &RuleArena<'_>,
    a: RuleExprId,
    c: RuleExprId,
    op: BvBinOp,
    width: u8,
    var_map: &[(u16, BvId)],
    b: &mut BvBuilder<'_>,
) -> (BvId, PredId) {
    let (av, a_ok) = lower_expr_bv_poison(arena, a, width, var_map, b);
    let (cv, c_ok) = lower_expr_bv_poison(arena, c, width, var_map, b);
    let limit = b.bv_const(u64::from(width), width);
    let in_bounds = b.cmp(BvCmp::Ult, cv, limit);
    let val = b.bv_bin(op, av, cv);
    let ab_ok = b.pred_and(a_ok, c_ok);
    let ok = b.pred_and(ab_ok, in_bounds);
    (val, ok)
}

fn lower_icmp(
    arena: &RuleArena<'_>,
    a: RuleExprId,
    c: RuleExprId,
    cmp: BvCmp,
    width: u8,
    var_map: &[(u16, BvId)],
    b: &mut BvBuilder<'_>,
) -> (BvId, PredId) {
    let (av, a_ok) = lower_expr_bv_poison(arena, a, width, var_map, b);
    let (cv, c_ok) = lower_expr_bv_poison(arena, c, width, var_map, b);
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
    vars: &[u16],
    bv_opts: BvOpts,
    alloc: Alloc<'a>,
) -> Result<(LratTrimStats, PccEnvelope<'a>, VerifiedArtifact<'a>), OptGateReject<'a>> {
    let mut builder = BvBuilder::new_in(alloc);
    let var_map = with alloc = alloc {
        let mut var_map = guard(Vec::with_capacity(vars.len()), alloc);
        for &v in vars {
            let name = format_scratch(alloc, format_args!("v{v}"));
            let bvid = builder.add_bv_var(name.0.as_str(), rule.width);
            var_map.0.push((v, bvid));
        }
        var_map
    };

    let (lhs_val, lhs_ok) =
        lower_expr_bv_poison(arena, rule.lhs, rule.width, var_map.0.as_slice(), &mut builder);
    let (rhs_val, rhs_ok) =
        lower_expr_bv_poison(arena, rule.rhs, rule.width, var_map.0.as_slice(), &mut builder);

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
            let lhs_fmt = arena.render_expr(rule.lhs, alloc);
            let rhs_fmt = arena.render_expr(rule.rhs, alloc);
            let spec_text = format_scratch(
                alloc,
                format_args!(
                    "opt-rule:{}:u{}:lhs={}",
                    rule.name.as_str(),
                    rule.width,
                    lhs_fmt.0.as_str()
                ),
            );
            let impl_text = format_scratch(
                alloc,
                format_args!(
                    "opt-rule:{}:u{}:rhs={}",
                    rule.name.as_str(),
                    rule.width,
                    rhs_fmt.0.as_str()
                ),
            );
            let (envelope, _seal_trim) = seal_bitvec_lrat_with_stats(
                rule.name.as_str(),
                EffectManifest::pure_total(),
                spec_text.0.as_bytes(),
                impl_text.0.as_bytes(),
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
        BvVerdict::Refuted(ce) => {
            Err(OptGateReject::FormalCounterexample { var_values: ce.bv_values })
        }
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

/// Computes total Knuth-Bendix Order weight of `id`.
pub fn kbo_weight(arena: &RuleArena<'_>, id: RuleExprId) -> u32 {
    kbo_weight_inner(arena, id, 0)
}

fn kbo_weight_inner(arena: &RuleArena<'_>, id: RuleExprId, depth: u32) -> u32 {
    if depth >= MAX_EXPR_DEPTH {
        return 0;
    }
    let Some(expr) = arena.get(id) else {
        return 0;
    };
    let w = kbo_op_weight(expr);
    match expr {
        RuleExpr::Var(_) | RuleExpr::Const(_) => w,
        RuleExpr::Neg(a) | RuleExpr::Not(a) => {
            w.saturating_add(kbo_weight_inner(arena, a, depth + 1))
        }
        RuleExpr::Add(a, b)
        | RuleExpr::Sub(a, b)
        | RuleExpr::Mul(a, b)
        | RuleExpr::And(a, b)
        | RuleExpr::Or(a, b)
        | RuleExpr::Xor(a, b)
        | RuleExpr::Shl(a, b)
        | RuleExpr::Lshr(a, b)
        | RuleExpr::Ashr(a, b)
        | RuleExpr::IcmpEq(a, b)
        | RuleExpr::IcmpNe(a, b) => w
            .saturating_add(kbo_weight_inner(arena, a, depth + 1))
            .saturating_add(kbo_weight_inner(arena, b, depth + 1)),
        RuleExpr::Select { cond, then_val, else_val } => w
            .saturating_add(kbo_weight_inner(arena, cond, depth + 1))
            .saturating_add(kbo_weight_inner(arena, then_val, depth + 1))
            .saturating_add(kbo_weight_inner(arena, else_val, depth + 1)),
    }
}

fn count_var_occurrences(arena: &RuleArena<'_>, id: RuleExprId, target_var: u16, depth: u32) -> u32 {
    if depth >= MAX_EXPR_DEPTH {
        return 0;
    }
    let Some(expr) = arena.get(id) else {
        return 0;
    };
    match expr {
        RuleExpr::Var(v) => u32::from(v == target_var),
        RuleExpr::Const(_) => 0,
        RuleExpr::Neg(a) | RuleExpr::Not(a) => {
            count_var_occurrences(arena, a, target_var, depth + 1)
        }
        RuleExpr::Add(a, b)
        | RuleExpr::Sub(a, b)
        | RuleExpr::Mul(a, b)
        | RuleExpr::And(a, b)
        | RuleExpr::Or(a, b)
        | RuleExpr::Xor(a, b)
        | RuleExpr::Shl(a, b)
        | RuleExpr::Lshr(a, b)
        | RuleExpr::Ashr(a, b)
        | RuleExpr::IcmpEq(a, b)
        | RuleExpr::IcmpNe(a, b) => count_var_occurrences(arena, a, target_var, depth + 1)
            .saturating_add(count_var_occurrences(arena, b, target_var, depth + 1)),
        RuleExpr::Select { cond, then_val, else_val } => {
            count_var_occurrences(arena, cond, target_var, depth + 1)
                .saturating_add(count_var_occurrences(arena, then_val, target_var, depth + 1))
                .saturating_add(count_var_occurrences(arena, else_val, target_var, depth + 1))
        }
    }
}

/// Checks whether `lhs ≻_KBO rhs` strictly holds under static Knuth-Bendix Order
/// (enforcing the variable-multiplicity condition `|x|_lhs >= |x|_rhs` for every variable `x`).
pub fn kbo_strictly_greater(
    arena: &RuleArena<'_>,
    lhs: RuleExprId,
    rhs: RuleExprId,
    alloc: Alloc<'_>,
) -> bool {
    kbo_gt_inner(arena, lhs, rhs, alloc, 0)
}

fn kbo_gt_inner(
    arena: &RuleArena<'_>,
    lhs: RuleExprId,
    rhs: RuleExprId,
    alloc: Alloc<'_>,
    depth: u32,
) -> bool {
    if depth >= MAX_EXPR_DEPTH {
        return false;
    }

    // 1. Variable-multiplicity admissibility: every variable in `rhs` must appear at least as
    //    many times in `lhs` as in `rhs`.
    let mut rhs_vars = guard(Vec::new(), alloc);
    with alloc = alloc {
        collect_vars(arena, rhs, &mut rhs_vars.0, 0);
    }
    for &v in rhs_vars.0.as_slice() {
        if count_var_occurrences(arena, lhs, v, 0) < count_var_occurrences(arena, rhs, v, 0) {
            return false;
        }
    }

    // 2. Total KBO weight comparison.
    let wl = kbo_weight(arena, lhs);
    let wr = kbo_weight(arena, rhs);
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

    match (el, er) {
        (RuleExpr::Const(cl), RuleExpr::Const(cr)) => cl > cr,
        (RuleExpr::Neg(a), RuleExpr::Neg(b)) | (RuleExpr::Not(a), RuleExpr::Not(b)) => {
            kbo_gt_inner(arena, a, b, alloc, depth + 1)
        }
        (RuleExpr::Add(a1, a2), RuleExpr::Add(b1, b2))
        | (RuleExpr::Sub(a1, a2), RuleExpr::Sub(b1, b2))
        | (RuleExpr::Mul(a1, a2), RuleExpr::Mul(b1, b2))
        | (RuleExpr::And(a1, a2), RuleExpr::And(b1, b2))
        | (RuleExpr::Or(a1, a2), RuleExpr::Or(b1, b2))
        | (RuleExpr::Xor(a1, a2), RuleExpr::Xor(b1, b2))
        | (RuleExpr::Shl(a1, a2), RuleExpr::Shl(b1, b2))
        | (RuleExpr::Lshr(a1, a2), RuleExpr::Lshr(b1, b2))
        | (RuleExpr::Ashr(a1, a2), RuleExpr::Ashr(b1, b2))
        | (RuleExpr::IcmpEq(a1, a2), RuleExpr::IcmpEq(b1, b2))
        | (RuleExpr::IcmpNe(a1, a2), RuleExpr::IcmpNe(b1, b2)) => {
            if !expr_structurally_eq(arena, a1, b1, 0) {
                kbo_gt_inner(arena, a1, b1, alloc, depth + 1)
            } else {
                kbo_gt_inner(arena, a2, b2, alloc, depth + 1)
            }
        }
        (
            RuleExpr::Select { cond: c1, then_val: t1, else_val: e1 },
            RuleExpr::Select { cond: c2, then_val: t2, else_val: e2 },
        ) => {
            if !expr_structurally_eq(arena, c1, c2, 0) {
                kbo_gt_inner(arena, c1, c2, alloc, depth + 1)
            } else if !expr_structurally_eq(arena, t1, t2, 0) {
                kbo_gt_inner(arena, t1, t2, alloc, depth + 1)
            } else {
                kbo_gt_inner(arena, e1, e2, alloc, depth + 1)
            }
        }
        (
            RuleExpr::Var(_)
            | RuleExpr::Const(_)
            | RuleExpr::Add(_, _)
            | RuleExpr::Sub(_, _)
            | RuleExpr::Mul(_, _)
            | RuleExpr::And(_, _)
            | RuleExpr::Or(_, _)
            | RuleExpr::Xor(_, _)
            | RuleExpr::Shl(_, _)
            | RuleExpr::Lshr(_, _)
            | RuleExpr::Ashr(_, _)
            | RuleExpr::Neg(_)
            | RuleExpr::Not(_)
            | RuleExpr::Select { .. }
            | RuleExpr::IcmpEq(_, _)
            | RuleExpr::IcmpNe(_, _),
            _,
        ) => false,
    }
}

/// Gate 3a + 3b: detects 1-step & 2-step DAG rewrite cycles (self-composition and cross-rule with
/// existing canonical rules) and enforces static `LHS ≻_KBO RHS` for [`RuleKind::Canonical`].
fn run_gate3_termination<'a>(
    arena: &RuleArena<'_>,
    candidate: &RewriteRule<'_>,
    existing_rules: &[RewriteRule<'_>],
    alloc: Alloc<'a>,
) -> Result<(u32, u32), OptGateReject<'a>> {
    let lhs_w = kbo_weight(arena, candidate.lhs);
    let rhs_w = kbo_weight(arena, candidate.rhs);

    if matches!(candidate.kind, RuleKind::Equiv) {
        return Ok((lhs_w, rhs_w));
    }

    let mut scratch = arena.clone_into(alloc);

    // 1. 1-step self-loop (`t0 -> t0`) or 1-step embedding expansion (`t0` embedded inside `t1`).
    if expr_structurally_eq(&scratch, candidate.lhs, candidate.rhs, 0)
        || expr_contains_subterm(&scratch, candidate.rhs, candidate.lhs, 0)
    {
        let s0 = scratch.render_expr(candidate.lhs, alloc);
        let s1 = scratch.render_expr(candidate.rhs, alloc);
        let witness = format_in!(alloc, "{} -> {}", s0.0.as_str(), s1.0.as_str());
        return Err(OptGateReject::NonTerminatingCycle { cycle_len: 1, witness });
    }

    // 2. 2-step self-composition cycle (`candidate(candidate(t0))` loops back to or embeds `t0`).
    let mut step2 = guard(Vec::new(), alloc);
    with alloc = alloc {
        collect_one_step_rewrites(
            &mut scratch, candidate.rhs, candidate.lhs, candidate.rhs, &mut step2.0, 0,
        );
    }
    for &t2 in step2.0.as_slice() {
        if expr_structurally_eq(&scratch, t2, candidate.lhs, 0)
            || expr_contains_subterm(&scratch, t2, candidate.lhs, 0)
        {
            let s0 = scratch.render_expr(candidate.lhs, alloc);
            let s1 = scratch.render_expr(candidate.rhs, alloc);
            let s2 = scratch.render_expr(t2, alloc);
            let witness =
                format_in!(alloc, "{} -> {} -> {}", s0.0.as_str(), s1.0.as_str(), s2.0.as_str());
            return Err(OptGateReject::NonTerminatingCycle { cycle_len: 2, witness });
        }
    }

    // 3. 2-step cross-rule cycles against existing canonical rules (`cand -> ex -> cand` and
    //    `ex -> cand -> ex`).
    for ex in existing_rules {
        if !matches!(ex.kind, RuleKind::Canonical) || ex.width != candidate.width {
            continue;
        }
        step2.0.clear();
        with alloc = alloc {
            collect_one_step_rewrites(&mut scratch, candidate.rhs, ex.lhs, ex.rhs, &mut step2.0, 0);
        }
        for &t2 in step2.0.as_slice() {
            if expr_structurally_eq(&scratch, t2, candidate.lhs, 0)
                || expr_contains_subterm(&scratch, t2, candidate.lhs, 0)
            {
                let s0 = scratch.render_expr(candidate.lhs, alloc);
                let s1 = scratch.render_expr(candidate.rhs, alloc);
                let s2 = scratch.render_expr(t2, alloc);
                let witness =
                    format_in!(alloc, "{} -> {} -> {}", s0.0.as_str(), s1.0.as_str(), s2.0.as_str());
                return Err(OptGateReject::NonTerminatingCycle { cycle_len: 2, witness });
            }
        }

        step2.0.clear();
        with alloc = alloc {
            collect_one_step_rewrites(
                &mut scratch, ex.rhs, candidate.lhs, candidate.rhs, &mut step2.0, 0,
            );
        }
        for &u2 in step2.0.as_slice() {
            if expr_structurally_eq(&scratch, u2, ex.lhs, 0)
                || expr_contains_subterm(&scratch, u2, ex.lhs, 0)
            {
                let s0 = scratch.render_expr(ex.lhs, alloc);
                let s1 = scratch.render_expr(ex.rhs, alloc);
                let s2 = scratch.render_expr(u2, alloc);
                let witness =
                    format_in!(alloc, "{} -> {} -> {}", s0.0.as_str(), s1.0.as_str(), s2.0.as_str());
                return Err(OptGateReject::NonTerminatingCycle { cycle_len: 2, witness });
            }
        }
    }

    // 4. Static Knuth-Bendix Order (`LHS ≻_KBO RHS`).
    if !kbo_strictly_greater(arena, candidate.lhs, candidate.rhs, alloc) {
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
        if after.t_loop_mc < before.t_loop_mc {
            return Ok(());
        }
        if after.l_crit_mc > before.l_crit_mc {
            return Err(CostRegressionKind::CriticalLatencyRegression {
                before_mc: before.l_crit_mc,
                after_mc: after.l_crit_mc,
            });
        }
        if after.l_crit_mc < before.l_crit_mc {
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
    alloc: Alloc<'a>,
) -> Result<OptGateCert<'a>, OptGateReject<'a>> {
    // Structural pre-validation.
    if candidate.width == 0 || candidate.width > 64 {
        return Err(OptGateReject::InvalidRule {
            reason: format_in!(
                alloc,
                "rule `{}` has invalid width {} (must be 1..=64)",
                candidate.name.as_str(),
                candidate.width
            ),
        });
    }
    if let Err(reason) = validate_expr_dag(arena, candidate.lhs, 0, alloc) {
        return Err(OptGateReject::InvalidRule { reason });
    }
    if let Err(reason) = validate_expr_dag(arena, candidate.rhs, 0, alloc) {
        return Err(OptGateReject::InvalidRule { reason });
    }

    let mut lhs_vars = guard(Vec::new(), alloc);
    let mut rhs_vars = guard(Vec::new(), alloc);
    with alloc = alloc {
        collect_vars(arena, candidate.lhs, &mut lhs_vars.0, 0);
        collect_vars(arena, candidate.rhs, &mut rhs_vars.0, 0);
    }
    lhs_vars.0.as_mut_slice().sort_unstable();

    for &rv in rhs_vars.0.as_slice() {
        if !lhs_vars.0.as_slice().contains(&rv) {
            return Err(OptGateReject::UnboundRhsVar { var: rv });
        }
    }

    // Gate 1: Edge-case + deterministic fuzzing AND structural subsumption check.
    let fuzz_cases_passed = run_gate1_fuzz(arena, candidate, lhs_vars.0.as_slice(), alloc)?;
    check_subsumption(arena, candidate, existing_rules, alloc)?;

    // Gate 2: Zero-TCB `bv_lrat` + `lrat-trim` formal refinement + `BLAZE-PCC-V1` certificate.
    let (trim_stats, envelope, verified) =
        run_gate2_formal(arena, candidate, lhs_vars.0.as_slice(), bv_opts, alloc)?;

    // Gate 3: Termination (Menendez–Nagarakatte 1/2-step cycle detection + static KBO).
    let (lhs_kbo_weight, rhs_kbo_weight) =
        run_gate3_termination(arena, candidate, existing_rules, alloc)?;

    // Gate 4: 5-Metric Pareto Cost Dominance.
    if let Err(kind) = check_pareto_cost_dominance(cost_before, cost_after, is_loop) {
        return Err(OptGateReject::CostRegression { kind });
    }

    Ok(OptGateCert {
        rule_name: candidate.name.clone_in(alloc),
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
        let rule = arena.rule("and_plus_xor_to_or", RuleKind::Canonical, 8, lhs, rhs, alloc);

        let cert = verify_rewrite_rule_pr(
            &arena,
            &rule,
            &[],
            COST_BEFORE,
            COST_WIN,
            true,
            BvOpts::default_fast(),
            alloc,
        )
        .expect("(x & y) + (x ^ y) => x | y must pass all 4 optimizer PR gates");

        assert_eq!(cert.rule_name.as_str(), "and_plus_xor_to_or");
        assert_eq!(cert.fuzz_cases_passed, 256);
        assert!(cert.lhs_kbo_weight > cert.rhs_kbo_weight);
        assert_eq!(cert.verified.kind(), CertKind::BitVecLrat);
        assert!(cert.verified.checked_steps() >= 1);
        assert!(cert.trim_stats.trimmed_steps <= cert.trim_stats.original_steps);

        // Round-trip wire verification through unmodified zero-TCB checker.
        let wire = serialize_envelope(&cert.envelope, alloc);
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
        let bad_rule = arena.rule("unsound_and_xor_to_add", RuleKind::Canonical, 8, lhs, rhs, alloc);

        let err = verify_rewrite_rule_pr(
            &arena,
            &bad_rule,
            &[],
            COST_BEFORE,
            COST_WIN,
            true,
            BvOpts::default_fast(),
            alloc,
        )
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
            arena.rule("sneaky_needle_bug", RuleKind::Canonical, 16, sneaky_lhs, x, alloc);

        let formal_err = verify_rewrite_rule_pr(
            &arena,
            &sneaky_rule,
            &[],
            COST_BEFORE,
            COST_WIN,
            false,
            BvOpts::default_fast(),
            alloc,
        )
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
        let existing = [arena.rule("canon_and_xor_or", RuleKind::Canonical, 8, ex_lhs, ex_rhs, alloc)];

        // Specialized redundant candidate: `((v2 + 1) & v3) + ((v2 + 1) ^ v3) => (v2 + 1) | v3`.
        let v2 = arena.var(2);
        let v3 = arena.var(3);
        let one = arena.konst(1);
        let a = arena.add(v2, one);
        let c_and = arena.and(a, v3);
        let c_xor = arena.xor(a, v3);
        let c_lhs = arena.add(c_and, c_xor);
        let c_rhs = arena.or(a, v3);
        let cand = arena.rule("specialized_redundant", RuleKind::Canonical, 8, c_lhs, c_rhs, alloc);

        let err = verify_rewrite_rule_pr(
            &arena,
            &cand,
            &existing,
            COST_BEFORE,
            COST_WIN,
            true,
            BvOpts::default_fast(),
            alloc,
        )
        .expect_err("specialized redundant rule must be rejected as SubsumedBy");

        match err {
            OptGateReject::SubsumedBy { existing_rule } => {
                assert_eq!(existing_rule.as_str(), "canon_and_xor_or");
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
        let looping = arena.rule("add_comm_loop", RuleKind::Canonical, 8, lhs, rhs, alloc);

        let err = verify_rewrite_rule_pr(
            &arena,
            &looping,
            &[],
            COST_BEFORE,
            COST_WIN,
            true,
            BvOpts::default_fast(),
            alloc,
        )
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
    fn gate_rejects_uop_bloating_rule_at_gate4() {
        let alloc = test_alloc();
        let mut arena = RuleArena::new_in(alloc);
        let x = arena.var(0);
        let y = arena.var(1);
        let x_and_y = arena.and(x, y);
        let x_xor_y = arena.xor(x, y);
        let lhs = arena.add(x_and_y, x_xor_y);
        let rhs = arena.or(x, y);
        let rule = arena.rule("valid_but_bloated", RuleKind::Canonical, 8, lhs, rhs, alloc);

        let bloated_cost = RuleCost {
            t_loop_mc: 1000,
            l_crit_mc: 1000,
            fused_uops: 5, // > COST_BEFORE.fused_uops (3) -> MUST reject!
            peak_regs: 3,
            code_bytes: 8,
        };

        let err = verify_rewrite_rule_pr(
            &arena,
            &rule,
            &[],
            COST_BEFORE,
            bloated_cost,
            true,
            BvOpts::default_fast(),
            alloc,
        )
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
        let good_shift = arena.rule("shl_zero_elim", RuleKind::Canonical, 8, shl0, x, alloc);
        let ok = verify_rewrite_rule_pr(
            &arena,
            &good_shift,
            &[],
            COST_BEFORE,
            COST_WIN,
            true,
            BvOpts::default_fast(),
            alloc,
        );
        assert!(ok.is_ok(), "x << 0 => x must pass poison-aware refinement: {ok:?}");

        // `x + (y & 0) => x << (y & 8)`: when `y = 8`, LHS is defined (`Some(x)`), RHS is POISON (`None`)!
        let eight = arena.konst(8);
        let y_and_0 = arena.and(y, zero);
        let bad_lhs = arena.add(x, y_and_0);
        let y_and_8 = arena.and(y, eight);
        let bad_rhs = arena.shl(x, y_and_8);
        let poison_intro =
            arena.rule("poison_introducing_shift", RuleKind::Canonical, 8, bad_lhs, bad_rhs, alloc);
        let err = verify_rewrite_rule_pr(
            &arena,
            &poison_intro,
            &[],
            COST_BEFORE,
            COST_WIN,
            true,
            BvOpts::default_fast(),
            alloc,
        )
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
