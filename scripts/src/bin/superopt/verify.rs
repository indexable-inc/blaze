//! Module 4 — Multi-Stage Soundness Gate (`verify.rs`).
//!
//! Zero wall-clock cutoffs! Every verification stage is governed by strict deterministic resource
//! budgets ([`VerifyBudget`]):
//! - **Stage 1 (µs):** 128-vector fast concrete + edge-case Alive2 `Refines` UB/trap/poison filter.
//! - **Stage 2 (ms):** Exhaustive exact bitvector verification at reduced widths (`i4`, `i8`).
//! - **Stage 3a (search-time filter + counterexample generator):**
//!   - Pure-Rust Tseitin bit-blasting CDCL SAT prover with exact `sat_conflict_limit` &
//!     `sat_propagation_fuel`.
//!   - Deterministic SMT-LIB2 (`QF_BV`) emitter with `(set-option :rlimit <N>)` + optional
//!     external `z3`/`bitwuzla` runner (OS hang-watchdog ONLY as a hard error/abort, never a fallback).
//! - **Stage 3b (zero-TCB certification):**
//!   - Lean 4 `v4.35.0` emitter targeting our isolated `BlazeLir.BlazeAirRules` leaf importing
//!     `BlazeLir.Semantics` (`Outcome`/`Refines`) with deterministic `set_option maxHeartbeats <N>`
//!     + `bv_decide` for fixed widths (8/32/64) and `∀ w, BitVec w` proof obligations.

use std::fmt::Write as _;
use std::path::Path;
use std::time::Duration;

use super::ir::{
    ConstFoldOp, ConstPred, EvalOutcome, MAX_SLICE_VARS, PatExpr, ProofTag, RuleEntry, SideCond,
    SliceOp, SplitMix64, sign_extend, width_mask,
};

/// Strict deterministic resource budgets for verification (ZERO wall-clock search cutoffs!).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct VerifyBudget {
    pub(crate) sat_conflict_limit: u64,
    pub(crate) sat_propagation_fuel: u64,
    pub(crate) smt_rlimit: u64,
    pub(crate) lean_max_heartbeats: u64,
    pub(crate) seed: u64,
}

impl Default for VerifyBudget {
    fn default() -> Self {
        Self {
            sat_conflict_limit: 4_096,
            sat_propagation_fuel: 250_000,
            smt_rlimit: 500_000,
            lean_max_heartbeats: 200_000,
            seed: 0xB1A2_E000_0000_0042,
        }
    }
}

/// Hard OS hang-watchdog ONLY for external solver subprocess deadlock protection (never a normal
/// timeout fallback — solver determinism comes strictly from `(set-option :rlimit <N>)`).
const SUBPROCESS_HANG_WATCHDOG: Duration = Duration::from_secs(120);

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Counterexample {
    pub(crate) width: u32,
    pub(crate) vars: Vec<u128>,
    pub(crate) consts: Vec<u128>,
    pub(crate) lhs: EvalOutcome,
    pub(crate) rhs: EvalOutcome,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum VerifyOutcome {
    /// Rejected by concrete filter, exhaustive check, CDCL bit-blaster, or SMT counterexample.
    Rejected { stage: &'static str, reason: String, counterexample: Option<Counterexample> },
    /// Search-time formal prover could not finish within deterministic budget — NEVER admitted.
    UnprovenCandidate { reason: String, smt2_query: String, lean_obligation: String },
    /// Formally verified by Stage 2 + Stage 3a (CDCL/SMT); carries Lean 4 `bv_decide` + `∀ w`
    /// proof obligation ready for zero-TCB certification in `tools/lean/BlazeLir/BlazeAirRules.lean`.
    Verified {
        proof: ProofTag,
        zero_tcb_ready: bool,
        smt2_query: String,
        lean_obligation: String,
    },
}

/// Runs the complete multi-stage verification gate on `rule`.
pub(crate) fn verify_rule(
    rule: &RuleEntry,
    budget: VerifyBudget,
    smt_cmd: Option<&str>,
    work_dir: Option<&Path>,
) -> VerifyOutcome {
    // Structural soundness & binding guards (prevents any unchecked slot indexing in CDCL/SMT).
    let (lv, lc) = rule.lhs.bound_masks();
    let (rv, rc) = rule.rhs.bound_masks();
    if (lv | lc | rv | rc) >> MAX_SLICE_VARS != 0 {
        return VerifyOutcome::Rejected {
            stage: "structural",
            reason: "pattern slot exceeds the verification input limit".to_owned(),
            counterexample: None,
        };
    }
    for cond in &rule.conds {
        if let SideCond::NonZero(slot) | SideCond::NonNegative(slot) = *cond {
            if usize::from(slot) >= MAX_SLICE_VARS || lv & (1u16 << slot) == 0 {
                return VerifyOutcome::Rejected {
                    stage: "structural",
                    reason: format!("side condition references unbound variable ?{slot}"),
                    counterexample: None,
                };
            }
        }
    }
    if !(1..=128).any(|w| width_allowed_by_conds(&rule.conds, w)) {
        return VerifyOutcome::Rejected {
            stage: "structural",
            reason: "no supported width satisfies side conditions".to_owned(),
            counterexample: None,
        };
    }
    if (rv & !lv) != 0 {
        return VerifyOutcome::Rejected {
            stage: "structural",
            reason: "RHS references variable unbound by LHS".to_owned(),
            counterexample: None,
        };
    }
    if (rc & !lc) != 0 {
        return VerifyOutcome::Rejected {
            stage: "structural",
            reason: "RHS references constant slot unbound by LHS".to_owned(),
            counterexample: None,
        };
    }
    if rule.rhs.has_trapping_op() && !rule.lhs.has_trapping_op() {
        return VerifyOutcome::Rejected {
            stage: "structural",
            reason: "RHS introduces trapping div/rem not present on LHS".to_owned(),
            counterexample: None,
        };
    }

    // --- Stage 1 (µs): 128-vector fast concrete + edge-case Alive2 refinement filter ---
    if let Err((reason, ce)) = stage1_concrete_128(rule, budget.seed) {
        return VerifyOutcome::Rejected { stage: "stage1_concrete_128", reason, counterexample: Some(ce) };
    }

    // --- Stage 2 (ms): Exhaustive exact bitvector verification ---
    let mut exhaustive_all_widths_up_to: Option<u8> = None;
    if let Some(max_w) = max_width_bound(&rule.conds).filter(|&w| w >= 1 && w <= 8) {
        let mut all_proved = true;
        for w in 1..=max_w {
            if !width_allowed_by_conds(&rule.conds, u32::from(w)) {
                continue;
            }
            match stage2_exhaustive_width(rule, u32::from(w)) {
                Ok(true) => {}
                Ok(false) => {
                    all_proved = false;
                }
                Err(ce) => {
                    return VerifyOutcome::Rejected {
                        stage: "stage2_exhaustive",
                        reason: format!("exhaustive i{w} refutation"),
                        counterexample: Some(ce),
                    };
                }
            }
        }
        if all_proved {
            exhaustive_all_widths_up_to = Some(max_w);
        }
    } else {
        for w in [4u8, 8u8] {
            if !width_allowed_by_conds(&rule.conds, u32::from(w)) {
                continue;
            }
            if let Err(ce) = stage2_exhaustive_width(rule, u32::from(w)) {
                return VerifyOutcome::Rejected {
                    stage: "stage2_exhaustive",
                    reason: format!("exhaustive i{w} refutation"),
                    counterexample: Some(ce),
                };
            }
        }
    }

    let smt2_query = emit_smtlib2(rule, 64, budget.smt_rlimit);
    let lean_obligation = emit_lean4_obligation(rule, budget.lean_max_heartbeats);

    // If the rule is explicitly width-bounded to `<= 8` and exhaustively proved for EVERY
    // allowed width in `1..=max_w`, it is zero-TCB certified via `ExhaustiveWidth`!
    if let Some(max_w) = exhaustive_all_widths_up_to {
        return VerifyOutcome::Verified {
            proof: ProofTag::ExhaustiveWidth(max_w),
            zero_tcb_ready: true,
            smt2_query,
            lean_obligation,
        };
    }

    // --- Stage 3a: Pure-Rust Bit-Blasting CDCL SAT Prover (deterministic conflict/prop fuel) ---
    let sat_width = [16u32, 8u32, 4u32]
        .into_iter()
        .find(|&w| width_allowed_by_conds(&rule.conds, w));
    let cdcl_verdict = match sat_width {
        Some(w) => stage3_cdcl_bitblast(rule, w, budget),
        None => CdclVerdict::UnsupportedOp("no CDCL check width allowed by rule side conditions".to_owned()),
    };
    let smt_supported = rule.root_flags() == 0
        && !rule.lhs.has_trapping_op()
        && width_allowed_by_conds(&rule.conds, 64)
        && !pat_uses_unsupported_op(&rule.lhs)
        && !pat_uses_unsupported_op(&rule.rhs);
    match cdcl_verdict {
        CdclVerdict::Sat(ce) => {
            return VerifyOutcome::Rejected {
                stage: "stage3_cdcl_bitblast",
                reason: format!("CDCL bit-blaster counterexample at i{}", sat_width.unwrap_or(16)),
                counterexample: Some(ce),
            };
        }
        CdclVerdict::Unsat => {
            // If an external SMT solver was also requested, cross-check at 64-bit with `:rlimit`.
            if smt_supported {
                if let (Some(cmd), Some(dir)) = (smt_cmd, work_dir) {
                    match run_external_smt(cmd, &smt2_query, dir) {
                        Ok(SmtRunResult::Unsat(hash)) => {
                            return VerifyOutcome::Verified {
                                proof: ProofTag::SmtVerified { solver_hash: hash },
                                zero_tcb_ready: false,
                                smt2_query,
                                lean_obligation,
                            };
                        }
                        Ok(SmtRunResult::Sat(model)) => {
                            return VerifyOutcome::Rejected {
                                stage: "stage3_smt_qfbv",
                                reason: format!("external SMT `{cmd}` refuted 64-bit rule: {model}"),
                                counterexample: None,
                            };
                        }
                        Ok(SmtRunResult::Unknown(msg)) => {
                            return VerifyOutcome::UnprovenCandidate {
                                reason: format!("external SMT `{cmd}` returned unknown under rlimit: {msg}"),
                                smt2_query,
                                lean_obligation,
                            };
                        }
                        Err(e) => {
                            return VerifyOutcome::UnprovenCandidate {
                                reason: format!("external SMT `{cmd}` error: {e}"),
                                smt2_query,
                                lean_obligation,
                            };
                        }
                    }
                }
            }
            // Internal CDCL search-time verification hash (still requires Lean 4 for zero-TCB admission!).
            let mut tag_input = Vec::from(b"cdcl-bitblast-v1:".as_slice());
            tag_input.extend_from_slice(&sat_width.unwrap_or(16).to_le_bytes());
            tag_input.extend_from_slice(smt2_query.as_bytes());
            let hash = hash_u64_blake3(&tag_input);
            return VerifyOutcome::Verified {
                proof: ProofTag::SmtVerified { solver_hash: hash },
                zero_tcb_ready: false,
                smt2_query,
                lean_obligation,
            };
        }
        CdclVerdict::UnsupportedOp(reason) | CdclVerdict::BudgetExceeded(reason) => {
            // Try external SMT (`:rlimit`) if configured and sound; otherwise remain strictly UnprovenCandidate.
            if smt_supported {
                if let (Some(cmd), Some(dir)) = (smt_cmd, work_dir) {
                    match run_external_smt(cmd, &smt2_query, dir) {
                        Ok(SmtRunResult::Unsat(hash)) => {
                            return VerifyOutcome::Verified {
                                proof: ProofTag::SmtVerified { solver_hash: hash },
                                zero_tcb_ready: false,
                                smt2_query,
                                lean_obligation,
                            };
                        }
                        Ok(SmtRunResult::Sat(model)) => {
                            return VerifyOutcome::Rejected {
                                stage: "stage3_smt_qfbv",
                                reason: format!("external SMT `{cmd}` refuted rule: {model}"),
                                counterexample: None,
                            };
                        }
                        Ok(SmtRunResult::Unknown(msg)) => {
                            return VerifyOutcome::UnprovenCandidate {
                                reason: format!("CDCL ({reason}); SMT unknown: {msg}"),
                                smt2_query,
                                lean_obligation,
                            };
                        }
                        Err(e) => {
                            return VerifyOutcome::UnprovenCandidate {
                                reason: format!("CDCL ({reason}); SMT error: {e}"),
                                smt2_query,
                                lean_obligation,
                            };
                        }
                    }
                }
            }
            VerifyOutcome::UnprovenCandidate { reason, smt2_query, lean_obligation }
        }
    }
}

fn pat_uses_unsupported_op(pat: &PatExpr) -> bool {
    match pat {
        PatExpr::Op { op, args } => {
            matches!(op, SliceOp::Rotl | SliceOp::Rotr | SliceOp::Clz | SliceOp::Ctz
                | SliceOp::Popcnt | SliceOp::Bswap | SliceOp::Bitrev)
                || args.iter().any(pat_uses_unsupported_op)
        }
        PatExpr::Var(_) | PatExpr::Const { .. } | PatExpr::ConstFold { .. }
        | PatExpr::Lit(_) | PatExpr::LitAllOnes => false,
    }
}

fn width_allowed_by_conds(conds: &[SideCond], width: u32) -> bool {
    for c in conds {
        match *c {
            SideCond::WidthAtMost(max_w) if width > u32::from(max_w) => return false,
            SideCond::WidthAtLeast(min_w) if width < u32::from(min_w) => return false,
            SideCond::NoSignedWrap | SideCond::NoUnsignedWrap | SideCond::Exact
            | SideCond::InRange | SideCond::Disjoint | SideCond::TargetIsa(_)
            | SideCond::WidthAtMost(_) | SideCond::WidthAtLeast(_) | SideCond::NonZero(_) | SideCond::NonNegative(_) => {}
        }
    }
    true
}

fn max_width_bound(conds: &[SideCond]) -> Option<u8> {
    conds
        .iter()
        .filter_map(|c| match *c {
            SideCond::WidthAtMost(w) => Some(w),
            SideCond::NoSignedWrap | SideCond::NoUnsignedWrap | SideCond::Exact
            | SideCond::InRange | SideCond::Disjoint | SideCond::TargetIsa(_)
            | SideCond::WidthAtLeast(_) | SideCond::NonZero(_) | SideCond::NonNegative(_) => None,
        })
        .min()
}

fn side_conds_satisfied_on_inputs(conds: &[SideCond], vars: &[u128], width: u32) -> bool {
    let m = width_mask(width);
    for c in conds {
        match *c {
            SideCond::NonZero(slot) => {
                if (vars.get(usize::from(slot)).copied().unwrap_or(0) & m) == 0 {
                    return false;
                }
            }
            SideCond::NonNegative(slot) => {
                let v = vars.get(usize::from(slot)).copied().unwrap_or(0) & m;
                if sign_extend(v, width) < 0 {
                    return false;
                }
            }
            SideCond::NoSignedWrap | SideCond::NoUnsignedWrap | SideCond::Exact
            | SideCond::InRange | SideCond::Disjoint | SideCond::TargetIsa(_)
            | SideCond::WidthAtMost(_) | SideCond::WidthAtLeast(_) => {}
        }
    }
    true
}

// ---------------------------------------------------------------------------
// Stage 1: 128-Vector Fast Concrete + Edge-Case Alive2 Filter
// ---------------------------------------------------------------------------

fn stage1_concrete_128(rule: &RuleEntry, seed: u64) -> Result<(), (String, Counterexample)> {
    let num_vars = rule.lhs.max_var_slot().map_or(0, |v| usize::from(v) + 1);
    let num_consts = rule.lhs.max_const_slot().map_or(0, |c| usize::from(c) + 1);
    let mut const_preds = [ConstPred::Any; MAX_SLICE_VARS];
    rule.lhs.const_preds(&mut const_preds);
    let rf = rule.root_flags();

    for width in [8u32, 16u32, 32u32, 64u32] {
        if !width_allowed_by_conds(&rule.conds, width) {
            continue;
        }
        let m = width_mask(width);
        let sign_bit = 1u128 << (width - 1);
        let edges: [u128; 16] = [
            0,
            1,
            2,
            3,
            4,
            7,
            m,                       // -1
            m.wrapping_sub(1) & m,   // -2
            sign_bit & m,            // INT_MIN
            (sign_bit - 1) & m,      // INT_MAX
            (sign_bit + 1) & m,      // INT_MIN + 1
            (sign_bit - 2) & m,      // INT_MAX - 1
            0x5555_5555_5555_5555u128 & m,
            0xAAAA_AAAA_AAAA_AAAAu128 & m,
            u128::from(width - 1) & m,
            u128::from(width) & m,
        ];
        let mut rng = SplitMix64::new(seed ^ u64::from(width).wrapping_mul(0x9E37_79B9));

        for trial in 0..128u8 {
            let mut vars = vec![0u128; num_vars];
            if trial < 32 {
                let samples = edges.iter().cycle().skip(usize::from(trial)).step_by(3);
                for (slot, &sample) in vars.iter_mut().zip(samples) {
                    *slot = sample;
                }
            } else {
                for slot in &mut vars {
                    *slot = (u128::from(rng.next_u64()) | (u128::from(rng.next_u64()) << 64)) & m;
                }
            }
            if !side_conds_satisfied_on_inputs(&rule.conds, &vars, width) {
                continue;
            }
            let mut consts = vec![0u128; num_consts];
            let mut consts_ok = true;
            for (slot, &pred) in consts.iter_mut().zip(&const_preds) {
                let picked = sample_const_for_pred(pred, width, trial, &mut rng);
                if pred.check(picked, width) {
                    *slot = picked & m;
                } else {
                    consts_ok = false;
                    break;
                }
            }
            if !consts_ok {
                continue;
            }

            let lhs_out = rule.lhs.eval(&vars, &consts, rf, width);
            let rhs_out = rule.rhs.eval(&vars, &consts, 0, width);
            if !EvalOutcome::refines(lhs_out, rhs_out) {
                return Err((
                    format!("Alive2 refinement failure at i{width} (lhs={lhs_out:?}, rhs={rhs_out:?})"),
                    Counterexample { width, vars, consts, lhs: lhs_out, rhs: rhs_out },
                ));
            }
        }
    }
    Ok(())
}

fn sample_const_for_pred(pred: ConstPred, width: u32, trial: u8, rng: &mut SplitMix64) -> u128 {
    let m = width_mask(width);
    match pred {
        ConstPred::Any => (u128::from(rng.next_u64()) ^ u128::from(trial)) & m,
        ConstPred::IsPowerOfTwo => 1u128 << (u32::from(trial) % width.max(1)),
        ConstPred::NonZero => ((u128::from(rng.next_u64()) & m).max(1)) & m,
        ConstPred::Mask => {
            let bits = 1 + (u32::from(trial) % width.max(1));
            width_mask(bits)
        }
        ConstPred::BitWidth => u128::from(width),
        ConstPred::LessThanWidth => u128::from(u32::from(trial) % width.max(1)),
        ConstPred::AllOnes => m,
        ConstPred::Exact(v) => u128::from(v) & m,
    }
}

// ---------------------------------------------------------------------------
// Stage 2: Exhaustive Exact Bitvector Verification (`i4` & `i8`)
// ---------------------------------------------------------------------------

fn stage2_exhaustive_width(rule: &RuleEntry, width: u32) -> Result<bool, Counterexample> {
    let num_vars = rule.lhs.max_var_slot().map_or(0, |v| usize::from(v) + 1);
    let num_consts = rule.lhs.max_const_slot().map_or(0, |c| usize::from(c) + 1);
    let total_inputs = num_vars + num_consts;
    let Some(domain) = 1u64.checked_shl(width) else {
        return Ok(false);
    };
    let Ok(exponent) = u32::try_from(total_inputs) else {
        return Ok(false);
    };
    let total_cases = domain.checked_pow(exponent);
    // Cap exhaustive search cleanly at 65,536 total states (exact for all i8 pairs & i4 triples).
    let Some(cases) = total_cases.filter(|&n| n <= 65_536) else {
        return Ok(false);
    };
    let mut const_preds = [ConstPred::Any; MAX_SLICE_VARS];
    rule.lhs.const_preds(&mut const_preds);
    let rf = rule.root_flags();

    let mut vars = vec![0u128; num_vars];
    let mut consts = vec![0u128; num_consts];
    for state in 0..cases {
        let mut rem = state;
        for slot in &mut vars {
            *slot = u128::from(rem % domain);
            rem /= domain;
        }
        let mut consts_ok = true;
        for (slot, &pred) in consts.iter_mut().zip(&const_preds) {
            let v = u128::from(rem % domain);
            rem /= domain;
            if !pred.check(v, width) {
                consts_ok = false;
                break;
            }
            *slot = v;
        }
        if !consts_ok || !side_conds_satisfied_on_inputs(&rule.conds, &vars, width) {
            continue;
        }
        let lhs_out = rule.lhs.eval(&vars, &consts, rf, width);
        let rhs_out = rule.rhs.eval(&vars, &consts, 0, width);
        if !EvalOutcome::refines(lhs_out, rhs_out) {
            return Err(Counterexample { width, vars, consts, lhs: lhs_out, rhs: rhs_out });
        }
    }
    Ok(true)
}

// ---------------------------------------------------------------------------
// Stage 3a: Pure-Rust Tseitin Bit-Blasting CDCL SAT Prover (Deterministic Fuel)
// ---------------------------------------------------------------------------

enum CdclVerdict {
    Unsat,
    Sat(Counterexample),
    UnsupportedOp(String),
    BudgetExceeded(String),
}

struct CnfBuilder {
    num_vars: i32,
    clauses: Vec<Vec<i32>>,
    lit_false: i32,
    lit_true: i32,
}

impl CnfBuilder {
    fn new() -> Self {
        let mut b = Self { num_vars: 2, clauses: Vec::new(), lit_false: 1, lit_true: 2 };
        b.clauses.push(vec![-1]); // var 1 = false
        b.clauses.push(vec![2]);  // var 2 = true
        b
    }

    fn fresh(&mut self) -> i32 {
        self.num_vars += 1;
        self.num_vars
    }

    fn fresh_bv(&mut self, width: usize) -> Vec<i32> {
        (0..width).map(|_| self.fresh()).collect()
    }

    fn const_bv(&self, val: u128, width: usize) -> Vec<i32> {
        (0..width)
            .map(|i| if ((val >> i) & 1) != 0 { self.lit_true } else { self.lit_false })
            .collect()
    }

    fn mk_and(&mut self, a: i32, b: i32) -> i32 {
        if a == self.lit_false || b == self.lit_false {
            return self.lit_false;
        }
        if a == self.lit_true {
            return b;
        }
        if b == self.lit_true {
            return a;
        }
        let o = self.fresh();
        self.clauses.push(vec![-o, a]);
        self.clauses.push(vec![-o, b]);
        self.clauses.push(vec![o, -a, -b]);
        o
    }

    fn mk_or(&mut self, a: i32, b: i32) -> i32 {
        if a == self.lit_true || b == self.lit_true {
            return self.lit_true;
        }
        if a == self.lit_false {
            return b;
        }
        if b == self.lit_false {
            return a;
        }
        let o = self.fresh();
        self.clauses.push(vec![o, -a]);
        self.clauses.push(vec![o, -b]);
        self.clauses.push(vec![-o, a, b]);
        o
    }

    fn mk_xor(&mut self, a: i32, b: i32) -> i32 {
        if a == self.lit_false {
            return b;
        }
        if b == self.lit_false {
            return a;
        }
        if a == self.lit_true {
            return -b;
        }
        if b == self.lit_true {
            return -a;
        }
        let o = self.fresh();
        self.clauses.push(vec![-o, a, b]);
        self.clauses.push(vec![-o, -a, -b]);
        self.clauses.push(vec![o, -a, b]);
        self.clauses.push(vec![o, a, -b]);
        o
    }

    fn mk_mux(&mut self, cond: i32, t: i32, f: i32) -> i32 {
        let ct = self.mk_and(cond, t);
        let nf = self.mk_and(-cond, f);
        self.mk_or(ct, nf)
    }

    fn mk_add(&mut self, a: &[i32], b: &[i32]) -> Vec<i32> {
        let mut carry = self.lit_false;
        let mut out = Vec::with_capacity(a.len().min(128));
        for (&x, &y) in a.iter().zip(b) {
            let axb = self.mk_xor(x, y);
            let sum = self.mk_xor(axb, carry);
            let ab = self.mk_and(x, y);
            let c_axb = self.mk_and(carry, axb);
            carry = self.mk_or(ab, c_axb);
            out.push(sum);
        }
        out
    }

    fn mk_neg(&mut self, a: &[i32]) -> Vec<i32> {
        let inv: Vec<i32> = a.iter().map(|&x| -x).collect();
        let one = self.const_bv(1, a.len());
        self.mk_add(&inv, &one)
    }

    fn mk_sub(&mut self, a: &[i32], b: &[i32]) -> Vec<i32> {
        let nb = self.mk_neg(b);
        self.mk_add(a, &nb)
    }

    /// Unsigned `<` comparator returning a single literal.
    fn mk_ult(&mut self, a: &[i32], b: &[i32]) -> i32 {
        let mut lt = self.lit_false;
        for (&x, &y) in a.iter().zip(b) {
            let bi_gt_ai = self.mk_and(-x, y);
            let eq = -self.mk_xor(x, y);
            let eq_lt = self.mk_and(eq, lt);
            lt = self.mk_or(bi_gt_ai, eq_lt);
        }
        lt
    }

    /// Signed `<` comparator returning a single literal.
    fn mk_slt(&mut self, a: &[i32], b: &[i32]) -> i32 {
        let mut fa = a.to_vec();
        let mut fb = b.to_vec();
        for bits in [&mut fa, &mut fb] {
            if let Some(sign) = bits.last_mut() {
                *sign = -*sign;
            }
        }
        self.mk_ult(&fa, &fb)
    }

    fn mk_bv_mux(&mut self, cond: i32, t: &[i32], f: &[i32]) -> Vec<i32> {
        t.iter().zip(f).map(|(&x, &y)| self.mk_mux(cond, x, y)).collect()
    }

    fn assert_neq(&mut self, a: &[i32], b: &[i32]) {
        let mut diffs = Vec::with_capacity(a.len().min(128));
        for (&x, &y) in a.iter().zip(b) {
            diffs.push(self.mk_xor(x, y));
        }
        self.clauses.push(diffs);
    }

    fn assert_nonzero(&mut self, a: &[i32]) {
        self.clauses.push(a.to_vec());
    }

    fn assert_nonneg(&mut self, a: &[i32]) {
        if let Some(&msb) = a.last() {
            self.clauses.push(vec![-msb]);
        }
    }
}

fn bitblast_pat(
    pat: &PatExpr,
    cnf: &mut CnfBuilder,
    var_bvs: &[Vec<i32>],
    const_bvs: &[Vec<i32>],
    width: usize,
) -> Result<Vec<i32>, String> {
    match pat {
        PatExpr::Var(v) => var_bvs.get(usize::from(*v)).cloned()
            .ok_or_else(|| format!("unbound variable ?{v}")),
        PatExpr::Const { slot, .. } => const_bvs.get(usize::from(*slot)).cloned()
            .ok_or_else(|| format!("unbound constant #{slot}")),
        PatExpr::Lit(v) => Ok(cnf.const_bv(u128::from(*v), width)),
        PatExpr::LitAllOnes => Ok(cnf.const_bv(u128::MAX, width)),
        PatExpr::ConstFold { op, lhs_slot, rhs_slot } => {
            let a = const_bvs.get(usize::from(*lhs_slot))
                .ok_or_else(|| format!("unbound constant #{lhs_slot}"))?;
            let b = if op.is_unary() {
                a
            } else {
                const_bvs.get(usize::from(*rhs_slot))
                    .ok_or_else(|| format!("unbound constant #{rhs_slot}"))?
            };
            match op {
                ConstFoldOp::Add => Ok(cnf.mk_add(a, b)),
                ConstFoldOp::Sub => Ok(cnf.mk_sub(a, b)),
                ConstFoldOp::And => Ok(a.iter().zip(b).map(|(&x, &y)| cnf.mk_and(x, y)).collect()),
                ConstFoldOp::Or => Ok(a.iter().zip(b).map(|(&x, &y)| cnf.mk_or(x, y)).collect()),
                ConstFoldOp::Xor => Ok(a.iter().zip(b).map(|(&x, &y)| cnf.mk_xor(x, y)).collect()),
                ConstFoldOp::Neg => Ok(cnf.mk_neg(a)),
                ConstFoldOp::Not => Ok(a.iter().map(|&x| -x).collect()),
                ConstFoldOp::Dec => {
                    let one = cnf.const_bv(1, width);
                    Ok(cnf.mk_sub(a, &one))
                }
                ConstFoldOp::Mul | ConstFoldOp::Ctz => Err(format!("bit-blaster does not support const-fold `{}`", op.as_str())),
            }
        }
        PatExpr::Op { op, args } => {
            if args.len() != op.arity() {
                return Err(format!("wrong number of operands for {}", op.as_str()));
            }
            let kids = args.iter()
                .map(|a| bitblast_pat(a, cnf, var_bvs, const_bvs, width))
                .collect::<Result<Vec<_>, _>>()?;
            let operand = |i: usize| kids.get(i).ok_or_else(|| format!("missing operand {i}"));
            let a = operand(0)?;
            match op {
                SliceOp::Add => Ok(cnf.mk_add(a, operand(1)?)),
                SliceOp::Sub => Ok(cnf.mk_sub(a, operand(1)?)),
                SliceOp::And => Ok(a.iter().zip(operand(1)?).map(|(&x, &y)| cnf.mk_and(x, y)).collect()),
                SliceOp::Or => Ok(a.iter().zip(operand(1)?).map(|(&x, &y)| cnf.mk_or(x, y)).collect()),
                SliceOp::Xor => Ok(a.iter().zip(operand(1)?).map(|(&x, &y)| cnf.mk_xor(x, y)).collect()),
                SliceOp::Not => Ok(a.iter().map(|&x| -x).collect()),
                SliceOp::Neg => Ok(cnf.mk_neg(a)),
                SliceOp::Umin => {
                    let lt = cnf.mk_ult(a, operand(1)?);
                    Ok(cnf.mk_bv_mux(lt, a, operand(1)?))
                }
                SliceOp::Umax => {
                    let lt = cnf.mk_ult(a, operand(1)?);
                    Ok(cnf.mk_bv_mux(lt, operand(1)?, a))
                }
                SliceOp::Smin => {
                    let lt = cnf.mk_slt(a, operand(1)?);
                    Ok(cnf.mk_bv_mux(lt, a, operand(1)?))
                }
                SliceOp::Smax => {
                    let lt = cnf.mk_slt(a, operand(1)?);
                    Ok(cnf.mk_bv_mux(lt, operand(1)?, a))
                }
                SliceOp::Select => {
                    let &cond = a.first().ok_or("empty select condition")?;
                    Ok(cnf.mk_bv_mux(cond, operand(1)?, operand(2)?))
                }
                SliceOp::Shl | SliceOp::Lshr | SliceOp::Ashr => {
                    let Some(PatExpr::Lit(k)) = args.get(1) else {
                        return Err("variable-amount shift requires SMT/Lean".to_owned());
                    };
                    let modulus = u64::try_from(width).map_err(|e| format!("invalid shift width {width}: {e}"))?;
                    let amount = k.checked_rem(modulus).ok_or("zero shift width")?;
                    let sh = usize::try_from(amount).map_err(|e| format!("invalid shift amount {amount}: {e}"))?;
                    if *op == SliceOp::Shl {
                        Ok(std::iter::repeat(cnf.lit_false).take(sh)
                            .chain(a.iter().copied()).take(width).collect())
                    } else {
                        let fill = if *op == SliceOp::Ashr {
                            *a.last().ok_or("empty signed shift operand")?
                        } else {
                            cnf.lit_false
                        };
                        Ok(a.iter().copied().skip(sh).chain(std::iter::repeat(fill))
                            .take(width).collect())
                    }
                }
                SliceOp::Rotl | SliceOp::Rotr | SliceOp::Clz | SliceOp::Ctz
                | SliceOp::Popcnt | SliceOp::Bswap | SliceOp::Bitrev
                | SliceOp::Udiv | SliceOp::Sdiv | SliceOp::Urem | SliceOp::Srem | SliceOp::Mul => Err(format!("bit-blaster does not support op `{}`", op.as_str())),
            }
        }
    }
}

/// Deterministic MiniSat-style CDCL solver with 1-UIP conflict clause learning and strict
/// `conflict_limit` + `propagation_fuel` resource caps (ZERO wall-clock!).
struct CdclSolver {
    clauses: Vec<Vec<i32>>,
    assign: Vec<i8>, // 0 = unassigned, 1 = true, -1 = false
    level: Vec<usize>,
    reason: Vec<Option<usize>>,
    trail: Vec<i32>,
    trail_lim: Vec<usize>,
    qhead: usize,
    conflicts: u64,
    propagations: u64,
    conflict_limit: u64,
    propagation_fuel: u64,
}

enum SatSolve {
    Sat(Vec<bool>),
    Unsat,
    BudgetExceeded,
    InvalidTrail,
}

fn literal_index(lit: i32) -> Option<usize> {
    match usize::try_from(lit.unsigned_abs()) {
        Ok(index) => Some(index),
        Err(_) => None,
    }
}

impl CdclSolver {
    fn new(cnf: CnfBuilder, conflict_limit: u64, propagation_fuel: u64) -> Option<Self> {
        let Ok(n) = usize::try_from(cnf.num_vars) else {
            return None;
        };
        let slots = n.checked_add(1)?;
        Some(Self {
            clauses: cnf.clauses,
            assign: vec![0; slots],
            level: vec![0; slots],
            reason: vec![None; slots],
            trail: Vec::new(),
            trail_lim: Vec::new(),
            qhead: 0,
            conflicts: 0,
            propagations: 0,
            conflict_limit,
            propagation_fuel,
        })
    }

    #[inline]
    fn lit_val(&self, lit: i32) -> Option<i8> {
        let &v = self.assign.get(literal_index(lit)?)?;
        Some(if lit > 0 { v } else { -v })
    }

    #[inline]
    fn decision_level(&self) -> usize {
        self.trail_lim.len()
    }

    fn enqueue(&mut self, lit: i32, reason: Option<usize>) -> Option<()> {
        let v = literal_index(lit)?;
        let level = self.decision_level();
        *self.assign.get_mut(v)? = if lit > 0 { 1 } else { -1 };
        *self.level.get_mut(v)? = level;
        *self.reason.get_mut(v)? = reason;
        self.trail.push(lit);
        Some(())
    }

    fn backtrack(&mut self, target: usize) -> Option<()> {
        let &cut = self.trail_lim.get(target)?;
        if cut > self.trail.len() {
            return None;
        }
        for lit in self.trail.drain(cut..) {
            let v = literal_index(lit)?;
            *self.assign.get_mut(v)? = 0;
            *self.level.get_mut(v)? = 0;
            *self.reason.get_mut(v)? = None;
        }
        self.trail_lim.truncate(target);
        self.qhead = self.trail.len();
        Some(())
    }

    fn propagate(&mut self) -> Result<Option<usize>, SatSolve> {
        loop {
            let mut progressed = false;
            for c_idx in 0..self.clauses.len() {
                if self.propagations >= self.propagation_fuel {
                    return Err(SatSolve::BudgetExceeded);
                }
                self.propagations += 1;
                let mut sat = false;
                let mut unassigned_lit = 0i32;
                let mut unassigned_cnt = 0usize;
                for &lit in self.clauses.get(c_idx).ok_or(SatSolve::InvalidTrail)? {
                    match self.lit_val(lit).ok_or(SatSolve::InvalidTrail)? {
                        1 => {
                            sat = true;
                            break;
                        }
                        0 => {
                            unassigned_lit = lit;
                            unassigned_cnt += 1;
                            if unassigned_cnt > 1 {
                                break;
                            }
                        }
                        _ => {}
                    }
                }
                if sat {
                    continue;
                }
                if unassigned_cnt == 0 {
                    return Ok(Some(c_idx));
                }
                if unassigned_cnt == 1 {
                    self.enqueue(unassigned_lit, Some(c_idx)).ok_or(SatSolve::InvalidTrail)?;
                    progressed = true;
                }
            }
            if !progressed {
                return Ok(None);
            }
        }
    }

    /// 1-UIP conflict analysis returning `(learned_clause, backtrack_level)`.
    fn analyze_conflict(&self, mut confl: usize) -> Option<(Vec<i32>, usize)> {
        let cur_lvl = self.decision_level();
        let mut seen = vec![false; self.assign.len()];
        let mut learned = vec![0i32]; // slot 0 reserved for asserting 1-UIP lit
        let mut counter = 0usize;
        let mut p = 0i32;
        let mut trail = self.trail.iter().rev();

        loop {
            for &lit in self.clauses.get(confl)? {
                if lit == p {
                    continue;
                }
                let v = literal_index(lit)?;
                let &lvl = self.level.get(v)?;
                let marked = seen.get_mut(v)?;
                if !*marked && lvl > 0 {
                    *marked = true;
                    if lvl == cur_lvl {
                        counter += 1;
                    } else {
                        learned.push(lit);
                    }
                }
            }
            // Walk trail backwards for next seen literal at current decision level.
            let pv = loop {
                p = *trail.next()?;
                let v = literal_index(p)?;
                if std::mem::take(seen.get_mut(v)?) {
                    break v;
                }
            };
            counter = counter.checked_sub(1)?;
            if counter == 0 {
                *learned.first_mut()? = -p;
                break;
            }
            confl = (*self.reason.get(pv)?)?;
        }

        let mut bt_lvl = 0usize;
        for &lit in learned.iter().skip(1) {
            bt_lvl = bt_lvl.max(*self.level.get(literal_index(lit)?)?);
        }
        Some((learned, bt_lvl))
    }

    fn solve(mut self) -> SatSolve {
        loop {
            let confl = match self.propagate() {
                Ok(c) => c,
                Err(outcome) => return outcome,
            };
            if let Some(c_idx) = confl {
                self.conflicts += 1;
                if self.decision_level() == 0 {
                    return SatSolve::Unsat;
                }
                if self.conflicts >= self.conflict_limit {
                    return SatSolve::BudgetExceeded;
                }
                let Some((learned, bt_lvl)) = self.analyze_conflict(c_idx) else {
                    return SatSolve::InvalidTrail;
                };
                let Some(&assert_lit) = learned.first() else {
                    return SatSolve::InvalidTrail;
                };
                if self.backtrack(bt_lvl).is_none() {
                    return SatSolve::InvalidTrail;
                }
                let new_idx = self.clauses.len();
                self.clauses.push(learned);
                if self.enqueue(assert_lit, Some(new_idx)).is_none() {
                    return SatSolve::InvalidTrail;
                }
            } else {
                // Deterministic variable selection: lowest unassigned variable index.
                let next_var = self.assign.iter().enumerate().skip(1).find(|&(_, &v)| v == 0);
                let Some((v, _)) = next_var else {
                    let model = self.assign.iter().map(|&v| v > 0).collect();
                    return SatSolve::Sat(model);
                };
                self.trail_lim.push(self.trail.len());
                let Ok(lit) = i32::try_from(v) else {
                    return SatSolve::InvalidTrail;
                };
                if self.enqueue(lit, None).is_none() {
                    return SatSolve::InvalidTrail;
                }
            }
        }
    }
}

fn stage3_cdcl_bitblast(rule: &RuleEntry, width: u32, budget: VerifyBudget) -> CdclVerdict {
    if rule.root_flags() != 0 {
        return CdclVerdict::UnsupportedOp(
            "poison-flag side conditions require SMT/Lean refinement proof".to_owned(),
        );
    }
    if !(1..=128).contains(&width) {
        return CdclVerdict::UnsupportedOp(format!("invalid bit-blast width {width}"));
    }
    let Ok(w) = usize::try_from(width) else {
        return CdclVerdict::UnsupportedOp(format!("invalid bit-blast width {width}"));
    };
    let num_vars = rule.lhs.max_var_slot().map_or(0, |v| usize::from(v) + 1);
    let num_consts = rule.lhs.max_const_slot().map_or(0, |c| usize::from(c) + 1);
    let mut const_preds = [ConstPred::Any; MAX_SLICE_VARS];
    rule.lhs.const_preds(&mut const_preds);
    for pred in const_preds.iter().take(num_consts) {
        if !matches!(pred, ConstPred::Any) {
            return CdclVerdict::UnsupportedOp(
                "constrained constant predicates require SMT/Lean".to_owned(),
            );
        }
    }

    // Each node creates at most ten literals per bit (subtraction uses two
    // ripple adders). Include input vectors, output XORs and two fixed literals.
    let nodes = rule.lhs.node_count().saturating_add(rule.rhs.node_count());
    let vectors = nodes.saturating_mul(10).saturating_add(num_vars + num_consts + 1);
    if i32::try_from(vectors.saturating_mul(w).saturating_add(2)).is_err() {
        return CdclVerdict::BudgetExceeded("CDCL literal index limit exceeded".to_owned());
    }
    let mut cnf = CnfBuilder::new();
    let var_bvs: Vec<Vec<i32>> = (0..num_vars).map(|_| cnf.fresh_bv(w)).collect();
    let const_bvs: Vec<Vec<i32>> = (0..num_consts).map(|_| cnf.fresh_bv(w)).collect();

    for c in &rule.conds {
        match *c {
            SideCond::NonZero(slot) | SideCond::NonNegative(slot) => {
                let Some(bits) = var_bvs.get(usize::from(slot)) else {
                    return CdclVerdict::UnsupportedOp(format!("unbound variable ?{slot}"));
                };
                if matches!(c, SideCond::NonZero(_)) {
                    cnf.assert_nonzero(bits);
                } else {
                    cnf.assert_nonneg(bits);
                }
            }
            SideCond::NoSignedWrap | SideCond::NoUnsignedWrap | SideCond::Exact
            | SideCond::InRange | SideCond::Disjoint | SideCond::TargetIsa(_)
            | SideCond::WidthAtMost(_) | SideCond::WidthAtLeast(_) => {}
        }
    }

    let lhs_bits = match bitblast_pat(&rule.lhs, &mut cnf, &var_bvs, &const_bvs, w) {
        Ok(b) => b,
        Err(e) => return CdclVerdict::UnsupportedOp(e),
    };
    let rhs_bits = match bitblast_pat(&rule.rhs, &mut cnf, &var_bvs, &const_bvs, w) {
        Ok(b) => b,
        Err(e) => return CdclVerdict::UnsupportedOp(e),
    };
    cnf.assert_neq(&lhs_bits, &rhs_bits);

    let Some(solver) = CdclSolver::new(cnf, budget.sat_conflict_limit, budget.sat_propagation_fuel) else {
        return CdclVerdict::UnsupportedOp("invalid CDCL variable count".to_owned());
    };
    match solver.solve() {
        SatSolve::InvalidTrail => CdclVerdict::UnsupportedOp("inconsistent CDCL conflict trail".to_owned()),
        SatSolve::Unsat => CdclVerdict::Unsat,
        SatSolve::BudgetExceeded => CdclVerdict::BudgetExceeded(format!(
            "CDCL reached deterministic limit (conflicts={}, props={})",
            budget.sat_conflict_limit, budget.sat_propagation_fuel
        )),
        SatSolve::Sat(model) => {
            let decode = |bv: &[i32]| -> Option<u128> {
                let mut acc = 0u128;
                for (i, &lit) in bv.iter().enumerate() {
                    if *model.get(literal_index(lit)?)? {
                        acc |= 1u128 << i;
                    }
                }
                Some(acc)
            };
            let vars = var_bvs.iter().map(|b| decode(b)).collect::<Option<Vec<_>>>();
            let consts = const_bvs.iter().map(|b| decode(b)).collect::<Option<Vec<_>>>();
            let (Some(vars), Some(consts)) = (vars, consts) else {
                return CdclVerdict::UnsupportedOp("incomplete CDCL model".to_owned());
            };
            let lhs = rule.lhs.eval(&vars, &consts, 0, width);
            let rhs = rule.rhs.eval(&vars, &consts, 0, width);
            CdclVerdict::Sat(Counterexample { width, vars, consts, lhs, rhs })
        }
    }
}

// ---------------------------------------------------------------------------
// Stage 3a (External SMT): Deterministic SMT-LIB2 (`QF_BV`) + `:rlimit`
// ---------------------------------------------------------------------------

/// Emits a complete, deterministic SMT-LIB2 (`QF_BV`) refutation query using `(set-option :rlimit <N>)`.
pub(crate) fn emit_smtlib2(rule: &RuleEntry, width: u32, rlimit: u64) -> String {
    let mut out = String::new();
    super::check_format(writeln!(out, "; Blaze superopt QF_BV search-time filter for rule `{}`", rule.name));
    out.push_str("(set-logic QF_BV)\n");
    super::check_format(writeln!(out, "(set-option :rlimit {rlimit})"));
    let num_vars = rule.lhs.max_var_slot().map_or(0, |v| usize::from(v) + 1);
    let num_consts = rule.lhs.max_const_slot().map_or(0, |c| usize::from(c) + 1);
    let mut const_preds = [ConstPred::Any; MAX_SLICE_VARS];
    rule.lhs.const_preds(&mut const_preds);

    for v in 0..num_vars {
        super::check_format(writeln!(out, "(declare-const v{v} (_ BitVec {width}))"));
    }
    for (c, &pred) in const_preds.iter().take(num_consts).enumerate() {
        super::check_format(writeln!(out, "(declare-const c{c} (_ BitVec {width}))"));
        match pred {
            ConstPred::Any => {}
            ConstPred::NonZero => {
                super::check_format(writeln!(out, "(assert (distinct c{c} (_ bv0 {width})))"));
            }
            ConstPred::IsPowerOfTwo => {
                super::check_format(writeln!(
                    out,
                    "(assert (and (distinct c{c} (_ bv0 {width})) (= (bvand c{c} (bvsub c{c} (_ bv1 {width}))) (_ bv0 {width}))))"
                ));
            }
            ConstPred::Mask => {
                super::check_format(writeln!(
                    out,
                    "(assert (and (distinct c{c} (_ bv0 {width})) (= (bvand c{c} (bvadd c{c} (_ bv1 {width}))) (_ bv0 {width}))))"
                ));
            }
            ConstPred::BitWidth => {
                super::check_format(writeln!(out, "(assert (= c{c} (_ bv{width} {width})))"));
            }
            ConstPred::LessThanWidth => {
                super::check_format(writeln!(out, "(assert (bvult c{c} (_ bv{width} {width})))"));
            }
            ConstPred::AllOnes => {
                super::check_format(writeln!(out, "(assert (= c{c} (bvnot (_ bv0 {width}))))"));
            }
            ConstPred::Exact(val) => {
                super::check_format(writeln!(out, "(assert (= c{c} (_ bv{val} {width})))"));
            }
        }
    }

    for cond in &rule.conds {
        match *cond {
            SideCond::NonZero(v) => {
                super::check_format(writeln!(out, "(assert (distinct v{v} (_ bv0 {width})))"));
            }
            SideCond::NonNegative(v) => {
                super::check_format(writeln!(out, "(assert (bvsge v{v} (_ bv0 {width})))"));
            }
            SideCond::NoSignedWrap | SideCond::NoUnsignedWrap | SideCond::Exact
            | SideCond::InRange | SideCond::Disjoint | SideCond::TargetIsa(_)
            | SideCond::WidthAtMost(_) | SideCond::WidthAtLeast(_) => {}
        }
    }

    let lhs_s = pat_to_smt(&rule.lhs, width);
    let rhs_s = pat_to_smt(&rule.rhs, width);
    super::check_format(writeln!(out, "(assert (distinct {lhs_s} {rhs_s}))"));
    out.push_str("(check-sat)\n");
    out
}

fn pat_to_smt(pat: &PatExpr, width: u32) -> String {
    match pat {
        PatExpr::Var(v) => format!("v{v}"),
        PatExpr::Const { slot, .. } => format!("c{slot}"),
        PatExpr::Lit(v) => format!("(_ bv{v} {width})"),
        PatExpr::LitAllOnes => format!("(bvnot (_ bv0 {width}))"),
        PatExpr::ConstFold { op, lhs_slot, rhs_slot } => match op {
            ConstFoldOp::Add => format!("(bvadd c{lhs_slot} c{rhs_slot})"),
            ConstFoldOp::Sub => format!("(bvsub c{lhs_slot} c{rhs_slot})"),
            ConstFoldOp::Mul => format!("(bvmul c{lhs_slot} c{rhs_slot})"),
            ConstFoldOp::And => format!("(bvand c{lhs_slot} c{rhs_slot})"),
            ConstFoldOp::Or => format!("(bvor c{lhs_slot} c{rhs_slot})"),
            ConstFoldOp::Xor => format!("(bvxor c{lhs_slot} c{rhs_slot})"),
            ConstFoldOp::Dec => format!("(bvsub c{lhs_slot} (_ bv1 {width}))"),
            ConstFoldOp::Neg => format!("(bvneg c{lhs_slot})"),
            ConstFoldOp::Not => format!("(bvnot c{lhs_slot})"),
            ConstFoldOp::Ctz => {
                // Exact bit-scan trailing-zero count in QF_BV (0..=width).
                let mut expr = format!("(_ bv{width} {width})");
                for bit in (0..width).rev() {
                    expr = format!(
                        "(ite (= ((_ extract {bit} {bit}) c{lhs_slot}) #b1) (_ bv{bit} {width}) {expr})"
                    );
                }
                expr
            }
        },
        PatExpr::Op { op, args } => {
            let a = args.first().map(|x| pat_to_smt(x, width)).unwrap_or_default();
            let b = args.get(1).map(|x| pat_to_smt(x, width)).unwrap_or_default();
            let c = args.get(2).map(|x| pat_to_smt(x, width)).unwrap_or_default();
            match op {
                SliceOp::Add => format!("(bvadd {a} {b})"),
                SliceOp::Sub => format!("(bvsub {a} {b})"),
                SliceOp::Mul => format!("(bvmul {a} {b})"),
                SliceOp::Udiv => format!("(bvudiv {a} {b})"),
                SliceOp::Sdiv => format!("(bvsdiv {a} {b})"),
                SliceOp::Urem => format!("(bvurem {a} {b})"),
                SliceOp::Srem => format!("(bvsrem {a} {b})"),
                SliceOp::And => format!("(bvand {a} {b})"),
                SliceOp::Or => format!("(bvor {a} {b})"),
                SliceOp::Xor => format!("(bvxor {a} {b})"),
                SliceOp::Shl => format!("(bvshl {a} (bvurem {b} (_ bv{width} {width})))"),
                SliceOp::Lshr => format!("(bvlshr {a} (bvurem {b} (_ bv{width} {width})))"),
                SliceOp::Ashr => format!("(bvashr {a} (bvurem {b} (_ bv{width} {width})))"),
                SliceOp::Umin => format!("(ite (bvult {a} {b}) {a} {b})"),
                SliceOp::Umax => format!("(ite (bvugt {a} {b}) {a} {b})"),
                SliceOp::Smin => format!("(ite (bvslt {a} {b}) {a} {b})"),
                SliceOp::Smax => format!("(ite (bvsgt {a} {b}) {a} {b})"),
                SliceOp::Neg => format!("(bvneg {a})"),
                SliceOp::Not => format!("(bvnot {a})"),
                SliceOp::Select => format!("(ite (= (bvand {a} (_ bv1 {width})) (_ bv1 {width})) {b} {c})"),
                SliceOp::Rotl | SliceOp::Rotr | SliceOp::Clz | SliceOp::Ctz
                | SliceOp::Popcnt | SliceOp::Bswap | SliceOp::Bitrev => format!("({} {a} {b})", op.as_str()),
            }
        }
    }
}

enum SmtRunResult {
    Unsat(u64),
    Sat(String),
    Unknown(String),
}

fn run_external_smt(cmd: &str, query: &str, work_dir: &Path) -> Result<SmtRunResult, String> {
    let tmp = blaze_script::TempDir::new("superopt-smt")
        .map_err(|e| format!("create smt temp dir: {e}"))?;
    let q_hash = hash_u64_blake3(query.as_bytes());
    let query_file = tmp.path().join(format!("query_{q_hash:016x}.smt2"));
    std::fs::write(&query_file, query)
        .map_err(|e| format!("write smt2 query {}: {e}", query_file.display()))?;
    let q_str = query_file.to_str().ok_or_else(|| format!("non-UTF-8 solver path: {query_file:?}"))?;
    let ran = blaze_script::run_within(&[cmd, q_str], work_dir, SUBPROCESS_HANG_WATCHDOG)
        .map_err(|e| format!("spawn `{cmd}`: {e}"))?;
    let Some(out) = ran else {
        return Err(format!(
            "FATAL: external solver `{cmd}` deadlocked past OS hang-watchdog (deterministic cutoff is :rlimit)"
        ));
    };
    if out.status != 0 {
        return Err(format!("solver `{cmd}` exited {}: {} {}", out.status, out.err(), out.out()));
    }
    let stdout = out.out();
    let first = stdout.trim();
    match first {
        "unsat" => {
            let mut data = Vec::from(query.as_bytes());
            data.extend_from_slice(cmd.as_bytes());
            Ok(SmtRunResult::Unsat(hash_u64_blake3(&data)))
        }
        "sat" => Ok(SmtRunResult::Sat(stdout.trim().to_owned())),
        other => Ok(SmtRunResult::Unknown(other.to_owned())),
    }
}

// ---------------------------------------------------------------------------
// Stage 3b: Zero-TCB Lean 4 `v4.35.0` Proof Obligation Emitter (`BlazeAirRules`)
// ---------------------------------------------------------------------------

/// Emits a self-contained Lean 4 `v4.35.0` proof block aligned with `BlazeLir.Semantics`
/// (`Outcome`/`Refines`) and our isolated `BlazeLir.BlazeAirRules` leaf:
/// - Fixed-width `BitVec 64` theorem using deterministic `set_option maxHeartbeats <N> in bv_decide`,
/// - Width-polymorphic `∀ {w : Nat} (v0 ... : BitVec w)` theorem obligation for LLM proof synthesis.
pub(crate) fn emit_lean4_obligation(rule: &RuleEntry, max_heartbeats: u64) -> String {
    let mut out = String::new();
    let num_vars = rule.lhs.max_var_slot().map_or(0, |v| usize::from(v) + 1);
    let num_consts = rule.lhs.max_const_slot().map_or(0, |c| usize::from(c) + 1);
    let thm_name = sanitize_lean_ident(&rule.name);

    let mut params64 = Vec::new();
    let mut params_poly = Vec::new();
    for v in 0..num_vars {
        params64.push(format!("(v{v} : BitVec 64)"));
        params_poly.push(format!("(v{v} : BitVec w)"));
    }
    for c in 0..num_consts {
        params64.push(format!("(c{c} : BitVec 64)"));
        params_poly.push(format!("(c{c} : BitVec w)"));
    }
    let lhs64 = pat_to_lean(&rule.lhs, Some(64));
    let rhs64 = pat_to_lean(&rule.rhs, Some(64));
    let lhs_poly = pat_to_lean(&rule.lhs, None);
    let rhs_poly = pat_to_lean(&rule.rhs, None);

    super::check_format(writeln!(
        out,
        "/-- Auto-emitted zero-TCB fixed-width proof obligation for `{}` (`{} => {}`). -/",
        thm_name,
        rule.lhs.format_sexpr(),
        rule.rhs.format_sexpr()
    ));
    super::check_format(writeln!(out, "set_option maxHeartbeats {max_heartbeats} in"));
    super::check_format(writeln!(
        out,
        "theorem {thm_name}_bv64 {} :",
        params64.join(" ")
    ));
    super::check_format(writeln!(
        out,
        "    BlazeLir.Refines (BlazeLir.Outcome.ok ({lhs64})) (BlazeLir.Outcome.ok ({rhs64})) := by"
    ));
    out.push_str("  intro _\n");
    out.push_str("  congr 1\n");
    out.push_str("  bv_decide\n\n");

    super::check_format(writeln!(
        out,
        "/-- Width-polymorphic obligation for LLM-assisted promotion into `BlazeLir.BlazeAirRules`:"
    ));
    super::check_format(writeln!(
        out,
        "    theorem {thm_name} {{w : Nat}} {} :",
        params_poly.join(" ")
    ));
    super::check_format(writeln!(
        out,
        "      BlazeLir.Refines (BlazeLir.Outcome.ok ({lhs_poly})) (BlazeLir.Outcome.ok ({rhs_poly}))"
    ));
    out.push_str("-/\n");
    out
}

fn sanitize_lean_ident(name: &str) -> String {
    let mut s: String = name
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect();
    if s.is_empty() || s.as_bytes().first().is_some_and(u8::is_ascii_digit) {
        s.insert_str(0, "r_");
    }
    s
}

fn pat_to_lean(pat: &PatExpr, fixed_width: Option<u32>) -> String {
    let w_str = match fixed_width {
        Some(w) => format!("{w}"),
        None => "w".to_owned(),
    };
    match pat {
        PatExpr::Var(v) => format!("v{v}"),
        PatExpr::Const { slot, .. } => format!("c{slot}"),
        PatExpr::Lit(v) => format!("BitVec.ofNat {w_str} {v}"),
        PatExpr::LitAllOnes => format!("(-BitVec.ofNat {w_str} 1)"),
        PatExpr::ConstFold { op, lhs_slot, rhs_slot } => match op {
            ConstFoldOp::Add => format!("(c{lhs_slot} + c{rhs_slot})"),
            ConstFoldOp::Sub => format!("(c{lhs_slot} - c{rhs_slot})"),
            ConstFoldOp::Mul => format!("(c{lhs_slot} * c{rhs_slot})"),
            ConstFoldOp::And => format!("(c{lhs_slot} &&& c{rhs_slot})"),
            ConstFoldOp::Or => format!("(c{lhs_slot} ||| c{rhs_slot})"),
            ConstFoldOp::Xor => format!("(c{lhs_slot} ^^^ c{rhs_slot})"),
            ConstFoldOp::Dec => format!("(c{lhs_slot} - BitVec.ofNat {w_str} 1)"),
            ConstFoldOp::Neg => format!("(-c{lhs_slot})"),
            ConstFoldOp::Not => format!("(~~~c{lhs_slot})"),
            ConstFoldOp::Ctz => format!("(BitVec.ctz c{lhs_slot})"),
        },
        PatExpr::Op { op, args } => {
            let a = args.first().map(|x| pat_to_lean(x, fixed_width)).unwrap_or_default();
            let b = args.get(1).map(|x| pat_to_lean(x, fixed_width)).unwrap_or_default();
            let c = args.get(2).map(|x| pat_to_lean(x, fixed_width)).unwrap_or_default();
            match op {
                SliceOp::Add => format!("({a} + {b})"),
                SliceOp::Sub => format!("({a} - {b})"),
                SliceOp::Mul => format!("({a} * {b})"),
                SliceOp::And => format!("({a} &&& {b})"),
                SliceOp::Or => format!("({a} ||| {b})"),
                SliceOp::Xor => format!("({a} ^^^ {b})"),
                SliceOp::Not => format!("(~~~{a})"),
                SliceOp::Neg => format!("(-{a})"),
                SliceOp::Shl => format!("({a} <<< ({b}.toNat % {w_str}))"),
                SliceOp::Lshr => format!("({a} >>> ({b}.toNat % {w_str}))"),
                SliceOp::Ashr => format!("(BitVec.sshiftRight {a} ({b}.toNat % {w_str}))"),
                SliceOp::Umin => format!("(if {a}.ult {b} then {a} else {b})"),
                SliceOp::Umax => format!("(if {b}.ult {a} then {a} else {b})"),
                SliceOp::Smin => format!("(if {a}.slt {b} then {a} else {b})"),
                SliceOp::Smax => format!("(if {b}.slt {a} then {a} else {b})"),
                SliceOp::Select => format!("(if {a}.getLsbD 0 then {b} else {c})"),
                SliceOp::Rotl | SliceOp::Rotr | SliceOp::Clz | SliceOp::Ctz
                | SliceOp::Popcnt | SliceOp::Bswap | SliceOp::Bitrev
                | SliceOp::Udiv | SliceOp::Sdiv | SliceOp::Urem | SliceOp::Srem => {
                    format!("(by fail \"unsupported operation {}\")", op.as_str())
                }
            }
        }
    }
}

fn hash_u64_blake3(data: &[u8]) -> u64 {
    let [a, b, c, d, e, f, g, h, ..] = blaze_blake3::hash(data);
    u64::from_le_bytes([a, b, c, d, e, f, g, h])
}
