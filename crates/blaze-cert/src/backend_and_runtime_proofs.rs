//! Machine-checked ARM64 backend lowering, register-allocation interference safety,
//! content-addressed store crash-recovery atomicity, and deadline-bounded scheduler zero-hang
//! liveness proofs for Blaze.
//!
//! Every positive theorem is proved with an independently fresh-verified LRAT certificate sealed
//! into a canonical `BLAZE-PCC-V1` [`crate::pcc::PccEnvelope`] and audited into a Rule-74
//! [`VerifiedArtifact`]. Every stateful safety/liveness proof is paired with a causal
//! planted-bug control that MUST be refuted with an exact concrete counterexample.
//!
//! Everything here is `#![no_std]`, `#![forbid(unsafe_code)]`, sans-IO, and explicitly allocated
//! via [`Alloc`].

use blaze_own::{AString, AVec, Alloc, format_in};

use crate::bv_lrat::{
    BvBinOp, BvBuilder, BvCmp, BvCounterexample, BvId, BvOpts, BvUnOp, BvVerdict, PredId, prove_bv,
};
use crate::coind_cegis::{
    CoindVerdict, LivenessSpec, LivenessVerdict, TransitionSystem, prove_coinductive_invariant,
    prove_liveness_rank,
};
use crate::pcc::{
    EffectManifest, VerifiedArtifact, seal_bitvec_lrat, serialize_envelope, verify_pcc_envelope,
};

// =================================================================================================
// Public Report Types
// =================================================================================================

/// Category of a machine-checked backend or runtime theorem (or causal planted-bug control).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BackendRuntimeKind {
    Arm64FlagsSoundness,
    Arm64InstructionSelection,
    RegAllocInterferenceSafety,
    StoreCrashRecoveryAtomicity,
    SchedulerZeroHangLiveness,
    PlantedBugControl,
}

/// Outcome of verifying one backend/runtime theorem or causal planted-bug control.
#[derive(Debug)]
pub struct BackendRuntimeReport<'a> {
    pub name: AString<'a>,
    pub kind: BackendRuntimeKind,
    pub passed: bool,
    pub summary: AString<'a>,
    pub verified: Option<VerifiedArtifact<'a>>,
    pub pcc_wire: Option<AString<'a>>,
    pub counterexample: Option<AString<'a>>,
}

// =================================================================================================
// Shared Bitvector & Report Helpers
// =================================================================================================

#[inline]
fn and_all(b: &mut BvBuilder<'_>, preds: &[PredId]) -> PredId {
    if preds.is_empty() {
        return b.pred_const(true);
    }
    let mut acc = preds[0];
    let mut i = 1usize;
    while i < preds.len() {
        let next = preds[i];
        acc = b.pred_and(acc, next);
        i += 1;
    }
    acc
}

fn format_counterexample<'a>(ce: &BvCounterexample<'_>, alloc: Alloc<'a>) -> AString<'a> {
    let mut out = AString::new_in(alloc);
    for (i, entry) in ce.bv_values.as_slice().iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let part = format_in!(alloc, "{}:u{}={}", entry.0.as_str(), entry.1, entry.2);
        out.push_str(part.as_str());
    }
    for entry in ce.bool_values.as_slice() {
        if !out.is_empty() {
            out.push_str(", ");
        }
        let part = format_in!(alloc, "{}:bool={}", entry.0.as_str(), entry.1);
        out.push_str(part.as_str());
    }
    if out.is_empty() {
        out.push_str("<empty counterexample>");
    }
    out
}

fn failed_report<'a>(
    name: &str,
    kind: BackendRuntimeKind,
    summary: AString<'a>,
    counterexample: Option<AString<'a>>,
    alloc: Alloc<'a>,
) -> BackendRuntimeReport<'a> {
    BackendRuntimeReport {
        name: AString::from_str_in(name, alloc),
        kind,
        passed: false,
        summary,
        verified: None,
        pcc_wire: None,
        counterexample,
    }
}

fn msb_is_set_64(b: &mut BvBuilder<'_>, x: BvId, c63: BvId, c1: BvId) -> PredId {
    let shifted = b.bv_bin(BvBinOp::LShr, x, c63);
    b.cmp(BvCmp::Eq, shifted, c1)
}

// =================================================================================================
// 1. ARM64 64-Bit SUBS NZCV Flags & Condition-Code Lowering Soundness
// =================================================================================================

/// Prove over all `2^128` pairs `(a, b) in u64 x u64` that ARM64 `SUBS Xd, Xn, Xm` hardware
/// `N, Z, C, V` flags (`AddWithCarry(a, ~b, 1)`) exactly decide all six comparison condition
/// codes (`EQ`, `NE`, `LO`, `LS`, `LT`, `LE`).
pub fn prove_arm64_subs_nzcv_flags<'a>(alloc: Alloc<'a>) -> BackendRuntimeReport<'a> {
    const NAME: &str = "backend_runtime::arm64_subs_nzcv_flags";

    let mut b = BvBuilder::new_in(alloc);
    let a = b.add_bv_var("a", 64);
    let rhs = b.add_bv_var("b", 64);

    let c0 = b.bv_const(0, 64);
    let c1 = b.bv_const(1, 64);
    let c63 = b.bv_const(63, 64);

    // Hardware `SUBS Xd, Xn, Xm`: `res = a - b` (wrapping 64-bit, equal to `a + ~b + 1 mod 2^64`).
    let res = b.bv_bin(BvBinOp::Sub, a, rhs);
    let not_b = b.bv_un(BvUnOp::Not, rhs);

    // Exact MSB predicates for `a`, `~b`, and `res`.
    let a_hi = msb_is_set_64(&mut b, a, c63, c1);
    let nb_hi = msb_is_set_64(&mut b, not_b, c63, c1);
    let res_hi = msb_is_set_64(&mut b, res, c63, c1);
    let not_res_hi = b.pred_not(res_hi);

    // N = res[63]
    let flag_n = res_hi;
    // Z = (res == 0)
    let flag_z = b.cmp(BvCmp::Eq, res, c0);
    // C = carry-out of bit 63 in `a + ~b + 1`:
    // `(a[63] & ~b[63]) | ((a[63] ^ ~b[63]) & !res[63])`
    let c_gen = b.pred_and(a_hi, nb_hi);
    let c_prop_xor = b.pred_xor(a_hi, nb_hi);
    let c_prop = b.pred_and(c_prop_xor, not_res_hi);
    let flag_c = b.pred_or(c_gen, c_prop);
    // V = signed overflow of `a - b` = `(((a ^ b) & (a ^ res)) >> 63) == 1`
    let xor_ab = b.bv_bin(BvBinOp::BitXor, a, rhs);
    let xor_ares = b.bv_bin(BvBinOp::BitXor, a, res);
    let ovf_word = b.bv_bin(BvBinOp::BitAnd, xor_ab, xor_ares);
    let flag_v = msb_is_set_64(&mut b, ovf_word, c63, c1);

    // Condition-code lowering predicates derived purely from NZCV flags.
    let not_z = b.pred_not(flag_z);
    let not_c = b.pred_not(flag_c);
    let ls_cond = b.pred_or(not_c, flag_z);
    let lt_cond = b.pred_xor(flag_n, flag_v);
    let le_cond = b.pred_or(flag_z, lt_cond);

    // Mathematical 64-bit comparison specifications.
    let spec_eq = b.cmp(BvCmp::Eq, a, rhs);
    let spec_ne = b.cmp(BvCmp::Ne, a, rhs);
    let spec_lo = b.cmp(BvCmp::Ult, a, rhs);
    let spec_ls = b.cmp(BvCmp::Ule, a, rhs);
    let spec_lt = b.cmp(BvCmp::Slt, a, rhs);
    let spec_le = b.cmp(BvCmp::Sle, a, rhs);

    // Biconditional equivalence for all six ARM64 condition codes.
    let iff_eq = b.pred_iff(flag_z, spec_eq);
    let iff_ne = b.pred_iff(not_z, spec_ne);
    let iff_lo = b.pred_iff(not_c, spec_lo);
    let iff_ls = b.pred_iff(ls_cond, spec_ls);
    let iff_lt = b.pred_iff(lt_cond, spec_lt);
    let iff_le = b.pred_iff(le_cond, spec_le);

    let goal = and_all(&mut b, &[iff_eq, iff_ne, iff_lo, iff_ls, iff_lt, iff_le]);
    b.set_goal(goal);

    let cert = match prove_bv(&b, BvOpts::default_fast(), alloc) {
        BvVerdict::Proved(c) => c,
        BvVerdict::Refuted(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            return failed_report(
                NAME,
                BackendRuntimeKind::Arm64FlagsSoundness,
                format_in!(alloc, "ARM64 SUBS NZCV flag soundness refuted: {}", ce_str.as_str()),
                Some(ce_str),
                alloc,
            );
        }
        BvVerdict::BudgetExceeded { conflicts } => {
            return failed_report(
                NAME,
                BackendRuntimeKind::Arm64FlagsSoundness,
                format_in!(alloc, "ARM64 SUBS NZCV proof exceeded budget ({conflicts} conflicts)"),
                None,
                alloc,
            );
        }
        BvVerdict::Refused { reason } => {
            return failed_report(NAME, BackendRuntimeKind::Arm64FlagsSoundness, reason, None, alloc);
        }
    };

    let manifest = EffectManifest::pure_total();
    let envelope = seal_bitvec_lrat(
        NAME,
        manifest,
        b"arm64:subs64_nzcv:EQ,NE,LO,LS,LT,LE<->u64/i64_cmp",
        b"res=a-b;N=res[63];Z=(res==0);C=(a[63]&~b[63])|((a[63]^~b[63])&!res[63]);V=((a^b)&(a^res))[63]",
        cert.cnf_text.as_str(),
        cert.lrat_text.as_str(),
        alloc,
    );
    let verified = match verify_pcc_envelope(&envelope, &manifest, alloc) {
        Ok(v) => v,
        Err(err) => {
            return failed_report(
                NAME,
                BackendRuntimeKind::Arm64FlagsSoundness,
                format_in!(alloc, "ARM64 SUBS NZCV PCC audit failed: {}", err.as_str()),
                None,
                alloc,
            );
        }
    };
    let wire = serialize_envelope(&envelope, alloc);
    let summary = format_in!(
        alloc,
        "proved ARM64 64-bit SUBS NZCV flags (EQ/NE/LO/LS/LT/LE) for all 2^128 operand pairs ({} LRAT steps, {} conflicts)",
        cert.num_proof_steps,
        cert.conflicts
    );
    BackendRuntimeReport {
        name: AString::from_str_in(NAME, alloc),
        kind: BackendRuntimeKind::Arm64FlagsSoundness,
        passed: true,
        summary,
        verified: Some(verified),
        pcc_wire: Some(wire),
        counterexample: None,
    }
}

// =================================================================================================
// 2. ARM64 64-Bit Instruction Selection & Peephole Rewrite Soundness
// =================================================================================================

/// Prove exact 64-bit ARM64 instruction selection & peephole rewrite identities:
/// - `ADD Xd, Xn, Xn == LSL Xd, Xn, #1`
/// - `(a & b) | BIC(a, b) == a` where `BIC(a, b) = a & !b`
/// - `!ORN(!a, b) == a & b` where `ORN(x, y) = x | !y` (De Morgan)
/// - `CSEL` branchless min (`ite(a <u b, a, b) <=u a && <=u b`) and max (`ite(a >u b, a, b) >=u a && >=u b`)
/// - `a - b == a + (-b)`, `SUB Xd, Xn, Xn == 0`, and `EOR Xd, Xn, Xn == 0`
pub fn prove_arm64_isel_identities<'a>(alloc: Alloc<'a>) -> BackendRuntimeReport<'a> {
    const NAME: &str = "backend_runtime::arm64_isel_identities";

    let mut b = BvBuilder::new_in(alloc);
    let a = b.add_bv_var("a", 64);
    let rhs = b.add_bv_var("b", 64);
    let c0 = b.bv_const(0, 64);
    let c1 = b.bv_const(1, 64);

    // 1. `ADD Xd, Xn, Xn == LSL Xd, Xn, #1`
    let add_aa = b.bv_bin(BvBinOp::Add, a, a);
    let lsl_a1 = b.bv_bin(BvBinOp::Shl, a, c1);
    let eq_add_lsl = b.cmp(BvCmp::Eq, add_aa, lsl_a1);

    // 2. `BIC Xd, Xn, Xm` (`a & !b`): `(a & b) | BIC(a, b) == a`
    let not_b = b.bv_un(BvUnOp::Not, rhs);
    let and_ab = b.bv_bin(BvBinOp::BitAnd, a, rhs);
    let bic_ab = b.bv_bin(BvBinOp::BitAnd, a, not_b);
    let recomb_a = b.bv_bin(BvBinOp::BitOr, and_ab, bic_ab);
    let eq_bic = b.cmp(BvCmp::Eq, recomb_a, a);

    // 3. `ORN Xd, Xn, Xm` (`x | !y`): `!ORN(!a, b) == a & b` (De Morgan)
    let not_a = b.bv_un(BvUnOp::Not, a);
    let orn_nab = b.bv_bin(BvBinOp::BitOr, not_a, not_b);
    let not_orn = b.bv_un(BvUnOp::Not, orn_nab);
    let eq_orn = b.cmp(BvCmp::Eq, not_orn, and_ab);

    // 4. `CSEL` branchless min / max bounds.
    let a_lt_b = b.cmp(BvCmp::Ult, a, rhs);
    let csel_min = b.bv_ite(a_lt_b, a, rhs);
    let min_le_a = b.cmp(BvCmp::Ule, csel_min, a);
    let min_le_b = b.cmp(BvCmp::Ule, csel_min, rhs);

    let a_gt_b = b.cmp(BvCmp::Ugt, a, rhs);
    let csel_max = b.bv_ite(a_gt_b, a, rhs);
    let max_ge_a = b.cmp(BvCmp::Uge, csel_max, a);
    let max_ge_b = b.cmp(BvCmp::Uge, csel_max, rhs);

    // 5. `NEG` + `SUB`: `a - b == a + (-b)`, `SUB Xd, Xn, Xn == 0`, `EOR Xd, Xn, Xn == 0`.
    let sub_ab = b.bv_bin(BvBinOp::Sub, a, rhs);
    let neg_b = b.bv_un(BvUnOp::Neg, rhs);
    let add_a_negb = b.bv_bin(BvBinOp::Add, a, neg_b);
    let eq_sub_neg = b.cmp(BvCmp::Eq, sub_ab, add_a_negb);

    let sub_aa = b.bv_bin(BvBinOp::Sub, a, a);
    let eq_sub_zero = b.cmp(BvCmp::Eq, sub_aa, c0);

    let eor_aa = b.bv_bin(BvBinOp::BitXor, a, a);
    let eq_eor_zero = b.cmp(BvCmp::Eq, eor_aa, c0);

    let goal = and_all(
        &mut b,
        &[
            eq_add_lsl,
            eq_bic,
            eq_orn,
            min_le_a,
            min_le_b,
            max_ge_a,
            max_ge_b,
            eq_sub_neg,
            eq_sub_zero,
            eq_eor_zero,
        ],
    );
    b.set_goal(goal);

    let cert = match prove_bv(&b, BvOpts::default_fast(), alloc) {
        BvVerdict::Proved(c) => c,
        BvVerdict::Refuted(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            return failed_report(
                NAME,
                BackendRuntimeKind::Arm64InstructionSelection,
                format_in!(alloc, "ARM64 ISEL peephole identities refuted: {}", ce_str.as_str()),
                Some(ce_str),
                alloc,
            );
        }
        BvVerdict::BudgetExceeded { conflicts } => {
            return failed_report(
                NAME,
                BackendRuntimeKind::Arm64InstructionSelection,
                format_in!(alloc, "ARM64 ISEL proof exceeded budget ({conflicts} conflicts)"),
                None,
                alloc,
            );
        }
        BvVerdict::Refused { reason } => {
            return failed_report(
                NAME,
                BackendRuntimeKind::Arm64InstructionSelection,
                reason,
                None,
                alloc,
            );
        }
    };

    let manifest = EffectManifest::pure_total();
    let envelope = seal_bitvec_lrat(
        NAME,
        manifest,
        b"arm64:isel64:ADD_LSL,BIC,ORN,CSEL_MINMAX,NEG_SUB,SUB_ZERO,EOR_ZERO",
        b"sota-a64-isel-peepholes-v1",
        cert.cnf_text.as_str(),
        cert.lrat_text.as_str(),
        alloc,
    );
    let verified = match verify_pcc_envelope(&envelope, &manifest, alloc) {
        Ok(v) => v,
        Err(err) => {
            return failed_report(
                NAME,
                BackendRuntimeKind::Arm64InstructionSelection,
                format_in!(alloc, "ARM64 ISEL PCC audit failed: {}", err.as_str()),
                None,
                alloc,
            );
        }
    };
    let wire = serialize_envelope(&envelope, alloc);
    let summary = format_in!(
        alloc,
        "proved 64-bit ARM64 ISEL identities (ADD/LSL, BIC, ORN, CSEL min/max, NEG/SUB, SUB/EOR zeroing; {} LRAT steps, {} conflicts)",
        cert.num_proof_steps,
        cert.conflicts
    );
    BackendRuntimeReport {
        name: AString::from_str_in(NAME, alloc),
        kind: BackendRuntimeKind::Arm64InstructionSelection,
        passed: true,
        summary,
        verified: Some(verified),
        pcc_wire: Some(wire),
        counterexample: None,
    }
}

// =================================================================================================
// 3. Register-Allocator Interference Safety (+ Planted Control 1)
// =================================================================================================

const REGALLOC_OP_DEF_V1: u64 = 0;
const REGALLOC_OP_DEF_V2: u64 = 1;
const REGALLOC_OP_KILL_V1: u64 = 2;
const REGALLOC_OP_KILL_V2: u64 = 3;
const REGALLOC_OP_WRITE_V1: u64 = 4;
const REGALLOC_OP_WRITE_V2: u64 = 5;

const REGALLOC_STATE_WIDTHS: [(&str, u8); 5] = [
    ("v1_live", 8),
    ("v2_live", 8),
    ("reg1", 8),
    ("reg2", 8),
    ("clobbered", 8),
];
const REGALLOC_EVENT_WIDTHS: [(&str, u8); 2] = [("op", 8), ("reg", 8)];

/// 2-virtual-register physical register-allocator interference state machine.
///
/// - State (`u8`): `v1_live` (0/1), `v2_live` (0/1), `reg1` (0..=7), `reg2` (0..=7),
///   `clobbered` (0/1).
/// - Events (`op: u8`, `reg: u8`): `0=DefV1(r)`, `1=DefV2(r)`, `2=KillV1`, `3=KillV2`,
///   `4=WriteV1`, `5=WriteV2`.
/// - When `enforce_interference == true`, defining a virtual register while the peer virtual
///   register is live forbids assigning the peer's physical register.
/// - When `enforce_interference == false` (Planted Control 1), the allocator omits the
///   interference check, allowing live register clobbering.
#[derive(Clone, Copy, Debug)]
pub struct RegAllocMachine {
    pub enforce_interference: bool,
}

impl TransitionSystem for RegAllocMachine {
    fn name(&self) -> &str {
        if self.enforce_interference {
            "backend_runtime::regalloc_interference_safety"
        } else {
            "planted::regalloc_missing_interference"
        }
    }

    fn state_widths(&self) -> &[(&str, u8)] {
        &REGALLOC_STATE_WIDTHS
    }

    fn event_widths(&self) -> &[(&str, u8)] {
        &REGALLOC_EVENT_WIDTHS
    }

    fn init(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
        let v1_live = state[0];
        let v2_live = state[1];
        let reg1 = state[2];
        let reg2 = state[3];
        let clobbered = state[4];

        let c0 = b.bv_const(0, 8);
        let p0 = b.cmp(BvCmp::Eq, v1_live, c0);
        let p1 = b.cmp(BvCmp::Eq, v2_live, c0);
        let p2 = b.cmp(BvCmp::Eq, reg1, c0);
        let p3 = b.cmp(BvCmp::Eq, reg2, c0);
        let p4 = b.cmp(BvCmp::Eq, clobbered, c0);
        and_all(b, &[p0, p1, p2, p3, p4])
    }

    fn invariant(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
        let v1_live = state[0];
        let v2_live = state[1];
        let reg1 = state[2];
        let reg2 = state[3];
        let clobbered = state[4];

        let c0 = b.bv_const(0, 8);
        let c1 = b.bv_const(1, 8);
        let c7 = b.bv_const(7, 8);

        let v1_bool = b.cmp(BvCmp::Ule, v1_live, c1);
        let v2_bool = b.cmp(BvCmp::Ule, v2_live, c1);
        let r1_valid = b.cmp(BvCmp::Ule, reg1, c7);
        let r2_valid = b.cmp(BvCmp::Ule, reg2, c7);
        let no_clobber = b.cmp(BvCmp::Eq, clobbered, c0);

        let v1_is_live = b.cmp(BvCmp::Eq, v1_live, c1);
        let v2_is_live = b.cmp(BvCmp::Eq, v2_live, c1);
        let both_live = b.pred_and(v1_is_live, v2_is_live);
        let regs_disjoint = b.cmp(BvCmp::Ne, reg1, reg2);
        let non_interference = b.pred_implies(both_live, regs_disjoint);

        and_all(b, &[v1_bool, v2_bool, r1_valid, r2_valid, no_clobber, non_interference])
    }

    fn step(
        &self,
        b: &mut BvBuilder<'_>,
        state: &[BvId],
        event: &[BvId],
        next_state: &[BvId],
    ) -> PredId {
        let v1_live = state[0];
        let v2_live = state[1];
        let reg1 = state[2];
        let reg2 = state[3];
        let clobbered = state[4];

        let op = event[0];
        let reg = event[1];

        let n_v1_live = next_state[0];
        let n_v2_live = next_state[1];
        let n_reg1 = next_state[2];
        let n_reg2 = next_state[3];
        let n_clobbered = next_state[4];

        let c0 = b.bv_const(0, 8);
        let c1 = b.bv_const(1, 8);
        let c7 = b.bv_const(7, 8);

        let op_def1 = b.bv_const(REGALLOC_OP_DEF_V1, 8);
        let op_def2 = b.bv_const(REGALLOC_OP_DEF_V2, 8);
        let op_kill1 = b.bv_const(REGALLOC_OP_KILL_V1, 8);
        let op_kill2 = b.bv_const(REGALLOC_OP_KILL_V2, 8);
        let op_write1 = b.bv_const(REGALLOC_OP_WRITE_V1, 8);
        let op_write2 = b.bv_const(REGALLOC_OP_WRITE_V2, 8);

        let is_def1 = b.cmp(BvCmp::Eq, op, op_def1);
        let is_def2 = b.cmp(BvCmp::Eq, op, op_def2);
        let is_kill1 = b.cmp(BvCmp::Eq, op, op_kill1);
        let is_kill2 = b.cmp(BvCmp::Eq, op, op_kill2);
        let is_write1 = b.cmp(BvCmp::Eq, op, op_write1);
        let is_write2 = b.cmp(BvCmp::Eq, op, op_write2);

        let r_valid = b.cmp(BvCmp::Ule, reg, c7);
        let v1_is_live = b.cmp(BvCmp::Eq, v1_live, c1);
        let v2_is_live = b.cmp(BvCmp::Eq, v2_live, c1);
        let v1_dead = b.cmp(BvCmp::Eq, v1_live, c0);
        let v2_dead = b.cmp(BvCmp::Eq, v2_live, c0);

        let r_ne_reg1 = b.cmp(BvCmp::Ne, reg, reg1);
        let r_ne_reg2 = b.cmp(BvCmp::Ne, reg, reg2);
        let r_eq_reg1 = b.cmp(BvCmp::Eq, reg, reg1);
        let r_eq_reg2 = b.cmp(BvCmp::Eq, reg, reg2);
        let reg1_eq_reg2 = b.cmp(BvCmp::Eq, reg1, reg2);

        // DefV1(r): writes `v1` into physical register `r`.
        let def1_guard = if self.enforce_interference {
            let safe_v2 = b.pred_or(v2_dead, r_ne_reg2);
            b.pred_and(r_valid, safe_v2)
        } else {
            r_valid
        };
        let fire_def1 = b.pred_and(is_def1, def1_guard);
        let def1_clobbers = b.pred_and(v2_is_live, r_eq_reg2);
        let def1_next_clob = b.bv_ite(def1_clobbers, c1, clobbered);

        // DefV2(r): writes `v2` into physical register `r`.
        let def2_guard = if self.enforce_interference {
            let safe_v1 = b.pred_or(v1_dead, r_ne_reg1);
            b.pred_and(r_valid, safe_v1)
        } else {
            r_valid
        };
        let fire_def2 = b.pred_and(is_def2, def2_guard);
        let def2_clobbers = b.pred_and(v1_is_live, r_eq_reg1);
        let def2_next_clob = b.bv_ite(def2_clobbers, c1, clobbered);

        // KillV1 / KillV2.
        let fire_kill1 = b.pred_and(is_kill1, v1_is_live);
        let fire_kill2 = b.pred_and(is_kill2, v2_is_live);

        // WriteV1 / WriteV2: sets `clobbered = 1` iff the peer virtual register is live in the
        // same physical register.
        let fire_write1 = b.pred_and(is_write1, v1_is_live);
        let write1_clobbers = b.pred_and(v2_is_live, reg1_eq_reg2);
        let write1_next_clob = b.bv_ite(write1_clobbers, c1, clobbered);

        let fire_write2 = b.pred_and(is_write2, v2_is_live);
        let write2_clobbers = b.pred_and(v1_is_live, reg1_eq_reg2);
        let write2_next_clob = b.bv_ite(write2_clobbers, c1, clobbered);

        // Fold mutually exclusive transitions (stutter if unguarded or unknown op).
        let mut exp_v1 = v1_live;
        let mut exp_v2 = v2_live;
        let mut exp_r1 = reg1;
        let mut exp_r2 = reg2;
        let mut exp_clob = clobbered;

        exp_clob = b.bv_ite(fire_write2, write2_next_clob, exp_clob);
        exp_clob = b.bv_ite(fire_write1, write1_next_clob, exp_clob);

        exp_v2 = b.bv_ite(fire_kill2, c0, exp_v2);
        exp_v1 = b.bv_ite(fire_kill1, c0, exp_v1);

        exp_v2 = b.bv_ite(fire_def2, c1, exp_v2);
        exp_r2 = b.bv_ite(fire_def2, reg, exp_r2);
        exp_clob = b.bv_ite(fire_def2, def2_next_clob, exp_clob);

        exp_v1 = b.bv_ite(fire_def1, c1, exp_v1);
        exp_r1 = b.bv_ite(fire_def1, reg, exp_r1);
        exp_clob = b.bv_ite(fire_def1, def1_next_clob, exp_clob);

        let eq_v1 = b.cmp(BvCmp::Eq, n_v1_live, exp_v1);
        let eq_v2 = b.cmp(BvCmp::Eq, n_v2_live, exp_v2);
        let eq_r1 = b.cmp(BvCmp::Eq, n_reg1, exp_r1);
        let eq_r2 = b.cmp(BvCmp::Eq, n_reg2, exp_r2);
        let eq_clob = b.cmp(BvCmp::Eq, n_clobbered, exp_clob);
        and_all(b, &[eq_v1, eq_v2, eq_r1, eq_r2, eq_clob])
    }
}

/// Coinductively prove across all traces that enforcing live-range interference guarantees zero
/// register clobbers (`clobbered == 0 && ((v1_live == 1 && v2_live == 1) => reg1 != reg2)`).
pub fn prove_regalloc_interference_safety<'a>(alloc: Alloc<'a>) -> BackendRuntimeReport<'a> {
    let sys = RegAllocMachine { enforce_interference: true };
    let name = sys.name();

    match prove_coinductive_invariant(&sys, BvOpts::default_fast(), alloc) {
        CoindVerdict::Proved { init_cert, step_cert, envelope, verified, .. } => {
            let wire = serialize_envelope(&envelope, alloc);
            let summary = format_in!(
                alloc,
                "proved coinductive regalloc non-interference & zero-clobber safety (init={} LRAT steps, step={} LRAT steps)",
                init_cert.num_proof_steps,
                step_cert.num_proof_steps
            );
            BackendRuntimeReport {
                name: AString::from_str_in(name, alloc),
                kind: BackendRuntimeKind::RegAllocInterferenceSafety,
                passed: true,
                summary,
                verified: Some(verified),
                pcc_wire: Some(wire),
                counterexample: None,
            }
        }
        CoindVerdict::InitViolated(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            failed_report(
                name,
                BackendRuntimeKind::RegAllocInterferenceSafety,
                format_in!(alloc, "regalloc init violated invariant: {}", ce_str.as_str()),
                Some(ce_str),
                alloc,
            )
        }
        CoindVerdict::StepViolated(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            failed_report(
                name,
                BackendRuntimeKind::RegAllocInterferenceSafety,
                format_in!(alloc, "regalloc step violated invariant: {}", ce_str.as_str()),
                Some(ce_str),
                alloc,
            )
        }
        CoindVerdict::BudgetExceeded { phase, conflicts } => failed_report(
            name,
            BackendRuntimeKind::RegAllocInterferenceSafety,
            format_in!(alloc, "regalloc proof exceeded budget in {phase} ({conflicts} conflicts)"),
            None,
            alloc,
        ),
        CoindVerdict::Refused { reason } => {
            failed_report(name, BackendRuntimeKind::RegAllocInterferenceSafety, reason, None, alloc)
        }
    }
}

/// Planted Control 1: disabling the interference guard (`enforce_interference = false`) MUST
/// be refuted with `CoindVerdict::StepViolated` exhibiting an exact register clobber.
pub fn verify_planted_regalloc_missing_interference<'a>(
    alloc: Alloc<'a>,
) -> BackendRuntimeReport<'a> {
    let sys = RegAllocMachine { enforce_interference: false };
    let name = sys.name();

    match prove_coinductive_invariant(&sys, BvOpts::default_fast(), alloc) {
        CoindVerdict::StepViolated(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            let summary = format_in!(
                alloc,
                "planted control caught missing regalloc interference guard via StepViolated ({})",
                ce_str.as_str()
            );
            BackendRuntimeReport {
                name: AString::from_str_in(name, alloc),
                kind: BackendRuntimeKind::PlantedBugControl,
                passed: true,
                summary,
                verified: None,
                pcc_wire: None,
                counterexample: Some(ce_str),
            }
        }
        other => failed_report(
            name,
            BackendRuntimeKind::PlantedBugControl,
            format_in!(
                alloc,
                "planted regalloc control expected CoindVerdict::StepViolated, got {other:?}"
            ),
            None,
            alloc,
        ),
    }
}

// =================================================================================================
// 4. Content-Addressed Store Crash-Recovery Atomicity (+ Planted Control 2)
// =================================================================================================

const STORE_OP_WRITE_SEG: u64 = 0;
const STORE_OP_FSYNC_SEG: u64 = 1;
const STORE_OP_FLIP_GEN: u64 = 2;
const STORE_OP_POWER_LOSS: u64 = 3;

const STORE_STATE_WIDTHS: [(&str, u8); 5] = [
    ("seg_written", 8),
    ("seg_synced", 8),
    ("gen_committed", 8),
    ("committed_valid", 8),
    ("torn_exposed", 8),
];
const STORE_EVENT_WIDTHS: [(&str, u8); 1] = [("op", 8)];

/// Content-addressed generation-flip store crash-atomicity state machine.
///
/// - State (`u8`): `seg_written` (0/1), `seg_synced` (0/1), `gen_committed` (0/1),
///   `committed_valid` (0/1), `torn_exposed` (0/1).
/// - Event (`op: u8`): `0=WriteSegment`, `1=FsyncSegment`, `2=FlipGeneration`,
///   `3=PowerLossCrash`.
/// - When `require_sync_before_flip == true`, `FlipGeneration` requires `seg_synced == 1`, so
///   no arbitrary sequence of writes, fsyncs, flips, and sudden power-loss crashes can ever
///   invalidate the committed generation or expose torn writes.
/// - When `require_sync_before_flip == false` (Planted Control 2), flipping an unsynced segment
///   invalidates `committed_valid` and exposes torn data on crash.
#[derive(Clone, Copy, Debug)]
pub struct StoreAtomicityMachine {
    pub require_sync_before_flip: bool,
}

impl TransitionSystem for StoreAtomicityMachine {
    fn name(&self) -> &str {
        if self.require_sync_before_flip {
            "backend_runtime::store_crash_recovery_atomicity"
        } else {
            "planted::store_unsynced_gen_flip"
        }
    }

    fn state_widths(&self) -> &[(&str, u8)] {
        &STORE_STATE_WIDTHS
    }

    fn event_widths(&self) -> &[(&str, u8)] {
        &STORE_EVENT_WIDTHS
    }

    fn init(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
        let seg_written = state[0];
        let seg_synced = state[1];
        let gen_committed = state[2];
        let committed_valid = state[3];
        let torn_exposed = state[4];

        let c0 = b.bv_const(0, 8);
        let c1 = b.bv_const(1, 8);

        let p0 = b.cmp(BvCmp::Eq, seg_written, c0);
        let p1 = b.cmp(BvCmp::Eq, seg_synced, c0);
        let p2 = b.cmp(BvCmp::Eq, gen_committed, c0);
        let p3 = b.cmp(BvCmp::Eq, committed_valid, c1);
        let p4 = b.cmp(BvCmp::Eq, torn_exposed, c0);
        and_all(b, &[p0, p1, p2, p3, p4])
    }

    fn invariant(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
        let seg_written = state[0];
        let seg_synced = state[1];
        let gen_committed = state[2];
        let committed_valid = state[3];
        let torn_exposed = state[4];

        let c0 = b.bv_const(0, 8);
        let c1 = b.bv_const(1, 8);

        let sw_bool = b.cmp(BvCmp::Ule, seg_written, c1);
        let ss_bool = b.cmp(BvCmp::Ule, seg_synced, c1);
        let gc_bool = b.cmp(BvCmp::Ule, gen_committed, c1);
        let ss_is_one = b.cmp(BvCmp::Eq, seg_synced, c1);
        let sw_is_one = b.cmp(BvCmp::Eq, seg_written, c1);
        let synced_implies_written = b.pred_implies(ss_is_one, sw_is_one);

        let valid_always = b.cmp(BvCmp::Eq, committed_valid, c1);
        let never_torn = b.cmp(BvCmp::Eq, torn_exposed, c0);

        and_all(b, &[sw_bool, ss_bool, gc_bool, synced_implies_written, valid_always, never_torn])
    }

    fn step(
        &self,
        b: &mut BvBuilder<'_>,
        state: &[BvId],
        event: &[BvId],
        next_state: &[BvId],
    ) -> PredId {
        let seg_written = state[0];
        let seg_synced = state[1];
        let gen_committed = state[2];
        let committed_valid = state[3];
        let torn_exposed = state[4];

        let op = event[0];

        let n_seg_written = next_state[0];
        let n_seg_synced = next_state[1];
        let n_gen_committed = next_state[2];
        let n_committed_valid = next_state[3];
        let n_torn_exposed = next_state[4];

        let c0 = b.bv_const(0, 8);
        let c1 = b.bv_const(1, 8);

        let op_write = b.bv_const(STORE_OP_WRITE_SEG, 8);
        let op_fsync = b.bv_const(STORE_OP_FSYNC_SEG, 8);
        let op_flip = b.bv_const(STORE_OP_FLIP_GEN, 8);
        let op_crash = b.bv_const(STORE_OP_POWER_LOSS, 8);

        let is_write = b.cmp(BvCmp::Eq, op, op_write);
        let is_fsync = b.cmp(BvCmp::Eq, op, op_fsync);
        let is_flip = b.cmp(BvCmp::Eq, op, op_flip);
        let is_crash = b.cmp(BvCmp::Eq, op, op_crash);

        let has_written = b.cmp(BvCmp::Eq, seg_written, c1);
        let has_synced = b.cmp(BvCmp::Eq, seg_synced, c1);
        let committed_is_invalid = b.cmp(BvCmp::Eq, committed_valid, c0);

        // Op 0 = WriteSegment: stages a fresh unsynced segment without touching committed gen.
        let fire_write = is_write;

        // Op 1 = FsyncSegment: marks staged segment durable iff `seg_written == 1`.
        let fire_fsync = b.pred_and(is_fsync, has_written);

        // Op 2 = FlipGeneration: commits staged segment; requires `seg_synced == 1` when safe.
        let flip_guard = if self.require_sync_before_flip {
            b.pred_and(has_written, has_synced)
        } else {
            has_written
        };
        let fire_flip = b.pred_and(is_flip, flip_guard);

        // Op 3 = PowerLossCrash: wipes unsynced staging writes; exposes torn data iff
        // `committed_valid == 0`.
        let fire_crash = is_crash;
        let crash_torn = b.bv_ite(committed_is_invalid, c1, torn_exposed);

        // Fold mutually exclusive transitions (stutter otherwise).
        let mut exp_sw = seg_written;
        let mut exp_ss = seg_synced;
        let mut exp_gc = gen_committed;
        let mut exp_cv = committed_valid;
        let mut exp_te = torn_exposed;

        // Op 3: PowerLossCrash
        exp_sw = b.bv_ite(fire_crash, c0, exp_sw);
        exp_ss = b.bv_ite(fire_crash, c0, exp_ss);
        exp_te = b.bv_ite(fire_crash, crash_torn, exp_te);

        // Op 2: FlipGeneration
        exp_gc = b.bv_ite(fire_flip, c1, exp_gc);
        exp_cv = b.bv_ite(fire_flip, seg_synced, exp_cv);
        exp_sw = b.bv_ite(fire_flip, c0, exp_sw);
        exp_ss = b.bv_ite(fire_flip, c0, exp_ss);

        // Op 1: FsyncSegment
        exp_ss = b.bv_ite(fire_fsync, c1, exp_ss);

        // Op 0: WriteSegment
        exp_sw = b.bv_ite(fire_write, c1, exp_sw);
        exp_ss = b.bv_ite(fire_write, c0, exp_ss);

        let eq_sw = b.cmp(BvCmp::Eq, n_seg_written, exp_sw);
        let eq_ss = b.cmp(BvCmp::Eq, n_seg_synced, exp_ss);
        let eq_gc = b.cmp(BvCmp::Eq, n_gen_committed, exp_gc);
        let eq_cv = b.cmp(BvCmp::Eq, n_committed_valid, exp_cv);
        let eq_te = b.cmp(BvCmp::Eq, n_torn_exposed, exp_te);
        and_all(b, &[eq_sw, eq_ss, eq_gc, eq_cv, eq_te])
    }
}

/// Coinductively prove across all infinite write/fsync/generation-flip/power-loss traces that
/// Blaze's fsync-before-flip store maintains `committed_valid == 1 && torn_exposed == 0`.
pub fn prove_store_crash_recovery_atomicity<'a>(alloc: Alloc<'a>) -> BackendRuntimeReport<'a> {
    let sys = StoreAtomicityMachine { require_sync_before_flip: true };
    let name = sys.name();

    match prove_coinductive_invariant(&sys, BvOpts::default_fast(), alloc) {
        CoindVerdict::Proved { init_cert, step_cert, envelope, verified, .. } => {
            let wire = serialize_envelope(&envelope, alloc);
            let summary = format_in!(
                alloc,
                "proved coinductive store crash-recovery atomicity (committed_valid==1 && torn_exposed==0; init={} LRAT steps, step={} LRAT steps)",
                init_cert.num_proof_steps,
                step_cert.num_proof_steps
            );
            BackendRuntimeReport {
                name: AString::from_str_in(name, alloc),
                kind: BackendRuntimeKind::StoreCrashRecoveryAtomicity,
                passed: true,
                summary,
                verified: Some(verified),
                pcc_wire: Some(wire),
                counterexample: None,
            }
        }
        CoindVerdict::InitViolated(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            failed_report(
                name,
                BackendRuntimeKind::StoreCrashRecoveryAtomicity,
                format_in!(alloc, "store init violated atomicity invariant: {}", ce_str.as_str()),
                Some(ce_str),
                alloc,
            )
        }
        CoindVerdict::StepViolated(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            failed_report(
                name,
                BackendRuntimeKind::StoreCrashRecoveryAtomicity,
                format_in!(alloc, "store step violated atomicity invariant: {}", ce_str.as_str()),
                Some(ce_str),
                alloc,
            )
        }
        CoindVerdict::BudgetExceeded { phase, conflicts } => failed_report(
            name,
            BackendRuntimeKind::StoreCrashRecoveryAtomicity,
            format_in!(alloc, "store atomicity proof exceeded budget in {phase} ({conflicts} conflicts)"),
            None,
            alloc,
        ),
        CoindVerdict::Refused { reason } => failed_report(
            name,
            BackendRuntimeKind::StoreCrashRecoveryAtomicity,
            reason,
            None,
            alloc,
        ),
    }
}

/// Planted Control 2: omitting the fsync barrier before generation flip
/// (`require_sync_before_flip = false`) MUST be refuted with `CoindVerdict::StepViolated`.
pub fn verify_planted_store_unsynced_gen_flip<'a>(alloc: Alloc<'a>) -> BackendRuntimeReport<'a> {
    let sys = StoreAtomicityMachine { require_sync_before_flip: false };
    let name = sys.name();

    match prove_coinductive_invariant(&sys, BvOpts::default_fast(), alloc) {
        CoindVerdict::StepViolated(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            let summary = format_in!(
                alloc,
                "planted control caught unsynced generation flip via StepViolated ({})",
                ce_str.as_str()
            );
            BackendRuntimeReport {
                name: AString::from_str_in(name, alloc),
                kind: BackendRuntimeKind::PlantedBugControl,
                passed: true,
                summary,
                verified: None,
                pcc_wire: None,
                counterexample: Some(ce_str),
            }
        }
        other => failed_report(
            name,
            BackendRuntimeKind::PlantedBugControl,
            format_in!(
                alloc,
                "planted store control expected CoindVerdict::StepViolated, got {other:?}"
            ),
            None,
            alloc,
        ),
    }
}

// =================================================================================================
// 5. Rule-18 Deadline-Bounded Scheduler Zero-Hang Liveness (+ Planted Control 3)
// =================================================================================================

const SCHED_STATE_WIDTHS: [(&str, u8); 3] = [
    ("pending", 8),
    ("ticks_left", 8),
    ("watchdog_tripped", 8),
];
const SCHED_EVENT_WIDTHS: [(&str, u8); 1] = [("work_done", 8)];

/// Blaze Rule-18 (`bounded-progress`) deadline-bounded scheduler state machine.
///
/// - State (`u8`): `pending` (0..=16), `ticks_left` (0..=16), `watchdog_tripped` (0/1).
/// - Event (`u8`): `work_done` (`1` = one task finishes during this tick; otherwise still waiting).
/// - Done: `pending == 0 || watchdog_tripped == 1` (either clean completion or typed watchdog
///   termination — never hangs).
/// - Well-founded ranking function: `rank(s) = ticks_left + (1 - watchdog_tripped)`.
/// - When `decrement_deadline == true`, every non-done step strictly decreases `rank(s)`.
/// - When `decrement_deadline == false` (Planted Control 3), an unbounded wait stalls forever
///   without decreasing `rank(s)` and MUST be caught as `LivenessVerdict::Livelock`.
#[derive(Clone, Copy, Debug)]
pub struct SchedulerMachine {
    pub decrement_deadline: bool,
}

impl TransitionSystem for SchedulerMachine {
    fn name(&self) -> &str {
        if self.decrement_deadline {
            "backend_runtime::scheduler_zero_hang_liveness"
        } else {
            "planted::scheduler_unbounded_wait_hang"
        }
    }

    fn state_widths(&self) -> &[(&str, u8)] {
        &SCHED_STATE_WIDTHS
    }

    fn event_widths(&self) -> &[(&str, u8)] {
        &SCHED_EVENT_WIDTHS
    }

    fn init(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
        let pending = state[0];
        let ticks_left = state[1];
        let watchdog_tripped = state[2];

        let c0 = b.bv_const(0, 8);
        let c16 = b.bv_const(16, 8);

        let p_bound = b.cmp(BvCmp::Ule, pending, c16);
        let t_bound = b.cmp(BvCmp::Ule, ticks_left, c16);
        let w_zero = b.cmp(BvCmp::Eq, watchdog_tripped, c0);
        and_all(b, &[p_bound, t_bound, w_zero])
    }

    fn invariant(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
        let pending = state[0];
        let ticks_left = state[1];
        let watchdog_tripped = state[2];

        let c1 = b.bv_const(1, 8);
        let c16 = b.bv_const(16, 8);

        let p_bound = b.cmp(BvCmp::Ule, pending, c16);
        let t_bound = b.cmp(BvCmp::Ule, ticks_left, c16);
        let w_bool = b.cmp(BvCmp::Ule, watchdog_tripped, c1);
        and_all(b, &[p_bound, t_bound, w_bool])
    }

    fn step(
        &self,
        b: &mut BvBuilder<'_>,
        state: &[BvId],
        event: &[BvId],
        next_state: &[BvId],
    ) -> PredId {
        let pending = state[0];
        let ticks_left = state[1];
        let watchdog_tripped = state[2];
        let work_done = event[0];

        let n_pending = next_state[0];
        let n_ticks_left = next_state[1];
        let n_watchdog = next_state[2];

        let c0 = b.bv_const(0, 8);
        let c1 = b.bv_const(1, 8);

        let is_done = self.done(b, state);
        let ticks_zero = b.cmp(BvCmp::Eq, ticks_left, c0);
        let made_progress = b.cmp(BvCmp::Eq, work_done, c1);

        let pending_minus_1 = b.bv_bin(BvBinOp::Sub, pending, c1);
        let ticks_minus_1 = b.bv_bin(BvBinOp::Sub, ticks_left, c1);

        // Active step with `ticks_left > 0`.
        let run_pending = b.bv_ite(made_progress, pending_minus_1, pending);
        let run_ticks = if self.decrement_deadline { ticks_minus_1 } else { ticks_left };
        let run_watchdog = c0;

        // Active step with `ticks_left == 0`: watchdog fires typed timeout failure.
        let active_pending = b.bv_ite(ticks_zero, pending, run_pending);
        let active_ticks = b.bv_ite(ticks_zero, c0, run_ticks);
        let active_watchdog = b.bv_ite(ticks_zero, c1, run_watchdog);

        // Terminal stutter when already done.
        let exp_pending = b.bv_ite(is_done, pending, active_pending);
        let exp_ticks = b.bv_ite(is_done, ticks_left, active_ticks);
        let exp_watchdog = b.bv_ite(is_done, watchdog_tripped, active_watchdog);

        let eq_p = b.cmp(BvCmp::Eq, n_pending, exp_pending);
        let eq_t = b.cmp(BvCmp::Eq, n_ticks_left, exp_ticks);
        let eq_w = b.cmp(BvCmp::Eq, n_watchdog, exp_watchdog);
        and_all(b, &[eq_p, eq_t, eq_w])
    }
}

impl LivenessSpec for SchedulerMachine {
    fn done(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
        let pending = state[0];
        let watchdog_tripped = state[2];
        let c0 = b.bv_const(0, 8);
        let c1 = b.bv_const(1, 8);

        let p_zero = b.cmp(BvCmp::Eq, pending, c0);
        let w_tripped = b.cmp(BvCmp::Eq, watchdog_tripped, c1);
        b.pred_or(p_zero, w_tripped)
    }

    fn rank(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> BvId {
        let ticks_left = state[1];
        let watchdog_tripped = state[2];
        let c1 = b.bv_const(1, 8);

        // `rank = ticks_left + (1 - watchdog_tripped)`:
        // - While `!done`, `watchdog_tripped == 0`, so `rank = ticks_left + 1 >= 1`.
        // - If `ticks_left > 0`, next has `ticks_left' = ticks_left - 1` => `rank' = ticks_left < rank`.
        // - If `ticks_left == 0`, next has `watchdog_tripped' = 1, ticks_left' = 0` => `rank' = 0 < 1`.
        let watchdog_budget = b.bv_bin(BvBinOp::Sub, c1, watchdog_tripped);
        b.bv_bin(BvBinOp::Add, ticks_left, watchdog_budget)
    }
}

/// Prove BOTH coinductive safety (`prove_coinductive_invariant`) AND zero-hang bounded-progress
/// liveness (`prove_liveness_rank`) for Blaze's Rule-18 deadline-bounded scheduler.
pub fn prove_scheduler_zero_hang_liveness<'a>(alloc: Alloc<'a>) -> BackendRuntimeReport<'a> {
    let sys = SchedulerMachine { decrement_deadline: true };
    let name = sys.name();
    let opts = BvOpts::default_fast();

    // Part A: Coinductive safety invariant (`pending <= 16 && ticks_left <= 16 && watchdog <= 1`).
    let (init_steps, step_steps) = match prove_coinductive_invariant(&sys, opts, alloc) {
        CoindVerdict::Proved { init_cert, step_cert, .. } => {
            (init_cert.num_proof_steps, step_cert.num_proof_steps)
        }
        CoindVerdict::InitViolated(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            return failed_report(
                name,
                BackendRuntimeKind::SchedulerZeroHangLiveness,
                format_in!(alloc, "scheduler safety init violated: {}", ce_str.as_str()),
                Some(ce_str),
                alloc,
            );
        }
        CoindVerdict::StepViolated(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            return failed_report(
                name,
                BackendRuntimeKind::SchedulerZeroHangLiveness,
                format_in!(alloc, "scheduler safety step violated: {}", ce_str.as_str()),
                Some(ce_str),
                alloc,
            );
        }
        CoindVerdict::BudgetExceeded { phase, conflicts } => {
            return failed_report(
                name,
                BackendRuntimeKind::SchedulerZeroHangLiveness,
                format_in!(
                    alloc,
                    "scheduler safety proof exceeded budget in {phase} ({conflicts} conflicts)"
                ),
                None,
                alloc,
            );
        }
        CoindVerdict::Refused { reason } => {
            return failed_report(
                name,
                BackendRuntimeKind::SchedulerZeroHangLiveness,
                reason,
                None,
                alloc,
            );
        }
    };

    // Part B: Zero-hang liveness ranking proof (`!done => rank(s') <u rank(s)`).
    match prove_liveness_rank(&sys, opts, alloc) {
        LivenessVerdict::Proved { rank_cert, envelope, verified, .. } => {
            let wire = serialize_envelope(&envelope, alloc);
            let summary = format_in!(
                alloc,
                "proved Rule-18 scheduler safety (init={init_steps}, step={step_steps} LRAT steps) and zero-hang liveness rank decrease ({} LRAT steps)",
                rank_cert.num_proof_steps
            );
            BackendRuntimeReport {
                name: AString::from_str_in(name, alloc),
                kind: BackendRuntimeKind::SchedulerZeroHangLiveness,
                passed: true,
                summary,
                verified: Some(verified),
                pcc_wire: Some(wire),
                counterexample: None,
            }
        }
        LivenessVerdict::Livelock(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            failed_report(
                name,
                BackendRuntimeKind::SchedulerZeroHangLiveness,
                format_in!(alloc, "scheduler zero-hang liveness refuted with livelock: {}", ce_str.as_str()),
                Some(ce_str),
                alloc,
            )
        }
        LivenessVerdict::BudgetExceeded { conflicts } => failed_report(
            name,
            BackendRuntimeKind::SchedulerZeroHangLiveness,
            format_in!(alloc, "scheduler liveness proof exceeded budget ({conflicts} conflicts)"),
            None,
            alloc,
        ),
        LivenessVerdict::Refused { reason } => failed_report(
            name,
            BackendRuntimeKind::SchedulerZeroHangLiveness,
            reason,
            None,
            alloc,
        ),
    }
}

/// Planted Control 3: disabling deadline countdown (`decrement_deadline = false`) MUST be refuted
/// with `LivenessVerdict::Livelock` exhibiting an unbounded-wait hang.
pub fn verify_planted_scheduler_unbounded_wait_hang<'a>(
    alloc: Alloc<'a>,
) -> BackendRuntimeReport<'a> {
    let sys = SchedulerMachine { decrement_deadline: false };
    let name = sys.name();

    match prove_liveness_rank(&sys, BvOpts::default_fast(), alloc) {
        LivenessVerdict::Livelock(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            let summary = format_in!(
                alloc,
                "planted control caught unbounded scheduler wait via Livelock ({})",
                ce_str.as_str()
            );
            BackendRuntimeReport {
                name: AString::from_str_in(name, alloc),
                kind: BackendRuntimeKind::PlantedBugControl,
                passed: true,
                summary,
                verified: None,
                pcc_wire: None,
                counterexample: Some(ce_str),
            }
        }
        other => failed_report(
            name,
            BackendRuntimeKind::PlantedBugControl,
            format_in!(
                alloc,
                "planted scheduler control expected LivenessVerdict::Livelock, got {other:?}"
            ),
            None,
            alloc,
        ),
    }
}

// =================================================================================================
// Full Backend & Runtime Proof Suite
// =================================================================================================

/// Run all 5 machine-checked backend & runtime proofs plus all 3 causal planted-bug controls,
/// returning a structured [`BackendRuntimeReport`] for each item.
pub fn verify_backend_and_runtime_suite<'a>(
    alloc: Alloc<'a>,
) -> AVec<'a, BackendRuntimeReport<'a>> {
    let mut reports = AVec::with_capacity_in(8, alloc);
    reports.push(prove_arm64_subs_nzcv_flags(alloc));
    reports.push(prove_arm64_isel_identities(alloc));
    reports.push(prove_regalloc_interference_safety(alloc));
    reports.push(prove_store_crash_recovery_atomicity(alloc));
    reports.push(prove_scheduler_zero_hang_liveness(alloc));
    reports.push(verify_planted_regalloc_missing_interference(alloc));
    reports.push(verify_planted_store_unsynced_gen_flip(alloc));
    reports.push(verify_planted_scheduler_unbounded_wait_hang(alloc));
    reports
}

// =================================================================================================
// Unit Tests
// =================================================================================================

#[cfg(test)]
mod tests {
    use blaze_own::Alloc;

    use super::{BackendRuntimeKind, verify_backend_and_runtime_suite};
    use crate::pcc::{EffectManifest, verify_pcc_wire};

    fn test_alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    #[test]
    fn backend_and_runtime_suite_all_proofs_and_controls_pass() {
        let alloc = test_alloc();
        let reports = verify_backend_and_runtime_suite(alloc);
        assert_eq!(reports.len(), 8, "expected 5 positive proofs + 3 planted controls");

        let manifest = EffectManifest::pure_total();
        let mut positive_count = 0usize;
        let mut control_count = 0usize;

        for report in reports.as_slice() {
            assert!(
                report.passed,
                "backend/runtime proof item `{}` failed: {}",
                report.name.as_str(),
                report.summary.as_str()
            );
            if report.kind == BackendRuntimeKind::PlantedBugControl {
                control_count += 1;
                assert!(
                    report.counterexample.is_some(),
                    "planted control `{}` must produce a concrete counterexample",
                    report.name.as_str()
                );
            } else {
                positive_count += 1;
                assert!(
                    report.verified.is_some(),
                    "positive proof `{}` must mint a VerifiedArtifact",
                    report.name.as_str()
                );
                let wire = report
                    .pcc_wire
                    .as_ref()
                    .expect("positive proof must carry a BLAZE-PCC-V1 wire envelope");
                let rechecked = verify_pcc_wire(wire.as_str(), &manifest, alloc)
                    .expect("BLAZE-PCC-V1 wire envelope must pass fresh zero-trust audit");
                assert_eq!(rechecked.item(), report.name.as_str());
            }
        }

        assert_eq!(positive_count, 5);
        assert_eq!(control_count, 3);
    }
}
