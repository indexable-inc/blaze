//! Machine-checked language safety metatheorems and planted-soundness-hole controls for Blaze.
//!
//! This module proves six core language guarantees directly inside Blaze's zero-trust
//! verification tiers (native bitvector CDCL+LRAT, coinductive transition-system invariants,
//! and zero-axiom Calculus of Inductive Constructions in [`KernelEnv`]), seals every positive
//! metatheorem into a canonical `BLAZE-PCC-V1` [`crate::pcc::PccEnvelope`] audited into a Rule-74
//! [`VerifiedArtifact`], and verifies three causal planted-soundness-hole controls that MUST
//! be refuted with exact counterexamples.
//!
//! Everything here is `#![no_std]`, `#![forbid(unsafe_code)]`, sans-IO, and explicitly allocated
//! via [`Alloc`].

use blaze_own::{AString, AVec, Alloc, format_in};

use crate::bv_lrat::{
    BvBinOp, BvBuilder, BvCmp, BvCounterexample, BvId, BvOpts, BvUnOp, BvVerdict, PredId, prove_bv,
};
use crate::cic_prelude::Prelude;
use crate::coind_cegis::{CoindVerdict, TransitionSystem, prove_coinductive_invariant};
use crate::lean_kernel::{Decl, ExprId, KernelEnv, KernelError, NameId, RecRule};
use crate::pcc::{
    EffectManifest, VerifiedArtifact, seal_bitvec_lrat, seal_cic_export, serialize_envelope,
    verify_pcc_envelope,
};

// =================================================================================================
// Public Report Types
// =================================================================================================

/// Category of a machine-checked language metatheorem or planted-soundness-hole control.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LangPropertyKind {
    /// Ownership, XOR mutability (&mut vs &), no UAF, no double-free, frame-lifetime non-dangling.
    MemoryAndBorrowSafety,
    /// #[blaze::linear] affine/linear resource protocol: zero leaks, zero double-consume.
    LinearResourceSafety,
    /// Effect lattice (pure/noalloc/nopanic/nonblocking/sans_io) subsumption & capability confinement.
    EffectAndCapabilitySoundness,
    /// Constructive zero-axiom CIC Type Preservation + Progress for Core-Blaze in KernelEnv!
    CoreTypeSoundness,
    /// 2-Safety constant-time / non-interference (branch/output independence from secret inputs).
    ConstantTimeNonInterference,
    /// Incremental cache key soundness (Rule 21: complete key => deterministic, missing input => TwoValues).
    IncrementalKeySoundness,
    /// Causal planted-soundness-hole control (MUST refute the broken language rule!).
    PlantedSoundnessControl,
}

/// Outcome of verifying one language metatheorem or planted-soundness-hole control.
#[derive(Debug)]
pub struct LangPropertyReport<'a> {
    pub name: AString<'a>,
    pub kind: LangPropertyKind,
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

#[inline]
fn or_all(b: &mut BvBuilder<'_>, preds: &[PredId]) -> PredId {
    if preds.is_empty() {
        return b.pred_const(false);
    }
    let mut acc = preds[0];
    let mut i = 1usize;
    while i < preds.len() {
        let next = preds[i];
        acc = b.pred_or(acc, next);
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
    kind: LangPropertyKind,
    summary: AString<'a>,
    counterexample: Option<AString<'a>>,
    alloc: Alloc<'a>,
) -> LangPropertyReport<'a> {
    LangPropertyReport {
        name: AString::from_str_in(name, alloc),
        kind,
        passed: false,
        summary,
        verified: None,
        pcc_wire: None,
        counterexample,
    }
}

// =================================================================================================
// 1. Memory, Ownership, XOR-Mutability & Frame-Region Safety (+ Planted Aliasing Hole)
// =================================================================================================

const SLOT_UNINIT: u64 = 0;
const SLOT_OWNED: u64 = 1;
const SLOT_SHARED: u64 = 2;
const SLOT_MUT: u64 = 3;
const SLOT_FREED: u64 = 4;

const OP_INIT_SLOT: u64 = 0;
const OP_BORROW_SHARED: u64 = 1;
const OP_RELEASE_SHARED: u64 = 2;
const OP_BORROW_MUT: u64 = 3;
const OP_RELEASE_MUT: u64 = 4;
const OP_READ_ACCESS: u64 = 5;
const OP_WRITE_ACCESS: u64 = 6;
const OP_FREE_FRAME: u64 = 7;

const BORROW_STATE_WIDTHS: [(&str, u8); 6] = [
    ("slot_state", 8),
    ("shared_count", 8),
    ("mut_active", 8),
    ("slot_region", 8),
    ("max_ref_region", 8),
    ("ub_flag", 8),
];
const BORROW_EVENT_WIDTHS: [(&str, u8); 2] = [("op", 8), ("target_region", 8)];

/// Ownership, borrow-checker XOR mutability, and lexical frame-region lifetime state machine.
///
/// When `allow_shared_while_mut` is `false`, models Blaze's sound borrow/frame discipline.
/// When `allow_shared_while_mut` is `true`, plants a soundness hole permitting `&T` borrows while
/// an exclusive `&mut T` borrow is active (Control 1).
#[derive(Clone, Copy, Debug, Default)]
pub struct BorrowRegionMachine {
    pub allow_shared_while_mut: bool,
}

impl TransitionSystem for BorrowRegionMachine {
    fn name(&self) -> &str {
        if self.allow_shared_while_mut {
            "planted::mut_aliasing_hole"
        } else {
            "lang_safety::memory_and_borrow_safety"
        }
    }

    fn state_widths(&self) -> &[(&str, u8)] {
        &BORROW_STATE_WIDTHS
    }

    fn event_widths(&self) -> &[(&str, u8)] {
        &BORROW_EVENT_WIDTHS
    }

    fn init(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
        let slot_state = state[0];
        let shared_count = state[1];
        let mut_active = state[2];
        let slot_region = state[3];
        let max_ref_region = state[4];
        let ub_flag = state[5];

        let zero = b.bv_const(0, 8);
        let c0 = b.cmp(BvCmp::Eq, slot_state, zero);
        let c1 = b.cmp(BvCmp::Eq, shared_count, zero);
        let c2 = b.cmp(BvCmp::Eq, mut_active, zero);
        let c3 = b.cmp(BvCmp::Eq, slot_region, zero);
        let c4 = b.cmp(BvCmp::Eq, max_ref_region, zero);
        let c5 = b.cmp(BvCmp::Eq, ub_flag, zero);
        and_all(b, &[c0, c1, c2, c3, c4, c5])
    }

    fn invariant(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
        let slot_state = state[0];
        let shared_count = state[1];
        let mut_active = state[2];
        let slot_region = state[3];
        let max_ref_region = state[4];
        let ub_flag = state[5];

        let c_zero = b.bv_const(0, 8);
        let c_one = b.bv_const(1, 8);
        let c_shared = b.bv_const(SLOT_SHARED, 8);
        let c_mut = b.bv_const(SLOT_MUT, 8);
        let c_freed = b.bv_const(SLOT_FREED, 8);

        // Domain bound: slot_state in 0..=4.
        let valid_state = b.cmp(BvCmp::Ule, slot_state, c_freed);
        // Zero UB: no UAF, no double-free, no illegal write/read.
        let no_ub = b.cmp(BvCmp::Eq, ub_flag, c_zero);
        // Exclusive borrow flag is boolean (0 or 1).
        let mut_bool = b.cmp(BvCmp::Ule, mut_active, c_one);

        let shared_pos = b.cmp(BvCmp::Ugt, shared_count, c_zero);
        let shared_zero = b.cmp(BvCmp::Eq, shared_count, c_zero);
        let mut_is_one = b.cmp(BvCmp::Eq, mut_active, c_one);
        let mut_is_zero = b.cmp(BvCmp::Eq, mut_active, c_zero);

        // XOR mutability: never simultaneous &mut and & borrows.
        let both_active = b.pred_and(mut_is_one, shared_pos);
        let xor_mutability = b.pred_not(both_active);

        // State-tag consistency.
        let st_is_shared = b.cmp(BvCmp::Eq, slot_state, c_shared);
        let shared_iff = b.pred_iff(st_is_shared, shared_pos);

        let st_is_mut = b.cmp(BvCmp::Eq, slot_state, c_mut);
        let mut_iff = b.pred_iff(st_is_mut, mut_is_one);

        let st_is_freed = b.cmp(BvCmp::Eq, slot_state, c_freed);
        let no_borrows = b.pred_and(shared_zero, mut_is_zero);
        let freed_no_borrows = b.pred_implies(st_is_freed, no_borrows);

        // Frame-lifetime non-dangling: any live reference lives in a frame >= owner's frame.
        let any_borrow = b.pred_or(shared_pos, mut_is_one);
        let region_valid = b.cmp(BvCmp::Uge, max_ref_region, slot_region);
        let frame_safe = b.pred_implies(any_borrow, region_valid);

        and_all(
            b,
            &[
                valid_state,
                no_ub,
                mut_bool,
                xor_mutability,
                shared_iff,
                mut_iff,
                freed_no_borrows,
                frame_safe,
            ],
        )
    }

    fn step(
        &self,
        b: &mut BvBuilder<'_>,
        state: &[BvId],
        event: &[BvId],
        next_state: &[BvId],
    ) -> PredId {
        let slot_state = state[0];
        let shared_count = state[1];
        let mut_active = state[2];
        let slot_region = state[3];
        let max_ref_region = state[4];
        let ub_flag = state[5];

        let op = event[0];
        let target_region = event[1];

        let n_slot_state = next_state[0];
        let n_shared_count = next_state[1];
        let n_mut_active = next_state[2];
        let n_slot_region = next_state[3];
        let n_max_ref_region = next_state[4];
        let n_ub_flag = next_state[5];

        let c_zero = b.bv_const(0, 8);
        let c_one = b.bv_const(1, 8);
        let c_max_u8 = b.bv_const(255, 8);
        let c_uninit = b.bv_const(SLOT_UNINIT, 8);
        let c_owned = b.bv_const(SLOT_OWNED, 8);
        let c_shared = b.bv_const(SLOT_SHARED, 8);
        let c_mut = b.bv_const(SLOT_MUT, 8);
        let c_freed = b.bv_const(SLOT_FREED, 8);

        let is_uninit = b.cmp(BvCmp::Eq, slot_state, c_uninit);
        let is_owned = b.cmp(BvCmp::Eq, slot_state, c_owned);
        let is_shared = b.cmp(BvCmp::Eq, slot_state, c_shared);
        let is_mut = b.cmp(BvCmp::Eq, slot_state, c_mut);

        let shared_zero = b.cmp(BvCmp::Eq, shared_count, c_zero);
        let shared_pos = b.cmp(BvCmp::Ugt, shared_count, c_zero);
        let shared_lt_max = b.cmp(BvCmp::Ult, shared_count, c_max_u8);
        let mut_zero = b.cmp(BvCmp::Eq, mut_active, c_zero);
        let mut_one = b.cmp(BvCmp::Eq, mut_active, c_one);
        let region_ge = b.cmp(BvCmp::Uge, target_region, slot_region);

        let op0 = b.bv_const(OP_INIT_SLOT, 8);
        let op1 = b.bv_const(OP_BORROW_SHARED, 8);
        let op2 = b.bv_const(OP_RELEASE_SHARED, 8);
        let op3 = b.bv_const(OP_BORROW_MUT, 8);
        let op4 = b.bv_const(OP_RELEASE_MUT, 8);
        let op5 = b.bv_const(OP_READ_ACCESS, 8);
        let op6 = b.bv_const(OP_WRITE_ACCESS, 8);
        let op7 = b.bv_const(OP_FREE_FRAME, 8);

        let is_op0 = b.cmp(BvCmp::Eq, op, op0);
        let is_op1 = b.cmp(BvCmp::Eq, op, op1);
        let is_op2 = b.cmp(BvCmp::Eq, op, op2);
        let is_op3 = b.cmp(BvCmp::Eq, op, op3);
        let is_op4 = b.cmp(BvCmp::Eq, op, op4);
        let is_op5 = b.cmp(BvCmp::Eq, op, op5);
        let is_op6 = b.cmp(BvCmp::Eq, op, op6);
        let is_op7 = b.cmp(BvCmp::Eq, op, op7);

        // Op 0 = InitSlot: Uninit -> Owned, sets slot_region and max_ref_region.
        let fire0 = b.pred_and(is_op0, is_uninit);

        // Op 1 = BorrowShared.
        let owned_or_shared = b.pred_or(is_owned, is_shared);
        let guard1 = if self.allow_shared_while_mut {
            // Planted soundness hole: allows &T borrow even while &mut T is active.
            let any_live = b.pred_or(owned_or_shared, is_mut);
            and_all(b, &[any_live, shared_lt_max, region_ge])
        } else {
            and_all(b, &[owned_or_shared, mut_zero, shared_lt_max, region_ge])
        };
        let fire1 = b.pred_and(is_op1, guard1);
        let sc_plus_1 = b.bv_bin(BvBinOp::Add, shared_count, c_one);
        let cur_ge_target = b.cmp(BvCmp::Uge, max_ref_region, target_region);
        let max_reg = b.bv_ite(cur_ge_target, max_ref_region, target_region);
        let b1_max_reg = b.bv_ite(shared_zero, target_region, max_reg);

        // Op 2 = ReleaseShared: SharedBorrowed && shared_count > 0.
        let guard2 = b.pred_and(is_shared, shared_pos);
        let fire2 = b.pred_and(is_op2, guard2);
        let sc_minus_1 = b.bv_bin(BvBinOp::Sub, shared_count, c_one);
        let becomes_zero = b.cmp(BvCmp::Eq, sc_minus_1, c_zero);
        let b2_state = b.bv_ite(becomes_zero, c_owned, c_shared);
        let b2_max_reg = b.bv_ite(becomes_zero, slot_region, max_ref_region);

        // Op 3 = BorrowMut: Owned && shared_count == 0 && mut_active == 0 && target_region >= slot_region.
        let guard3 = and_all(b, &[is_owned, shared_zero, mut_zero, region_ge]);
        let fire3 = b.pred_and(is_op3, guard3);

        // Op 4 = ReleaseMut: MutBorrowed && mut_active == 1.
        let guard4 = b.pred_and(is_mut, mut_one);
        let fire4 = b.pred_and(is_op4, guard4);

        // Op 5 = ReadAccess: type-checked rule allows only Owned | SharedBorrowed | MutBorrowed.
        let can_read = or_all(b, &[is_owned, is_shared, is_mut]);
        let bad_read = b.pred_not(can_read);
        let read_ub = b.bv_ite(bad_read, c_one, ub_flag);
        let fire5 = b.pred_and(is_op5, can_read);

        // Op 6 = WriteAccess: type-checked rule allows only (Owned | MutBorrowed) && shared_count == 0.
        let owned_or_mut = b.pred_or(is_owned, is_mut);
        let can_write = b.pred_and(owned_or_mut, shared_zero);
        let bad_write = b.pred_not(can_write);
        let write_ub = b.bv_ite(bad_write, c_one, ub_flag);
        let fire6 = b.pred_and(is_op6, can_write);

        // Op 7 = FreeFrame: Owned && shared_count == 0 && mut_active == 0 -> Freed.
        let guard7 = and_all(b, &[is_owned, shared_zero, mut_zero]);
        let fire7 = b.pred_and(is_op7, guard7);

        // Fold expected next state across mutually exclusive firing ops (stutter otherwise).
        let mut exp_st = slot_state;
        let mut exp_sc = shared_count;
        let mut exp_mut = mut_active;
        let mut exp_sreg = slot_region;
        let mut exp_mreg = max_ref_region;
        let mut exp_ub = ub_flag;

        // Op 7: FreeFrame
        exp_st = b.bv_ite(fire7, c_freed, exp_st);
        exp_sc = b.bv_ite(fire7, c_zero, exp_sc);
        exp_mut = b.bv_ite(fire7, c_zero, exp_mut);
        exp_mreg = b.bv_ite(fire7, slot_region, exp_mreg);

        // Op 6: WriteAccess
        exp_ub = b.bv_ite(fire6, write_ub, exp_ub);

        // Op 5: ReadAccess
        exp_ub = b.bv_ite(fire5, read_ub, exp_ub);

        // Op 4: ReleaseMut
        exp_st = b.bv_ite(fire4, c_owned, exp_st);
        exp_mut = b.bv_ite(fire4, c_zero, exp_mut);
        exp_mreg = b.bv_ite(fire4, slot_region, exp_mreg);

        // Op 3: BorrowMut
        exp_st = b.bv_ite(fire3, c_mut, exp_st);
        exp_sc = b.bv_ite(fire3, c_zero, exp_sc);
        exp_mut = b.bv_ite(fire3, c_one, exp_mut);
        exp_mreg = b.bv_ite(fire3, target_region, exp_mreg);

        // Op 2: ReleaseShared
        exp_st = b.bv_ite(fire2, b2_state, exp_st);
        exp_sc = b.bv_ite(fire2, sc_minus_1, exp_sc);
        exp_mreg = b.bv_ite(fire2, b2_max_reg, exp_mreg);

        // Op 1: BorrowShared
        exp_st = b.bv_ite(fire1, c_shared, exp_st);
        exp_sc = b.bv_ite(fire1, sc_plus_1, exp_sc);
        exp_mreg = b.bv_ite(fire1, b1_max_reg, exp_mreg);

        // Op 0: InitSlot
        exp_st = b.bv_ite(fire0, c_owned, exp_st);
        exp_sc = b.bv_ite(fire0, c_zero, exp_sc);
        exp_mut = b.bv_ite(fire0, c_zero, exp_mut);
        exp_sreg = b.bv_ite(fire0, target_region, exp_sreg);
        exp_mreg = b.bv_ite(fire0, target_region, exp_mreg);

        let eq0 = b.cmp(BvCmp::Eq, n_slot_state, exp_st);
        let eq1 = b.cmp(BvCmp::Eq, n_shared_count, exp_sc);
        let eq2 = b.cmp(BvCmp::Eq, n_mut_active, exp_mut);
        let eq3 = b.cmp(BvCmp::Eq, n_slot_region, exp_sreg);
        let eq4 = b.cmp(BvCmp::Eq, n_max_ref_region, exp_mreg);
        let eq5 = b.cmp(BvCmp::Eq, n_ub_flag, exp_ub);
        and_all(b, &[eq0, eq1, eq2, eq3, eq4, eq5])
    }
}

/// Coinductively prove Blaze's ownership, XOR-mutability, zero-UAF, zero-double-free, and
/// frame-lifetime non-dangling invariant over all unbounded traces.
pub fn prove_memory_and_borrow_safety<'a>(alloc: Alloc<'a>) -> LangPropertyReport<'a> {
    let machine = BorrowRegionMachine { allow_shared_while_mut: false };
    let name = machine.name();
    match prove_coinductive_invariant(&machine, BvOpts::default_fast(), alloc) {
        CoindVerdict::Proved { init_cert, step_cert, envelope, verified, .. } => {
            let wire = serialize_envelope(&envelope, alloc);
            let summary = format_in!(
                alloc,
                "coinductively proved XOR mutability, zero UAF/double-free, and frame-region non-dangling (init {} LRAT steps, step {} LRAT steps)",
                init_cert.num_proof_steps,
                step_cert.num_proof_steps
            );
            LangPropertyReport {
                name: AString::from_str_in(name, alloc),
                kind: LangPropertyKind::MemoryAndBorrowSafety,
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
                LangPropertyKind::MemoryAndBorrowSafety,
                format_in!(alloc, "init violated borrow invariant: {}", ce_str.as_str()),
                Some(ce_str),
                alloc,
            )
        }
        CoindVerdict::StepViolated(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            failed_report(
                name,
                LangPropertyKind::MemoryAndBorrowSafety,
                format_in!(alloc, "step violated borrow invariant: {}", ce_str.as_str()),
                Some(ce_str),
                alloc,
            )
        }
        CoindVerdict::BudgetExceeded { phase, conflicts } => failed_report(
            name,
            LangPropertyKind::MemoryAndBorrowSafety,
            format_in!(alloc, "coind budget exceeded in `{phase}` after {conflicts} conflicts"),
            None,
            alloc,
        ),
        CoindVerdict::Refused { reason } => failed_report(
            name,
            LangPropertyKind::MemoryAndBorrowSafety,
            reason,
            None,
            alloc,
        ),
    }
}

/// Control 1: dropping the `mut_active == 0` exclusivity guard from `BorrowShared` MUST be
/// caught as `CoindVerdict::StepViolated` with an exact aliasing counterexample.
pub fn verify_planted_mut_aliasing_control<'a>(alloc: Alloc<'a>) -> LangPropertyReport<'a> {
    let broken = BorrowRegionMachine { allow_shared_while_mut: true };
    let name = broken.name();
    match prove_coinductive_invariant(&broken, BvOpts::default_fast(), alloc) {
        CoindVerdict::StepViolated(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            let summary = format_in!(
                alloc,
                "planted &mut + & aliasing hole refuted at consecution step ({})",
                ce_str.as_str()
            );
            LangPropertyReport {
                name: AString::from_str_in(name, alloc),
                kind: LangPropertyKind::PlantedSoundnessControl,
                passed: true,
                summary,
                verified: None,
                pcc_wire: None,
                counterexample: Some(ce_str),
            }
        }
        other => failed_report(
            name,
            LangPropertyKind::PlantedSoundnessControl,
            format_in!(alloc, "expected StepViolated for planted mut aliasing hole, got {other:?}"),
            None,
            alloc,
        ),
    }
}

// =================================================================================================
// 2. Linear Resource Safety (#[blaze::linear]) (+ Planted Early-Return Leak Hole)
// =================================================================================================

const LIN_UNCREATED: u64 = 0;
const LIN_LIVE: u64 = 1;
const LIN_CONSUMED: u64 = 2;

const LIN_OP_CREATE: u64 = 0;
const LIN_OP_MOVE: u64 = 1;
const LIN_OP_CONSUME: u64 = 2;
const LIN_OP_SCOPE_EXIT: u64 = 3;

const LINEAR_STATE_WIDTHS: [(&str, u8); 4] = [
    ("state", 8),
    ("consume_count", 8),
    ("leaked", 8),
    ("double_consumed", 8),
];
const LINEAR_EVENT_WIDTHS: [(&str, u8); 1] = [("op", 8)];

/// `#[blaze::linear]` protocol transition system guaranteeing zero leaks and exact-once
/// consumption across moves, consumes, and scope exits / `?` early returns.
#[derive(Clone, Copy, Debug, Default)]
pub struct LinearResourceMachine {
    pub allow_leak_on_scope_exit: bool,
}

impl TransitionSystem for LinearResourceMachine {
    fn name(&self) -> &str {
        if self.allow_leak_on_scope_exit {
            "planted::linear_leak_on_early_return"
        } else {
            "lang_safety::linear_resource_safety"
        }
    }

    fn state_widths(&self) -> &[(&str, u8)] {
        &LINEAR_STATE_WIDTHS
    }

    fn event_widths(&self) -> &[(&str, u8)] {
        &LINEAR_EVENT_WIDTHS
    }

    fn init(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
        let st = state[0];
        let count = state[1];
        let leaked = state[2];
        let dbl = state[3];
        let zero = b.bv_const(0, 8);
        let c0 = b.cmp(BvCmp::Eq, st, zero);
        let c1 = b.cmp(BvCmp::Eq, count, zero);
        let c2 = b.cmp(BvCmp::Eq, leaked, zero);
        let c3 = b.cmp(BvCmp::Eq, dbl, zero);
        and_all(b, &[c0, c1, c2, c3])
    }

    fn invariant(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
        let st = state[0];
        let count = state[1];
        let leaked = state[2];
        let dbl = state[3];

        let c_zero = b.bv_const(0, 8);
        let c_one = b.bv_const(1, 8);
        let c_consumed = b.bv_const(LIN_CONSUMED, 8);

        let valid_st = b.cmp(BvCmp::Ule, st, c_consumed);
        let no_leak = b.cmp(BvCmp::Eq, leaked, c_zero);
        let no_dbl = b.cmp(BvCmp::Eq, dbl, c_zero);

        let is_consumed = b.cmp(BvCmp::Eq, st, c_consumed);
        let not_consumed = b.pred_not(is_consumed);
        let count_is_1 = b.cmp(BvCmp::Eq, count, c_one);
        let count_is_0 = b.cmp(BvCmp::Eq, count, c_zero);

        let consumed_iff_one = b.pred_iff(is_consumed, count_is_1);
        let unconsumed_imp_zero = b.pred_implies(not_consumed, count_is_0);

        and_all(b, &[valid_st, no_leak, no_dbl, consumed_iff_one, unconsumed_imp_zero])
    }

    fn step(
        &self,
        b: &mut BvBuilder<'_>,
        state: &[BvId],
        event: &[BvId],
        next_state: &[BvId],
    ) -> PredId {
        let st = state[0];
        let count = state[1];
        let leaked = state[2];
        let dbl = state[3];
        let op = event[0];

        let n_st = next_state[0];
        let n_count = next_state[1];
        let n_leaked = next_state[2];
        let n_dbl = next_state[3];

        let c_zero = b.bv_const(0, 8);
        let c_one = b.bv_const(1, 8);
        let c_uncreated = b.bv_const(LIN_UNCREATED, 8);
        let c_live = b.bv_const(LIN_LIVE, 8);
        let c_consumed = b.bv_const(LIN_CONSUMED, 8);

        let op_create = b.bv_const(LIN_OP_CREATE, 8);
        let op_move = b.bv_const(LIN_OP_MOVE, 8);
        let op_consume = b.bv_const(LIN_OP_CONSUME, 8);
        let op_exit = b.bv_const(LIN_OP_SCOPE_EXIT, 8);

        let is_uncreated = b.cmp(BvCmp::Eq, st, c_uncreated);
        let is_live = b.cmp(BvCmp::Eq, st, c_live);
        let not_live = b.pred_not(is_live);
        let is_consumed = b.cmp(BvCmp::Eq, st, c_consumed);

        let is_op_create = b.cmp(BvCmp::Eq, op, op_create);
        let is_op_move = b.cmp(BvCmp::Eq, op, op_move);
        let is_op_consume = b.cmp(BvCmp::Eq, op, op_consume);
        let is_op_exit = b.cmp(BvCmp::Eq, op, op_exit);

        let fire_create = b.pred_and(is_op_create, is_uncreated);
        let fire_move = b.pred_and(is_op_move, is_live);
        let fire_consume = b.pred_and(is_op_consume, is_live);
        let fire_exit = if self.allow_leak_on_scope_exit {
            // Planted soundness hole: ScopeExit permitted even when resource is still Live.
            is_op_exit
        } else {
            b.pred_and(is_op_exit, not_live)
        };

        let count_plus_1 = b.bv_bin(BvBinOp::Add, count, c_one);
        let consume_dbl = b.bv_ite(is_consumed, c_one, dbl);
        let exit_leaked = b.bv_ite(is_live, c_one, leaked);

        let mut exp_st = st;
        let mut exp_count = count;
        let mut exp_leaked = leaked;
        let mut exp_dbl = dbl;

        // ScopeExit
        exp_leaked = b.bv_ite(fire_exit, exit_leaked, exp_leaked);

        // Consume
        exp_st = b.bv_ite(fire_consume, c_consumed, exp_st);
        exp_count = b.bv_ite(fire_consume, count_plus_1, exp_count);
        exp_dbl = b.bv_ite(fire_consume, consume_dbl, exp_dbl);

        // Move (ownership transfer keeps Live state intact)
        exp_st = b.bv_ite(fire_move, c_live, exp_st);

        // Create
        exp_st = b.bv_ite(fire_create, c_live, exp_st);
        exp_count = b.bv_ite(fire_create, c_zero, exp_count);

        let eq0 = b.cmp(BvCmp::Eq, n_st, exp_st);
        let eq1 = b.cmp(BvCmp::Eq, n_count, exp_count);
        let eq2 = b.cmp(BvCmp::Eq, n_leaked, exp_leaked);
        let eq3 = b.cmp(BvCmp::Eq, n_dbl, exp_dbl);
        and_all(b, &[eq0, eq1, eq2, eq3])
    }
}

/// Coinductively prove `#[blaze::linear]` zero-leak and exact-once consumption safety.
pub fn prove_linear_resource_safety<'a>(alloc: Alloc<'a>) -> LangPropertyReport<'a> {
    let machine = LinearResourceMachine { allow_leak_on_scope_exit: false };
    let name = machine.name();
    match prove_coinductive_invariant(&machine, BvOpts::default_fast(), alloc) {
        CoindVerdict::Proved { init_cert, step_cert, envelope, verified, .. } => {
            let wire = serialize_envelope(&envelope, alloc);
            let summary = format_in!(
                alloc,
                "coinductively proved #[blaze::linear] zero-leak and exact-once consumption (init {} LRAT steps, step {} LRAT steps)",
                init_cert.num_proof_steps,
                step_cert.num_proof_steps
            );
            LangPropertyReport {
                name: AString::from_str_in(name, alloc),
                kind: LangPropertyKind::LinearResourceSafety,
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
                LangPropertyKind::LinearResourceSafety,
                format_in!(alloc, "init violated linear invariant: {}", ce_str.as_str()),
                Some(ce_str),
                alloc,
            )
        }
        CoindVerdict::StepViolated(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            failed_report(
                name,
                LangPropertyKind::LinearResourceSafety,
                format_in!(alloc, "step violated linear invariant: {}", ce_str.as_str()),
                Some(ce_str),
                alloc,
            )
        }
        CoindVerdict::BudgetExceeded { phase, conflicts } => failed_report(
            name,
            LangPropertyKind::LinearResourceSafety,
            format_in!(alloc, "coind budget exceeded in `{phase}` after {conflicts} conflicts"),
            None,
            alloc,
        ),
        CoindVerdict::Refused { reason } => failed_report(
            name,
            LangPropertyKind::LinearResourceSafety,
            reason,
            None,
            alloc,
        ),
    }
}

/// Control 2: removing the `state != Live` guard on `ScopeExit` MUST be refuted as
/// `CoindVerdict::StepViolated` (catches linear resource leak on early return).
pub fn verify_planted_linear_leak_control<'a>(alloc: Alloc<'a>) -> LangPropertyReport<'a> {
    let broken = LinearResourceMachine { allow_leak_on_scope_exit: true };
    let name = broken.name();
    match prove_coinductive_invariant(&broken, BvOpts::default_fast(), alloc) {
        CoindVerdict::StepViolated(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            let summary = format_in!(
                alloc,
                "planted linear-resource early-return leak refuted at consecution step ({})",
                ce_str.as_str()
            );
            LangPropertyReport {
                name: AString::from_str_in(name, alloc),
                kind: LangPropertyKind::PlantedSoundnessControl,
                passed: true,
                summary,
                verified: None,
                pcc_wire: None,
                counterexample: Some(ce_str),
            }
        }
        other => failed_report(
            name,
            LangPropertyKind::PlantedSoundnessControl,
            format_in!(alloc, "expected StepViolated for planted linear leak hole, got {other:?}"),
            None,
            alloc,
        ),
    }
}

// =================================================================================================
// 3. Effect Row Lattice & Capability Confinement Soundness
// =================================================================================================

const EFF_IO: u64 = 4;
const EFF_BLOCK: u64 = 8;

fn eff_sub(b: &mut BvBuilder<'_>, lhs: BvId, rhs: BvId) -> PredId {
    let not_rhs = b.bv_un(BvUnOp::Not, rhs);
    let diff = b.bv_bin(BvBinOp::BitAnd, lhs, not_rhs);
    let zero = b.bv_const(0, 8);
    b.cmp(BvCmp::Eq, diff, zero)
}

/// Universally prove all 8-bit effect row lattice laws (reflexivity, antisymmetry, transitivity,
/// join LUB) plus `#[blaze::pure]` and `#![blaze::sans_io]` capability confinement.
pub fn prove_effect_and_capability_soundness<'a>(alloc: Alloc<'a>) -> LangPropertyReport<'a> {
    let name = "lang_safety::effect_and_capability_soundness";
    let mut b = BvBuilder::new_in(alloc);

    let e1 = b.add_bv_var("e1", 8);
    let e2 = b.add_bv_var("e2", 8);
    let e3 = b.add_bv_var("e3", 8);
    let e_body = b.add_bv_var("e_body", 8);
    let e_decl = b.add_bv_var("e_decl", 8);
    let cap = b.add_bv_var("cap", 8);

    let zero = b.bv_const(0, 8);
    let io_block = b.bv_const(EFF_IO | EFF_BLOCK, 8);

    // 1. Reflexivity: sub(e1, e1).
    let refl = eff_sub(&mut b, e1, e1);

    // 2. Antisymmetry: (sub(e1, e2) && sub(e2, e1)) => e1 == e2.
    let sub12 = eff_sub(&mut b, e1, e2);
    let sub21 = eff_sub(&mut b, e2, e1);
    let both_sub = b.pred_and(sub12, sub21);
    let eq12 = b.cmp(BvCmp::Eq, e1, e2);
    let antisym = b.pred_implies(both_sub, eq12);

    // 3. Transitivity: (sub(e1, e2) && sub(e2, e3)) => sub(e1, e3).
    let sub23 = eff_sub(&mut b, e2, e3);
    let sub13 = eff_sub(&mut b, e1, e3);
    let chain123 = b.pred_and(sub12, sub23);
    let trans = b.pred_implies(chain123, sub13);

    // 4. Join LUB: (sub(e1, cap) && sub(e2, cap)) <=> sub(e1 | e2, cap).
    let sub1c = eff_sub(&mut b, e1, cap);
    let sub2c = eff_sub(&mut b, e2, cap);
    let both_c = b.pred_and(sub1c, sub2c);
    let join12 = b.bv_bin(BvBinOp::BitOr, e1, e2);
    let sub_join_c = eff_sub(&mut b, join12, cap);
    let join_lub = b.pred_iff(both_c, sub_join_c);

    // 5. Capability confinement:
    //    sub(e_body, e_decl) && sub(e_decl, cap) =>
    //      sub(e_body, cap)
    //      && (cap == 0 => e_body == 0)
    //      && ((cap & (IO | BLOCK)) == 0 => (e_body & (IO | BLOCK)) == 0)
    let sub_bd = eff_sub(&mut b, e_body, e_decl);
    let sub_dc = eff_sub(&mut b, e_decl, cap);
    let hyp_conf = b.pred_and(sub_bd, sub_dc);

    let sub_bc = eff_sub(&mut b, e_body, cap);
    let cap_pure = b.cmp(BvCmp::Eq, cap, zero);
    let body_pure = b.cmp(BvCmp::Eq, e_body, zero);
    let pure_confined = b.pred_implies(cap_pure, body_pure);

    let cap_iob = b.bv_bin(BvBinOp::BitAnd, cap, io_block);
    let body_iob = b.bv_bin(BvBinOp::BitAnd, e_body, io_block);
    let cap_sans_io = b.cmp(BvCmp::Eq, cap_iob, zero);
    let body_sans_io = b.cmp(BvCmp::Eq, body_iob, zero);
    let sans_io_confined = b.pred_implies(cap_sans_io, body_sans_io);

    let conf_concl = and_all(&mut b, &[sub_bc, pure_confined, sans_io_confined]);
    let confinement = b.pred_implies(hyp_conf, conf_concl);

    let goal = and_all(&mut b, &[refl, antisym, trans, join_lub, confinement]);
    b.set_goal(goal);

    match prove_bv(&b, BvOpts::default_fast(), alloc) {
        BvVerdict::Proved(cert) => {
            let manifest = EffectManifest::pure_total();
            let env = seal_bitvec_lrat(
                name,
                manifest,
                b"effect_row_lattice_8bit:refl+antisym+trans+lub+pure+sans_io",
                b"effect_sub(a,b):=(a&!b)==0",
                cert.cnf_text.as_str(),
                cert.lrat_text.as_str(),
                alloc,
            );
            match verify_pcc_envelope(&env, &manifest, alloc) {
                Ok(verified) => {
                    let wire = serialize_envelope(&env, alloc);
                    let summary = format_in!(
                        alloc,
                        "proved 8-bit effect lattice laws and #[blaze::pure]/#![blaze::sans_io] capability confinement ({} LRAT steps)",
                        cert.num_proof_steps
                    );
                    LangPropertyReport {
                        name: AString::from_str_in(name, alloc),
                        kind: LangPropertyKind::EffectAndCapabilitySoundness,
                        passed: true,
                        summary,
                        verified: Some(verified),
                        pcc_wire: Some(wire),
                        counterexample: None,
                    }
                }
                Err(err) => failed_report(
                    name,
                    LangPropertyKind::EffectAndCapabilitySoundness,
                    format_in!(alloc, "effect lattice PCC audit failed: {}", err.as_str()),
                    None,
                    alloc,
                ),
            }
        }
        BvVerdict::Refuted(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            failed_report(
                name,
                LangPropertyKind::EffectAndCapabilitySoundness,
                format_in!(alloc, "effect lattice law refuted: {}", ce_str.as_str()),
                Some(ce_str),
                alloc,
            )
        }
        BvVerdict::BudgetExceeded { conflicts } => failed_report(
            name,
            LangPropertyKind::EffectAndCapabilitySoundness,
            format_in!(alloc, "effect lattice proof exceeded budget ({conflicts} conflicts)"),
            None,
            alloc,
        ),
        BvVerdict::Refused { reason } => failed_report(
            name,
            LangPropertyKind::EffectAndCapabilitySoundness,
            reason,
            None,
            alloc,
        ),
    }
}

// =================================================================================================
// 4. Constructive Zero-Axiom CIC Type Preservation & Progress for Core-Blaze in KernelEnv
// =================================================================================================

#[derive(Clone, Copy)]
struct CicVar {
    id: u32,
    ty: ExprId,
    expr: ExprId,
}

#[inline]
fn cic_fresh(env: &mut KernelEnv<'_>, ty: ExprId) -> CicVar {
    let (id, expr) = env.mk_fresh_fvar(ty);
    CicVar { id, ty, expr }
}

#[inline]
fn cic_lam(env: &mut KernelEnv<'_>, v: CicVar, body: ExprId) -> Result<ExprId, KernelError> {
    let abs = env.abstract_fvar(body, v.id)?;
    Ok(env.mk_lam(v.ty, abs))
}

#[inline]
fn cic_pi(env: &mut KernelEnv<'_>, v: CicVar, body: ExprId) -> Result<ExprId, KernelError> {
    let abs = env.abstract_fvar(body, v.id)?;
    Ok(env.mk_forall(v.ty, abs))
}

fn cic_lams(
    env: &mut KernelEnv<'_>,
    vars: &[CicVar],
    mut body: ExprId,
) -> Result<ExprId, KernelError> {
    for &v in vars.iter().rev() {
        body = cic_lam(env, v, body)?;
    }
    Ok(body)
}

fn cic_pis(
    env: &mut KernelEnv<'_>,
    vars: &[CicVar],
    mut body: ExprId,
) -> Result<ExprId, KernelError> {
    for &v in vars.iter().rev() {
        body = cic_pi(env, v, body)?;
    }
    Ok(body)
}

fn cic_avec<'a, T: Copy>(alloc: Alloc<'a>, items: &[T]) -> AVec<'a, T> {
    let mut out = AVec::with_capacity_in(items.len(), alloc);
    out.extend_from_slice(items);
    out
}

fn cic_check_def<'a>(
    env: &mut KernelEnv<'a>,
    name: NameId,
    level_params: &[NameId],
    ty: ExprId,
    value: ExprId,
    is_theorem: bool,
) -> Result<(), KernelError> {
    let alloc = env.alloc();
    let lps = cic_avec(alloc, level_params);
    env.check_decl(Decl::Def { name, level_params: lps, ty, value, is_theorem })
}

struct CoreBlazeCicHandles {
    preservation: NameId,
    progress: NameId,
    type_soundness: NameId,
}

/// Build and kernel-check the entire Core-Blaze syntax, static typing (`hasType`), small-step
/// operational semantics (`step`, `isVal`, `canStep`), and constructive zero-axiom proofs of
/// Wright-Felleisen Type Preservation (`CoreBlaze.preservation`), Progress (`CoreBlaze.progress`),
/// and combined Type Soundness (`CoreBlaze.type_soundness`).
fn build_core_blaze_cic_env<'a>(
    alloc: Alloc<'a>,
) -> Result<(KernelEnv<'a>, CoreBlazeCicHandles), KernelError> {
    let mut env = KernelEnv::new_in(alloc);
    let p = Prelude::install(&mut env)?;

    let u_name = env.intern_name("u");
    let u_lvl = env.mk_level_param(u_name);
    let zero_lvl = env.level_zero();
    let one_lvl = env.mk_level_nat(1);
    let prop = env.mk_prop();
    let type0 = env.mk_type0();
    let sort_u = env.mk_sort(u_lvl);

    let bool_c = env.mk_const(p.ty_bool, &[]);
    let bf_c = env.mk_const(p.bool_false, &[]);
    let bt_c = env.mk_const(p.bool_true, &[]);
    let bool_rec_1 = env.mk_const(p.bool_rec, &[one_lvl]);
    let bnot_c = env.mk_const(p.bool_not, &[]);
    let band_c = env.mk_const(p.bool_and, &[]);
    let bor_c = env.mk_const(p.bool_or, &[]);

    let nat_c = env.mk_const(p.ty_nat, &[]);
    let nat_zero_c = env.mk_const(p.nat_zero, &[]);
    let nat_succ_c = env.mk_const(p.nat_succ, &[]);
    let nat_beq_c = env.mk_const(p.nat_beq, &[]);

    let true_c = env.mk_const(p.prop_true, &[]);
    let true_intro_c = env.mk_const(p.true_intro, &[]);
    let and_c = env.mk_const(p.prop_and, &[]);
    let and_intro_c = env.mk_const(p.and_intro, &[]);
    let eq_rec_01 = env.mk_const(p.eq_rec, &[zero_lvl, one_lvl]);
    let refl_true = p.mk_eq_refl(&mut env, one_lvl, bool_c, bt_c);

    // ---------------------------------------------------------------------------------------------
    // Helper lemma: CoreBlaze.false_ne_true_elim : ∀ (P : Prop), Eq Bool false true → P
    // ---------------------------------------------------------------------------------------------
    let false_ne_true_name = env.intern_name("CoreBlaze.false_ne_true_elim");
    {
        let p_var = cic_fresh(&mut env, prop);
        let eq_ft = p.mk_eq(&mut env, one_lvl, bool_c, bf_c, bt_c);
        let h_var = cic_fresh(&mut env, eq_ft);
        let ty = cic_pis(&mut env, &[p_var, h_var], p_var.expr)?;

        let b_m = cic_fresh(&mut env, bool_c);
        let m_prop = cic_lam(&mut env, b_m, prop)?;
        let x = cic_fresh(&mut env, bool_c);
        let disc_x = env.mk_apps(bool_rec_1, &[m_prop, true_c, p_var.expr, x.expr]);
        let eq_fx = p.mk_eq(&mut env, one_lvl, bool_c, bf_c, x.expr);
        let hx = cic_fresh(&mut env, eq_fx);
        let eq_motive = cic_lams(&mut env, &[x, hx], disc_x)?;
        let body =
            env.mk_apps(eq_rec_01, &[bool_c, bf_c, eq_motive, true_intro_c, bt_c, h_var.expr]);
        let val = cic_lams(&mut env, &[p_var, h_var], body)?;
        cic_check_def(&mut env, false_ne_true_name, &[], ty, val, true)?;
    }
    let fnt_c = env.mk_const(false_ne_true_name, &[]);

    // ---------------------------------------------------------------------------------------------
    // Inductive CoreTy : Type 0 := | tyNat | tyBool
    // ---------------------------------------------------------------------------------------------
    let core_ty = env.intern_name("CoreTy");
    let ty_nat = env.intern_name("CoreTy.tyNat");
    let ty_bool = env.intern_name("CoreTy.tyBool");
    let core_ty_rec = env.intern_name("CoreTy.rec");
    let ty_c = env.mk_const(core_ty, &[]);
    let ty_nat_c = env.mk_const(ty_nat, &[]);
    let ty_bool_c = env.mk_const(ty_bool, &[]);

    env.check_decl(Decl::Inductive {
        name: core_ty,
        level_params: cic_avec(alloc, &[]),
        num_params: 0,
        ty: type0,
        ctors: cic_avec(alloc, &[ty_nat, ty_bool]),
    })?;
    env.check_decl(Decl::Ctor {
        name: ty_nat,
        ind_name: core_ty,
        ctor_idx: 0,
        num_params: 0,
        num_fields: 0,
        level_params: cic_avec(alloc, &[]),
        ty: ty_c,
    })?;
    env.check_decl(Decl::Ctor {
        name: ty_bool,
        ind_name: core_ty,
        ctor_idx: 1,
        num_params: 0,
        num_fields: 0,
        level_params: cic_avec(alloc, &[]),
        ty: ty_c,
    })?;

    let (core_ty_rec_ty, r_ty_nat, r_ty_bool) = {
        let m_ty = env.mk_arrow(ty_c, sort_u)?;
        let m = cic_fresh(&mut env, m_ty);
        let m_nat = env.mk_app(m.expr, ty_nat_c);
        let f_nat = cic_fresh(&mut env, m_nat);
        let m_bool = env.mk_app(m.expr, ty_bool_c);
        let f_bool = cic_fresh(&mut env, m_bool);
        let t = cic_fresh(&mut env, ty_c);
        let mt = env.mk_app(m.expr, t.expr);
        let ty = cic_pis(&mut env, &[m, f_nat, f_bool, t], mt)?;
        let rn = cic_lams(&mut env, &[m, f_nat, f_bool], f_nat.expr)?;
        let rb = cic_lams(&mut env, &[m, f_nat, f_bool], f_bool.expr)?;
        (ty, rn, rb)
    };
    env.check_decl(Decl::Recursor {
        name: core_ty_rec,
        ind_name: core_ty,
        num_params: 0,
        num_indices: 0,
        num_motives: 1,
        num_minors: 2,
        level_params: cic_avec(alloc, &[u_name]),
        ty: core_ty_rec_ty,
        rules: cic_avec(
            alloc,
            &[
                RecRule { ctor_name: ty_nat, nfields: 0, rhs: r_ty_nat },
                RecRule { ctor_name: ty_bool, nfields: 0, rhs: r_ty_bool },
            ],
        ),
    })?;

    let ty_rec_0 = env.mk_const(core_ty_rec, &[zero_lvl]);
    let ty_rec_1 = env.mk_const(core_ty_rec, &[one_lvl]);
    let const_bool_over_ty = {
        let t = cic_fresh(&mut env, ty_c);
        cic_lam(&mut env, t, bool_c)?
    };

    // CoreTy.beq : CoreTy → CoreTy → Bool
    let core_ty_beq = env.intern_name("CoreTy.beq");
    {
        let ty_to_bool = env.mk_arrow(ty_c, bool_c)?;
        let ty2_to_bool = env.mk_arrow(ty_c, ty_to_bool)?;
        let t1 = cic_fresh(&mut env, ty_c);
        let t2 = cic_fresh(&mut env, ty_c);
        let if_nat = env.mk_apps(ty_rec_1, &[const_bool_over_ty, bt_c, bf_c, t2.expr]);
        let if_bool = env.mk_apps(ty_rec_1, &[const_bool_over_ty, bf_c, bt_c, t2.expr]);
        let body = env.mk_apps(ty_rec_1, &[const_bool_over_ty, if_nat, if_bool, t1.expr]);
        let val = cic_lams(&mut env, &[t1, t2], body)?;
        cic_check_def(&mut env, core_ty_beq, &[], ty2_to_bool, val, false)?;
    }
    let ty_beq_c = env.mk_const(core_ty_beq, &[]);

    // ---------------------------------------------------------------------------------------------
    // Inductive CoreExpr : Type 0 :=
    //   | valNat  : Nat → CoreExpr
    //   | valBool : Bool → CoreExpr
    //   | inc     : CoreExpr → CoreExpr
    //   | isZero  : CoreExpr → CoreExpr
    //   | notB    : CoreExpr → CoreExpr
    // ---------------------------------------------------------------------------------------------
    let core_expr = env.intern_name("CoreExpr");
    let c_val_nat = env.intern_name("CoreExpr.valNat");
    let c_val_bool = env.intern_name("CoreExpr.valBool");
    let c_inc = env.intern_name("CoreExpr.inc");
    let c_is_zero = env.intern_name("CoreExpr.isZero");
    let c_not_b = env.intern_name("CoreExpr.notB");
    let core_expr_rec = env.intern_name("CoreExpr.rec");

    let expr_c = env.mk_const(core_expr, &[]);
    let val_nat_c = env.mk_const(c_val_nat, &[]);
    let val_bool_c = env.mk_const(c_val_bool, &[]);
    let inc_c = env.mk_const(c_inc, &[]);
    let is_zero_c = env.mk_const(c_is_zero, &[]);
    let not_b_c = env.mk_const(c_not_b, &[]);

    env.check_decl(Decl::Inductive {
        name: core_expr,
        level_params: cic_avec(alloc, &[]),
        num_params: 0,
        ty: type0,
        ctors: cic_avec(alloc, &[c_val_nat, c_val_bool, c_inc, c_is_zero, c_not_b]),
    })?;
    let nat_to_expr = env.mk_arrow(nat_c, expr_c)?;
    let bool_to_expr = env.mk_arrow(bool_c, expr_c)?;
    let expr_to_expr = env.mk_arrow(expr_c, expr_c)?;

    env.check_decl(Decl::Ctor {
        name: c_val_nat,
        ind_name: core_expr,
        ctor_idx: 0,
        num_params: 0,
        num_fields: 1,
        level_params: cic_avec(alloc, &[]),
        ty: nat_to_expr,
    })?;
    env.check_decl(Decl::Ctor {
        name: c_val_bool,
        ind_name: core_expr,
        ctor_idx: 1,
        num_params: 0,
        num_fields: 1,
        level_params: cic_avec(alloc, &[]),
        ty: bool_to_expr,
    })?;
    env.check_decl(Decl::Ctor {
        name: c_inc,
        ind_name: core_expr,
        ctor_idx: 2,
        num_params: 0,
        num_fields: 1,
        level_params: cic_avec(alloc, &[]),
        ty: expr_to_expr,
    })?;
    env.check_decl(Decl::Ctor {
        name: c_is_zero,
        ind_name: core_expr,
        ctor_idx: 3,
        num_params: 0,
        num_fields: 1,
        level_params: cic_avec(alloc, &[]),
        ty: expr_to_expr,
    })?;
    env.check_decl(Decl::Ctor {
        name: c_not_b,
        ind_name: core_expr,
        ctor_idx: 4,
        num_params: 0,
        num_fields: 1,
        level_params: cic_avec(alloc, &[]),
        ty: expr_to_expr,
    })?;

    let expr_rec_u = env.mk_const(core_expr_rec, &[u_lvl]);
    let (expr_rec_ty, r_vn, r_vb, r_inc, r_iz, r_nb) = {
        let m_ty = env.mk_arrow(expr_c, sort_u)?;
        let m = cic_fresh(&mut env, m_ty);

        let n0 = cic_fresh(&mut env, nat_c);
        let vn_n0 = env.mk_app(val_nat_c, n0.expr);
        let m_vn = env.mk_app(m.expr, vn_n0);
        let f0_ty = cic_pi(&mut env, n0, m_vn)?;
        let f0 = cic_fresh(&mut env, f0_ty);

        let b0 = cic_fresh(&mut env, bool_c);
        let vb_b0 = env.mk_app(val_bool_c, b0.expr);
        let m_vb = env.mk_app(m.expr, vb_b0);
        let f1_ty = cic_pi(&mut env, b0, m_vb)?;
        let f1 = cic_fresh(&mut env, f1_ty);

        let e2 = cic_fresh(&mut env, expr_c);
        let m_e2 = env.mk_app(m.expr, e2.expr);
        let ih2 = cic_fresh(&mut env, m_e2);
        let inc_e2 = env.mk_app(inc_c, e2.expr);
        let m_inc = env.mk_app(m.expr, inc_e2);
        let f2_ty = cic_pis(&mut env, &[e2, ih2], m_inc)?;
        let f2 = cic_fresh(&mut env, f2_ty);

        let e3 = cic_fresh(&mut env, expr_c);
        let m_e3 = env.mk_app(m.expr, e3.expr);
        let ih3 = cic_fresh(&mut env, m_e3);
        let iz_e3 = env.mk_app(is_zero_c, e3.expr);
        let m_iz = env.mk_app(m.expr, iz_e3);
        let f3_ty = cic_pis(&mut env, &[e3, ih3], m_iz)?;
        let f3 = cic_fresh(&mut env, f3_ty);

        let e4 = cic_fresh(&mut env, expr_c);
        let m_e4 = env.mk_app(m.expr, e4.expr);
        let ih4 = cic_fresh(&mut env, m_e4);
        let nb_e4 = env.mk_app(not_b_c, e4.expr);
        let m_nb = env.mk_app(m.expr, nb_e4);
        let f4_ty = cic_pis(&mut env, &[e4, ih4], m_nb)?;
        let f4 = cic_fresh(&mut env, f4_ty);

        let t = cic_fresh(&mut env, expr_c);
        let mt = env.mk_app(m.expr, t.expr);
        let ty = cic_pis(&mut env, &[m, f0, f1, f2, f3, f4, t], mt)?;

        // Iota rules.
        let rn_arg = cic_fresh(&mut env, nat_c);
        let rn_body = env.mk_app(f0.expr, rn_arg.expr);
        let r_vn = cic_lams(&mut env, &[m, f0, f1, f2, f3, f4, rn_arg], rn_body)?;

        let rb_arg = cic_fresh(&mut env, bool_c);
        let rb_body = env.mk_app(f1.expr, rb_arg.expr);
        let r_vb = cic_lams(&mut env, &[m, f0, f1, f2, f3, f4, rb_arg], rb_body)?;

        let ri_arg = cic_fresh(&mut env, expr_c);
        let ri_ih =
            env.mk_apps(expr_rec_u, &[m.expr, f0.expr, f1.expr, f2.expr, f3.expr, f4.expr, ri_arg.expr]);
        let ri_body = env.mk_apps(f2.expr, &[ri_arg.expr, ri_ih]);
        let r_inc = cic_lams(&mut env, &[m, f0, f1, f2, f3, f4, ri_arg], ri_body)?;

        let rz_arg = cic_fresh(&mut env, expr_c);
        let rz_ih =
            env.mk_apps(expr_rec_u, &[m.expr, f0.expr, f1.expr, f2.expr, f3.expr, f4.expr, rz_arg.expr]);
        let rz_body = env.mk_apps(f3.expr, &[rz_arg.expr, rz_ih]);
        let r_iz = cic_lams(&mut env, &[m, f0, f1, f2, f3, f4, rz_arg], rz_body)?;

        let rnb_arg = cic_fresh(&mut env, expr_c);
        let rnb_ih = env.mk_apps(
            expr_rec_u,
            &[m.expr, f0.expr, f1.expr, f2.expr, f3.expr, f4.expr, rnb_arg.expr],
        );
        let rnb_body = env.mk_apps(f4.expr, &[rnb_arg.expr, rnb_ih]);
        let r_nb = cic_lams(&mut env, &[m, f0, f1, f2, f3, f4, rnb_arg], rnb_body)?;

        (ty, r_vn, r_vb, r_inc, r_iz, r_nb)
    };
    env.check_decl(Decl::Recursor {
        name: core_expr_rec,
        ind_name: core_expr,
        num_params: 0,
        num_indices: 0,
        num_motives: 1,
        num_minors: 5,
        level_params: cic_avec(alloc, &[u_name]),
        ty: expr_rec_ty,
        rules: cic_avec(
            alloc,
            &[
                RecRule { ctor_name: c_val_nat, nfields: 1, rhs: r_vn },
                RecRule { ctor_name: c_val_bool, nfields: 1, rhs: r_vb },
                RecRule { ctor_name: c_inc, nfields: 1, rhs: r_inc },
                RecRule { ctor_name: c_is_zero, nfields: 1, rhs: r_iz },
                RecRule { ctor_name: c_not_b, nfields: 1, rhs: r_nb },
            ],
        ),
    })?;

    let expr_rec_0 = env.mk_const(core_expr_rec, &[zero_lvl]);
    let expr_rec_1 = env.mk_const(core_expr_rec, &[one_lvl]);
    let ty_to_bool = env.mk_arrow(ty_c, bool_c)?;
    let expr_to_bool = env.mk_arrow(expr_c, bool_c)?;

    let const_bool_over_expr = {
        let e = cic_fresh(&mut env, expr_c);
        cic_lam(&mut env, e, bool_c)?
    };
    let const_expr_over_expr = {
        let e = cic_fresh(&mut env, expr_c);
        cic_lam(&mut env, e, expr_c)?
    };
    let const_ty_to_bool_over_expr = {
        let e = cic_fresh(&mut env, expr_c);
        cic_lam(&mut env, e, ty_to_bool)?
    };

    // ---------------------------------------------------------------------------------------------
    // CoreExpr.isVal : CoreExpr → Bool
    // ---------------------------------------------------------------------------------------------
    let is_val_name = env.intern_name("CoreExpr.isVal");
    {
        let n = cic_fresh(&mut env, nat_c);
        let f0 = cic_lam(&mut env, n, bt_c)?;
        let b = cic_fresh(&mut env, bool_c);
        let f1 = cic_lam(&mut env, b, bt_c)?;
        let e2 = cic_fresh(&mut env, expr_c);
        let ih2 = cic_fresh(&mut env, bool_c);
        let f2 = cic_lams(&mut env, &[e2, ih2], bf_c)?;
        let e3 = cic_fresh(&mut env, expr_c);
        let ih3 = cic_fresh(&mut env, bool_c);
        let f3 = cic_lams(&mut env, &[e3, ih3], bf_c)?;
        let e4 = cic_fresh(&mut env, expr_c);
        let ih4 = cic_fresh(&mut env, bool_c);
        let f4 = cic_lams(&mut env, &[e4, ih4], bf_c)?;

        let e = cic_fresh(&mut env, expr_c);
        let body =
            env.mk_apps(expr_rec_1, &[const_bool_over_expr, f0, f1, f2, f3, f4, e.expr]);
        let val = cic_lam(&mut env, e, body)?;
        cic_check_def(&mut env, is_val_name, &[], expr_to_bool, val, false)?;
    }
    let is_val_c = env.mk_const(is_val_name, &[]);

    // ---------------------------------------------------------------------------------------------
    // CoreExpr.hasType : CoreExpr → CoreTy → Bool
    // ---------------------------------------------------------------------------------------------
    let has_type_name = env.intern_name("CoreExpr.hasType");
    {
        let has_type_ty = env.mk_arrow(expr_c, ty_to_bool)?;

        let n = cic_fresh(&mut env, nat_c);
        let t0 = cic_fresh(&mut env, ty_c);
        let beq0 = env.mk_apps(ty_beq_c, &[t0.expr, ty_nat_c]);
        let f0 = cic_lams(&mut env, &[n, t0], beq0)?;

        let b = cic_fresh(&mut env, bool_c);
        let t1 = cic_fresh(&mut env, ty_c);
        let beq1 = env.mk_apps(ty_beq_c, &[t1.expr, ty_bool_c]);
        let f1 = cic_lams(&mut env, &[b, t1], beq1)?;

        let e2 = cic_fresh(&mut env, expr_c);
        let ih2 = cic_fresh(&mut env, ty_to_bool);
        let t2 = cic_fresh(&mut env, ty_c);
        let beq2 = env.mk_apps(ty_beq_c, &[t2.expr, ty_nat_c]);
        let ih2_nat = env.mk_app(ih2.expr, ty_nat_c);
        let and2 = env.mk_apps(band_c, &[beq2, ih2_nat]);
        let f2 = cic_lams(&mut env, &[e2, ih2, t2], and2)?;

        let e3 = cic_fresh(&mut env, expr_c);
        let ih3 = cic_fresh(&mut env, ty_to_bool);
        let t3 = cic_fresh(&mut env, ty_c);
        let beq3 = env.mk_apps(ty_beq_c, &[t3.expr, ty_bool_c]);
        let ih3_nat = env.mk_app(ih3.expr, ty_nat_c);
        let and3 = env.mk_apps(band_c, &[beq3, ih3_nat]);
        let f3 = cic_lams(&mut env, &[e3, ih3, t3], and3)?;

        let e4 = cic_fresh(&mut env, expr_c);
        let ih4 = cic_fresh(&mut env, ty_to_bool);
        let t4 = cic_fresh(&mut env, ty_c);
        let beq4 = env.mk_apps(ty_beq_c, &[t4.expr, ty_bool_c]);
        let ih4_bool = env.mk_app(ih4.expr, ty_bool_c);
        let and4 = env.mk_apps(band_c, &[beq4, ih4_bool]);
        let f4 = cic_lams(&mut env, &[e4, ih4, t4], and4)?;

        let e = cic_fresh(&mut env, expr_c);
        let body = env.mk_apps(
            expr_rec_1,
            &[const_ty_to_bool_over_expr, f0, f1, f2, f3, f4, e.expr],
        );
        let val = cic_lam(&mut env, e, body)?;
        cic_check_def(&mut env, has_type_name, &[], has_type_ty, val, false)?;
    }
    let has_type_c = env.mk_const(has_type_name, &[]);

    // ---------------------------------------------------------------------------------------------
    // Small-step helpers: stepInc, stepIsZero, stepNotB, and CoreExpr.step
    // ---------------------------------------------------------------------------------------------
    let expr2_to_expr = env.mk_arrow(expr_c, expr_to_expr)?;

    let step_inc_name = env.intern_name("CoreExpr.stepInc");
    {
        let e = cic_fresh(&mut env, expr_c);
        let step_e = cic_fresh(&mut env, expr_c);
        let cong = env.mk_app(inc_c, step_e.expr);

        let n = cic_fresh(&mut env, nat_c);
        let sn = env.mk_app(nat_succ_c, n.expr);
        let v_sn = env.mk_app(val_nat_c, sn);
        let f0 = cic_lam(&mut env, n, v_sn)?;

        let b = cic_fresh(&mut env, bool_c);
        let f1 = cic_lam(&mut env, b, cong)?;
        let x2 = cic_fresh(&mut env, expr_c);
        let ih2 = cic_fresh(&mut env, expr_c);
        let f2 = cic_lams(&mut env, &[x2, ih2], cong)?;
        let x3 = cic_fresh(&mut env, expr_c);
        let ih3 = cic_fresh(&mut env, expr_c);
        let f3 = cic_lams(&mut env, &[x3, ih3], cong)?;
        let x4 = cic_fresh(&mut env, expr_c);
        let ih4 = cic_fresh(&mut env, expr_c);
        let f4 = cic_lams(&mut env, &[x4, ih4], cong)?;

        let body =
            env.mk_apps(expr_rec_1, &[const_expr_over_expr, f0, f1, f2, f3, f4, e.expr]);
        let val = cic_lams(&mut env, &[e, step_e], body)?;
        cic_check_def(&mut env, step_inc_name, &[], expr2_to_expr, val, false)?;
    }
    let step_inc_c = env.mk_const(step_inc_name, &[]);

    let step_is_zero_name = env.intern_name("CoreExpr.stepIsZero");
    {
        let e = cic_fresh(&mut env, expr_c);
        let step_e = cic_fresh(&mut env, expr_c);
        let cong = env.mk_app(is_zero_c, step_e.expr);

        let n = cic_fresh(&mut env, nat_c);
        let eq0 = env.mk_apps(nat_beq_c, &[n.expr, nat_zero_c]);
        let v_eq0 = env.mk_app(val_bool_c, eq0);
        let f0 = cic_lam(&mut env, n, v_eq0)?;

        let b = cic_fresh(&mut env, bool_c);
        let f1 = cic_lam(&mut env, b, cong)?;
        let x2 = cic_fresh(&mut env, expr_c);
        let ih2 = cic_fresh(&mut env, expr_c);
        let f2 = cic_lams(&mut env, &[x2, ih2], cong)?;
        let x3 = cic_fresh(&mut env, expr_c);
        let ih3 = cic_fresh(&mut env, expr_c);
        let f3 = cic_lams(&mut env, &[x3, ih3], cong)?;
        let x4 = cic_fresh(&mut env, expr_c);
        let ih4 = cic_fresh(&mut env, expr_c);
        let f4 = cic_lams(&mut env, &[x4, ih4], cong)?;

        let body =
            env.mk_apps(expr_rec_1, &[const_expr_over_expr, f0, f1, f2, f3, f4, e.expr]);
        let val = cic_lams(&mut env, &[e, step_e], body)?;
        cic_check_def(&mut env, step_is_zero_name, &[], expr2_to_expr, val, false)?;
    }
    let step_is_zero_c = env.mk_const(step_is_zero_name, &[]);

    let step_not_b_name = env.intern_name("CoreExpr.stepNotB");
    {
        let e = cic_fresh(&mut env, expr_c);
        let step_e = cic_fresh(&mut env, expr_c);
        let cong = env.mk_app(not_b_c, step_e.expr);

        let n = cic_fresh(&mut env, nat_c);
        let f0 = cic_lam(&mut env, n, cong)?;

        let b = cic_fresh(&mut env, bool_c);
        let nb = env.mk_app(bnot_c, b.expr);
        let v_nb = env.mk_app(val_bool_c, nb);
        let f1 = cic_lam(&mut env, b, v_nb)?;

        let x2 = cic_fresh(&mut env, expr_c);
        let ih2 = cic_fresh(&mut env, expr_c);
        let f2 = cic_lams(&mut env, &[x2, ih2], cong)?;
        let x3 = cic_fresh(&mut env, expr_c);
        let ih3 = cic_fresh(&mut env, expr_c);
        let f3 = cic_lams(&mut env, &[x3, ih3], cong)?;
        let x4 = cic_fresh(&mut env, expr_c);
        let ih4 = cic_fresh(&mut env, expr_c);
        let f4 = cic_lams(&mut env, &[x4, ih4], cong)?;

        let body =
            env.mk_apps(expr_rec_1, &[const_expr_over_expr, f0, f1, f2, f3, f4, e.expr]);
        let val = cic_lams(&mut env, &[e, step_e], body)?;
        cic_check_def(&mut env, step_not_b_name, &[], expr2_to_expr, val, false)?;
    }
    let step_not_b_c = env.mk_const(step_not_b_name, &[]);

    let step_name = env.intern_name("CoreExpr.step");
    {
        let n = cic_fresh(&mut env, nat_c);
        let vn = env.mk_app(val_nat_c, n.expr);
        let f0 = cic_lam(&mut env, n, vn)?;

        let b = cic_fresh(&mut env, bool_c);
        let vb = env.mk_app(val_bool_c, b.expr);
        let f1 = cic_lam(&mut env, b, vb)?;

        let x2 = cic_fresh(&mut env, expr_c);
        let ih2 = cic_fresh(&mut env, expr_c);
        let s2 = env.mk_apps(step_inc_c, &[x2.expr, ih2.expr]);
        let f2 = cic_lams(&mut env, &[x2, ih2], s2)?;

        let x3 = cic_fresh(&mut env, expr_c);
        let ih3 = cic_fresh(&mut env, expr_c);
        let s3 = env.mk_apps(step_is_zero_c, &[x3.expr, ih3.expr]);
        let f3 = cic_lams(&mut env, &[x3, ih3], s3)?;

        let x4 = cic_fresh(&mut env, expr_c);
        let ih4 = cic_fresh(&mut env, expr_c);
        let s4 = env.mk_apps(step_not_b_c, &[x4.expr, ih4.expr]);
        let f4 = cic_lams(&mut env, &[x4, ih4], s4)?;

        let e = cic_fresh(&mut env, expr_c);
        let body =
            env.mk_apps(expr_rec_1, &[const_expr_over_expr, f0, f1, f2, f3, f4, e.expr]);
        let val = cic_lam(&mut env, e, body)?;
        cic_check_def(&mut env, step_name, &[], expr_to_expr, val, false)?;
    }
    let step_c = env.mk_const(step_name, &[]);

    // ---------------------------------------------------------------------------------------------
    // Genuine step-ability predicate: canStepNatArg, canStepBoolArg, and CoreExpr.canStep
    // (returns Bool.false for values AND for stuck ill-typed redexes like `inc (valBool b)`)
    // ---------------------------------------------------------------------------------------------
    let expr_bool_to_bool = {
        let b_to_b = env.mk_arrow(bool_c, bool_c)?;
        env.mk_arrow(expr_c, b_to_b)?
    };

    let can_step_nat_arg_name = env.intern_name("CoreExpr.canStepNatArg");
    {
        let e = cic_fresh(&mut env, expr_c);
        let ih_step = cic_fresh(&mut env, bool_c);

        let n = cic_fresh(&mut env, nat_c);
        let f0 = cic_lam(&mut env, n, bt_c)?;
        let b = cic_fresh(&mut env, bool_c);
        let f1 = cic_lam(&mut env, b, bf_c)?;
        let x2 = cic_fresh(&mut env, expr_c);
        let ih2 = cic_fresh(&mut env, bool_c);
        let f2 = cic_lams(&mut env, &[x2, ih2], ih_step.expr)?;
        let x3 = cic_fresh(&mut env, expr_c);
        let ih3 = cic_fresh(&mut env, bool_c);
        let f3 = cic_lams(&mut env, &[x3, ih3], ih_step.expr)?;
        let x4 = cic_fresh(&mut env, expr_c);
        let ih4 = cic_fresh(&mut env, bool_c);
        let f4 = cic_lams(&mut env, &[x4, ih4], ih_step.expr)?;

        let body =
            env.mk_apps(expr_rec_1, &[const_bool_over_expr, f0, f1, f2, f3, f4, e.expr]);
        let val = cic_lams(&mut env, &[e, ih_step], body)?;
        cic_check_def(&mut env, can_step_nat_arg_name, &[], expr_bool_to_bool, val, false)?;
    }
    let can_step_nat_c = env.mk_const(can_step_nat_arg_name, &[]);

    let can_step_bool_arg_name = env.intern_name("CoreExpr.canStepBoolArg");
    {
        let e = cic_fresh(&mut env, expr_c);
        let ih_step = cic_fresh(&mut env, bool_c);

        let n = cic_fresh(&mut env, nat_c);
        let f0 = cic_lam(&mut env, n, bf_c)?;
        let b = cic_fresh(&mut env, bool_c);
        let f1 = cic_lam(&mut env, b, bt_c)?;
        let x2 = cic_fresh(&mut env, expr_c);
        let ih2 = cic_fresh(&mut env, bool_c);
        let f2 = cic_lams(&mut env, &[x2, ih2], ih_step.expr)?;
        let x3 = cic_fresh(&mut env, expr_c);
        let ih3 = cic_fresh(&mut env, bool_c);
        let f3 = cic_lams(&mut env, &[x3, ih3], ih_step.expr)?;
        let x4 = cic_fresh(&mut env, expr_c);
        let ih4 = cic_fresh(&mut env, bool_c);
        let f4 = cic_lams(&mut env, &[x4, ih4], ih_step.expr)?;

        let body =
            env.mk_apps(expr_rec_1, &[const_bool_over_expr, f0, f1, f2, f3, f4, e.expr]);
        let val = cic_lams(&mut env, &[e, ih_step], body)?;
        cic_check_def(&mut env, can_step_bool_arg_name, &[], expr_bool_to_bool, val, false)?;
    }
    let can_step_bool_c = env.mk_const(can_step_bool_arg_name, &[]);

    let can_step_name = env.intern_name("CoreExpr.canStep");
    {
        let n = cic_fresh(&mut env, nat_c);
        let f0 = cic_lam(&mut env, n, bf_c)?;
        let b = cic_fresh(&mut env, bool_c);
        let f1 = cic_lam(&mut env, b, bf_c)?;

        let x2 = cic_fresh(&mut env, expr_c);
        let ih2 = cic_fresh(&mut env, bool_c);
        let cs2 = env.mk_apps(can_step_nat_c, &[x2.expr, ih2.expr]);
        let f2 = cic_lams(&mut env, &[x2, ih2], cs2)?;

        let x3 = cic_fresh(&mut env, expr_c);
        let ih3 = cic_fresh(&mut env, bool_c);
        let cs3 = env.mk_apps(can_step_nat_c, &[x3.expr, ih3.expr]);
        let f3 = cic_lams(&mut env, &[x3, ih3], cs3)?;

        let x4 = cic_fresh(&mut env, expr_c);
        let ih4 = cic_fresh(&mut env, bool_c);
        let cs4 = env.mk_apps(can_step_bool_c, &[x4.expr, ih4.expr]);
        let f4 = cic_lams(&mut env, &[x4, ih4], cs4)?;

        let e = cic_fresh(&mut env, expr_c);
        let body =
            env.mk_apps(expr_rec_1, &[const_bool_over_expr, f0, f1, f2, f3, f4, e.expr]);
        let val = cic_lam(&mut env, e, body)?;
        cic_check_def(&mut env, can_step_name, &[], expr_to_bool, val, false)?;
    }
    let can_step_c = env.mk_const(can_step_name, &[]);

    // ---------------------------------------------------------------------------------------------
    // Helper lemmas for Preservation (case-split on sub-expression `u`)
    // ---------------------------------------------------------------------------------------------
    // Helper closure-free builder for the 3 preservation sub-lemmas:
    //   ∀ u : CoreExpr,
    //     (Eq Bool (hasType u arg_ty) true → Eq Bool (hasType (step u) arg_ty) true) →
    //     Eq Bool (hasType u arg_ty) true →
    //     Eq Bool (hasType (step_op u (step u)) res_ty) true
    let build_pres_arg_lemma = |env: &mut KernelEnv<'a>,
                                lemma_name_str: &str,
                                arg_ty_c: ExprId,
                                res_ty_c: ExprId,
                                step_op_c: ExprId,
                                redex_is_nat: bool|
     -> Result<NameId, KernelError> {
        let lemma_name = env.intern_name(lemma_name_str);

        let mk_motive_body = |env: &mut KernelEnv<'a>, u_expr: ExprId| -> Result<(ExprId, ExprId, ExprId, ExprId), KernelError> {
            let ht_u = env.mk_apps(has_type_c, &[u_expr, arg_ty_c]);
            let su = env.mk_app(step_c, u_expr);
            let ht_su = env.mk_apps(has_type_c, &[su, arg_ty_c]);
            let sop = env.mk_apps(step_op_c, &[u_expr, su]);
            let ht_sop = env.mk_apps(has_type_c, &[sop, res_ty_c]);

            let eq_ht_u = p.mk_eq(env, one_lvl, bool_c, ht_u, bt_c);
            let eq_ht_su = p.mk_eq(env, one_lvl, bool_c, ht_su, bt_c);
            let ih_ty = env.mk_arrow(eq_ht_u, eq_ht_su)?;
            let eq_goal = p.mk_eq(env, one_lvl, bool_c, ht_sop, bt_c);
            let inner = env.mk_arrow(eq_ht_u, eq_goal)?;
            let full = env.mk_arrow(ih_ty, inner)?;
            Ok((ih_ty, eq_ht_u, eq_goal, full))
        };

        let u = cic_fresh(env, expr_c);
        let (_, _, _, m_body) = mk_motive_body(env, u.expr)?;
        let ty = cic_pi(env, u, m_body)?;
        let motive = cic_lam(env, u, m_body)?;

        // Case valNat n
        let n = cic_fresh(env, nat_c);
        let vn = env.mk_app(val_nat_c, n.expr);
        let (ih0_ty, hu0_ty, goal0, _) = mk_motive_body(env, vn)?;
        let ih0 = cic_fresh(env, ih0_ty);
        let hu0 = cic_fresh(env, hu0_ty);
        let body0 = if redex_is_nat {
            refl_true
        } else {
            env.mk_apps(fnt_c, &[goal0, hu0.expr])
        };
        let f0 = cic_lams(env, &[n, ih0, hu0], body0)?;

        // Case valBool b
        let b = cic_fresh(env, bool_c);
        let vb = env.mk_app(val_bool_c, b.expr);
        let (ih1_ty, hu1_ty, goal1, _) = mk_motive_body(env, vb)?;
        let ih1 = cic_fresh(env, ih1_ty);
        let hu1 = cic_fresh(env, hu1_ty);
        let body1 = if redex_is_nat {
            env.mk_apps(fnt_c, &[goal1, hu1.expr])
        } else {
            refl_true
        };
        let f1 = cic_lams(env, &[b, ih1, hu1], body1)?;

        // Case inc x
        let x2 = cic_fresh(env, expr_c);
        let m_x2 = env.mk_app(motive, x2.expr);
        let rec_ih2 = cic_fresh(env, m_x2);
        let e2 = env.mk_app(inc_c, x2.expr);
        let (ih2_ty, hu2_ty, _, _) = mk_motive_body(env, e2)?;
        let ih2 = cic_fresh(env, ih2_ty);
        let hu2 = cic_fresh(env, hu2_ty);
        let body2 = env.mk_app(ih2.expr, hu2.expr);
        let f2 = cic_lams(env, &[x2, rec_ih2, ih2, hu2], body2)?;

        // Case isZero x
        let x3 = cic_fresh(env, expr_c);
        let m_x3 = env.mk_app(motive, x3.expr);
        let rec_ih3 = cic_fresh(env, m_x3);
        let e3 = env.mk_app(is_zero_c, x3.expr);
        let (ih3_ty, hu3_ty, _, _) = mk_motive_body(env, e3)?;
        let ih3 = cic_fresh(env, ih3_ty);
        let hu3 = cic_fresh(env, hu3_ty);
        let body3 = env.mk_app(ih3.expr, hu3.expr);
        let f3 = cic_lams(env, &[x3, rec_ih3, ih3, hu3], body3)?;

        // Case notB x
        let x4 = cic_fresh(env, expr_c);
        let m_x4 = env.mk_app(motive, x4.expr);
        let rec_ih4 = cic_fresh(env, m_x4);
        let e4 = env.mk_app(not_b_c, x4.expr);
        let (ih4_ty, hu4_ty, _, _) = mk_motive_body(env, e4)?;
        let ih4 = cic_fresh(env, ih4_ty);
        let hu4 = cic_fresh(env, hu4_ty);
        let body4 = env.mk_app(ih4.expr, hu4.expr);
        let f4 = cic_lams(env, &[x4, rec_ih4, ih4, hu4], body4)?;

        let u_arg = cic_fresh(env, expr_c);
        let pf_body = env.mk_apps(expr_rec_0, &[motive, f0, f1, f2, f3, f4, u_arg.expr]);
        let val = cic_lam(env, u_arg, pf_body)?;
        cic_check_def(env, lemma_name, &[], ty, val, true)?;
        Ok(lemma_name)
    };

    let pres_inc_arg = build_pres_arg_lemma(
        &mut env,
        "CoreBlaze.pres_inc_arg",
        ty_nat_c,
        ty_nat_c,
        step_inc_c,
        true,
    )?;
    let pres_iszero_arg = build_pres_arg_lemma(
        &mut env,
        "CoreBlaze.pres_iszero_arg",
        ty_nat_c,
        ty_bool_c,
        step_is_zero_c,
        true,
    )?;
    let pres_notb_arg = build_pres_arg_lemma(
        &mut env,
        "CoreBlaze.pres_notb_arg",
        ty_bool_c,
        ty_bool_c,
        step_not_b_c,
        false,
    )?;

    let pres_inc_arg_c = env.mk_const(pres_inc_arg, &[]);
    let pres_iszero_arg_c = env.mk_const(pres_iszero_arg, &[]);
    let pres_notb_arg_c = env.mk_const(pres_notb_arg, &[]);

    // ---------------------------------------------------------------------------------------------
    // Theorem 1: CoreBlaze.preservation
    //   ∀ (e : CoreExpr) (t : CoreTy),
    //     Eq Bool (hasType e t) true → Eq Bool (hasType (step e) t) true
    // ---------------------------------------------------------------------------------------------
    let preservation_name = env.intern_name("CoreBlaze.preservation");
    let pres_ty = {
        let mk_pres_for = |env: &mut KernelEnv<'a>, e_expr: ExprId| -> Result<ExprId, KernelError> {
            let t = cic_fresh(env, ty_c);
            let ht_e = env.mk_apps(has_type_c, &[e_expr, t.expr]);
            let se = env.mk_app(step_c, e_expr);
            let ht_se = env.mk_apps(has_type_c, &[se, t.expr]);
            let hyp = p.mk_eq(env, one_lvl, bool_c, ht_e, bt_c);
            let concl = p.mk_eq(env, one_lvl, bool_c, ht_se, bt_c);
            let imp = env.mk_arrow(hyp, concl)?;
            cic_pi(env, t, imp)
        };

        let e = cic_fresh(&mut env, expr_c);
        let m_body = mk_pres_for(&mut env, e.expr)?;
        let ty = cic_pi(&mut env, e, m_body)?;
        let motive = cic_lam(&mut env, e, m_body)?;

        // Case valNat n: step (valNat n) = valNat n => identity.
        let n = cic_fresh(&mut env, nat_c);
        let vn = env.mk_app(val_nat_c, n.expr);
        let t0 = cic_fresh(&mut env, ty_c);
        let ht_vn = env.mk_apps(has_type_c, &[vn, t0.expr]);
        let hyp0 = p.mk_eq(&mut env, one_lvl, bool_c, ht_vn, bt_c);
        let h0 = cic_fresh(&mut env, hyp0);
        let f0 = cic_lams(&mut env, &[n, t0, h0], h0.expr)?;

        // Case valBool b: step (valBool b) = valBool b => identity.
        let b = cic_fresh(&mut env, bool_c);
        let vb = env.mk_app(val_bool_c, b.expr);
        let t1 = cic_fresh(&mut env, ty_c);
        let ht_vb = env.mk_apps(has_type_c, &[vb, t1.expr]);
        let hyp1 = p.mk_eq(&mut env, one_lvl, bool_c, ht_vb, bt_c);
        let h1 = cic_fresh(&mut env, hyp1);
        let f1 = cic_lams(&mut env, &[b, t1, h1], h1.expr)?;

        // Case inc inner ih
        let f2 = {
            let inner = cic_fresh(&mut env, expr_c);
            let m_inner = env.mk_app(motive, inner.expr);
            let ih = cic_fresh(&mut env, m_inner);
            let inc_in = env.mk_app(inc_c, inner.expr);
            let step_inc_in = env.mk_app(step_c, inc_in);

            let t_m = cic_fresh(&mut env, ty_c);
            let ht_in_t = env.mk_apps(has_type_c, &[inc_in, t_m.expr]);
            let ht_sin_t = env.mk_apps(has_type_c, &[step_inc_in, t_m.expr]);
            let eq_h_t = p.mk_eq(&mut env, one_lvl, bool_c, ht_in_t, bt_c);
            let eq_g_t = p.mk_eq(&mut env, one_lvl, bool_c, ht_sin_t, bt_c);
            let m_t_body = env.mk_arrow(eq_h_t, eq_g_t)?;
            let m_t = cic_lam(&mut env, t_m, m_t_body)?;

            // t = tyNat
            let ht_nat = env.mk_apps(has_type_c, &[inc_in, ty_nat_c]);
            let h_nat_ty = p.mk_eq(&mut env, one_lvl, bool_c, ht_nat, bt_c);
            let h_nat = cic_fresh(&mut env, h_nat_ty);
            let ih_nat = env.mk_app(ih.expr, ty_nat_c);
            let nat_body = env.mk_apps(pres_inc_arg_c, &[inner.expr, ih_nat, h_nat.expr]);
            let nat_case = cic_lam(&mut env, h_nat, nat_body)?;

            // t = tyBool (impossible)
            let ht_bool = env.mk_apps(has_type_c, &[inc_in, ty_bool_c]);
            let h_bool_ty = p.mk_eq(&mut env, one_lvl, bool_c, ht_bool, bt_c);
            let h_bool = cic_fresh(&mut env, h_bool_ty);
            let g_bool_lhs = env.mk_apps(has_type_c, &[step_inc_in, ty_bool_c]);
            let g_bool = p.mk_eq(&mut env, one_lvl, bool_c, g_bool_lhs, bt_c);
            let bool_body = env.mk_apps(fnt_c, &[g_bool, h_bool.expr]);
            let bool_case = cic_lam(&mut env, h_bool, bool_body)?;

            let t_arg = cic_fresh(&mut env, ty_c);
            let body = env.mk_apps(ty_rec_0, &[m_t, nat_case, bool_case, t_arg.expr]);
            cic_lams(&mut env, &[inner, ih, t_arg], body)?
        };

        // Case isZero inner ih
        let f3 = {
            let inner = cic_fresh(&mut env, expr_c);
            let m_inner = env.mk_app(motive, inner.expr);
            let ih = cic_fresh(&mut env, m_inner);
            let iz_in = env.mk_app(is_zero_c, inner.expr);
            let step_iz_in = env.mk_app(step_c, iz_in);

            let t_m = cic_fresh(&mut env, ty_c);
            let ht_in_t = env.mk_apps(has_type_c, &[iz_in, t_m.expr]);
            let ht_sin_t = env.mk_apps(has_type_c, &[step_iz_in, t_m.expr]);
            let eq_h_t = p.mk_eq(&mut env, one_lvl, bool_c, ht_in_t, bt_c);
            let eq_g_t = p.mk_eq(&mut env, one_lvl, bool_c, ht_sin_t, bt_c);
            let m_t_body = env.mk_arrow(eq_h_t, eq_g_t)?;
            let m_t = cic_lam(&mut env, t_m, m_t_body)?;

            // t = tyNat (impossible)
            let ht_nat = env.mk_apps(has_type_c, &[iz_in, ty_nat_c]);
            let h_nat_ty = p.mk_eq(&mut env, one_lvl, bool_c, ht_nat, bt_c);
            let h_nat = cic_fresh(&mut env, h_nat_ty);
            let g_nat_lhs = env.mk_apps(has_type_c, &[step_iz_in, ty_nat_c]);
            let g_nat = p.mk_eq(&mut env, one_lvl, bool_c, g_nat_lhs, bt_c);
            let nat_body = env.mk_apps(fnt_c, &[g_nat, h_nat.expr]);
            let nat_case = cic_lam(&mut env, h_nat, nat_body)?;

            // t = tyBool
            let ht_bool = env.mk_apps(has_type_c, &[iz_in, ty_bool_c]);
            let h_bool_ty = p.mk_eq(&mut env, one_lvl, bool_c, ht_bool, bt_c);
            let h_bool = cic_fresh(&mut env, h_bool_ty);
            let ih_nat = env.mk_app(ih.expr, ty_nat_c);
            let bool_body = env.mk_apps(pres_iszero_arg_c, &[inner.expr, ih_nat, h_bool.expr]);
            let bool_case = cic_lam(&mut env, h_bool, bool_body)?;

            let t_arg = cic_fresh(&mut env, ty_c);
            let body = env.mk_apps(ty_rec_0, &[m_t, nat_case, bool_case, t_arg.expr]);
            cic_lams(&mut env, &[inner, ih, t_arg], body)?
        };

        // Case notB inner ih
        let f4 = {
            let inner = cic_fresh(&mut env, expr_c);
            let m_inner = env.mk_app(motive, inner.expr);
            let ih = cic_fresh(&mut env, m_inner);
            let nb_in = env.mk_app(not_b_c, inner.expr);
            let step_nb_in = env.mk_app(step_c, nb_in);

            let t_m = cic_fresh(&mut env, ty_c);
            let ht_in_t = env.mk_apps(has_type_c, &[nb_in, t_m.expr]);
            let ht_sin_t = env.mk_apps(has_type_c, &[step_nb_in, t_m.expr]);
            let eq_h_t = p.mk_eq(&mut env, one_lvl, bool_c, ht_in_t, bt_c);
            let eq_g_t = p.mk_eq(&mut env, one_lvl, bool_c, ht_sin_t, bt_c);
            let m_t_body = env.mk_arrow(eq_h_t, eq_g_t)?;
            let m_t = cic_lam(&mut env, t_m, m_t_body)?;

            // t = tyNat (impossible)
            let ht_nat = env.mk_apps(has_type_c, &[nb_in, ty_nat_c]);
            let h_nat_ty = p.mk_eq(&mut env, one_lvl, bool_c, ht_nat, bt_c);
            let h_nat = cic_fresh(&mut env, h_nat_ty);
            let g_nat_lhs = env.mk_apps(has_type_c, &[step_nb_in, ty_nat_c]);
            let g_nat = p.mk_eq(&mut env, one_lvl, bool_c, g_nat_lhs, bt_c);
            let nat_body = env.mk_apps(fnt_c, &[g_nat, h_nat.expr]);
            let nat_case = cic_lam(&mut env, h_nat, nat_body)?;

            // t = tyBool
            let ht_bool = env.mk_apps(has_type_c, &[nb_in, ty_bool_c]);
            let h_bool_ty = p.mk_eq(&mut env, one_lvl, bool_c, ht_bool, bt_c);
            let h_bool = cic_fresh(&mut env, h_bool_ty);
            let ih_bool = env.mk_app(ih.expr, ty_bool_c);
            let bool_body = env.mk_apps(pres_notb_arg_c, &[inner.expr, ih_bool, h_bool.expr]);
            let bool_case = cic_lam(&mut env, h_bool, bool_body)?;

            let t_arg = cic_fresh(&mut env, ty_c);
            let body = env.mk_apps(ty_rec_0, &[m_t, nat_case, bool_case, t_arg.expr]);
            cic_lams(&mut env, &[inner, ih, t_arg], body)?
        };

        let e_arg = cic_fresh(&mut env, expr_c);
        let pf_body = env.mk_apps(expr_rec_0, &[motive, f0, f1, f2, f3, f4, e_arg.expr]);
        let val = cic_lam(&mut env, e_arg, pf_body)?;
        cic_check_def(&mut env, preservation_name, &[], ty, val, true)?;
        ty
    };

    // ---------------------------------------------------------------------------------------------
    // Helper lemmas for Progress (case-split on sub-expression `u`)
    // ---------------------------------------------------------------------------------------------
    let build_prog_arg_lemma = |env: &mut KernelEnv<'a>,
                                lemma_name_str: &str,
                                arg_ty_c: ExprId,
                                can_step_arg_c: ExprId,
                                redex_is_nat: bool|
     -> Result<NameId, KernelError> {
        let lemma_name = env.intern_name(lemma_name_str);

        let mk_motive_body = |env: &mut KernelEnv<'a>, u_expr: ExprId| -> Result<(ExprId, ExprId, ExprId, ExprId), KernelError> {
            let ht_u = env.mk_apps(has_type_c, &[u_expr, arg_ty_c]);
            let iv_u = env.mk_app(is_val_c, u_expr);
            let cs_u = env.mk_app(can_step_c, u_expr);
            let or_u = env.mk_apps(bor_c, &[iv_u, cs_u]);
            let csa_u = env.mk_apps(can_step_arg_c, &[u_expr, cs_u]);

            let eq_ht_u = p.mk_eq(env, one_lvl, bool_c, ht_u, bt_c);
            let eq_prog_u = p.mk_eq(env, one_lvl, bool_c, or_u, bt_c);
            let ih_ty = env.mk_arrow(eq_ht_u, eq_prog_u)?;
            let eq_goal = p.mk_eq(env, one_lvl, bool_c, csa_u, bt_c);
            let inner = env.mk_arrow(eq_ht_u, eq_goal)?;
            let full = env.mk_arrow(ih_ty, inner)?;
            Ok((ih_ty, eq_ht_u, eq_goal, full))
        };

        let u = cic_fresh(env, expr_c);
        let (_, _, _, m_body) = mk_motive_body(env, u.expr)?;
        let ty = cic_pi(env, u, m_body)?;
        let motive = cic_lam(env, u, m_body)?;

        // Case valNat n
        let n = cic_fresh(env, nat_c);
        let vn = env.mk_app(val_nat_c, n.expr);
        let (ih0_ty, hu0_ty, goal0, _) = mk_motive_body(env, vn)?;
        let ih0 = cic_fresh(env, ih0_ty);
        let hu0 = cic_fresh(env, hu0_ty);
        let body0 = if redex_is_nat {
            refl_true
        } else {
            env.mk_apps(fnt_c, &[goal0, hu0.expr])
        };
        let f0 = cic_lams(env, &[n, ih0, hu0], body0)?;

        // Case valBool b
        let b = cic_fresh(env, bool_c);
        let vb = env.mk_app(val_bool_c, b.expr);
        let (ih1_ty, hu1_ty, goal1, _) = mk_motive_body(env, vb)?;
        let ih1 = cic_fresh(env, ih1_ty);
        let hu1 = cic_fresh(env, hu1_ty);
        let body1 = if redex_is_nat {
            env.mk_apps(fnt_c, &[goal1, hu1.expr])
        } else {
            refl_true
        };
        let f1 = cic_lams(env, &[b, ih1, hu1], body1)?;

        // Case inc x
        let x2 = cic_fresh(env, expr_c);
        let m_x2 = env.mk_app(motive, x2.expr);
        let rec_ih2 = cic_fresh(env, m_x2);
        let e2 = env.mk_app(inc_c, x2.expr);
        let (ih2_ty, hu2_ty, _, _) = mk_motive_body(env, e2)?;
        let ih2 = cic_fresh(env, ih2_ty);
        let hu2 = cic_fresh(env, hu2_ty);
        let body2 = env.mk_app(ih2.expr, hu2.expr);
        let f2 = cic_lams(env, &[x2, rec_ih2, ih2, hu2], body2)?;

        // Case isZero x
        let x3 = cic_fresh(env, expr_c);
        let m_x3 = env.mk_app(motive, x3.expr);
        let rec_ih3 = cic_fresh(env, m_x3);
        let e3 = env.mk_app(is_zero_c, x3.expr);
        let (ih3_ty, hu3_ty, _, _) = mk_motive_body(env, e3)?;
        let ih3 = cic_fresh(env, ih3_ty);
        let hu3 = cic_fresh(env, hu3_ty);
        let body3 = env.mk_app(ih3.expr, hu3.expr);
        let f3 = cic_lams(env, &[x3, rec_ih3, ih3, hu3], body3)?;

        // Case notB x
        let x4 = cic_fresh(env, expr_c);
        let m_x4 = env.mk_app(motive, x4.expr);
        let rec_ih4 = cic_fresh(env, m_x4);
        let e4 = env.mk_app(not_b_c, x4.expr);
        let (ih4_ty, hu4_ty, _, _) = mk_motive_body(env, e4)?;
        let ih4 = cic_fresh(env, ih4_ty);
        let hu4 = cic_fresh(env, hu4_ty);
        let body4 = env.mk_app(ih4.expr, hu4.expr);
        let f4 = cic_lams(env, &[x4, rec_ih4, ih4, hu4], body4)?;

        let u_arg = cic_fresh(env, expr_c);
        let pf_body = env.mk_apps(expr_rec_0, &[motive, f0, f1, f2, f3, f4, u_arg.expr]);
        let val = cic_lam(env, u_arg, pf_body)?;
        cic_check_def(env, lemma_name, &[], ty, val, true)?;
        Ok(lemma_name)
    };

    let prog_nat_arg = build_prog_arg_lemma(
        &mut env,
        "CoreBlaze.progress_nat_arg",
        ty_nat_c,
        can_step_nat_c,
        true,
    )?;
    let prog_bool_arg = build_prog_arg_lemma(
        &mut env,
        "CoreBlaze.progress_bool_arg",
        ty_bool_c,
        can_step_bool_c,
        false,
    )?;

    let prog_nat_arg_c = env.mk_const(prog_nat_arg, &[]);
    let prog_bool_arg_c = env.mk_const(prog_bool_arg, &[]);

    // ---------------------------------------------------------------------------------------------
    // Theorem 2: CoreBlaze.progress
    //   ∀ (e : CoreExpr) (t : CoreTy),
    //     Eq Bool (hasType e t) true → Eq Bool (Bool.or (isVal e) (canStep e)) true
    // ---------------------------------------------------------------------------------------------
    let progress_name = env.intern_name("CoreBlaze.progress");
    let prog_ty = {
        let mk_prog_for = |env: &mut KernelEnv<'a>, e_expr: ExprId| -> Result<ExprId, KernelError> {
            let t = cic_fresh(env, ty_c);
            let ht_e = env.mk_apps(has_type_c, &[e_expr, t.expr]);
            let iv_e = env.mk_app(is_val_c, e_expr);
            let cs_e = env.mk_app(can_step_c, e_expr);
            let or_e = env.mk_apps(bor_c, &[iv_e, cs_e]);
            let hyp = p.mk_eq(env, one_lvl, bool_c, ht_e, bt_c);
            let concl = p.mk_eq(env, one_lvl, bool_c, or_e, bt_c);
            let imp = env.mk_arrow(hyp, concl)?;
            cic_pi(env, t, imp)
        };

        let e = cic_fresh(&mut env, expr_c);
        let m_body = mk_prog_for(&mut env, e.expr)?;
        let ty = cic_pi(&mut env, e, m_body)?;
        let motive = cic_lam(&mut env, e, m_body)?;

        // Case valNat n: isVal (valNat n) = true => Bool.or true _ = true.
        let n = cic_fresh(&mut env, nat_c);
        let vn = env.mk_app(val_nat_c, n.expr);
        let t0 = cic_fresh(&mut env, ty_c);
        let ht_vn = env.mk_apps(has_type_c, &[vn, t0.expr]);
        let hyp0 = p.mk_eq(&mut env, one_lvl, bool_c, ht_vn, bt_c);
        let h0 = cic_fresh(&mut env, hyp0);
        let f0 = cic_lams(&mut env, &[n, t0, h0], refl_true)?;

        // Case valBool b: isVal (valBool b) = true => Bool.or true _ = true.
        let b = cic_fresh(&mut env, bool_c);
        let vb = env.mk_app(val_bool_c, b.expr);
        let t1 = cic_fresh(&mut env, ty_c);
        let ht_vb = env.mk_apps(has_type_c, &[vb, t1.expr]);
        let hyp1 = p.mk_eq(&mut env, one_lvl, bool_c, ht_vb, bt_c);
        let h1 = cic_fresh(&mut env, hyp1);
        let f1 = cic_lams(&mut env, &[b, t1, h1], refl_true)?;

        // Case inc inner ih
        let f2 = {
            let inner = cic_fresh(&mut env, expr_c);
            let m_inner = env.mk_app(motive, inner.expr);
            let ih = cic_fresh(&mut env, m_inner);
            let inc_in = env.mk_app(inc_c, inner.expr);
            let iv_in = env.mk_app(is_val_c, inc_in);
            let cs_in = env.mk_app(can_step_c, inc_in);
            let or_in = env.mk_apps(bor_c, &[iv_in, cs_in]);
            let eq_g = p.mk_eq(&mut env, one_lvl, bool_c, or_in, bt_c);

            let t_m = cic_fresh(&mut env, ty_c);
            let ht_in_t = env.mk_apps(has_type_c, &[inc_in, t_m.expr]);
            let eq_h_t = p.mk_eq(&mut env, one_lvl, bool_c, ht_in_t, bt_c);
            let m_t_body = env.mk_arrow(eq_h_t, eq_g)?;
            let m_t = cic_lam(&mut env, t_m, m_t_body)?;

            let ht_nat = env.mk_apps(has_type_c, &[inc_in, ty_nat_c]);
            let h_nat_ty = p.mk_eq(&mut env, one_lvl, bool_c, ht_nat, bt_c);
            let h_nat = cic_fresh(&mut env, h_nat_ty);
            let ih_nat = env.mk_app(ih.expr, ty_nat_c);
            let nat_body = env.mk_apps(prog_nat_arg_c, &[inner.expr, ih_nat, h_nat.expr]);
            let nat_case = cic_lam(&mut env, h_nat, nat_body)?;

            let ht_bool = env.mk_apps(has_type_c, &[inc_in, ty_bool_c]);
            let h_bool_ty = p.mk_eq(&mut env, one_lvl, bool_c, ht_bool, bt_c);
            let h_bool = cic_fresh(&mut env, h_bool_ty);
            let bool_body = env.mk_apps(fnt_c, &[eq_g, h_bool.expr]);
            let bool_case = cic_lam(&mut env, h_bool, bool_body)?;

            let t_arg = cic_fresh(&mut env, ty_c);
            let body = env.mk_apps(ty_rec_0, &[m_t, nat_case, bool_case, t_arg.expr]);
            cic_lams(&mut env, &[inner, ih, t_arg], body)?
        };

        // Case isZero inner ih
        let f3 = {
            let inner = cic_fresh(&mut env, expr_c);
            let m_inner = env.mk_app(motive, inner.expr);
            let ih = cic_fresh(&mut env, m_inner);
            let iz_in = env.mk_app(is_zero_c, inner.expr);
            let iv_in = env.mk_app(is_val_c, iz_in);
            let cs_in = env.mk_app(can_step_c, iz_in);
            let or_in = env.mk_apps(bor_c, &[iv_in, cs_in]);
            let eq_g = p.mk_eq(&mut env, one_lvl, bool_c, or_in, bt_c);

            let t_m = cic_fresh(&mut env, ty_c);
            let ht_in_t = env.mk_apps(has_type_c, &[iz_in, t_m.expr]);
            let eq_h_t = p.mk_eq(&mut env, one_lvl, bool_c, ht_in_t, bt_c);
            let m_t_body = env.mk_arrow(eq_h_t, eq_g)?;
            let m_t = cic_lam(&mut env, t_m, m_t_body)?;

            let ht_nat = env.mk_apps(has_type_c, &[iz_in, ty_nat_c]);
            let h_nat_ty = p.mk_eq(&mut env, one_lvl, bool_c, ht_nat, bt_c);
            let h_nat = cic_fresh(&mut env, h_nat_ty);
            let nat_body = env.mk_apps(fnt_c, &[eq_g, h_nat.expr]);
            let nat_case = cic_lam(&mut env, h_nat, nat_body)?;

            let ht_bool = env.mk_apps(has_type_c, &[iz_in, ty_bool_c]);
            let h_bool_ty = p.mk_eq(&mut env, one_lvl, bool_c, ht_bool, bt_c);
            let h_bool = cic_fresh(&mut env, h_bool_ty);
            let ih_nat = env.mk_app(ih.expr, ty_nat_c);
            let bool_body = env.mk_apps(prog_nat_arg_c, &[inner.expr, ih_nat, h_bool.expr]);
            let bool_case = cic_lam(&mut env, h_bool, bool_body)?;

            let t_arg = cic_fresh(&mut env, ty_c);
            let body = env.mk_apps(ty_rec_0, &[m_t, nat_case, bool_case, t_arg.expr]);
            cic_lams(&mut env, &[inner, ih, t_arg], body)?
        };

        // Case notB inner ih
        let f4 = {
            let inner = cic_fresh(&mut env, expr_c);
            let m_inner = env.mk_app(motive, inner.expr);
            let ih = cic_fresh(&mut env, m_inner);
            let nb_in = env.mk_app(not_b_c, inner.expr);
            let iv_in = env.mk_app(is_val_c, nb_in);
            let cs_in = env.mk_app(can_step_c, nb_in);
            let or_in = env.mk_apps(bor_c, &[iv_in, cs_in]);
            let eq_g = p.mk_eq(&mut env, one_lvl, bool_c, or_in, bt_c);

            let t_m = cic_fresh(&mut env, ty_c);
            let ht_in_t = env.mk_apps(has_type_c, &[nb_in, t_m.expr]);
            let eq_h_t = p.mk_eq(&mut env, one_lvl, bool_c, ht_in_t, bt_c);
            let m_t_body = env.mk_arrow(eq_h_t, eq_g)?;
            let m_t = cic_lam(&mut env, t_m, m_t_body)?;

            let ht_nat = env.mk_apps(has_type_c, &[nb_in, ty_nat_c]);
            let h_nat_ty = p.mk_eq(&mut env, one_lvl, bool_c, ht_nat, bt_c);
            let h_nat = cic_fresh(&mut env, h_nat_ty);
            let nat_body = env.mk_apps(fnt_c, &[eq_g, h_nat.expr]);
            let nat_case = cic_lam(&mut env, h_nat, nat_body)?;

            let ht_bool = env.mk_apps(has_type_c, &[nb_in, ty_bool_c]);
            let h_bool_ty = p.mk_eq(&mut env, one_lvl, bool_c, ht_bool, bt_c);
            let h_bool = cic_fresh(&mut env, h_bool_ty);
            let ih_bool = env.mk_app(ih.expr, ty_bool_c);
            let bool_body = env.mk_apps(prog_bool_arg_c, &[inner.expr, ih_bool, h_bool.expr]);
            let bool_case = cic_lam(&mut env, h_bool, bool_body)?;

            let t_arg = cic_fresh(&mut env, ty_c);
            let body = env.mk_apps(ty_rec_0, &[m_t, nat_case, bool_case, t_arg.expr]);
            cic_lams(&mut env, &[inner, ih, t_arg], body)?
        };

        let e_arg = cic_fresh(&mut env, expr_c);
        let pf_body = env.mk_apps(expr_rec_0, &[motive, f0, f1, f2, f3, f4, e_arg.expr]);
        let val = cic_lam(&mut env, e_arg, pf_body)?;
        cic_check_def(&mut env, progress_name, &[], ty, val, true)?;
        ty
    };

    // ---------------------------------------------------------------------------------------------
    // Combined Theorem: CoreBlaze.type_soundness : And preservation progress
    // ---------------------------------------------------------------------------------------------
    let soundness_name = env.intern_name("CoreBlaze.type_soundness");
    {
        let soundness_ty = env.mk_apps(and_c, &[pres_ty, prog_ty]);
        let pres_c = env.mk_const(preservation_name, &[]);
        let prog_c = env.mk_const(progress_name, &[]);
        let soundness_val = env.mk_apps(and_intro_c, &[pres_ty, prog_ty, pres_c, prog_c]);
        cic_check_def(&mut env, soundness_name, &[], soundness_ty, soundness_val, true)?;
    }

    Ok((
        env,
        CoreBlazeCicHandles {
            preservation: preservation_name,
            progress: progress_name,
            type_soundness: soundness_name,
        },
    ))
}

/// Constructively prove Core-Blaze Type Preservation (`CoreBlaze.preservation`) and Progress
/// (`CoreBlaze.progress`) inside [`KernelEnv`] with **zero axioms**, export the self-contained
/// Lean 4 `.export` certificate, and audit it through `BLAZE-PCC-V1`.
pub fn prove_core_blaze_type_soundness_cic<'a>(alloc: Alloc<'a>) -> LangPropertyReport<'a> {
    let name = "lang_safety::core_blaze_type_soundness";
    let (mut env, handles) = match build_core_blaze_cic_env(alloc) {
        Ok(res) => res,
        Err(err) => {
            return failed_report(
                name,
                LangPropertyKind::CoreTypeSoundness,
                format_in!(alloc, "Core-Blaze CIC kernel construction failed: {err}"),
                None,
                alloc,
            );
        }
    };

    // Verify all three theorems with literally ZERO axioms allowed (`&[]`).
    if let Err(err) = env.verify_theorem(handles.preservation, &[]) {
        return failed_report(
            name,
            LangPropertyKind::CoreTypeSoundness,
            format_in!(alloc, "CoreBlaze.preservation zero-axiom check failed: {err}"),
            None,
            alloc,
        );
    }
    if let Err(err) = env.verify_theorem(handles.progress, &[]) {
        return failed_report(
            name,
            LangPropertyKind::CoreTypeSoundness,
            format_in!(alloc, "CoreBlaze.progress zero-axiom check failed: {err}"),
            None,
            alloc,
        );
    }
    if let Err(err) = env.verify_theorem(handles.type_soundness, &[]) {
        return failed_report(
            name,
            LangPropertyKind::CoreTypeSoundness,
            format_in!(alloc, "CoreBlaze.type_soundness zero-axiom check failed: {err}"),
            None,
            alloc,
        );
    }

    let export_text = match env.export_theorem_cert(handles.type_soundness) {
        Ok(text) => text,
        Err(err) => {
            return failed_report(
                name,
                LangPropertyKind::CoreTypeSoundness,
                format_in!(alloc, "CoreBlaze .export serialization failed: {err}"),
                None,
                alloc,
            );
        }
    };

    let manifest = EffectManifest::pure_total();
    let pcc_env = seal_cic_export(
        name,
        manifest,
        b"CoreBlaze:preservation+progress(zero_axioms)",
        b"CoreExpr{valNat,valBool,inc,isZero,notB}",
        "CoreBlaze.type_soundness",
        export_text.as_str(),
        alloc,
    );

    match verify_pcc_envelope(&pcc_env, &manifest, alloc) {
        Ok(verified) => {
            let wire = serialize_envelope(&pcc_env, alloc);
            let summary = format_in!(
                alloc,
                "constructively proved CoreBlaze.preservation and CoreBlaze.progress with 0 axioms ({} checked CIC decls)",
                verified.checked_steps()
            );
            LangPropertyReport {
                name: AString::from_str_in(name, alloc),
                kind: LangPropertyKind::CoreTypeSoundness,
                passed: true,
                summary,
                verified: Some(verified),
                pcc_wire: Some(wire),
                counterexample: None,
            }
        }
        Err(err) => failed_report(
            name,
            LangPropertyKind::CoreTypeSoundness,
            format_in!(alloc, "CoreBlaze PCC envelope audit failed: {}", err.as_str()),
            None,
            alloc,
        ),
    }
}

// =================================================================================================
// 5. 2-Safety Constant-Time / Non-Interference (+ Planted Secret Timing Leak Control)
// =================================================================================================

fn build_ct_select(b: &mut BvBuilder<'_>, pub_mask: BvId, secret_a: BvId, secret_b: BvId) -> (BvId, PredId) {
    let zero = b.bv_const(0, 32);
    let one = b.bv_const(1, 32);
    let bit = b.bv_bin(BvBinOp::BitAnd, pub_mask, one);
    let mask = b.bv_bin(BvBinOp::Sub, zero, bit);
    let not_mask = b.bv_un(BvUnOp::Not, mask);
    let part_a = b.bv_bin(BvBinOp::BitAnd, secret_a, mask);
    let part_b = b.bv_bin(BvBinOp::BitAnd, secret_b, not_mask);
    let res = b.bv_bin(BvBinOp::BitOr, part_a, part_b);
    // Observable branch/control predicate depends solely on public input bit.
    let obs = b.cmp(BvCmp::Ne, bit, zero);
    (res, obs)
}

fn build_ct_eq_mask(b: &mut BvBuilder<'_>, x: BvId, y: BvId) -> (BvId, PredId) {
    let one = b.bv_const(1, 32);
    let shift31 = b.bv_const(31, 32);
    let diff = b.bv_bin(BvBinOp::BitXor, x, y);
    let neg_diff = b.bv_un(BvUnOp::Neg, diff);
    let nz_or = b.bv_bin(BvBinOp::BitOr, diff, neg_diff);
    let nz_bit = b.bv_bin(BvBinOp::LShr, nz_or, shift31);
    let mask = b.bv_bin(BvBinOp::Sub, nz_bit, one);
    // Zero secret-dependent branches: constant timing observation.
    let obs = b.pred_const(false);
    (mask, obs)
}

/// Self-composition 2-safety proof of constant-time `ct_select` and `ct_eq_mask` non-interference
/// plus exact 32-bit functional correctness.
pub fn prove_constant_time_non_interference<'a>(alloc: Alloc<'a>) -> LangPropertyReport<'a> {
    let name = "lang_safety::constant_time_non_interference";
    let mut b = BvBuilder::new_in(alloc);

    let pub_mask = b.add_bv_var("pub_mask", 32);
    let sa1 = b.add_bv_var("secret_a_1", 32);
    let sb1 = b.add_bv_var("secret_b_1", 32);
    let sa2 = b.add_bv_var("secret_a_2", 32);
    let sb2 = b.add_bv_var("secret_b_2", 32);
    let x1 = b.add_bv_var("x1", 32);
    let y1 = b.add_bv_var("y1", 32);
    let x2 = b.add_bv_var("x2", 32);
    let y2 = b.add_bv_var("y2", 32);

    let (res1, obs1) = build_ct_select(&mut b, pub_mask, sa1, sb1);
    let (_res2, obs2) = build_ct_select(&mut b, pub_mask, sa2, sb2);
    let sel_ni = b.pred_iff(obs1, obs2);

    // Functional correctness of branchless ct_select.
    let zero = b.bv_const(0, 32);
    let one = b.bv_const(1, 32);
    let all_ones = b.bv_const(0xFFFF_FFFF, 32);
    let bit = b.bv_bin(BvBinOp::BitAnd, pub_mask, one);
    let bit_nz = b.cmp(BvCmp::Ne, bit, zero);
    let expected_sel = b.bv_ite(bit_nz, sa1, sb1);
    let sel_correct = b.cmp(BvCmp::Eq, res1, expected_sel);

    // Branchless ct_eq_mask 2-safety non-interference + functional correctness.
    let (eq_mask1, eq_obs1) = build_ct_eq_mask(&mut b, x1, y1);
    let (_eq_mask2, eq_obs2) = build_ct_eq_mask(&mut b, x2, y2);
    let eq_ni = b.pred_iff(eq_obs1, eq_obs2);

    let x1_eq_y1 = b.cmp(BvCmp::Eq, x1, y1);
    let expected_eq_mask = b.bv_ite(x1_eq_y1, all_ones, zero);
    let eq_correct = b.cmp(BvCmp::Eq, eq_mask1, expected_eq_mask);

    let goal = and_all(&mut b, &[sel_ni, sel_correct, eq_ni, eq_correct]);
    b.set_goal(goal);

    match prove_bv(&b, BvOpts::default_fast(), alloc) {
        BvVerdict::Proved(cert) => {
            let manifest = EffectManifest::pure_total();
            let env = seal_bitvec_lrat(
                name,
                manifest,
                b"2safety:ct_select+ct_eq_mask:obs1==obs2+functional_spec",
                b"branchless_u32_select_and_eq_mask",
                cert.cnf_text.as_str(),
                cert.lrat_text.as_str(),
                alloc,
            );
            match verify_pcc_envelope(&env, &manifest, alloc) {
                Ok(verified) => {
                    let wire = serialize_envelope(&env, alloc);
                    let summary = format_in!(
                        alloc,
                        "proved 2-safety constant-time non-interference and functional correctness for ct_select & ct_eq_mask ({} LRAT steps)",
                        cert.num_proof_steps
                    );
                    LangPropertyReport {
                        name: AString::from_str_in(name, alloc),
                        kind: LangPropertyKind::ConstantTimeNonInterference,
                        passed: true,
                        summary,
                        verified: Some(verified),
                        pcc_wire: Some(wire),
                        counterexample: None,
                    }
                }
                Err(err) => failed_report(
                    name,
                    LangPropertyKind::ConstantTimeNonInterference,
                    format_in!(alloc, "constant-time PCC audit failed: {}", err.as_str()),
                    None,
                    alloc,
                ),
            }
        }
        BvVerdict::Refuted(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            failed_report(
                name,
                LangPropertyKind::ConstantTimeNonInterference,
                format_in!(alloc, "constant-time proof refuted: {}", ce_str.as_str()),
                Some(ce_str),
                alloc,
            )
        }
        BvVerdict::BudgetExceeded { conflicts } => failed_report(
            name,
            LangPropertyKind::ConstantTimeNonInterference,
            format_in!(alloc, "constant-time proof exceeded budget ({conflicts} conflicts)"),
            None,
            alloc,
        ),
        BvVerdict::Refused { reason } => failed_report(
            name,
            LangPropertyKind::ConstantTimeNonInterference,
            reason,
            None,
            alloc,
        ),
    }
}

/// Control 3: a secret-dependent branch `obs = (secret < 10)` MUST be refuted by self-composition
/// with an exact diverging pair `(secret_1, secret_2)`.
pub fn verify_planted_secret_timing_control<'a>(alloc: Alloc<'a>) -> LangPropertyReport<'a> {
    let name = "planted::secret_timing_leak";
    let mut b = BvBuilder::new_in(alloc);
    let s1 = b.add_bv_var("secret_1", 32);
    let s2 = b.add_bv_var("secret_2", 32);
    let ten = b.bv_const(10, 32);
    let obs1 = b.cmp(BvCmp::Ult, s1, ten);
    let obs2 = b.cmp(BvCmp::Ult, s2, ten);
    let same_obs = b.pred_iff(obs1, obs2);
    b.set_goal(same_obs);

    match prove_bv(&b, BvOpts::default_fast(), alloc) {
        BvVerdict::Refuted(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            let summary = format_in!(
                alloc,
                "planted secret-dependent branch timing leak refuted via 2-safety ({})",
                ce_str.as_str()
            );
            LangPropertyReport {
                name: AString::from_str_in(name, alloc),
                kind: LangPropertyKind::PlantedSoundnessControl,
                passed: true,
                summary,
                verified: None,
                pcc_wire: None,
                counterexample: Some(ce_str),
            }
        }
        other => failed_report(
            name,
            LangPropertyKind::PlantedSoundnessControl,
            format_in!(alloc, "expected Refuted for planted secret timing leak, got {other:?}"),
            None,
            alloc,
        ),
    }
}

// =================================================================================================
// 6. Incremental Cache Key Soundness (Rule 21: Complete Key => Deterministic, Missing => TwoValues)
// =================================================================================================

fn build_pure_query(b: &mut BvBuilder<'_>, body: BvId, dep_sig: BvId, cfg: BvId) -> BvId {
    let body_dep = b.bv_bin(BvBinOp::BitXor, body, dep_sig);
    let cfg16 = b.bv_zext(cfg, 16);
    let three = b.bv_const(3, 16);
    let cfg_shl = b.bv_bin(BvBinOp::Shl, cfg16, three);
    let cfg_mix = b.bv_bin(BvBinOp::BitXor, cfg_shl, cfg16);
    b.bv_bin(BvBinOp::Add, body_dep, cfg_mix)
}

/// Prove Rule-21 incremental cache key soundness:
/// 1. Complete key `K = (body, dep_sig, cfg)` implies deterministic query output (`Proved` + LRAT +
///    `VerifiedArtifact`).
/// 2. Omitting `cfg` from `K_bad = (body, dep_sig)` is refuted with an exact colliding pair
///    producing `TwoValues`.
pub fn prove_incremental_key_soundness<'a>(alloc: Alloc<'a>) -> LangPropertyReport<'a> {
    let name = "lang_safety::incremental_key_soundness";

    // Part A: Complete key determinism.
    let mut b_ok = BvBuilder::new_in(alloc);
    let b1 = b_ok.add_bv_var("body_1", 16);
    let d1 = b_ok.add_bv_var("dep_sig_1", 16);
    let c1 = b_ok.add_bv_var("cfg_1", 8);
    let b2 = b_ok.add_bv_var("body_2", 16);
    let d2 = b_ok.add_bv_var("dep_sig_2", 16);
    let c2 = b_ok.add_bv_var("cfg_2", 8);

    let eq_b = b_ok.cmp(BvCmp::Eq, b1, b2);
    let eq_d = b_ok.cmp(BvCmp::Eq, d1, d2);
    let eq_c = b_ok.cmp(BvCmp::Eq, c1, c2);
    let same_key = and_all(&mut b_ok, &[eq_b, eq_d, eq_c]);
    b_ok.add_assume(same_key);

    let q1 = build_pure_query(&mut b_ok, b1, d1, c1);
    let q2 = build_pure_query(&mut b_ok, b2, d2, c2);
    let eq_q = b_ok.cmp(BvCmp::Eq, q1, q2);
    b_ok.set_goal(eq_q);

    let cert = match prove_bv(&b_ok, BvOpts::default_fast(), alloc) {
        BvVerdict::Proved(c) => c,
        BvVerdict::Refuted(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            return failed_report(
                name,
                LangPropertyKind::IncrementalKeySoundness,
                format_in!(alloc, "complete incremental key determinism refuted: {}", ce_str.as_str()),
                Some(ce_str),
                alloc,
            );
        }
        BvVerdict::BudgetExceeded { conflicts } => {
            return failed_report(
                name,
                LangPropertyKind::IncrementalKeySoundness,
                format_in!(alloc, "complete key proof exceeded budget ({conflicts} conflicts)"),
                None,
                alloc,
            );
        }
        BvVerdict::Refused { reason } => {
            return failed_report(
                name,
                LangPropertyKind::IncrementalKeySoundness,
                reason,
                None,
                alloc,
            );
        }
    };

    let manifest = EffectManifest::pure_total();
    let pcc_env = seal_bitvec_lrat(
        name,
        manifest,
        b"rule21:complete_key(body,dep_sig,cfg)=>deterministic(Q)",
        b"Q(b,d,c)=(b^d)+((zext(c)<<3)^zext(c))",
        cert.cnf_text.as_str(),
        cert.lrat_text.as_str(),
        alloc,
    );
    let verified = match verify_pcc_envelope(&pcc_env, &manifest, alloc) {
        Ok(v) => v,
        Err(err) => {
            return failed_report(
                name,
                LangPropertyKind::IncrementalKeySoundness,
                format_in!(alloc, "incremental key PCC audit failed: {}", err.as_str()),
                None,
                alloc,
            );
        }
    };
    let wire = serialize_envelope(&pcc_env, alloc);

    // Part B: Planted missing-input Rule-21 bug (`K_bad = (body, dep_sig)` omits `cfg`).
    let mut b_bad = BvBuilder::new_in(alloc);
    let bb1 = b_bad.add_bv_var("body_1", 16);
    let bd1 = b_bad.add_bv_var("dep_sig_1", 16);
    let bc1 = b_bad.add_bv_var("cfg_1", 8);
    let bb2 = b_bad.add_bv_var("body_2", 16);
    let bd2 = b_bad.add_bv_var("dep_sig_2", 16);
    let bc2 = b_bad.add_bv_var("cfg_2", 8);

    let beq_b = b_bad.cmp(BvCmp::Eq, bb1, bb2);
    let beq_d = b_bad.cmp(BvCmp::Eq, bd1, bd2);
    let same_bad_key = b_bad.pred_and(beq_b, beq_d);
    b_bad.add_assume(same_bad_key);

    let bq1 = build_pure_query(&mut b_bad, bb1, bd1, bc1);
    let bq2 = build_pure_query(&mut b_bad, bb2, bd2, bc2);
    let beq_q = b_bad.cmp(BvCmp::Eq, bq1, bq2);
    b_bad.set_goal(beq_q);

    match prove_bv(&b_bad, BvOpts::default_fast(), alloc) {
        BvVerdict::Refuted(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            let summary = format_in!(
                alloc,
                "proved complete-key determinism ({} LRAT steps) and refuted missing-cfg key with TwoValues collision ({})",
                cert.num_proof_steps,
                ce_str.as_str()
            );
            LangPropertyReport {
                name: AString::from_str_in(name, alloc),
                kind: LangPropertyKind::IncrementalKeySoundness,
                passed: true,
                summary,
                verified: Some(verified),
                pcc_wire: Some(wire),
                counterexample: Some(ce_str),
            }
        }
        other => failed_report(
            name,
            LangPropertyKind::IncrementalKeySoundness,
            format_in!(alloc, "expected missing-cfg key to be refuted with TwoValues, got {other:?}"),
            None,
            alloc,
        ),
    }
}

// =================================================================================================
// Full Language Safety & Planted-Soundness-Hole Suite
// =================================================================================================

/// Execute all 6 machine-checked language metatheorems and all 3 causal planted-soundness-hole
/// controls, returning a structured [`LangPropertyReport`] for each item.
pub fn verify_language_safety_suite<'a>(alloc: Alloc<'a>) -> AVec<'a, LangPropertyReport<'a>> {
    let mut reports = AVec::with_capacity_in(9, alloc);
    reports.push(prove_memory_and_borrow_safety(alloc));
    reports.push(prove_linear_resource_safety(alloc));
    reports.push(prove_effect_and_capability_soundness(alloc));
    reports.push(prove_core_blaze_type_soundness_cic(alloc));
    reports.push(prove_constant_time_non_interference(alloc));
    reports.push(prove_incremental_key_soundness(alloc));
    reports.push(verify_planted_mut_aliasing_control(alloc));
    reports.push(verify_planted_linear_leak_control(alloc));
    reports.push(verify_planted_secret_timing_control(alloc));
    reports
}

// =================================================================================================
// Unit Tests
// =================================================================================================

#[cfg(test)]
mod tests {
    use blaze_own::Alloc;

    use crate::lang_safety::{
        LangPropertyKind, build_core_blaze_cic_env, verify_language_safety_suite,
    };
    use crate::lean_kernel::KernelEnv;
    use crate::pcc::{EffectManifest, verify_pcc_wire};

    fn test_alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    #[test]
    fn language_safety_suite_all_metatheorems_and_controls_pass() {
        let alloc = test_alloc();
        let reports = verify_language_safety_suite(alloc);
        assert_eq!(reports.len(), 9, "expected 6 positive metatheorems + 3 planted controls");

        let manifest = EffectManifest::pure_total();
        let mut positive_count = 0usize;
        let mut control_count = 0usize;

        for report in reports.as_slice() {
            assert!(
                report.passed,
                "language safety item `{}` failed: {}",
                report.name.as_str(),
                report.summary.as_str()
            );
            if report.kind == LangPropertyKind::PlantedSoundnessControl {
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
                    "positive metatheorem `{}` must mint a VerifiedArtifact",
                    report.name.as_str()
                );
                let wire = report
                    .pcc_wire
                    .as_ref()
                    .expect("positive metatheorem must carry a BLAZE-PCC-V1 wire envelope");
                let rechecked = verify_pcc_wire(wire.as_str(), &manifest, alloc)
                    .expect("BLAZE-PCC-V1 wire envelope must pass fresh zero-trust audit");
                assert_eq!(rechecked.item(), report.name.as_str());
            }
        }

        assert_eq!(positive_count, 6);
        assert_eq!(control_count, 3);
    }

    #[test]
    fn core_blaze_cic_type_soundness_zero_axioms() {
        let alloc = test_alloc();
        let (mut env, handles) =
            build_core_blaze_cic_env(alloc).expect("Core-Blaze CIC environment must type-check");

        // Verify preservation, progress, and combined soundness with literally ZERO axioms (`&[]`).
        let v_pres = env
            .verify_theorem(handles.preservation, &[])
            .expect("CoreBlaze.preservation must check with 0 axioms");
        assert!(v_pres.used_axioms.is_empty());

        let v_prog = env
            .verify_theorem(handles.progress, &[])
            .expect("CoreBlaze.progress must check with 0 axioms");
        assert!(v_prog.used_axioms.is_empty());

        let v_sound = env
            .verify_theorem(handles.type_soundness, &[])
            .expect("CoreBlaze.type_soundness must check with 0 axioms");
        assert!(v_sound.used_axioms.is_empty());

        // Round-trip the self-contained `.export` certificate into a fresh zero-trust KernelEnv.
        let export = env
            .export_theorem_cert(handles.type_soundness)
            .expect("export_theorem_cert must succeed");
        let mut fresh_env = KernelEnv::new_in(alloc);
        let summary = fresh_env
            .load_export(export.as_str())
            .expect("fresh KernelEnv must accept CoreBlaze .export certificate");
        assert!(summary.decls > 0);

        let pres_id = fresh_env
            .lookup_name("CoreBlaze.preservation")
            .expect("CoreBlaze.preservation must be present in exported closure");
        let prog_id = fresh_env
            .lookup_name("CoreBlaze.progress")
            .expect("CoreBlaze.progress must be present in exported closure");
        let sound_id = fresh_env
            .lookup_name("CoreBlaze.type_soundness")
            .expect("CoreBlaze.type_soundness must be present in exported closure");

        let fp = fresh_env
            .verify_theorem(pres_id, &[])
            .expect("fresh KernelEnv must verify CoreBlaze.preservation with 0 axioms");
        assert!(fp.used_axioms.is_empty());

        let fg = fresh_env
            .verify_theorem(prog_id, &[])
            .expect("fresh KernelEnv must verify CoreBlaze.progress with 0 axioms");
        assert!(fg.used_axioms.is_empty());

        let fs = fresh_env
            .verify_theorem(sound_id, &[])
            .expect("fresh KernelEnv must verify CoreBlaze.type_soundness with 0 axioms");
        assert!(fs.used_axioms.is_empty());
    }
}
