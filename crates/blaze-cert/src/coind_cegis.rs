//! Coinductive bitvector transition-system verifier and Proof-Carrying CEGIS
//! spec-to-implementation synthesizer.
//!
//! - **Part A (Coinductive Transition-System Verification):** proves safety invariants of
//!   non-terminating reactive systems (`Init(s) -> Inv(s)` and
//!   `Inv(s) && Step(s, e, s') -> Inv(s')`) as well as lockstep simulation/refinement relations
//!   (`prove_transition_refinement`), producing two independently checked LRAT certificates sealed
//!   into a canonical [`PccEnvelope`] and audited into a Rule-74 [`VerifiedArtifact`].
//! - **Part B (Proof-Carrying CEGIS Synthesizer):** synthesizes provably-correct bitvector
//!   implementations from pure specifications (`requires` / `ensures`) using bottom-up
//!   observational-equivalence enumeration driven by exact CDCL+LRAT counterexample feedback,
//!   returning formatted Rust source alongside its [`LratCert`], [`PccEnvelope`], and
//!   [`VerifiedArtifact`].
//!
//! Everything here is `#![no_std]`, `#![forbid(unsafe_code)]`, sans-IO, and explicitly allocated
//! via [`Alloc`].

use core::fmt::{self, Write};

use blaze_int::{Int, idx, len32};
use blaze_own::cap::{String, Vec};
use blaze_own::{AString, AVec, Alloc, DropWith, LinearGuard, format_in};

use crate::bv_lrat::{
    BvBinOp, BvBuilder, BvCmp, BvCounterexample, BvId, BvOpts, BvUnOp, BvVerdict, LratCert,
    PredId, prove_bv,
};
use crate::cic_ir::{CicBinOp, CicExpr, CicExprId, CicFn, CicTy, CicUnOp};
use crate::guarded::{Guarded, format_scratch, guard};
use crate::pcc::{
    EffectManifest, PccEnvelope, VerifiedArtifact, seal_bitvec_lrat, seal_coinductive_lrat,
    verify_pcc_envelope,
};

// ============================================================================
// Small Bitvector & Sibling-Interface Helpers
// ============================================================================

#[inline]
fn bv_mask(width: u8) -> u64 {
    if width == 0 {
        0
    } else if width >= 64 {
        u64::MAX
    } else {
        (1u64 << u32::from(width)) - 1
    }
}

#[inline]
fn bv_sign_extend(val: u64, width: u8) -> i64 {
    let mask = bv_mask(width);
    let masked = val & mask;
    if width == 0 || width >= 64 {
        return masked.cast_signed();
    }
    let sign_bit = 1u64 << u32::from(width - 1);
    if (masked & sign_bit) != 0 {
        (masked | !mask).cast_signed()
    } else {
        masked.cast_signed()
    }
}

#[inline]
fn mk_const(b: &mut BvBuilder<'_>, width: u8, value: u64) -> BvId {
    b.bv_const(value & bv_mask(width), width)
}

#[inline]
fn cert_cnf_lrat<'a>(cert: &'a LratCert<'_>) -> (&'a str, &'a str) {
    (cert.cnf_text.as_str(), cert.lrat_text.as_str())
}

fn validate_widths<'a>(
    sys_name: &str,
    role: &str,
    fields: &[(&str, u8)],
    alloc: Alloc<'a>,
) -> Result<(), AString<'a>> {
    for &(field_name, width) in fields {
        if width == 0 || width > 64 {
            return Err(format_in!(
                alloc,
                "coind `{sys_name}` {role} field `{field_name}` has invalid bit-width {width} (must be 1..=64)"
            ));
        }
    }
    Ok(())
}

fn format_machine_spec_bytes<'a>(
    name: &str,
    state_widths: &[(&str, u8)],
    event_widths: &[(&str, u8)],
    alloc: Alloc<'a>,
) -> Guarded<'a, String> {
    let mut out = guard(String::new(), alloc);
    with alloc = alloc {
        out.0.push_str("coind:");
        out.0.push_str(name);
        for (prefix, widths) in [("|state:[", state_widths), ("|event:[", event_widths)] {
            out.0.push_str(prefix);
            for (i, &(field, width)) in widths.iter().enumerate() {
                if i > 0 {
                    out.0.push(',');
                }
                let part = format_scratch(alloc, format_args!("{field}:u{width}"));
                out.0.push_str(part.0.as_str());
            }
            out.0.push(']');
        }
    }
    out
}

fn add_named_vars<'a>(
    b: &mut BvBuilder<'_>,
    prefix: &str,
    widths: &[(&str, u8)],
    alloc: Alloc<'a>,
) -> Guarded<'a, Vec<BvId>> {
    with alloc = alloc {
        let mut out = guard(Vec::with_capacity(widths.len()), alloc);
        append_named_vars(b, prefix, widths, &mut out.0);
        out
    }
}

fn append_named_vars(
    b: &mut BvBuilder<'_>,
    prefix: &str,
    widths: &[(&str, u8)],
    out: &mut Vec<BvId>,
) using alloc: Alloc<'_> {
    let mut full = guard(String::new(), alloc);
    for &(field, width) in widths {
        let name = if prefix.is_empty() {
            field
        } else {
            full.0.clear();
            full.0.push_str(prefix);
            full.0.push_str(field);
            full.0.as_str()
        };
        out.push(b.add_bv_var(name, width));
    }
}

fn add_state_frames<'a>(
    b: &mut BvBuilder<'_>,
    widths: &[(&str, u8)],
    count: u32,
    alloc: Alloc<'a>,
) -> Guarded<'a, Vec<BvId>> {
    let mut frames = guard(Vec::new(), alloc);
    with alloc = alloc {
        for frame in 0..count {
            let prefix = format_scratch(alloc, format_args!("s{frame}::"));
            append_named_vars(b, prefix.0.as_str(), widths, &mut frames.0);
        }
    }
    frames
}

fn state_frame(states: &[BvId], width: usize, frame: usize) -> &[BvId] {
    let start = width * frame;
    &states[start..start + width]
}

fn pred_and_all(b: &mut BvBuilder<'_>, preds: &[PredId]) -> PredId {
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

fn extract_ce_param_values<'a>(
    ce: &BvCounterexample<'_>,
    params: &[(&str, u8)],
    alloc: Alloc<'a>,
) -> Option<Guarded<'a, Vec<u64>>> {
    let mut vals = with alloc = alloc { guard(Vec::with_capacity(params.len()), alloc) };
    for (pos, &(name, width)) in params.iter().enumerate() {
        let mask = bv_mask(width);
        let mut found: Option<u64> = None;
        for entry in ce.bv_values.as_slice() {
            if entry.0.as_str() == name {
                found = Some(entry.2 & mask);
                break;
            }
        }
        let value = if let Some(v) = found {
            v
        } else if pos < ce.bv_values.len() {
            ce.bv_values[pos].2 & mask
        } else {
            return None;
        };
        with alloc = alloc {
            vals.0.push(value);
        }
    }
    Some(vals)
}

// ============================================================================
// Part A: Coinductive Transition-System Verifier
// ============================================================================

/// Metadata snapshot describing a reactive transition system's state and event schema.
#[derive(Debug)]
pub struct CoindMachine<'a> {
    pub name: AString<'a>,
    pub state_vars: AVec<'a, (AString<'a>, u8)>,
    pub event_vars: AVec<'a, (AString<'a>, u8)>,
}

impl<'a> CoindMachine<'a> {
    /// Capture the named state/event schema of any [`TransitionSystem`].
    pub fn from_system<S: TransitionSystem>(sys: &S, alloc: Alloc<'a>) -> Self {
        let sw = sys.state_widths();
        let ew = sys.event_widths();
        let mut state_vars = AVec::with_capacity_in(sw.len(), alloc);
        for &(field, width) in sw {
            state_vars.push((AString::from_str_in(field, alloc), width));
        }
        let mut event_vars = AVec::with_capacity_in(ew.len(), alloc);
        for &(field, width) in ew {
            event_vars.push((AString::from_str_in(field, alloc), width));
        }
        Self {
            name: AString::from_str_in(sys.name(), alloc),
            state_vars,
            event_vars,
        }
    }
}

/// Pure-data, closure-free specification of a reactive bitvector transition system.
///
/// Safety is verified as a greatest fixed point (coinductive invariant):
/// 1. Initiation: `Init(s) => Inv(s)`
/// 2. Consecution: `Inv(s) && Step(s, e, s') => Inv(s')`
///
/// Because [`TransitionSystem::step`] returns a relation predicate `Step(s, e, s')`, both
/// deterministic functions and nondeterministic transitions are supported directly.
pub trait TransitionSystem {
    fn name(&self) -> &str;
    fn state_widths(&self) -> &[(&str, u8)];
    fn event_widths(&self) -> &[(&str, u8)];
    fn init(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId;
    fn invariant(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId;
    fn step(
        &self,
        b: &mut BvBuilder<'_>,
        state: &[BvId],
        event: &[BvId],
        next_state: &[BvId],
    ) -> PredId;
}

/// Pure-data specification of a lockstep simulation / refinement relation between an
/// implementation transition system and an abstract specification transition system.
///
/// Refinement obligations:
/// 1. Initiation: `Init_impl(s_i) && Init_spec(s_s) => Rel(s_i, s_s)`
/// 2. Lockstep preservation:
///    `Rel(s_i, s_s) && Step_impl(s_i, e, s_i') && Step_spec(s_s, e, s_s') => Rel(s_i', s_s')`
pub trait RefinementSpec {
    fn name(&self) -> &str;
    fn impl_state_widths(&self) -> &[(&str, u8)];
    fn spec_state_widths(&self) -> &[(&str, u8)];
    fn event_widths(&self) -> &[(&str, u8)];
    fn init_impl(&self, b: &mut BvBuilder<'_>, s_impl: &[BvId]) -> PredId;
    fn init_spec(&self, b: &mut BvBuilder<'_>, s_spec: &[BvId]) -> PredId;
    fn relation(&self, b: &mut BvBuilder<'_>, s_impl: &[BvId], s_spec: &[BvId]) -> PredId;
    fn step_impl(
        &self,
        b: &mut BvBuilder<'_>,
        s_impl: &[BvId],
        event: &[BvId],
        next_impl: &[BvId],
    ) -> PredId;
    fn step_spec(
        &self,
        b: &mut BvBuilder<'_>,
        s_spec: &[BvId],
        event: &[BvId],
        next_spec: &[BvId],
    ) -> PredId;
}

/// Outcome of proving a coinductive transition-system invariant or refinement relation.
#[derive(Debug)]
pub enum CoindVerdict<'a> {
    /// Both initiation and consecution were proved with fresh-verified LRAT certificates,
    /// sealed into a canonical [`PccEnvelope`], and audited into a [`VerifiedArtifact`].
    Proved {
        name: AString<'a>,
        init_cert: LratCert<'a>,
        step_cert: LratCert<'a>,
        envelope: PccEnvelope<'a>,
        verified: VerifiedArtifact<'a>,
    },
    /// Exact initial state violating `Inv(s)` (or `Rel(s_i, s_s)`).
    InitViolated(BvCounterexample<'a>),
    /// Exact 1-step counterexample `(s, e, s')` satisfying `Inv(s) && Step(s, e, s') && !Inv(s')`.
    StepViolated(BvCounterexample<'a>),
    /// CDCL conflict budget exceeded during `"init"` or `"step"`.
    BudgetExceeded {
        phase: &'static str,
        conflicts: u32,
    },
    /// Invalid machine specification or PCC verification refusal.
    Refused {
        reason: AString<'a>,
    },
}

/// Prove that `sys`'s invariant holds across all unbounded runs via coinduction:
/// 1. Initiation: `Init(s) -> Inv(s)`
/// 2. Consecution: `Inv(s) && Step(s, e, s') -> Inv(s')`
/// 3. Seal both fresh-verified LRAT proofs via [`seal_coinductive_lrat`] and audit via
///    [`verify_pcc_envelope`] against [`EffectManifest::pure_total`].
pub fn prove_coinductive_invariant<'a, S: TransitionSystem>(
    sys: &S,
    opts: BvOpts,
    alloc: Alloc<'a>,
) -> CoindVerdict<'a> {
    let sys_name = sys.name();
    let state_widths = sys.state_widths();
    let event_widths = sys.event_widths();

    if state_widths.is_empty() {
        return CoindVerdict::Refused {
            reason: format_in!(alloc, "coind `{sys_name}` has no state variables"),
        };
    }
    if let Err(reason) = validate_widths(sys_name, "state", state_widths, alloc) {
        return CoindVerdict::Refused { reason };
    }
    if let Err(reason) = validate_widths(sys_name, "event", event_widths, alloc) {
        return CoindVerdict::Refused { reason };
    }

    // Phase 1: Initiation (`Init(s) => Inv(s)`).
    let mut init_b = BvBuilder::new_in(alloc);
    let init_state = add_named_vars(&mut init_b, "", state_widths, alloc);
    let init_pred = sys.init(&mut init_b, init_state.0.as_slice());
    let init_inv = sys.invariant(&mut init_b, init_state.0.as_slice());
    init_b.add_assume(init_pred);
    init_b.set_goal(init_inv);

    let init_cert = match prove_bv(&init_b, opts, alloc) {
        BvVerdict::Proved(cert) => cert,
        BvVerdict::Refuted(ce) => return CoindVerdict::InitViolated(ce),
        BvVerdict::BudgetExceeded { conflicts, .. } => {
            return CoindVerdict::BudgetExceeded { phase: "init", conflicts };
        }
        BvVerdict::Refused { reason } => return CoindVerdict::Refused { reason },
    };

    // Phase 2: Consecution (`Inv(s) && Step(s, e, s') => Inv(s')`).
    let mut step_b = BvBuilder::new_in(alloc);
    let state = add_named_vars(&mut step_b, "", state_widths, alloc);
    let event = add_named_vars(&mut step_b, "ev::", event_widths, alloc);
    let next_state = add_named_vars(&mut step_b, "next::", state_widths, alloc);

    let inv_s = sys.invariant(&mut step_b, state.0.as_slice());
    let step_rel = sys.step(&mut step_b, state.0.as_slice(), event.0.as_slice(), next_state.0.as_slice());
    let inv_next = sys.invariant(&mut step_b, next_state.0.as_slice());
    step_b.add_assume(inv_s);
    step_b.add_assume(step_rel);
    step_b.set_goal(inv_next);

    let step_cert = match prove_bv(&step_b, opts, alloc) {
        BvVerdict::Proved(cert) => cert,
        BvVerdict::Refuted(ce) => return CoindVerdict::StepViolated(ce),
        BvVerdict::BudgetExceeded { conflicts, .. } => {
            return CoindVerdict::BudgetExceeded { phase: "step", conflicts };
        }
        BvVerdict::Refused { reason } => return CoindVerdict::Refused { reason },
    };

    // Phase 3: Seal both LRAT certificates into a canonical PCC envelope and verify it.
    let spec_desc = format_machine_spec_bytes(sys_name, state_widths, event_widths, alloc);
    let impl_desc = format_scratch(alloc, format_args!("coind_transition_system:{sys_name}"));
    let manifest = EffectManifest::pure_total();
    let (init_cnf, init_lrat) = cert_cnf_lrat(&init_cert);
    let (step_cnf, step_lrat) = cert_cnf_lrat(&step_cert);
    let envelope = seal_coinductive_lrat(
        sys_name,
        manifest,
        spec_desc.0.as_bytes(),
        impl_desc.0.as_bytes(),
        init_cnf,
        init_lrat,
        step_cnf,
        step_lrat,
        alloc,
    );

    let verified = match verify_pcc_envelope(&envelope, &manifest, alloc) {
        Ok(v) => v,
        Err(err) => {
            return CoindVerdict::Refused {
                reason: format_in!(
                    alloc,
                    "coind `{sys_name}` failed PCC envelope audit: {}",
                    err.as_str()
                ),
            };
        }
    };

    CoindVerdict::Proved {
        name: AString::from_str_in(sys_name, alloc),
        init_cert,
        step_cert,
        envelope,
        verified,
    }
}

/// Prove lockstep simulation / refinement between an implementation transition system and a
/// specification transition system:
/// 1. `Init_impl(s_i) && Init_spec(s_s) -> Rel(s_i, s_s)`
/// 2. `Rel(s_i, s_s) && Step_impl(s_i, e, s_i') && Step_spec(s_s, e, s_s') -> Rel(s_i', s_s')`
pub fn prove_transition_refinement<'a, R: RefinementSpec>(
    spec: &R,
    opts: BvOpts,
    alloc: Alloc<'a>,
) -> CoindVerdict<'a> {
    let ref_name = spec.name();
    let impl_widths = spec.impl_state_widths();
    let spec_widths = spec.spec_state_widths();
    let event_widths = spec.event_widths();

    if impl_widths.is_empty() || spec_widths.is_empty() {
        return CoindVerdict::Refused {
            reason: format_in!(
                alloc,
                "refinement `{ref_name}` requires non-empty impl and spec state variables"
            ),
        };
    }
    if let Err(reason) = validate_widths(ref_name, "impl_state", impl_widths, alloc) {
        return CoindVerdict::Refused { reason };
    }
    if let Err(reason) = validate_widths(ref_name, "spec_state", spec_widths, alloc) {
        return CoindVerdict::Refused { reason };
    }
    if let Err(reason) = validate_widths(ref_name, "event", event_widths, alloc) {
        return CoindVerdict::Refused { reason };
    }

    // Phase 1: Initial relation (`Init_impl(s_i) && Init_spec(s_s) => Rel(s_i, s_s)`).
    let mut init_b = BvBuilder::new_in(alloc);
    let s_impl0 = add_named_vars(&mut init_b, "impl::", impl_widths, alloc);
    let s_spec0 = add_named_vars(&mut init_b, "spec::", spec_widths, alloc);
    let init_i = spec.init_impl(&mut init_b, s_impl0.0.as_slice());
    let init_s = spec.init_spec(&mut init_b, s_spec0.0.as_slice());
    let rel0 = spec.relation(&mut init_b, s_impl0.0.as_slice(), s_spec0.0.as_slice());
    init_b.add_assume(init_i);
    init_b.add_assume(init_s);
    init_b.set_goal(rel0);

    let init_cert = match prove_bv(&init_b, opts, alloc) {
        BvVerdict::Proved(cert) => cert,
        BvVerdict::Refuted(ce) => return CoindVerdict::InitViolated(ce),
        BvVerdict::BudgetExceeded { conflicts, .. } => {
            return CoindVerdict::BudgetExceeded { phase: "refinement::init", conflicts };
        }
        BvVerdict::Refused { reason } => return CoindVerdict::Refused { reason },
    };

    // Phase 2: Lockstep preservation.
    let mut step_b = BvBuilder::new_in(alloc);
    let s_impl = add_named_vars(&mut step_b, "impl::", impl_widths, alloc);
    let s_spec = add_named_vars(&mut step_b, "spec::", spec_widths, alloc);
    let event = add_named_vars(&mut step_b, "ev::", event_widths, alloc);
    let next_impl = add_named_vars(&mut step_b, "next_impl::", impl_widths, alloc);
    let next_spec = add_named_vars(&mut step_b, "next_spec::", spec_widths, alloc);

    let rel = spec.relation(&mut step_b, s_impl.0.as_slice(), s_spec.0.as_slice());
    let step_i =
        spec.step_impl(&mut step_b, s_impl.0.as_slice(), event.0.as_slice(), next_impl.0.as_slice());
    let step_s =
        spec.step_spec(&mut step_b, s_spec.0.as_slice(), event.0.as_slice(), next_spec.0.as_slice());
    let rel_next = spec.relation(&mut step_b, next_impl.0.as_slice(), next_spec.0.as_slice());

    step_b.add_assume(rel);
    step_b.add_assume(step_i);
    step_b.add_assume(step_s);
    step_b.set_goal(rel_next);

    let step_cert = match prove_bv(&step_b, opts, alloc) {
        BvVerdict::Proved(cert) => cert,
        BvVerdict::Refuted(ce) => return CoindVerdict::StepViolated(ce),
        BvVerdict::BudgetExceeded { conflicts, .. } => {
            return CoindVerdict::BudgetExceeded { phase: "refinement::step", conflicts };
        }
        BvVerdict::Refused { reason } => return CoindVerdict::Refused { reason },
    };

    let spec_desc = format_machine_spec_bytes(ref_name, spec_widths, event_widths, alloc);
    let impl_desc = format_machine_spec_bytes(ref_name, impl_widths, event_widths, alloc);
    let manifest = EffectManifest::pure_total();
    let (init_cnf, init_lrat) = cert_cnf_lrat(&init_cert);
    let (step_cnf, step_lrat) = cert_cnf_lrat(&step_cert);
    let envelope = seal_coinductive_lrat(
        ref_name,
        manifest,
        spec_desc.0.as_bytes(),
        impl_desc.0.as_bytes(),
        init_cnf,
        init_lrat,
        step_cnf,
        step_lrat,
        alloc,
    );

    let verified = match verify_pcc_envelope(&envelope, &manifest, alloc) {
        Ok(v) => v,
        Err(err) => {
            return CoindVerdict::Refused {
                reason: format_in!(
                    alloc,
                    "refinement `{ref_name}` failed PCC envelope audit: {}",
                    err.as_str()
                ),
            };
        }
    };

    CoindVerdict::Proved {
        name: AString::from_str_in(ref_name, alloc),
        init_cert,
        step_cert,
        envelope,
        verified,
    }
}

// ============================================================================
// Built-in Demo Transition Systems (`blaze prove --validate-worlds`)
// ============================================================================

/// Bounded ring-buffer reactive transition system.
///
/// - State: `head: u8`, `len: u8`, `cap: u8`
/// - Event: `op: u2` (`0 = Noop`, `1 = Push`, `2 = Pop`, `3 = Clear`)
/// - Coinductive invariant: `1 <= cap <= 128 && head < cap && len <= cap`
#[derive(Clone, Copy, Debug, Default)]
pub struct RingBufferMachine;

const RING_STATE_WIDTHS: [(&str, u8); 3] = [("head", 8), ("len", 8), ("cap", 8)];
const RING_EVENT_WIDTHS: [(&str, u8); 1] = [("op", 2)];

impl TransitionSystem for RingBufferMachine {
    fn name(&self) -> &str {
        "coind::ring_buffer"
    }

    fn state_widths(&self) -> &[(&str, u8)] {
        &RING_STATE_WIDTHS
    }

    fn event_widths(&self) -> &[(&str, u8)] {
        &RING_EVENT_WIDTHS
    }

    fn init(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
        let head = state[0];
        let len = state[1];
        let cap = state[2];
        let zero = mk_const(b, 8, 0);
        let one = mk_const(b, 8, 1);
        let max_cap = mk_const(b, 8, 128);

        let head_zero = b.cmp(BvCmp::Eq, head, zero);
        let len_zero = b.cmp(BvCmp::Eq, len, zero);
        let cap_ge_1 = b.cmp(BvCmp::Uge, cap, one);
        let cap_le_max = b.cmp(BvCmp::Ule, cap, max_cap);
        pred_and_all(b, &[head_zero, len_zero, cap_ge_1, cap_le_max])
    }

    fn invariant(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
        let head = state[0];
        let len = state[1];
        let cap = state[2];
        let one = mk_const(b, 8, 1);
        let max_cap = mk_const(b, 8, 128);

        let cap_ge_1 = b.cmp(BvCmp::Uge, cap, one);
        let cap_le_max = b.cmp(BvCmp::Ule, cap, max_cap);
        let head_lt_cap = b.cmp(BvCmp::Ult, head, cap);
        let len_le_cap = b.cmp(BvCmp::Ule, len, cap);
        pred_and_all(b, &[cap_ge_1, cap_le_max, head_lt_cap, len_le_cap])
    }

    fn step(
        &self,
        b: &mut BvBuilder<'_>,
        state: &[BvId],
        event: &[BvId],
        next_state: &[BvId],
    ) -> PredId {
        let head = state[0];
        let len = state[1];
        let cap = state[2];
        let op = event[0];
        let n_head = next_state[0];
        let n_len = next_state[1];
        let n_cap = next_state[2];

        let zero8 = mk_const(b, 8, 0);
        let one8 = mk_const(b, 8, 1);
        let op_noop = mk_const(b, 2, 0);
        let op_push = mk_const(b, 2, 1);
        let op_pop = mk_const(b, 2, 2);

        let is_noop = b.cmp(BvCmp::Eq, op, op_noop);
        let is_push = b.cmp(BvCmp::Eq, op, op_push);
        let is_pop = b.cmp(BvCmp::Eq, op, op_pop);

        // Push branch: if `len < cap` then `len + 1` else `len`; `head` unchanged.
        let can_push = b.cmp(BvCmp::Ult, len, cap);
        let len_plus_1 = b.bv_bin(BvBinOp::Add, len, one8);
        let push_len = b.bv_ite(can_push, len_plus_1, len);
        let push_head = head;

        // Pop branch: if `len > 0` then `len - 1` and wrap `head + 1` modulo `cap`.
        let can_pop = b.cmp(BvCmp::Ugt, len, zero8);
        let len_minus_1 = b.bv_bin(BvBinOp::Sub, len, one8);
        let pop_len = b.bv_ite(can_pop, len_minus_1, zero8);
        let head_plus_1 = b.bv_bin(BvBinOp::Add, head, one8);
        let wraps = b.cmp(BvCmp::Eq, head_plus_1, cap);
        let next_pop_head = b.bv_ite(wraps, zero8, head_plus_1);
        let pop_head = b.bv_ite(can_pop, next_pop_head, head);

        // Clear branch (`op == 3`): `head = 0`, `len = 0`.
        let sel_head_23 = b.bv_ite(is_pop, pop_head, zero8);
        let sel_head_123 = b.bv_ite(is_push, push_head, sel_head_23);
        let expected_head = b.bv_ite(is_noop, head, sel_head_123);

        let sel_len_23 = b.bv_ite(is_pop, pop_len, zero8);
        let sel_len_123 = b.bv_ite(is_push, push_len, sel_len_23);
        let expected_len = b.bv_ite(is_noop, len, sel_len_123);

        let eq_head = b.cmp(BvCmp::Eq, n_head, expected_head);
        let eq_len = b.cmp(BvCmp::Eq, n_len, expected_len);
        let eq_cap = b.cmp(BvCmp::Eq, n_cap, cap);
        pred_and_all(b, &[eq_head, eq_len, eq_cap])
    }
}

/// Bounded-retry protocol state machine with saturating ticks, resets, and exhaustion phase.
///
/// - State: `retries: u8`, `max_retries: u8`, `phase: u2`
///   (`0 = Idle`, `1 = Retrying`, `2 = Exhausted`, `3 = Succeeded`)
/// - Event: `ev: u2` (`0 = Tick`, `1 = Reset`, `2 = Succeed`, `3 = Hold`)
/// - Coinductive invariant:
///   `1 <= max_retries <= 200 && retries <= max_retries && (phase == 2 => retries == max_retries)`
#[derive(Clone, Copy, Debug, Default)]
pub struct BoundedRetryMachine;

const RETRY_STATE_WIDTHS: [(&str, u8); 3] = [("retries", 8), ("max_retries", 8), ("phase", 2)];
const RETRY_EVENT_WIDTHS: [(&str, u8); 1] = [("ev", 2)];

impl TransitionSystem for BoundedRetryMachine {
    fn name(&self) -> &str {
        "coind::bounded_retry"
    }

    fn state_widths(&self) -> &[(&str, u8)] {
        &RETRY_STATE_WIDTHS
    }

    fn event_widths(&self) -> &[(&str, u8)] {
        &RETRY_EVENT_WIDTHS
    }

    fn init(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
        let retries = state[0];
        let max_retries = state[1];
        let phase = state[2];

        let zero8 = mk_const(b, 8, 0);
        let one8 = mk_const(b, 8, 1);
        let cap200 = mk_const(b, 8, 200);
        let phase_idle = mk_const(b, 2, 0);

        let r_zero = b.cmp(BvCmp::Eq, retries, zero8);
        let max_ge_1 = b.cmp(BvCmp::Uge, max_retries, one8);
        let max_le_200 = b.cmp(BvCmp::Ule, max_retries, cap200);
        let p_idle = b.cmp(BvCmp::Eq, phase, phase_idle);
        pred_and_all(b, &[r_zero, max_ge_1, max_le_200, p_idle])
    }

    fn invariant(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
        let retries = state[0];
        let max_retries = state[1];
        let phase = state[2];

        let one8 = mk_const(b, 8, 1);
        let cap200 = mk_const(b, 8, 200);
        let phase_exhausted = mk_const(b, 2, 2);

        let max_ge_1 = b.cmp(BvCmp::Uge, max_retries, one8);
        let max_le_200 = b.cmp(BvCmp::Ule, max_retries, cap200);
        let bounded = b.cmp(BvCmp::Ule, retries, max_retries);
        let is_exhausted = b.cmp(BvCmp::Eq, phase, phase_exhausted);
        let at_limit = b.cmp(BvCmp::Eq, retries, max_retries);
        let exhausted_at_limit = b.pred_implies(is_exhausted, at_limit);
        pred_and_all(b, &[max_ge_1, max_le_200, bounded, exhausted_at_limit])
    }

    fn step(
        &self,
        b: &mut BvBuilder<'_>,
        state: &[BvId],
        event: &[BvId],
        next_state: &[BvId],
    ) -> PredId {
        let retries = state[0];
        let max_retries = state[1];
        let phase = state[2];
        let ev = event[0];
        let n_retries = next_state[0];
        let n_max = next_state[1];
        let n_phase = next_state[2];

        let zero8 = mk_const(b, 8, 0);
        let one8 = mk_const(b, 8, 1);
        let p_idle = mk_const(b, 2, 0);
        let p_retrying = mk_const(b, 2, 1);
        let p_exhausted = mk_const(b, 2, 2);
        let p_succeeded = mk_const(b, 2, 3);

        let ev_tick = mk_const(b, 2, 0);
        let ev_reset = mk_const(b, 2, 1);
        let ev_succeed = mk_const(b, 2, 2);

        let is_tick = b.cmp(BvCmp::Eq, ev, ev_tick);
        let is_reset = b.cmp(BvCmp::Eq, ev, ev_reset);
        let is_succeed = b.cmp(BvCmp::Eq, ev, ev_succeed);

        // Tick: increment up to `max_retries`, saturating in `Exhausted`.
        let can_inc = b.cmp(BvCmp::Ult, retries, max_retries);
        let inc_r = b.bv_bin(BvBinOp::Add, retries, one8);
        let tick_r = b.bv_ite(can_inc, inc_r, max_retries);
        let hits_max = b.cmp(BvCmp::Eq, inc_r, max_retries);
        let inc_phase = b.bv_ite(hits_max, p_exhausted, p_retrying);
        let tick_phase = b.bv_ite(can_inc, inc_phase, p_exhausted);

        // Select expected next `retries`.
        let r_reset_or_rest = b.bv_ite(is_reset, zero8, retries);
        let expected_r = b.bv_ite(is_tick, tick_r, r_reset_or_rest);

        // Select expected next `phase`.
        let ph_succ_or_hold = b.bv_ite(is_succeed, p_succeeded, phase);
        let ph_reset_or_rest = b.bv_ite(is_reset, p_idle, ph_succ_or_hold);
        let expected_phase = b.bv_ite(is_tick, tick_phase, ph_reset_or_rest);

        let eq_r = b.cmp(BvCmp::Eq, n_retries, expected_r);
        let eq_max = b.cmp(BvCmp::Eq, n_max, max_retries);
        let eq_phase = b.cmp(BvCmp::Eq, n_phase, expected_phase);
        pred_and_all(b, &[eq_r, eq_max, eq_phase])
    }
}

// ============================================================================
// Part A.2: k-Induction Coinductive Safety Prover
// ============================================================================

/// Outcome of proving a coinductive safety invariant via `k`-induction (`k = 1..=max_k`).
#[derive(Debug)]
pub enum KIndVerdict<'a> {
    Proved {
        name: AString<'a>,
        k: u32,
        base_certs: AVec<'a, LratCert<'a>>,
        step_cert: LratCert<'a>,
        envelope: PccEnvelope<'a>,
        verified: VerifiedArtifact<'a>,
    },
    /// Exact reachable counterexample trace of length `violation_step + 1` starting from `Init(s_0)`.
    ReachableViolation {
        violation_step: u32,
        counterexample: BvCounterexample<'a>,
    },
    BudgetExceeded {
        k_tried: u32,
        conflicts: u32,
    },
    Refused {
        reason: AString<'a>,
    },
}

/// Automatically proves safety invariants via `k`-induction over `k = 1..=max_k`:
///
/// For each `k`:
/// - Base step `k - 1`: checks
///   `Init(s_0) && Step(s_0, e_0, s_1) && ... && Step(s_{k-2}, e_{k-2}, s_{k-1}) => Inv(s_{k-1})`.
///   If refuted, returns [`KIndVerdict::ReachableViolation`] with `violation_step = k - 1`
///   immediately.
/// - Induction step `k`: checks
///   `(AND_{j=0..k} Inv(s_j)) && (AND_{j=0..k} Step(s_j, e_j, s_{j+1})) => Inv(s_k)`.
///   If proved, seals `(base_certs[last], step_cert)` into a canonical [`PccEnvelope`] via
///   [`seal_coinductive_lrat`], audits via [`verify_pcc_envelope`] against
///   [`EffectManifest::pure_total`], and returns [`KIndVerdict::Proved`].
///   If refuted, increases `k` and retries (the `k`-step counterexample may be unreachable).
pub fn prove_coinductive_k_induction<'a, S: TransitionSystem>(
    sys: &S,
    max_k: u32,
    opts: BvOpts,
    alloc: Alloc<'a>,
) -> KIndVerdict<'a> {
    let sys_name = sys.name();
    let state_widths = sys.state_widths();
    let event_widths = sys.event_widths();

    if max_k == 0 || max_k == u32::MAX {
        return KIndVerdict::Refused {
            reason: format_in!(
                alloc,
                "k-induction `{sys_name}` requires 1 <= max_k < u32::MAX, got {max_k}"
            ),
        };
    }
    if state_widths.is_empty() {
        return KIndVerdict::Refused {
            reason: format_in!(alloc, "k-induction `{sys_name}` has no state variables"),
        };
    }
    if let Err(reason) = validate_widths(sys_name, "state", state_widths, alloc) {
        return KIndVerdict::Refused { reason };
    }
    if let Err(reason) = validate_widths(sys_name, "event", event_widths, alloc) {
        return KIndVerdict::Refused { reason };
    }

    let mut base_certs = AVec::with_capacity_in(idx(max_k), alloc);
    let mut k: u32 = 1;
    while k <= max_k {
        let base_depth = k - 1;

        // Base step `base_depth = k - 1`:
        // `Init(s_0) && Step(s_0, e_0, s_1) && ... && Step(s_{k-2}, e_{k-2}, s_{k-1}) => Inv(s_{k-1})`.
        let mut base_b = BvBuilder::new_in(alloc);
        let base_states = add_state_frames(&mut base_b, state_widths, k, alloc);
        let init_pred = sys.init(
            &mut base_b,
            state_frame(base_states.0.as_slice(), state_widths.len(), 0),
        );
        base_b.add_assume(init_pred);

        let mut step_j: u32 = 0;
        while step_j < base_depth {
            let ev_prefix = format_scratch(alloc, format_args!("e{step_j}::"));
            let ev_vars = add_named_vars(&mut base_b, ev_prefix.0.as_str(), event_widths, alloc);
            let cur_s = idx(step_j);
            let nxt_s = idx(step_j + 1);
            let step_rel = sys.step(
                &mut base_b,
                state_frame(base_states.0.as_slice(), state_widths.len(), cur_s),
                ev_vars.0.as_slice(),
                state_frame(base_states.0.as_slice(), state_widths.len(), nxt_s),
            );
            base_b.add_assume(step_rel);
            step_j += 1;
        }
        let base_goal = sys.invariant(
            &mut base_b,
            state_frame(base_states.0.as_slice(), state_widths.len(), idx(base_depth)),
        );
        base_b.set_goal(base_goal);

        match prove_bv(&base_b, opts, alloc) {
            BvVerdict::Proved(cert) => {
                base_certs.push(cert);
            }
            BvVerdict::Refuted(counterexample) => {
                return KIndVerdict::ReachableViolation {
                    violation_step: base_depth,
                    counterexample,
                };
            }
            BvVerdict::BudgetExceeded { conflicts, .. } => {
                return KIndVerdict::BudgetExceeded { k_tried: k, conflicts };
            }
            BvVerdict::Refused { reason } => {
                return KIndVerdict::Refused { reason };
            }
        }

        // Induction step `k`:
        // `(AND_{j=0..k} Inv(s_j)) && (AND_{j=0..k} Step(s_j, e_j, s_{j+1})) => Inv(s_k)`.
        let mut ind_b = BvBuilder::new_in(alloc);
        let ind_states = add_state_frames(&mut ind_b, state_widths, k + 1, alloc);

        let mut j: u32 = 0;
        while j < k {
            let cur_s = idx(j);
            let nxt_s = idx(j + 1);
            let current = state_frame(ind_states.0.as_slice(), state_widths.len(), cur_s);
            let next = state_frame(ind_states.0.as_slice(), state_widths.len(), nxt_s);
            let inv_j = sys.invariant(&mut ind_b, current);
            ind_b.add_assume(inv_j);
            let ev_prefix = format_scratch(alloc, format_args!("e{j}::"));
            let ev_vars = add_named_vars(&mut ind_b, ev_prefix.0.as_str(), event_widths, alloc);
            let step_j = sys.step(&mut ind_b, current, ev_vars.0.as_slice(), next);
            ind_b.add_assume(step_j);
            j += 1;
        }
        let ind_goal = sys.invariant(
            &mut ind_b,
            state_frame(ind_states.0.as_slice(), state_widths.len(), idx(k)),
        );
        ind_b.set_goal(ind_goal);

        match prove_bv(&ind_b, opts, alloc) {
            BvVerdict::Proved(step_cert) => {
                let last_base_idx = base_certs.len() - 1;
                let (base_cnf, base_lrat) = cert_cnf_lrat(&base_certs[last_base_idx]);
                let (step_cnf, step_lrat) = cert_cnf_lrat(&step_cert);
                let spec_desc =
                    format_machine_spec_bytes(sys_name, state_widths, event_widths, alloc);
                let impl_desc =
                    format_scratch(alloc, format_args!("coind_k_induction:{sys_name}:k={k}"));
                let manifest = EffectManifest::pure_total();
                let envelope = seal_coinductive_lrat(
                    sys_name,
                    manifest,
                    spec_desc.0.as_bytes(),
                    impl_desc.0.as_bytes(),
                    base_cnf,
                    base_lrat,
                    step_cnf,
                    step_lrat,
                    alloc,
                );
                let verified = match verify_pcc_envelope(&envelope, &manifest, alloc) {
                    Ok(v) => v,
                    Err(err) => {
                        return KIndVerdict::Refused {
                            reason: format_in!(
                                alloc,
                                "k-induction `{sys_name}` (k={k}) failed PCC envelope audit: {}",
                                err.as_str()
                            ),
                        };
                    }
                };
                return KIndVerdict::Proved {
                    name: AString::from_str_in(sys_name, alloc),
                    k,
                    base_certs,
                    step_cert,
                    envelope,
                    verified,
                };
            }
            BvVerdict::Refuted(_) => {
                // Spurious induction counterexample at depth `k`; widen to `k + 1`.
            }
            BvVerdict::BudgetExceeded { conflicts, .. } => {
                return KIndVerdict::BudgetExceeded { k_tried: k, conflicts };
            }
            BvVerdict::Refused { reason } => {
                return KIndVerdict::Refused { reason };
            }
        }

        if k == max_k {
            break;
        }
        k += 1;
    }

    KIndVerdict::BudgetExceeded { k_tried: max_k, conflicts: 0 }
}

/// Cyclic 3-stage pipeline state machine whose safety property (`stage != 3`) is NOT 1-step
/// inductive (unreachable state `4` transitions directly into fault state `3`), yet IS proved
/// automatically at `k = 2` by [`prove_coinductive_k_induction`] because `step` never outputs `4`.
///
/// - State: `stage: u8` (`0 = Fetch`, `1 = Decode`, `2 = Execute`, `3 = Fault`, `4 = UnreachableTrap`)
/// - Event: `advance: u1` (`1 = advance stage`, `0 = hold valid stage`)
/// - Safety property: `stage != 3`
#[derive(Clone, Copy, Debug, Default)]
pub struct PipelineStageMachine;

const PIPELINE_STATE_WIDTHS: [(&str, u8); 1] = [("stage", 8)];
const PIPELINE_EVENT_WIDTHS: [(&str, u8); 1] = [("advance", 1)];

impl TransitionSystem for PipelineStageMachine {
    fn name(&self) -> &str {
        "coind::pipeline_stage"
    }

    fn state_widths(&self) -> &[(&str, u8)] {
        &PIPELINE_STATE_WIDTHS
    }

    fn event_widths(&self) -> &[(&str, u8)] {
        &PIPELINE_EVENT_WIDTHS
    }

    fn init(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
        let stage = state[0];
        let zero = mk_const(b, 8, 0);
        b.cmp(BvCmp::Eq, stage, zero)
    }

    fn invariant(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
        let stage = state[0];
        let fault = mk_const(b, 8, 3);
        b.cmp(BvCmp::Ne, stage, fault)
    }

    fn step(
        &self,
        b: &mut BvBuilder<'_>,
        state: &[BvId],
        event: &[BvId],
        next_state: &[BvId],
    ) -> PredId {
        let stage = state[0];
        let advance = event[0];
        let n_stage = next_state[0];

        let c0 = mk_const(b, 8, 0);
        let c1 = mk_const(b, 8, 1);
        let c2 = mk_const(b, 8, 2);
        let c3 = mk_const(b, 8, 3);
        let c4 = mk_const(b, 8, 4);
        let one1 = mk_const(b, 1, 1);

        let do_adv = b.cmp(BvCmp::Eq, advance, one1);
        let is_0 = b.cmp(BvCmp::Eq, stage, c0);
        let is_1 = b.cmp(BvCmp::Eq, stage, c1);
        let is_2 = b.cmp(BvCmp::Eq, stage, c2);
        let is_3 = b.cmp(BvCmp::Eq, stage, c3);
        let is_4 = b.cmp(BvCmp::Eq, stage, c4);

        let next_0 = b.bv_ite(do_adv, c1, c0);
        let next_1 = b.bv_ite(do_adv, c2, c1);
        let next_2 = b.bv_ite(do_adv, c0, c2);

        // `4 -> 3` breaks 1-step induction, while `else -> 0` ensures `4` has no predecessor.
        let t4 = b.bv_ite(is_4, c3, c0);
        let t3 = b.bv_ite(is_3, c3, t4);
        let t2 = b.bv_ite(is_2, next_2, t3);
        let t1 = b.bv_ite(is_1, next_1, t2);
        let expected = b.bv_ite(is_0, next_0, t1);
        b.cmp(BvCmp::Eq, n_stage, expected)
    }
}

// ============================================================================
// Part A.3: Coinductive Liveness / Progress Ranking-Function Prover
// ============================================================================

/// Extension of [`TransitionSystem`] with a completion predicate `done` and a well-founded
/// unsigned ranking function `V(s)` proving bounded progress:
/// `Inv(s) && !Done(s) && Step(s, e, s') => V(s') <u V(s)`.
pub trait LivenessSpec: TransitionSystem {
    /// States where the progress goal has been reached (no further decrease required).
    fn done(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId;
    /// Well-founded unsigned ranking measure `V(s)` that must strictly decrease while `!done(s)`.
    fn rank(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> BvId;
}

/// Outcome of proving liveness / progress via a well-founded unsigned ranking function.
#[derive(Debug)]
pub enum LivenessVerdict<'a> {
    Proved {
        name: AString<'a>,
        rank_cert: LratCert<'a>,
        envelope: PccEnvelope<'a>,
        verified: VerifiedArtifact<'a>,
    },
    /// Exact 1-step livelock / non-progress counterexample `(s, e, s')` where
    /// `Inv(s) && !Done(s) && Step(s, e, s') && V(s') >=u V(s)`.
    Livelock(BvCounterexample<'a>),
    BudgetExceeded {
        conflicts: u32,
    },
    Refused {
        reason: AString<'a>,
    },
}

/// Prove that `sys`'s unsigned ranking function `V(s)` strictly decreases on every non-done
/// transition (`Inv(s) && !Done(s) && Step(s, e, s') => V(s') <u V(s)`), sealing the fresh-checked
/// LRAT certificate into a canonical `BLAZE-PCC-V1` [`PccEnvelope`] and auditing it into a Rule-74
/// [`VerifiedArtifact`].
pub fn prove_liveness_rank<'a, L: LivenessSpec>(
    sys: &L,
    opts: BvOpts,
    alloc: Alloc<'a>,
) -> LivenessVerdict<'a> {
    let sys_name = sys.name();
    let state_widths = sys.state_widths();
    let event_widths = sys.event_widths();

    if state_widths.is_empty() {
        return LivenessVerdict::Refused {
            reason: format_in!(alloc, "liveness `{sys_name}` has no state variables"),
        };
    }
    if let Err(reason) = validate_widths(sys_name, "state", state_widths, alloc) {
        return LivenessVerdict::Refused { reason };
    }
    if let Err(reason) = validate_widths(sys_name, "event", event_widths, alloc) {
        return LivenessVerdict::Refused { reason };
    }

    let mut b = BvBuilder::new_in(alloc);
    let state = add_named_vars(&mut b, "", state_widths, alloc);
    let event = add_named_vars(&mut b, "ev::", event_widths, alloc);
    let next_state = add_named_vars(&mut b, "next::", state_widths, alloc);

    let inv_s = sys.invariant(&mut b, state.0.as_slice());
    let done_s = sys.done(&mut b, state.0.as_slice());
    let not_done_s = b.pred_not(done_s);
    let step_rel = sys.step(&mut b, state.0.as_slice(), event.0.as_slice(), next_state.0.as_slice());

    let rank_s = sys.rank(&mut b, state.0.as_slice());
    let rank_next = sys.rank(&mut b, next_state.0.as_slice());
    let w_cur = b.term_width(rank_s);
    let w_nxt = b.term_width(rank_next);
    if w_cur == 0 || w_cur > 64 || w_cur != w_nxt {
        return LivenessVerdict::Refused {
            reason: format_in!(
                alloc,
                "liveness `{sys_name}` rank bit-widths mismatch or invalid ({w_cur} vs {w_nxt})"
            ),
        };
    }

    let decreases = b.cmp(BvCmp::Ult, rank_next, rank_s);
    b.add_assume(inv_s);
    b.add_assume(not_done_s);
    b.add_assume(step_rel);
    b.set_goal(decreases);

    let rank_cert = match prove_bv(&b, opts, alloc) {
        BvVerdict::Proved(cert) => cert,
        BvVerdict::Refuted(ce) => return LivenessVerdict::Livelock(ce),
        BvVerdict::BudgetExceeded { conflicts, .. } => {
            return LivenessVerdict::BudgetExceeded { conflicts };
        }
        BvVerdict::Refused { reason } => return LivenessVerdict::Refused { reason },
    };

    let spec_desc = format_machine_spec_bytes(sys_name, state_widths, event_widths, alloc);
    let impl_desc = format_scratch(alloc, format_args!("coind_liveness_rank:{sys_name}:u{w_cur}"));
    let manifest = EffectManifest::pure_total();
    let (cnf_text, lrat_text) = cert_cnf_lrat(&rank_cert);
    let envelope = seal_bitvec_lrat(
        sys_name,
        manifest,
        spec_desc.0.as_bytes(),
        impl_desc.0.as_bytes(),
        cnf_text,
        lrat_text,
        alloc,
    );

    let verified = match verify_pcc_envelope(&envelope, &manifest, alloc) {
        Ok(v) => v,
        Err(err) => {
            return LivenessVerdict::Refused {
                reason: format_in!(
                    alloc,
                    "liveness `{sys_name}` failed PCC envelope audit: {}",
                    err.as_str()
                ),
            };
        }
    };

    LivenessVerdict::Proved {
        name: AString::from_str_in(sys_name, alloc),
        rank_cert,
        envelope,
        verified,
    }
}

/// Bounded countdown progress machine where both safety (`retries <= max_retries`) and liveness
/// (`done: retries == max_retries`, `rank: max_retries - retries`) are proved with LRAT + PCC.
#[derive(Clone, Copy, Debug, Default)]
pub struct CountdownProgressMachine;

const COUNTDOWN_STATE_WIDTHS: [(&str, u8); 2] = [("retries", 8), ("max_retries", 8)];
const COUNTDOWN_EVENT_WIDTHS: [(&str, u8); 0] = [];

impl TransitionSystem for CountdownProgressMachine {
    fn name(&self) -> &str {
        "coind::countdown_progress"
    }

    fn state_widths(&self) -> &[(&str, u8)] {
        &COUNTDOWN_STATE_WIDTHS
    }

    fn event_widths(&self) -> &[(&str, u8)] {
        &COUNTDOWN_EVENT_WIDTHS
    }

    fn init(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
        let retries = state[0];
        let max_retries = state[1];
        let zero = mk_const(b, 8, 0);
        let one = mk_const(b, 8, 1);
        let cap = mk_const(b, 8, 200);
        let r0 = b.cmp(BvCmp::Eq, retries, zero);
        let m_lo = b.cmp(BvCmp::Uge, max_retries, one);
        let m_hi = b.cmp(BvCmp::Ule, max_retries, cap);
        pred_and_all(b, &[r0, m_lo, m_hi])
    }

    fn invariant(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
        let retries = state[0];
        let max_retries = state[1];
        let one = mk_const(b, 8, 1);
        let cap = mk_const(b, 8, 200);
        let m_lo = b.cmp(BvCmp::Uge, max_retries, one);
        let m_hi = b.cmp(BvCmp::Ule, max_retries, cap);
        let bounded = b.cmp(BvCmp::Ule, retries, max_retries);
        pred_and_all(b, &[m_lo, m_hi, bounded])
    }

    fn step(
        &self,
        b: &mut BvBuilder<'_>,
        state: &[BvId],
        _event: &[BvId],
        next_state: &[BvId],
    ) -> PredId {
        let retries = state[0];
        let max_retries = state[1];
        let n_retries = next_state[0];
        let n_max = next_state[1];

        let one = mk_const(b, 8, 1);
        let can_inc = b.cmp(BvCmp::Ult, retries, max_retries);
        let inc_r = b.bv_bin(BvBinOp::Add, retries, one);
        let expected_r = b.bv_ite(can_inc, inc_r, max_retries);
        let eq_r = b.cmp(BvCmp::Eq, n_retries, expected_r);
        let eq_max = b.cmp(BvCmp::Eq, n_max, max_retries);
        b.pred_and(eq_r, eq_max)
    }
}

impl LivenessSpec for CountdownProgressMachine {
    fn done(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
        b.cmp(BvCmp::Eq, state[0], state[1])
    }

    fn rank(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> BvId {
        b.bv_bin(BvBinOp::Sub, state[1], state[0])
    }
}

// ============================================================================
// Part B: 2040 AI-Era Proof-Carrying CEGIS Synthesizer
// ============================================================================

/// Pure bitvector expression node inside a flat [`SynthProgram`] DAG pool.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SynthExpr {
    Var(u32),
    Const(u64),
    Un(BvUnOp, u32),
    Bin(BvBinOp, u32, u32),
    Ite {
        cmp: BvCmp,
        lhs: u32,
        rhs: u32,
        then_e: u32,
        else_e: u32,
    },
}

/// Synthesized bitvector program stored as a topologically ordered flat node pool.
#[derive(Debug)]
pub struct SynthProgram<'a> {
    pub nodes: AVec<'a, SynthExpr>,
    pub root: u32,
    pub width: u8,
}

fn eval_un_bv(op: BvUnOp, val: u64, width: u8) -> u64 {
    let mask = bv_mask(width);
    let v = val & mask;
    match op {
        BvUnOp::Not => (!v) & mask,
        BvUnOp::Neg => v.wrapping_neg() & mask,
    }
}

fn eval_bin_bv(op: BvBinOp, lhs: u64, rhs: u64, width: u8) -> u64 {
    let mask = bv_mask(width);
    let a = lhs & mask;
    let b = rhs & mask;
    let w64 = u64::from(width);
    match op {
        BvBinOp::Add => a.wrapping_add(b) & mask,
        BvBinOp::Sub => a.wrapping_sub(b) & mask,
        BvBinOp::Mul => a.wrapping_mul(b) & mask,
        BvBinOp::BitAnd => (a & b) & mask,
        BvBinOp::BitOr => (a | b) & mask,
        BvBinOp::BitXor => (a ^ b) & mask,
        BvBinOp::Shl => {
            if b >= w64 {
                0
            } else {
                let sh = b.truncate_to::<u32>();
                (a << sh) & mask
            }
        }
        BvBinOp::LShr => {
            if b >= w64 {
                0
            } else {
                let sh = b.truncate_to::<u32>();
                (a >> sh) & mask
            }
        }
        BvBinOp::AShr => {
            let sa = bv_sign_extend(a, width);
            if b >= w64 {
                if sa < 0 { mask } else { 0 }
            } else {
                let sh = b.truncate_to::<u32>();
                (sa >> sh).cast_unsigned() & mask
            }
        }
        BvBinOp::UDiv => {
            if b == 0 {
                0
            } else {
                (a / b) & mask
            }
        }
        BvBinOp::URem => {
            if b == 0 {
                a
            } else {
                (a % b) & mask
            }
        }
    }
}

fn eval_cmp_bv(cmp: BvCmp, lhs: u64, rhs: u64, width: u8) -> bool {
    let mask = bv_mask(width);
    let a = lhs & mask;
    let b = rhs & mask;
    match cmp {
        BvCmp::Eq => a == b,
        BvCmp::Ne => a != b,
        BvCmp::Ult => a < b,
        BvCmp::Ule => a <= b,
        BvCmp::Ugt => a > b,
        BvCmp::Uge => a >= b,
        BvCmp::Slt => bv_sign_extend(a, width) < bv_sign_extend(b, width),
        BvCmp::Sle => bv_sign_extend(a, width) <= bv_sign_extend(b, width),
        BvCmp::Sgt => bv_sign_extend(a, width) > bv_sign_extend(b, width),
        BvCmp::Sge => bv_sign_extend(a, width) >= bv_sign_extend(b, width),
    }
}

fn eval_node_rec(nodes: &[SynthExpr], node_id: u32, width: u8, env: &[u64]) -> u64 {
    let pos = idx(node_id);
    if pos >= nodes.len() {
        return 0;
    }
    let mask = bv_mask(width);
    match nodes[pos] {
        SynthExpr::Var(i) => {
            let p = idx(i);
            if p < env.len() { env[p] & mask } else { 0 }
        }
        SynthExpr::Const(v) => v & mask,
        SynthExpr::Un(op, a) => {
            let va = eval_node_rec(nodes, a, width, env);
            eval_un_bv(op, va, width)
        }
        SynthExpr::Bin(op, a, c) => {
            let va = eval_node_rec(nodes, a, width, env);
            let vc = eval_node_rec(nodes, c, width, env);
            eval_bin_bv(op, va, vc, width)
        }
        SynthExpr::Ite { cmp, lhs, rhs, then_e, else_e } => {
            let vl = eval_node_rec(nodes, lhs, width, env);
            let vr = eval_node_rec(nodes, rhs, width, env);
            if eval_cmp_bv(cmp, vl, vr, width) {
                eval_node_rec(nodes, then_e, width, env)
            } else {
                eval_node_rec(nodes, else_e, width, env)
            }
        }
    }
}

fn lower_node_rec(
    nodes: &[SynthExpr],
    node_id: u32,
    width: u8,
    b: &mut BvBuilder<'_>,
    param_ids: &[BvId],
) -> BvId {
    let pos = idx(node_id);
    match nodes[pos] {
        SynthExpr::Var(i) => param_ids[idx(i)],
        SynthExpr::Const(v) => mk_const(b, width, v),
        SynthExpr::Un(op, a) => {
            let va = lower_node_rec(nodes, a, width, b, param_ids);
            b.bv_un(op, va)
        }
        SynthExpr::Bin(op, a, c) => {
            let va = lower_node_rec(nodes, a, width, b, param_ids);
            let vc = lower_node_rec(nodes, c, width, b, param_ids);
            b.bv_bin(op, va, vc)
        }
        SynthExpr::Ite { cmp, lhs, rhs, then_e, else_e } => {
            let vl = lower_node_rec(nodes, lhs, width, b, param_ids);
            let vr = lower_node_rec(nodes, rhs, width, b, param_ids);
            let cond = b.cmp(cmp, vl, vr);
            let vt = lower_node_rec(nodes, then_e, width, b, param_ids);
            let ve = lower_node_rec(nodes, else_e, width, b, param_ids);
            b.bv_ite(cond, vt, ve)
        }
    }
}

fn bin_op_rust_symbol(op: BvBinOp) -> &'static str {
    match op {
        BvBinOp::Add => "+",
        BvBinOp::Sub => "-",
        BvBinOp::Mul => "*",
        BvBinOp::BitAnd => "&",
        BvBinOp::BitOr => "|",
        BvBinOp::BitXor => "^",
        BvBinOp::Shl => "<<",
        BvBinOp::LShr => ">>",
        BvBinOp::AShr => ">>",
        BvBinOp::UDiv => "/",
        BvBinOp::URem => "%",
    }
}

fn cmp_op_rust_symbol(cmp: BvCmp) -> &'static str {
    match cmp {
        BvCmp::Eq => "==",
        BvCmp::Ne => "!=",
        BvCmp::Ult | BvCmp::Slt => "<",
        BvCmp::Ule | BvCmp::Sle => "<=",
        BvCmp::Ugt | BvCmp::Sgt => ">",
        BvCmp::Uge | BvCmp::Sge => ">=",
    }
}

fn write_node_rust(
    out: &mut impl Write,
    nodes: &[SynthExpr],
    node_id: u32,
    param_names: &[&str],
) -> fmt::Result {
    let pos = idx(node_id);
    if pos >= nodes.len() {
        return out.write_str("0");
    }
    match nodes[pos] {
        SynthExpr::Var(i) => {
            let p = idx(i);
            if let Some(name) = param_names.get(p) {
                out.write_str(name)
            } else {
                write!(out, "p{i}")
            }
        }
        SynthExpr::Const(v) => write!(out, "{v}"),
        SynthExpr::Un(op, a) => {
            let (prefix, suffix) = match op {
                BvUnOp::Not => ("(!", ")"),
                BvUnOp::Neg => ("(", ".wrapping_neg())"),
            };
            out.write_str(prefix)?;
            write_node_rust(out, nodes, a, param_names)?;
            out.write_str(suffix)
        }
        SynthExpr::Bin(op, a, c) => {
            let sym = bin_op_rust_symbol(op);
            out.write_char('(')?;
            write_node_rust(out, nodes, a, param_names)?;
            write!(out, " {sym} ")?;
            write_node_rust(out, nodes, c, param_names)?;
            out.write_char(')')
        }
        SynthExpr::Ite { cmp, lhs, rhs, then_e, else_e } => {
            let sym = cmp_op_rust_symbol(cmp);
            out.write_str("if ")?;
            write_node_rust(out, nodes, lhs, param_names)?;
            write!(out, " {sym} ")?;
            write_node_rust(out, nodes, rhs, param_names)?;
            out.write_str(" { ")?;
            write_node_rust(out, nodes, then_e, param_names)?;
            out.write_str(" } else { ")?;
            write_node_rust(out, nodes, else_e, param_names)?;
            out.write_str(" }")
        }
    }
}

impl<'a> SynthProgram<'a> {
    /// Evaluate the synthesized program on concrete parameter values `env`.
    pub fn eval(&self, env: &[u64]) -> u64 {
        eval_node_rec(self.nodes.as_slice(), self.root, self.width, env)
    }

    /// Lower the synthesized program into `b` over `param_ids`.
    pub fn lower_to_bv(&self, b: &mut BvBuilder<'_>, param_ids: &[BvId]) -> BvId {
        lower_node_rec(self.nodes.as_slice(), self.root, self.width, b, param_ids)
    }

    /// Render the synthesized program as clean, idiomatic Rust source.
    pub fn format_rust<'b>(&self, param_names: &[&str], alloc: Alloc<'b>) -> AString<'b> {
        let mut out = AString::new_in(alloc);
        write_node_rust(&mut out, self.nodes.as_slice(), self.root, param_names)
            .expect("formatting into an owned string is infallible");
        out
    }
}

/// Pure specification of a function to synthesize with proof-carrying CEGIS.
pub trait SynthSpec {
    fn name(&self) -> &str;
    fn params(&self) -> &[(&str, u8)];
    fn out_width(&self) -> u8;
    fn requires(&self, b: &mut BvBuilder<'_>, params: &[BvId]) -> PredId;
    fn ensures(&self, b: &mut BvBuilder<'_>, params: &[BvId], result: BvId) -> PredId;
}

/// Configuration for [`synthesize_verified_impl`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CegisOpts {
    pub max_depth: u8,
    pub max_candidates: u32,
    pub max_cegis_rounds: u32,
    pub bv_opts: BvOpts,
}

impl CegisOpts {
    pub fn default_fast() -> Self {
        Self {
            max_depth: 2,
            max_candidates: 4096,
            max_cegis_rounds: 32,
            bv_opts: BvOpts::default_fast(),
        }
    }
}

impl Default for CegisOpts {
    fn default() -> Self {
        Self::default_fast()
    }
}

/// Result of running Proof-Carrying CEGIS synthesis on a [`SynthSpec`].
#[derive(Debug)]
pub enum SynthVerdict<'a> {
    Synthesized {
        name: AString<'a>,
        program: SynthProgram<'a>,
        rust_source: AString<'a>,
        cert: LratCert<'a>,
        envelope: PccEnvelope<'a>,
        verified: VerifiedArtifact<'a>,
        cegis_rounds: u32,
        candidates_pruned: u32,
    },
    NotFound {
        candidates_checked: u32,
        cegis_rounds: u32,
    },
}

// ----------------------------------------------------------------------------
// Compact Sub-DAG Extraction & Observational-Equivalence Deduplication Table
// ----------------------------------------------------------------------------

fn copy_reachable_node<'a>(
    pool: &[SynthExpr],
    node_id: u32,
    remap: &mut [u32],
    out: &mut AVec<'a, SynthExpr>,
) -> u32 {
    let pos = idx(node_id);
    if remap[pos] != u32::MAX {
        return remap[pos];
    }
    let mapped = match pool[pos] {
        SynthExpr::Var(i) => SynthExpr::Var(i),
        SynthExpr::Const(v) => SynthExpr::Const(v),
        SynthExpr::Un(op, a) => {
            let ma = copy_reachable_node(pool, a, remap, out);
            SynthExpr::Un(op, ma)
        }
        SynthExpr::Bin(op, a, c) => {
            let ma = copy_reachable_node(pool, a, remap, out);
            let mc = copy_reachable_node(pool, c, remap, out);
            SynthExpr::Bin(op, ma, mc)
        }
        SynthExpr::Ite { cmp, lhs, rhs, then_e, else_e } => {
            let ml = copy_reachable_node(pool, lhs, remap, out);
            let mr = copy_reachable_node(pool, rhs, remap, out);
            let mt = copy_reachable_node(pool, then_e, remap, out);
            let me = copy_reachable_node(pool, else_e, remap, out);
            SynthExpr::Ite { cmp, lhs: ml, rhs: mr, then_e: mt, else_e: me }
        }
    };
    let new_id = len32(out.len()).unwrap_or(u32::MAX);
    out.push(mapped);
    remap[pos] = new_id;
    new_id
}

fn extract_minimal_program<'a>(
    pool: &[SynthExpr],
    candidate: SynthExpr,
    width: u8,
    alloc: Alloc<'a>,
) -> SynthProgram<'a> {
    let mut remap_storage = with alloc = alloc {
        guard(Vec::from_elem(u32::MAX, pool.len()), alloc)
    };
    let remap = &mut remap_storage.0;
    let mut nodes = AVec::new_in(alloc);
    let root_expr = match candidate {
        SynthExpr::Var(i) => SynthExpr::Var(i),
        SynthExpr::Const(v) => SynthExpr::Const(v),
        SynthExpr::Un(op, a) => {
            let ma = copy_reachable_node(pool, a, remap.as_mut_slice(), &mut nodes);
            SynthExpr::Un(op, ma)
        }
        SynthExpr::Bin(op, a, c) => {
            let ma = copy_reachable_node(pool, a, remap.as_mut_slice(), &mut nodes);
            let mc = copy_reachable_node(pool, c, remap.as_mut_slice(), &mut nodes);
            SynthExpr::Bin(op, ma, mc)
        }
        SynthExpr::Ite { cmp, lhs, rhs, then_e, else_e } => {
            let ml = copy_reachable_node(pool, lhs, remap.as_mut_slice(), &mut nodes);
            let mr = copy_reachable_node(pool, rhs, remap.as_mut_slice(), &mut nodes);
            let mt = copy_reachable_node(pool, then_e, remap.as_mut_slice(), &mut nodes);
            let me = copy_reachable_node(pool, else_e, remap.as_mut_slice(), &mut nodes);
            SynthExpr::Ite { cmp, lhs: ml, rhs: mr, then_e: mt, else_e: me }
        }
    };
    let root = len32(nodes.len()).unwrap_or(u32::MAX);
    nodes.push(root_expr);
    SynthProgram { nodes, root, width }
}

fn hash_signature(outs: &[u64]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &v in outs {
        h ^= v;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

struct ObsEquivPool<'a> {
    nodes: Guarded<'a, Vec<SynthExpr>>,
    /// Flat row-major matrix: candidate `c` owns `sig_data[c * stride .. (c + 1) * stride]`.
    sig_data: Guarded<'a, Vec<u64>>,
    stride: usize,
    /// Open-addressed hash table storing `candidate_idx + 1` (`0` = empty).
    buckets: Guarded<'a, Vec<u32>>,
}

impl<'a> ObsEquivPool<'a> {
    fn new_in(stride: usize, alloc: Alloc<'a>) -> Self {
        let cap = 2048usize;
        with alloc = alloc {
            Self {
                nodes: guard(Vec::with_capacity(512), alloc),
                sig_data: guard(Vec::with_capacity(512usize.saturating_mul(stride)), alloc),
                stride,
                buckets: guard(Vec::from_elem(0u32, cap), alloc),
            }
        }
    }

    fn sig_slice(&self, node_idx: usize) -> &[u64] {
        let start = node_idx * self.stride;
        &self.sig_data.0[start..start + self.stride]
    }

    fn grow_buckets(&mut self, alloc: Alloc<'a>) {
        let new_cap = self.buckets.0.len() * 2;
        let mask = new_cap - 1;
        let mut next = with alloc = alloc { guard(Vec::from_elem(0u32, new_cap), alloc) };
        let count = self.nodes.0.len();
        let mut i = 0usize;
        while i < count {
            let h = hash_signature(self.sig_slice(i));
            let mut slot = h.truncate_to::<usize>() & mask;
            while next.0[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            next.0[slot] = len32(i + 1).unwrap_or(u32::MAX);
            i += 1;
        }
        self.buckets = next;
    }

    /// Insert `expr` with signature `outs` if no observationally equivalent expression exists.
    /// Returns `true` if inserted, `false` if pruned as a duplicate.
    fn try_insert(&mut self, expr: SynthExpr, outs: &[u64], alloc: Alloc<'a>) -> bool {
        if self.stride == 0 {
            with alloc = alloc {
                self.nodes.0.push(expr);
            }
            return true;
        }
        if (self.nodes.0.len() + 1) * 2 >= self.buckets.0.len() {
            self.grow_buckets(alloc);
        }
        let mask = self.buckets.0.len() - 1;
        let h = hash_signature(outs);
        let mut slot = h.truncate_to::<usize>() & mask;
        loop {
            let entry = self.buckets.0[slot];
            if entry == 0 {
                let new_idx = self.nodes.0.len();
                with alloc = alloc {
                    self.nodes.0.push(expr);
                    self.sig_data.0.extend_from_slice(outs);
                }
                self.buckets.0[slot] = len32(new_idx + 1).unwrap_or(u32::MAX);
                return true;
            }
            let existing = idx(entry - 1);
            if self.sig_slice(existing) == outs {
                return false;
            }
            slot = (slot + 1) & mask;
        }
    }
}

fn eval_expr_across_corpus(
    expr: SynthExpr,
    width: u8,
    corpus: &[u64],
    num_params: usize,
    corpus_len: usize,
    pool: &ObsEquivPool<'_>,
    scratch_outs: &mut Vec<u64>,
) using alloc: Alloc<'_> {
    scratch_outs.clear();
    let mask = bv_mask(width);
    match expr {
        SynthExpr::Var(p) => {
            let pi = idx(p);
            let mut row = 0usize;
            while row < corpus_len {
                let v = corpus[row * num_params + pi] & mask;
                scratch_outs.push(v);
                row += 1;
            }
        }
        SynthExpr::Const(c) => {
            let masked = c & mask;
            let mut row = 0usize;
            while row < corpus_len {
                scratch_outs.push(masked);
                row += 1;
            }
        }
        SynthExpr::Un(op, a) => {
            let sa = pool.sig_slice(idx(a));
            let mut row = 0usize;
            while row < corpus_len {
                scratch_outs.push(eval_un_bv(op, sa[row], width));
                row += 1;
            }
        }
        SynthExpr::Bin(op, a, c) => {
            let sa = pool.sig_slice(idx(a));
            let sc = pool.sig_slice(idx(c));
            let mut row = 0usize;
            while row < corpus_len {
                scratch_outs.push(eval_bin_bv(op, sa[row], sc[row], width));
                row += 1;
            }
        }
        SynthExpr::Ite { cmp, lhs, rhs, then_e, else_e } => {
            let sl = pool.sig_slice(idx(lhs));
            let sr = pool.sig_slice(idx(rhs));
            let st = pool.sig_slice(idx(then_e));
            let se = pool.sig_slice(idx(else_e));
            let mut row = 0usize;
            while row < corpus_len {
                let v = if eval_cmp_bv(cmp, sl[row], sr[row], width) {
                    st[row]
                } else {
                    se[row]
                };
                scratch_outs.push(v);
                row += 1;
            }
        }
    }
}

fn passes_corpus(
    eval_b: &BvBuilder<'_>,
    ens_pred: PredId,
    corpus: &[u64],
    num_params: usize,
    corpus_len: usize,
    cand_outs: &[u64],
    eval_env: &mut [u64],
) -> bool {
    let mut row = 0usize;
    while row < corpus_len {
        let base = row * num_params;
        let mut p = 0usize;
        while p < num_params {
            eval_env[p] = corpus[base + p];
            p += 1;
        }
        eval_env[num_params] = cand_outs[row];
        if !eval_b.eval_pred(ens_pred, eval_env, &[]) {
            return false;
        }
        row += 1;
    }
    true
}

fn corpus_contains(corpus: &[u64], num_params: usize, corpus_len: usize, tuple: &[u64]) -> bool {
    let mut row = 0usize;
    while row < corpus_len {
        let base = row * num_params;
        if &corpus[base..base + num_params] == tuple {
            return true;
        }
        row += 1;
    }
    false
}

fn seed_initial_corpus<'a>(
    eval_b: &BvBuilder<'_>,
    req_pred: PredId,
    params: &[(&str, u8)],
    eval_env: &mut [u64],
    alloc: Alloc<'a>,
) -> (Guarded<'a, Vec<u64>>, usize) {
    let num_params = params.len();
    let mut corpus = guard(Vec::new(), alloc);
    let mut corpus_len = 0usize;
    let max_seeds = 2usize;

    // Small ordered corner table; kept tiny (2 seeds) so CEGIS actively engages SAT
    // counterexample feedback rather than brute-forcing concrete tables.
    let raw_patterns: [[u64; 4]; 12] = [
        [0, 0, 0, 0],
        [0, 1, 0, 1],
        [1, 1, 1, 1],
        [1, 2, 3, 4],
        [2, 1, 0, 2],
        [3, 5, 7, 11],
        [7, 3, 1, 0],
        [15, 16, 17, 18],
        [42, 13, 5, 9],
        [128, 1, 2, 3],
        [u64::MAX, 0, 1, 2],
        [u64::MAX, u64::MAX, 0, 1],
    ];

    for pat in &raw_patterns {
        if corpus_len >= max_seeds {
            break;
        }
        let mut p = 0usize;
        while p < num_params {
            let mask = bv_mask(params[p].1);
            let val = pat[p % 4] & mask;
            eval_env[p] = val;
            p += 1;
        }
        eval_env[num_params] = 0;
        let row = &eval_env[..num_params];
        if eval_b.eval_pred(req_pred, eval_env, &[])
            && !corpus_contains(corpus.0.as_slice(), num_params, corpus_len, row)
        {
            with alloc = alloc {
                corpus.0.extend_from_slice(row);
            }
            corpus_len += 1;
        }
    }

    (corpus, corpus_len)
}

const BIN_OPS_ORDERED: [BvBinOp; 8] = [
    BvBinOp::BitXor,
    BvBinOp::BitAnd,
    BvBinOp::BitOr,
    BvBinOp::Shl,
    BvBinOp::LShr,
    BvBinOp::Sub,
    BvBinOp::Add,
    BvBinOp::Mul,
];

const UN_OPS_ORDERED: [BvUnOp; 2] = [BvUnOp::Not, BvUnOp::Neg];
const ITE_CMPS_ORDERED: [BvCmp; 4] = [BvCmp::Ult, BvCmp::Ule, BvCmp::Eq, BvCmp::Slt];

fn is_commutative_bin(op: BvBinOp) -> bool {
    matches!(
        op,
        BvBinOp::BitXor | BvBinOp::BitAnd | BvBinOp::BitOr | BvBinOp::Add | BvBinOp::Mul
    )
}

fn is_self_trivial_bin(op: BvBinOp) -> bool {
    matches!(op, BvBinOp::BitXor | BvBinOp::BitAnd | BvBinOp::BitOr | BvBinOp::Sub)
}

struct RoundSearchResult<'a> {
    candidate: Option<SynthProgram<'a>>,
    checked: u32,
    pruned: u32,
}

fn test_and_maybe_store<'a>(
    expr: SynthExpr,
    store_in_pool: bool,
    width: u8,
    eval_b: &BvBuilder<'_>,
    ens_pred: PredId,
    corpus: &[u64],
    num_params: usize,
    corpus_len: usize,
    pool: &mut ObsEquivPool<'a>,
    scratch_outs: &mut Vec<u64>,
    eval_env: &mut [u64],
    checked: &mut u32,
    pruned: &mut u32,
    alloc: Alloc<'a>,
) -> Option<SynthProgram<'a>> {
    *checked = checked.saturating_add(1);
    with alloc = alloc {
        eval_expr_across_corpus(expr, width, corpus, num_params, corpus_len, pool, scratch_outs);
    }
    if passes_corpus(
        eval_b,
        ens_pred,
        corpus,
        num_params,
        corpus_len,
        scratch_outs.as_slice(),
        eval_env,
    ) {
        return Some(extract_minimal_program(pool.nodes.0.as_slice(), expr, width, alloc));
    }
    *pruned = pruned.saturating_add(1);
    if store_in_pool {
        let inserted = pool.try_insert(expr, scratch_outs.as_slice(), alloc);
        if !inserted {
            *pruned = pruned.saturating_add(1);
        }
    }
    None
}

fn enumerate_candidate_for_corpus<'a>(
    params: &[(&str, u8)],
    out_width: u8,
    opts: CegisOpts,
    eval_b: &BvBuilder<'_>,
    ens_pred: PredId,
    corpus: &[u64],
    corpus_len: usize,
    eval_env: &mut [u64],
    alloc: Alloc<'a>,
) -> RoundSearchResult<'a> {
    let num_params = params.len();
    let mut pool = ObsEquivPool::new_in(corpus_len, alloc);
    let mut scratch_storage = with alloc = alloc {
        guard(Vec::with_capacity(corpus_len), alloc)
    };
    let scratch_outs = &mut scratch_storage.0;
    let mut checked: u32 = 0;
    let mut pruned: u32 = 0;
    let store_d0 = opts.max_depth >= 1;
    let store_d1 = opts.max_depth >= 2;
    let mask = bv_mask(out_width);

    // ------------------------------------------------------------------------
    // Depth 0: parameters matching `out_width` + canonical constants `{0, 1, 2, mask}`.
    // ------------------------------------------------------------------------
    let mut p = 0usize;
    while p < num_params && checked < opts.max_candidates {
        if params[p].1 == out_width {
            let pid = len32(p).unwrap_or(0);
            if let Some(prog) = test_and_maybe_store(
                SynthExpr::Var(pid),
                store_d0,
                out_width,
                eval_b,
                ens_pred,
                corpus,
                num_params,
                corpus_len,
                &mut pool,
                scratch_outs,
                eval_env,
                &mut checked,
                &mut pruned,
                alloc,
            ) {
                return RoundSearchResult { candidate: Some(prog), checked, pruned };
            }
        }
        p += 1;
    }

    let seed_consts: [u64; 4] = [0, 1, 2, mask];
    for &c in &seed_consts {
        if checked >= opts.max_candidates {
            break;
        }
        if let Some(prog) = test_and_maybe_store(
            SynthExpr::Const(c & mask),
            store_d0,
            out_width,
            eval_b,
            ens_pred,
            corpus,
            num_params,
            corpus_len,
            &mut pool,
            scratch_outs,
            eval_env,
            &mut checked,
            &mut pruned,
            alloc,
        ) {
            return RoundSearchResult { candidate: Some(prog), checked, pruned };
        }
    }

    if opts.max_depth == 0 {
        return RoundSearchResult { candidate: None, checked, pruned };
    }

    let d0_end = pool.nodes.0.len();

    // ------------------------------------------------------------------------
    // Depth 1: Unary + Binary over Depth 0 atoms.
    // ------------------------------------------------------------------------
    for &op in &UN_OPS_ORDERED {
        let mut i = 0usize;
        while i < d0_end && checked < opts.max_candidates {
            let id_i = len32(i).unwrap_or(0);
            if let Some(prog) = test_and_maybe_store(
                SynthExpr::Un(op, id_i),
                store_d1,
                out_width,
                eval_b,
                ens_pred,
                corpus,
                num_params,
                corpus_len,
                &mut pool,
                scratch_outs,
                eval_env,
                &mut checked,
                &mut pruned,
                alloc,
            ) {
                return RoundSearchResult { candidate: Some(prog), checked, pruned };
            }
            i += 1;
        }
    }

    for &op in &BIN_OPS_ORDERED {
        let comm = is_commutative_bin(op);
        let self_triv = is_self_trivial_bin(op);
        let mut i = 0usize;
        while i < d0_end && checked < opts.max_candidates {
            let mut j = if comm { i } else { 0 };
            while j < d0_end && checked < opts.max_candidates {
                if self_triv && i == j {
                    j += 1;
                    continue;
                }
                let id_i = len32(i).unwrap_or(0);
                let id_j = len32(j).unwrap_or(0);
                if let Some(prog) = test_and_maybe_store(
                    SynthExpr::Bin(op, id_i, id_j),
                    store_d1,
                    out_width,
                    eval_b,
                    ens_pred,
                    corpus,
                    num_params,
                    corpus_len,
                    &mut pool,
                    scratch_outs,
                    eval_env,
                    &mut checked,
                    &mut pruned,
                    alloc,
                ) {
                    return RoundSearchResult { candidate: Some(prog), checked, pruned };
                }
                j += 1;
            }
            i += 1;
        }
    }

    if opts.max_depth == 1 {
        return RoundSearchResult { candidate: None, checked, pruned };
    }

    let d1_end = pool.nodes.0.len();

    // ------------------------------------------------------------------------
    // Depth 2a: `Ite` over Depth 0 comparisons and branches (finds `max`, `min`, clamping fast).
    // ------------------------------------------------------------------------
    for &cmp in &ITE_CMPS_ORDERED {
        let mut lhs = 0usize;
        while lhs < d0_end && checked < opts.max_candidates {
            let mut rhs = 0usize;
            while rhs < d0_end && checked < opts.max_candidates {
                if lhs == rhs {
                    rhs += 1;
                    continue;
                }
                let mut then_e = 0usize;
                while then_e < d0_end && checked < opts.max_candidates {
                    let mut else_e = 0usize;
                    while else_e < d0_end && checked < opts.max_candidates {
                        if then_e == else_e {
                            else_e += 1;
                            continue;
                        }
                        let expr = SynthExpr::Ite {
                            cmp,
                            lhs: len32(lhs).unwrap_or(0),
                            rhs: len32(rhs).unwrap_or(0),
                            then_e: len32(then_e).unwrap_or(0),
                            else_e: len32(else_e).unwrap_or(0),
                        };
                        if let Some(prog) = test_and_maybe_store(
                            expr,
                            false,
                            out_width,
                            eval_b,
                            ens_pred,
                            corpus,
                            num_params,
                            corpus_len,
                            &mut pool,
                            scratch_outs,
                            eval_env,
                            &mut checked,
                            &mut pruned,
                            alloc,
                        ) {
                            return RoundSearchResult { candidate: Some(prog), checked, pruned };
                        }
                        else_e += 1;
                    }
                    then_e += 1;
                }
                rhs += 1;
            }
            lhs += 1;
        }
    }

    // ------------------------------------------------------------------------
    // Depth 2b: Binary compositions combining Depth 0 and Depth 1 (e.g. `x & (x - 1)`).
    // ------------------------------------------------------------------------
    for &op in &BIN_OPS_ORDERED {
        let comm = is_commutative_bin(op);
        let mut i = 0usize;
        while i < d0_end && checked < opts.max_candidates {
            let mut j = d0_end;
            while j < d1_end && checked < opts.max_candidates {
                let id_i = len32(i).unwrap_or(0);
                let id_j = len32(j).unwrap_or(0);
                if let Some(prog) = test_and_maybe_store(
                    SynthExpr::Bin(op, id_i, id_j),
                    false,
                    out_width,
                    eval_b,
                    ens_pred,
                    corpus,
                    num_params,
                    corpus_len,
                    &mut pool,
                    scratch_outs,
                    eval_env,
                    &mut checked,
                    &mut pruned,
                    alloc,
                ) {
                    return RoundSearchResult { candidate: Some(prog), checked, pruned };
                }
                if !comm && checked < opts.max_candidates {
                    if let Some(prog) = test_and_maybe_store(
                        SynthExpr::Bin(op, id_j, id_i),
                        false,
                        out_width,
                        eval_b,
                        ens_pred,
                        corpus,
                        num_params,
                        corpus_len,
                        &mut pool,
                        scratch_outs,
                        eval_env,
                        &mut checked,
                        &mut pruned,
                        alloc,
                    ) {
                        return RoundSearchResult { candidate: Some(prog), checked, pruned };
                    }
                }
                j += 1;
            }
            i += 1;
        }
    }

    // ------------------------------------------------------------------------
    // Depth 2c: Unary over Depth 1 nodes.
    // ------------------------------------------------------------------------
    for &op in &UN_OPS_ORDERED {
        let mut j = d0_end;
        while j < d1_end && checked < opts.max_candidates {
            let id_j = len32(j).unwrap_or(0);
            if let Some(prog) = test_and_maybe_store(
                SynthExpr::Un(op, id_j),
                false,
                out_width,
                eval_b,
                ens_pred,
                corpus,
                num_params,
                corpus_len,
                &mut pool,
                scratch_outs,
                eval_env,
                &mut checked,
                &mut pruned,
                alloc,
            ) {
                return RoundSearchResult { candidate: Some(prog), checked, pruned };
            }
            j += 1;
        }
    }

    RoundSearchResult { candidate: None, checked, pruned }
}

/// Synthesize a provably-correct bitvector implementation from `spec` using Counterexample-Guided
/// Inductive Synthesis (CEGIS) backed by Blaze's exact CDCL+LRAT verifier and Rule-74 PCC sealing.
pub fn synthesize_verified_impl<'a, S: SynthSpec>(
    spec: &S,
    opts: CegisOpts,
    alloc: Alloc<'a>,
) -> SynthVerdict<'a> {
    let spec_name = spec.name();
    let params = spec.params();
    let out_width = spec.out_width();

    if out_width == 0 || out_width > 64 {
        return SynthVerdict::NotFound { candidates_checked: 0, cegis_rounds: 0 };
    }
    for &(_, w) in params {
        if w == 0 || w > 64 {
            return SynthVerdict::NotFound { candidates_checked: 0, cegis_rounds: 0 };
        }
    }

    let num_params = params.len();

    // Build one reusable concrete evaluator over `params` + `__result` using `BvBuilder::eval_pred`.
    let mut eval_b = BvBuilder::new_in(alloc);
    let eval_param_ids = add_named_vars(&mut eval_b, "", params, alloc);
    let eval_res_id = eval_b.add_bv_var("__result", out_width);
    let eval_req = spec.requires(&mut eval_b, eval_param_ids.0.as_slice());
    let eval_ens = spec.ensures(&mut eval_b, eval_param_ids.0.as_slice(), eval_res_id);

    let mut eval_storage = with alloc = alloc {
        guard(Vec::from_elem(0u64, num_params + 1), alloc)
    };
    let eval_env = eval_storage.0.as_mut_slice();
    let (mut corpus, mut corpus_len) =
        seed_initial_corpus(&eval_b, eval_req, params, eval_env, alloc);

    let param_names = with alloc = alloc {
        let mut names = guard(Vec::with_capacity(num_params), alloc);
        names.0.extend_from_iter(params.iter().map(|&(name, _)| name));
        names
    };

    let mut total_checked: u32 = 0;
    let mut total_pruned: u32 = 0;
    let mut cegis_rounds: u32 = 0;

    while cegis_rounds < opts.max_cegis_rounds {
        let round = enumerate_candidate_for_corpus(
            params,
            out_width,
            opts,
            &eval_b,
            eval_ens,
            corpus.0.as_slice(),
            corpus_len,
            eval_env,
            alloc,
        );
        total_checked = total_checked.saturating_add(round.checked);
        total_pruned = total_pruned.saturating_add(round.pruned);

        let Some(program) = round.candidate else {
            return SynthVerdict::NotFound { candidates_checked: total_checked, cegis_rounds };
        };

        // Submit candidate to the exact CDCL+LRAT verifier.
        cegis_rounds = cegis_rounds.saturating_add(1);
        let mut verify_b = BvBuilder::new_in(alloc);
        let v_param_ids = add_named_vars(&mut verify_b, "", params, alloc);
        let v_req = spec.requires(&mut verify_b, v_param_ids.0.as_slice());
        let v_res = program.lower_to_bv(&mut verify_b, v_param_ids.0.as_slice());
        let v_ens = spec.ensures(&mut verify_b, v_param_ids.0.as_slice(), v_res);
        verify_b.add_assume(v_req);
        verify_b.set_goal(v_ens);

        match prove_bv(&verify_b, opts.bv_opts, alloc) {
            BvVerdict::Proved(cert) => {
                let rust_source = program.format_rust(param_names.0.as_slice(), alloc);
                let spec_desc =
                    format_scratch(alloc, format_args!("cegis_spec:{spec_name}:u{out_width}"));
                let manifest = EffectManifest::pure_total();
                let (cnf_text, lrat_text) = cert_cnf_lrat(&cert);
                let envelope = seal_bitvec_lrat(
                    spec_name,
                    manifest,
                    spec_desc.0.as_bytes(),
                    rust_source.as_bytes(),
                    cnf_text,
                    lrat_text,
                    alloc,
                );
                match verify_pcc_envelope(&envelope, &manifest, alloc) {
                    Ok(verified) => {
                        return SynthVerdict::Synthesized {
                            name: AString::from_str_in(spec_name, alloc),
                            program,
                            rust_source,
                            cert,
                            envelope,
                            verified,
                            cegis_rounds,
                            candidates_pruned: total_pruned,
                        };
                    }
                    Err(_) => {
                        return SynthVerdict::NotFound {
                            candidates_checked: total_checked,
                            cegis_rounds,
                        };
                    }
                }
            }
            BvVerdict::Refuted(ce) => {
                // CEGIS feedback: add exact counterexample inputs to corpus so every future
                // candidate violating this point is pruned immediately.
                let Some(ce_inputs) = extract_ce_param_values(&ce, params, alloc) else {
                    return SynthVerdict::NotFound {
                        candidates_checked: total_checked,
                        cegis_rounds,
                    };
                };
                if corpus_contains(
                    corpus.0.as_slice(),
                    num_params,
                    corpus_len,
                    ce_inputs.0.as_slice(),
                ) {
                    return SynthVerdict::NotFound {
                        candidates_checked: total_checked,
                        cegis_rounds,
                    };
                }
                with alloc = alloc {
                    corpus.0.extend_from_slice(ce_inputs.0.as_slice());
                }
                corpus_len += 1;
            }
            BvVerdict::BudgetExceeded { .. } | BvVerdict::Refused { .. } => {
                return SynthVerdict::NotFound { candidates_checked: total_checked, cegis_rounds };
            }
        }
    }

    SynthVerdict::NotFound { candidates_checked: total_checked, cegis_rounds }
}

// ============================================================================
// Built-in CEGIS Synthesis Demos
// ============================================================================

/// Pure spec for `max_u8(x: u8, y: u8) -> r`:
/// `ensures r >= x && r >= y && (r == x || r == y)`.
#[derive(Clone, Copy, Debug, Default)]
pub struct MaxU8Spec;

const MAX_U8_PARAMS: [(&str, u8); 2] = [("x", 8), ("y", 8)];

impl SynthSpec for MaxU8Spec {
    fn name(&self) -> &str {
        "cegis::max_u8"
    }

    fn params(&self) -> &[(&str, u8)] {
        &MAX_U8_PARAMS
    }

    fn out_width(&self) -> u8 {
        8
    }

    fn requires(&self, b: &mut BvBuilder<'_>, _params: &[BvId]) -> PredId {
        b.pred_const(true)
    }

    fn ensures(&self, b: &mut BvBuilder<'_>, params: &[BvId], result: BvId) -> PredId {
        let x = params[0];
        let y = params[1];
        let ge_x = b.cmp(BvCmp::Uge, result, x);
        let ge_y = b.cmp(BvCmp::Uge, result, y);
        let eq_x = b.cmp(BvCmp::Eq, result, x);
        let eq_y = b.cmp(BvCmp::Eq, result, y);
        let is_one = b.pred_or(eq_x, eq_y);
        pred_and_all(b, &[ge_x, ge_y, is_one])
    }
}

/// Pure spec for `double_u16(x: u16) -> r`:
/// `ensures r == x + x` (synthesizes `(x << 1)` via shift-first operator ordering).
#[derive(Clone, Copy, Debug, Default)]
pub struct DoubleU16Spec;

const DOUBLE_U16_PARAMS: [(&str, u8); 1] = [("x", 16)];

impl SynthSpec for DoubleU16Spec {
    fn name(&self) -> &str {
        "cegis::double_u16"
    }

    fn params(&self) -> &[(&str, u8)] {
        &DOUBLE_U16_PARAMS
    }

    fn out_width(&self) -> u8 {
        16
    }

    fn requires(&self, b: &mut BvBuilder<'_>, _params: &[BvId]) -> PredId {
        b.pred_const(true)
    }

    fn ensures(&self, b: &mut BvBuilder<'_>, params: &[BvId], result: BvId) -> PredId {
        let x = params[0];
        let sum = b.bv_bin(BvBinOp::Add, x, x);
        b.cmp(BvCmp::Eq, result, sum)
    }
}

/// Pure spec for `branchless_xor_swap_cancel_u16(x: u16, y: u16) -> r`:
/// `ensures (r ^ y) == x` (synthesizes `(x ^ y)` + LRAT proof).
#[derive(Clone, Copy, Debug, Default)]
pub struct XorSwapCancelU16Spec;

const XOR_U16_PARAMS: [(&str, u8); 2] = [("x", 16), ("y", 16)];

impl SynthSpec for XorSwapCancelU16Spec {
    fn name(&self) -> &str {
        "cegis::branchless_xor_swap_cancel_u16"
    }

    fn params(&self) -> &[(&str, u8)] {
        &XOR_U16_PARAMS
    }

    fn out_width(&self) -> u8 {
        16
    }

    fn requires(&self, b: &mut BvBuilder<'_>, _params: &[BvId]) -> PredId {
        b.pred_const(true)
    }

    fn ensures(&self, b: &mut BvBuilder<'_>, params: &[BvId], result: BvId) -> PredId {
        let x = params[0];
        let y = params[1];
        let cancelled = b.bv_bin(BvBinOp::BitXor, result, y);
        b.cmp(BvCmp::Eq, cancelled, x)
    }
}

/// Run Blaze's built-in proof-carrying CEGIS synthesis demos (`max_u8`, `double_u16`, and
/// `branchless_xor_swap_cancel_u16`), returning each synthesized implementation together with
/// its independently verified LRAT certificate and Rule-74 [`VerifiedArtifact`].
pub fn run_builtin_cegis_demos<'a>(alloc: Alloc<'a>) -> AVec<'a, SynthVerdict<'a>> {
    let opts = CegisOpts::default_fast();
    let mut out = AVec::with_capacity_in(3, alloc);
    out.push(synthesize_verified_impl(&MaxU8Spec, opts, alloc));
    out.push(synthesize_verified_impl(&DoubleU16Spec, opts, alloc));
    out.push(synthesize_verified_impl(&XorSwapCancelU16Spec, opts, alloc));
    out
}

// ============================================================================
// Part B.2: Dynamic Spec CEGIS From Parsed `CicFn`
// ============================================================================

const MAX_CIC_LOWER_DEPTH: u32 = 256;

#[inline]
const fn low_u64_of_i128(val: i128) -> u64 {
    let bytes = val.to_le_bytes();
    u64::from_le_bytes([
        bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
    ])
}

fn infer_cic_bv_ty(spec_fn: &CicFn<'_>, id: CicExprId, depth: u32) -> Option<CicTy> {
    if depth > MAX_CIC_LOWER_DEPTH {
        return None;
    }
    let expr = spec_fn.expr(id)?;
    match expr {
        CicExpr::Param(p) => spec_fn.params.as_slice().get(idx(p)).map(|param| param.ty),
        CicExpr::Result => Some(spec_fn.ret_ty),
        CicExpr::IntLit(_) | CicExpr::UintLit(_) => None,
        CicExpr::UnOp { op: CicUnOp::Neg | CicUnOp::BitNot, arg } => {
            infer_cic_bv_ty(spec_fn, arg, depth + 1)
        }
        CicExpr::BinOp { op, lhs, rhs } if !op.returns_bool() => {
            infer_cic_bv_ty(spec_fn, lhs, depth + 1)
                .or_else(|| infer_cic_bv_ty(spec_fn, rhs, depth + 1))
        }
        CicExpr::Select { then_val, else_val, .. } => {
            infer_cic_bv_ty(spec_fn, then_val, depth + 1)
                .or_else(|| infer_cic_bv_ty(spec_fn, else_val, depth + 1))
        }
        CicExpr::BoolLit(_)
        | CicExpr::UnOp { op: CicUnOp::Not, .. }
        | CicExpr::BinOp { .. }
        | CicExpr::Trap
        | CicExpr::Ub => None,
    }
}

fn is_cic_bool_expr(spec_fn: &CicFn<'_>, id: CicExprId, depth: u32) -> bool {
    if depth > MAX_CIC_LOWER_DEPTH {
        return false;
    }
    let Some(expr) = spec_fn.expr(id) else {
        return false;
    };
    match expr {
        CicExpr::BoolLit(_) => true,
        CicExpr::Param(p) => {
            spec_fn.params.as_slice().get(idx(p)).is_some_and(|param| param.ty.is_bool())
        }
        CicExpr::Result => spec_fn.ret_ty.is_bool(),
        CicExpr::UnOp { op: CicUnOp::Not, .. } => true,
        CicExpr::UnOp { op: CicUnOp::BitNot, arg } => is_cic_bool_expr(spec_fn, arg, depth + 1),
        CicExpr::BinOp { op, lhs, rhs } => {
            op.returns_bool()
                || (matches!(op, CicBinOp::BitAnd | CicBinOp::BitOr | CicBinOp::BitXor)
                    && is_cic_bool_expr(spec_fn, lhs, depth + 1)
                    && is_cic_bool_expr(spec_fn, rhs, depth + 1))
        }
        CicExpr::Select { then_val, else_val, .. } => {
            is_cic_bool_expr(spec_fn, then_val, depth + 1)
                || is_cic_bool_expr(spec_fn, else_val, depth + 1)
        }
        CicExpr::IntLit(_)
        | CicExpr::UintLit(_)
        | CicExpr::UnOp { op: CicUnOp::Neg, .. }
        | CicExpr::Trap
        | CicExpr::Ub => false,
    }
}

fn lower_signed_div_or_rem(
    b: &mut BvBuilder<'_>,
    lhs: BvId,
    rhs: BvId,
    width: u8,
    is_rem: bool,
) -> BvId {
    let zero = mk_const(b, width, 0);
    let lhs_neg = b.cmp(BvCmp::Slt, lhs, zero);
    let rhs_neg = b.cmp(BvCmp::Slt, rhs, zero);
    let neg_lhs = b.bv_un(BvUnOp::Neg, lhs);
    let neg_rhs = b.bv_un(BvUnOp::Neg, rhs);
    let abs_lhs = b.bv_ite(lhs_neg, neg_lhs, lhs);
    let abs_rhs = b.bv_ite(rhs_neg, neg_rhs, rhs);
    if is_rem {
        let urem = b.bv_bin(BvBinOp::URem, abs_lhs, abs_rhs);
        let neg_rem = b.bv_un(BvUnOp::Neg, urem);
        b.bv_ite(lhs_neg, neg_rem, urem)
    } else {
        let udiv = b.bv_bin(BvBinOp::UDiv, abs_lhs, abs_rhs);
        let neg_div = b.bv_un(BvUnOp::Neg, udiv);
        let diff_sign = b.pred_xor(lhs_neg, rhs_neg);
        b.bv_ite(diff_sign, neg_div, udiv)
    }
}

fn lower_cic_bv(
    spec_fn: &CicFn<'_>,
    id: CicExprId,
    expected_width: u8,
    b: &mut BvBuilder<'_>,
    params: &[BvId],
    result: Option<BvId>,
    depth: u32,
) -> Option<BvId> {
    if depth > MAX_CIC_LOWER_DEPTH {
        return None;
    }
    let expr = spec_fn.expr(id)?;
    match expr {
        CicExpr::Param(p) => params.get(idx(p)).copied(),
        CicExpr::Result => result,
        CicExpr::UintLit(v) => Some(mk_const(b, expected_width, v)),
        CicExpr::IntLit(n) => Some(mk_const(b, expected_width, low_u64_of_i128(n))),
        CicExpr::UnOp { op, arg } => match op {
            CicUnOp::Neg => {
                let inner = lower_cic_bv(spec_fn, arg, expected_width, b, params, result, depth + 1)?;
                Some(b.bv_un(BvUnOp::Neg, inner))
            }
            CicUnOp::BitNot => {
                let inner = lower_cic_bv(spec_fn, arg, expected_width, b, params, result, depth + 1)?;
                Some(b.bv_un(BvUnOp::Not, inner))
            }
            CicUnOp::Not => None,
        },
        CicExpr::BinOp { op, lhs, rhs } => {
            if op.returns_bool() {
                return None;
            }
            let pair_ty = infer_cic_bv_ty(spec_fn, lhs, depth + 1)
                .or_else(|| infer_cic_bv_ty(spec_fn, rhs, depth + 1));
            let op_width = pair_ty.and_then(CicTy::bit_width).unwrap_or(expected_width);
            let is_signed = pair_ty.map_or(spec_fn.ret_ty.is_signed(), CicTy::is_signed);
            let lv = lower_cic_bv(spec_fn, lhs, op_width, b, params, result, depth + 1)?;
            let rv = lower_cic_bv(spec_fn, rhs, op_width, b, params, result, depth + 1)?;
            let lw = b.term_width(lv);
            if lw != b.term_width(rv) {
                return None;
            }
            let out = match op {
                CicBinOp::Add => b.bv_bin(BvBinOp::Add, lv, rv),
                CicBinOp::Sub => b.bv_bin(BvBinOp::Sub, lv, rv),
                CicBinOp::Mul => b.bv_bin(BvBinOp::Mul, lv, rv),
                CicBinOp::Div => {
                    if is_signed {
                        lower_signed_div_or_rem(b, lv, rv, lw, false)
                    } else {
                        b.bv_bin(BvBinOp::UDiv, lv, rv)
                    }
                }
                CicBinOp::Rem => {
                    if is_signed {
                        lower_signed_div_or_rem(b, lv, rv, lw, true)
                    } else {
                        b.bv_bin(BvBinOp::URem, lv, rv)
                    }
                }
                CicBinOp::BitAnd => b.bv_bin(BvBinOp::BitAnd, lv, rv),
                CicBinOp::BitOr => b.bv_bin(BvBinOp::BitOr, lv, rv),
                CicBinOp::BitXor => b.bv_bin(BvBinOp::BitXor, lv, rv),
                CicBinOp::Shl => b.bv_bin(BvBinOp::Shl, lv, rv),
                CicBinOp::Shr => {
                    if is_signed {
                        b.bv_bin(BvBinOp::AShr, lv, rv)
                    } else {
                        b.bv_bin(BvBinOp::LShr, lv, rv)
                    }
                }
                CicBinOp::Eq
                | CicBinOp::Ne
                | CicBinOp::Lt
                | CicBinOp::Le
                | CicBinOp::Gt
                | CicBinOp::Ge
                | CicBinOp::And
                | CicBinOp::Or
                | CicBinOp::Implies => return None,
            };
            Some(out)
        }
        CicExpr::Select { cond, then_val, else_val } => {
            let c = lower_cic_pred(spec_fn, cond, b, params, result, depth + 1)?;
            let branch_w = infer_cic_bv_ty(spec_fn, then_val, depth + 1)
                .or_else(|| infer_cic_bv_ty(spec_fn, else_val, depth + 1))
                .and_then(CicTy::bit_width)
                .unwrap_or(expected_width);
            let tv = lower_cic_bv(spec_fn, then_val, branch_w, b, params, result, depth + 1)?;
            let ev = lower_cic_bv(spec_fn, else_val, branch_w, b, params, result, depth + 1)?;
            if b.term_width(tv) != b.term_width(ev) {
                return None;
            }
            Some(b.bv_ite(c, tv, ev))
        }
        CicExpr::BoolLit(_) | CicExpr::Trap | CicExpr::Ub => None,
    }
}

fn lower_cic_pred(
    spec_fn: &CicFn<'_>,
    id: CicExprId,
    b: &mut BvBuilder<'_>,
    params: &[BvId],
    result: Option<BvId>,
    depth: u32,
) -> Option<PredId> {
    if depth > MAX_CIC_LOWER_DEPTH {
        return None;
    }
    let expr = spec_fn.expr(id)?;
    match expr {
        CicExpr::BoolLit(v) => Some(b.pred_const(v)),
        CicExpr::UnOp { op: CicUnOp::Not | CicUnOp::BitNot, arg } => {
            let inner = lower_cic_pred(spec_fn, arg, b, params, result, depth + 1)?;
            Some(b.pred_not(inner))
        }
        CicExpr::Select { cond, then_val, else_val } => {
            let c = lower_cic_pred(spec_fn, cond, b, params, result, depth + 1)?;
            let t = lower_cic_pred(spec_fn, then_val, b, params, result, depth + 1)?;
            let e = lower_cic_pred(spec_fn, else_val, b, params, result, depth + 1)?;
            let nc = b.pred_not(c);
            let ct = b.pred_implies(c, t);
            let nce = b.pred_implies(nc, e);
            Some(b.pred_and(ct, nce))
        }
        CicExpr::BinOp { op, lhs, rhs } => match op {
            CicBinOp::And => {
                let lp = lower_cic_pred(spec_fn, lhs, b, params, result, depth + 1)?;
                let rp = lower_cic_pred(spec_fn, rhs, b, params, result, depth + 1)?;
                Some(b.pred_and(lp, rp))
            }
            CicBinOp::Or => {
                let lp = lower_cic_pred(spec_fn, lhs, b, params, result, depth + 1)?;
                let rp = lower_cic_pred(spec_fn, rhs, b, params, result, depth + 1)?;
                Some(b.pred_or(lp, rp))
            }
            CicBinOp::Implies => {
                let lp = lower_cic_pred(spec_fn, lhs, b, params, result, depth + 1)?;
                let rp = lower_cic_pred(spec_fn, rhs, b, params, result, depth + 1)?;
                Some(b.pred_implies(lp, rp))
            }
            CicBinOp::BitAnd | CicBinOp::BitOr | CicBinOp::BitXor => {
                let lp = lower_cic_pred(spec_fn, lhs, b, params, result, depth + 1)?;
                let rp = lower_cic_pred(spec_fn, rhs, b, params, result, depth + 1)?;
                let out = match op {
                    CicBinOp::BitAnd => b.pred_and(lp, rp),
                    CicBinOp::BitOr => b.pred_or(lp, rp),
                    CicBinOp::BitXor => b.pred_xor(lp, rp),
                    _ => return None,
                };
                Some(out)
            }
            CicBinOp::Eq
            | CicBinOp::Ne
            | CicBinOp::Lt
            | CicBinOp::Le
            | CicBinOp::Gt
            | CicBinOp::Ge => {
                let lhs_bool = is_cic_bool_expr(spec_fn, lhs, depth + 1);
                let rhs_bool = is_cic_bool_expr(spec_fn, rhs, depth + 1);
                if lhs_bool && rhs_bool {
                    let lp = lower_cic_pred(spec_fn, lhs, b, params, result, depth + 1)?;
                    let rp = lower_cic_pred(spec_fn, rhs, b, params, result, depth + 1)?;
                    let out = match op {
                        CicBinOp::Eq => b.pred_iff(lp, rp),
                        CicBinOp::Ne => b.pred_xor(lp, rp),
                        CicBinOp::Le => b.pred_implies(lp, rp),
                        CicBinOp::Ge => b.pred_implies(rp, lp),
                        CicBinOp::Lt => {
                            let not_l = b.pred_not(lp);
                            b.pred_and(not_l, rp)
                        }
                        CicBinOp::Gt => {
                            let not_r = b.pred_not(rp);
                            b.pred_and(lp, not_r)
                        }
                        _ => return None,
                    };
                    return Some(out);
                }

                let pair_ty = infer_cic_bv_ty(spec_fn, lhs, depth + 1)
                    .or_else(|| infer_cic_bv_ty(spec_fn, rhs, depth + 1));
                let default_w = spec_fn.ret_ty.bit_width().unwrap_or(64);
                let cmp_w = pair_ty.and_then(CicTy::bit_width).unwrap_or(default_w);
                let is_signed = pair_ty.map_or(spec_fn.ret_ty.is_signed(), CicTy::is_signed);
                let lv = lower_cic_bv(spec_fn, lhs, cmp_w, b, params, result, depth + 1)?;
                let rv = lower_cic_bv(spec_fn, rhs, cmp_w, b, params, result, depth + 1)?;
                if b.term_width(lv) != b.term_width(rv) {
                    return None;
                }
                let cmp = match op {
                    CicBinOp::Eq => BvCmp::Eq,
                    CicBinOp::Ne => BvCmp::Ne,
                    CicBinOp::Lt => {
                        if is_signed { BvCmp::Slt } else { BvCmp::Ult }
                    }
                    CicBinOp::Le => {
                        if is_signed { BvCmp::Sle } else { BvCmp::Ule }
                    }
                    CicBinOp::Gt => {
                        if is_signed { BvCmp::Sgt } else { BvCmp::Ugt }
                    }
                    CicBinOp::Ge => {
                        if is_signed { BvCmp::Sge } else { BvCmp::Uge }
                    }
                    _ => return None,
                };
                Some(b.cmp(cmp, lv, rv))
            }
            _ => None,
        },
        _ => None,
    }
}

/// Data-driven [`SynthSpec`] adapter backed directly by a parsed [`CicFn`] contract
/// (`requires` / `ensures`), enabling Proof-Carrying CEGIS synthesis for arbitrary
/// `#[blaze::synthesize]` functions without a hand-written Rust trait impl.
pub struct DynamicBvSpec<'f, 's, 'a> {
    spec_fn: &'f CicFn<'s>,
    params: Guarded<'a, Vec<(&'s str, u8)>>,
    out_width: u8,
}

/// Alias for [`DynamicBvSpec`] when lowering directly from [`CicFn`].
pub type DynamicCicSpec<'f, 's, 'a> = DynamicBvSpec<'f, 's, 'a>;

impl<'f, 's, 'a> DynamicBvSpec<'f, 's, 'a> {
    /// Validate and build a [`DynamicBvSpec`] from `spec_fn`.
    ///
    /// Verifies that the return type and all parameters are fixed-width integers (`1..=64` bits),
    /// that at least one `ensures` clause exists, and that every `requires` and `ensures`
    /// predicate lowers cleanly into [`BvBuilder`].
    pub fn try_from_cic(spec_fn: &'f CicFn<'s>, alloc: Alloc<'a>) -> Result<Self, AString<'a>> {
        let Some(out_width) = spec_fn.ret_ty.bit_width() else {
            return Err(format_in!(
                alloc,
                "dynamic cegis `{}` requires fixed-width integer return type, got {:?}",
                spec_fn.name.as_str(),
                spec_fn.ret_ty
            ));
        };
        if out_width == 0 || out_width > 64 {
            return Err(format_in!(
                alloc,
                "dynamic cegis `{}` return bit-width {out_width} out of range 1..=64",
                spec_fn.name.as_str()
            ));
        }
        if spec_fn.ensures.is_empty() {
            return Err(format_in!(
                alloc,
                "dynamic cegis `{}` requires at least one `ensures` postcondition",
                spec_fn.name.as_str()
            ));
        }

        let raw_params = with alloc = alloc { Vec::with_capacity(spec_fn.params.len()) };
        let mut params = guard(raw_params, alloc);
        for param in spec_fn.params.as_slice() {
            let Some(w) = param.ty.bit_width() else {
                return Err(format_in!(
                    alloc,
                    "dynamic cegis `{}` parameter `{}` must be fixed-width integer, got {:?}",
                    spec_fn.name.as_str(),
                    param.name,
                    param.ty
                ));
            };
            if w == 0 || w > 64 {
                return Err(format_in!(
                    alloc,
                    "dynamic cegis `{}` parameter `{}` bit-width {w} out of range 1..=64",
                    spec_fn.name.as_str(),
                    param.name
                ));
            }
            with alloc = alloc {
                params.0.push((param.name, w));
            }
        }

        // Trial-lower every `requires` and `ensures` clause once so `SynthSpec` lowering is
        // guaranteed total (Rule 3: no silent fallback; Rule 74: verify once).
        let mut trial_b = BvBuilder::new_in(alloc);
        let trial_params = add_named_vars(&mut trial_b, "", params.0.as_slice(), alloc);
        let trial_res = trial_b.add_bv_var("__result", out_width);
        for &req_id in spec_fn.requires.as_slice() {
            if lower_cic_pred(spec_fn, req_id, &mut trial_b, trial_params.0.as_slice(), None, 0)
                .is_none()
            {
                return Err(format_in!(
                    alloc,
                    "dynamic cegis `{}` could not lower `requires` expr {:?}",
                    spec_fn.name.as_str(),
                    req_id
                ));
            }
        }
        for &ens_id in spec_fn.ensures.as_slice() {
            if lower_cic_pred(
                spec_fn,
                ens_id,
                &mut trial_b,
                trial_params.0.as_slice(),
                Some(trial_res),
                0,
            )
            .is_none()
            {
                return Err(format_in!(
                    alloc,
                    "dynamic cegis `{}` could not lower `ensures` expr {:?}",
                    spec_fn.name.as_str(),
                    ens_id
                ));
            }
        }

        Ok(Self { spec_fn, params, out_width })
    }
}

impl<'f, 's, 'a> SynthSpec for DynamicBvSpec<'f, 's, 'a> {
    fn name(&self) -> &str {
        self.spec_fn.name.as_str()
    }

    fn params(&self) -> &[(&str, u8)] {
        self.params.0.as_slice()
    }

    fn out_width(&self) -> u8 {
        self.out_width
    }

    fn requires(&self, b: &mut BvBuilder<'_>, params: &[BvId]) -> PredId {
        let reqs = self.spec_fn.requires.as_slice();
        if reqs.is_empty() {
            return b.pred_const(true);
        }
        let mut acc = lower_cic_pred(self.spec_fn, reqs[0], b, params, None, 0)
            .unwrap_or_else(|| b.pred_const(false));
        let mut i = 1usize;
        while i < reqs.len() {
            let next = lower_cic_pred(self.spec_fn, reqs[i], b, params, None, 0)
                .unwrap_or_else(|| b.pred_const(false));
            acc = b.pred_and(acc, next);
            i += 1;
        }
        acc
    }

    fn ensures(&self, b: &mut BvBuilder<'_>, params: &[BvId], result: BvId) -> PredId {
        let enss = self.spec_fn.ensures.as_slice();
        if enss.is_empty() {
            return b.pred_const(false);
        }
        let mut acc = lower_cic_pred(self.spec_fn, enss[0], b, params, Some(result), 0)
            .unwrap_or_else(|| b.pred_const(false));
        let mut i = 1usize;
        while i < enss.len() {
            let next = lower_cic_pred(self.spec_fn, enss[i], b, params, Some(result), 0)
                .unwrap_or_else(|| b.pred_const(false));
            acc = b.pred_and(acc, next);
            i += 1;
        }
        acc
    }
}

/// Synthesize a provably-correct bitvector implementation + fresh-checked LRAT proof +
/// `BLAZE-PCC-V1` [`VerifiedArtifact`] directly from a parsed [`CicFn`] whose `requires` /
/// `ensures` define the contract (ignoring its body, e.g. `todo!()`).
pub fn synthesize_cic_spec<'a>(
    spec_fn: &CicFn<'_>,
    opts: CegisOpts,
    alloc: Alloc<'a>,
) -> SynthVerdict<'a> {
    let Ok(dyn_spec) = DynamicBvSpec::try_from_cic(spec_fn, alloc) else {
        return SynthVerdict::NotFound { candidates_checked: 0, cegis_rounds: 0 };
    };
    synthesize_verified_impl(&dyn_spec, opts, alloc)
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pcc::CertKind;

    fn test_alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    /// Broken ring buffer that forgets to guard `len < cap` before `len += 1`.
    struct BrokenRingBufferMachine;

    const BROKEN_RING_STATE: [(&str, u8); 2] = [("len", 8), ("cap", 8)];
    const BROKEN_RING_EVENT: [(&str, u8); 1] = [("push", 1)];

    impl TransitionSystem for BrokenRingBufferMachine {
        fn name(&self) -> &str {
            "coind::broken_ring_buffer"
        }

        fn state_widths(&self) -> &[(&str, u8)] {
            &BROKEN_RING_STATE
        }

        fn event_widths(&self) -> &[(&str, u8)] {
            &BROKEN_RING_EVENT
        }

        fn init(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
            let len = state[0];
            let cap = state[1];
            let zero = mk_const(b, 8, 0);
            let one = mk_const(b, 8, 1);
            let max_cap = mk_const(b, 8, 128);
            let l0 = b.cmp(BvCmp::Eq, len, zero);
            let c1 = b.cmp(BvCmp::Uge, cap, one);
            let c2 = b.cmp(BvCmp::Ule, cap, max_cap);
            pred_and_all(b, &[l0, c1, c2])
        }

        fn invariant(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
            let len = state[0];
            let cap = state[1];
            let one = mk_const(b, 8, 1);
            let max_cap = mk_const(b, 8, 128);
            let c1 = b.cmp(BvCmp::Uge, cap, one);
            let c2 = b.cmp(BvCmp::Ule, cap, max_cap);
            let le = b.cmp(BvCmp::Ule, len, cap);
            pred_and_all(b, &[c1, c2, le])
        }

        fn step(
            &self,
            b: &mut BvBuilder<'_>,
            state: &[BvId],
            event: &[BvId],
            next_state: &[BvId],
        ) -> PredId {
            let len = state[0];
            let cap = state[1];
            let push = event[0];
            let n_len = next_state[0];
            let n_cap = next_state[1];

            let one8 = mk_const(b, 8, 1);
            let one1 = mk_const(b, 1, 1);
            let do_push = b.cmp(BvCmp::Eq, push, one1);
            // BUG: increments `len` without checking `len < cap`!
            let inc_len = b.bv_bin(BvBinOp::Add, len, one8);
            let expected_len = b.bv_ite(do_push, inc_len, len);
            let eq_len = b.cmp(BvCmp::Eq, n_len, expected_len);
            let eq_cap = b.cmp(BvCmp::Eq, n_cap, cap);
            b.pred_and(eq_len, eq_cap)
        }
    }

    #[test]
    fn coinductive_ring_buffer_and_bounded_retry_proved_with_pcc() {
        let alloc = test_alloc();
        let opts = BvOpts::default_fast();

        let ring_meta = CoindMachine::from_system(&RingBufferMachine, alloc);
        assert_eq!(ring_meta.name.as_str(), "coind::ring_buffer");
        assert_eq!(ring_meta.state_vars.len(), 3);
        assert_eq!(ring_meta.event_vars.len(), 1);

        match prove_coinductive_invariant(&RingBufferMachine, opts, alloc) {
            CoindVerdict::Proved { name, init_cert, step_cert, envelope, verified } => {
                assert_eq!(name.as_str(), "coind::ring_buffer");
                assert!(init_cert.fresh_verified, "ring buffer init LRAT must be fresh-verified");
                assert!(step_cert.fresh_verified, "ring buffer step LRAT must be fresh-verified");
                assert_eq!(envelope.kind, CertKind::CoinductiveLrat);
                assert_eq!(verified.kind(), CertKind::CoinductiveLrat);
                assert_eq!(verified.item(), "coind::ring_buffer");
                assert_eq!(verified.effects(), EffectManifest::pure_total());
                assert!(verified.checked_steps() >= 2);
            }
            other => panic!("expected RingBufferMachine proved, got {other:?}"),
        }

        match prove_coinductive_invariant(&BoundedRetryMachine, opts, alloc) {
            CoindVerdict::Proved { name, init_cert, step_cert, envelope, verified } => {
                assert_eq!(name.as_str(), "coind::bounded_retry");
                assert!(
                    init_cert.fresh_verified,
                    "bounded retry init LRAT must be fresh-verified"
                );
                assert!(
                    step_cert.fresh_verified,
                    "bounded retry step LRAT must be fresh-verified"
                );
                assert_eq!(envelope.kind, CertKind::CoinductiveLrat);
                assert_eq!(verified.kind(), CertKind::CoinductiveLrat);
                assert_eq!(verified.item(), "coind::bounded_retry");
                assert_eq!(verified.effects(), EffectManifest::pure_total());
                assert!(verified.checked_steps() >= 2);
            }
            other => panic!("expected BoundedRetryMachine proved, got {other:?}"),
        }
    }

    #[test]
    fn coinductive_catches_broken_invariant_with_exact_step_counterexample() {
        let alloc = test_alloc();
        let opts = BvOpts::default_fast();

        match prove_coinductive_invariant(&BrokenRingBufferMachine, opts, alloc) {
            CoindVerdict::StepViolated(ce) => {
                let mut len_val: Option<u64> = None;
                let mut cap_val: Option<u64> = None;
                for entry in ce.bv_values.as_slice() {
                    if entry.0.as_str() == "len" {
                        len_val = Some(entry.2);
                    } else if entry.0.as_str() == "cap" {
                        cap_val = Some(entry.2);
                    }
                }
                let len_v = len_val.expect("counterexample must include `len`");
                let cap_v = cap_val.expect("counterexample must include `cap`");
                assert_eq!(
                    len_v, cap_v,
                    "unguarded push breaks `len <= cap` precisely when `len == cap`"
                );
            }
            other => panic!("expected StepViolated with len == cap, got {other:?}"),
        }
    }

    #[test]
    fn cegis_synthesizes_verified_max_and_xor_inverse_with_lrat() {
        let alloc = test_alloc();
        let opts = CegisOpts::default_fast();

        match synthesize_verified_impl(&MaxU8Spec, opts, alloc) {
            SynthVerdict::Synthesized {
                name,
                program,
                rust_source,
                cert,
                envelope,
                verified,
                cegis_rounds,
                ..
            } => {
                assert_eq!(name.as_str(), "cegis::max_u8");
                assert!(cert.fresh_verified, "max_u8 LRAT certificate must be fresh-verified");
                assert_eq!(envelope.kind, CertKind::BitVecLrat);
                assert_eq!(verified.kind(), CertKind::BitVecLrat);
                assert_eq!(verified.effects(), EffectManifest::pure_total());
                assert!(cegis_rounds >= 1, "expected >= 1 CEGIS round, got {cegis_rounds}");
                assert!(!rust_source.is_empty());
                assert_eq!(program.eval(&[0, 0]), 0);
                assert_eq!(program.eval(&[3, 9]), 9);
                assert_eq!(program.eval(&[250, 17]), 250);
            }
            other => panic!("expected MaxU8Spec synthesized, got {other:?}"),
        }

        match synthesize_verified_impl(&XorSwapCancelU16Spec, opts, alloc) {
            SynthVerdict::Synthesized {
                name,
                program,
                rust_source,
                cert,
                envelope,
                verified,
                cegis_rounds,
                ..
            } => {
                assert_eq!(name.as_str(), "cegis::branchless_xor_swap_cancel_u16");
                assert!(cert.fresh_verified, "xor_inv LRAT certificate must be fresh-verified");
                assert_eq!(envelope.kind, CertKind::BitVecLrat);
                assert_eq!(verified.kind(), CertKind::BitVecLrat);
                assert_eq!(verified.effects(), EffectManifest::pure_total());
                assert!(cegis_rounds >= 1, "expected >= 1 CEGIS round, got {cegis_rounds}");
                assert!(!rust_source.is_empty());
                assert_eq!(program.eval(&[0x1234, 0xabcd]), 0x1234 ^ 0xabcd);
                assert_eq!(program.eval(&[0xffff, 0x00ff]), 0xff00);
            }
            other => panic!("expected XorSwapCancelU16Spec synthesized, got {other:?}"),
        }
    }

    /// Lockstep refinement: a saturating counter storing `(count, full_flag)` refines an abstract
    /// saturating counter `(count)` via `impl.count == spec.count && (impl.full == 1 <=> impl.count == 10)`.
    struct SaturatingCounterRefinement;

    const REF_IMPL_STATE: [(&str, u8); 2] = [("count", 8), ("full", 1)];
    const REF_SPEC_STATE: [(&str, u8); 1] = [("count", 8)];
    const REF_EVENT: [(&str, u8); 1] = [("inc", 1)];

    impl RefinementSpec for SaturatingCounterRefinement {
        fn name(&self) -> &str {
            "refinement::saturating_counter"
        }

        fn impl_state_widths(&self) -> &[(&str, u8)] {
            &REF_IMPL_STATE
        }

        fn spec_state_widths(&self) -> &[(&str, u8)] {
            &REF_SPEC_STATE
        }

        fn event_widths(&self) -> &[(&str, u8)] {
            &REF_EVENT
        }

        fn init_impl(&self, b: &mut BvBuilder<'_>, s_impl: &[BvId]) -> PredId {
            let z8 = mk_const(b, 8, 0);
            let z1 = mk_const(b, 1, 0);
            let c0 = b.cmp(BvCmp::Eq, s_impl[0], z8);
            let f0 = b.cmp(BvCmp::Eq, s_impl[1], z1);
            b.pred_and(c0, f0)
        }

        fn init_spec(&self, b: &mut BvBuilder<'_>, s_spec: &[BvId]) -> PredId {
            let z8 = mk_const(b, 8, 0);
            b.cmp(BvCmp::Eq, s_spec[0], z8)
        }

        fn relation(&self, b: &mut BvBuilder<'_>, s_impl: &[BvId], s_spec: &[BvId]) -> PredId {
            let ten = mk_const(b, 8, 10);
            let one1 = mk_const(b, 1, 1);
            let same = b.cmp(BvCmp::Eq, s_impl[0], s_spec[0]);
            let bounded = b.cmp(BvCmp::Ule, s_impl[0], ten);
            let is_ten = b.cmp(BvCmp::Eq, s_impl[0], ten);
            let is_full = b.cmp(BvCmp::Eq, s_impl[1], one1);
            let flag_ok = b.pred_iff(is_full, is_ten);
            pred_and_all(b, &[same, bounded, flag_ok])
        }

        fn step_impl(
            &self,
            b: &mut BvBuilder<'_>,
            s_impl: &[BvId],
            event: &[BvId],
            next_impl: &[BvId],
        ) -> PredId {
            let count = s_impl[0];
            let full = s_impl[1];
            let inc = event[0];
            let one8 = mk_const(b, 8, 1);
            let ten = mk_const(b, 8, 10);
            let zero1 = mk_const(b, 1, 0);
            let one1 = mk_const(b, 1, 1);

            let do_inc = b.cmp(BvCmp::Eq, inc, one1);
            let not_full = b.cmp(BvCmp::Eq, full, zero1);
            let will_inc = b.pred_and(do_inc, not_full);
            let plus1 = b.bv_bin(BvBinOp::Add, count, one8);
            let next_c = b.bv_ite(will_inc, plus1, count);
            let hits_ten = b.cmp(BvCmp::Eq, next_c, ten);
            let next_f = b.bv_ite(hits_ten, one1, zero1);

            let eq_c = b.cmp(BvCmp::Eq, next_impl[0], next_c);
            let eq_f = b.cmp(BvCmp::Eq, next_impl[1], next_f);
            b.pred_and(eq_c, eq_f)
        }

        fn step_spec(
            &self,
            b: &mut BvBuilder<'_>,
            s_spec: &[BvId],
            event: &[BvId],
            next_spec: &[BvId],
        ) -> PredId {
            let count = s_spec[0];
            let inc = event[0];
            let one8 = mk_const(b, 8, 1);
            let ten = mk_const(b, 8, 10);
            let one1 = mk_const(b, 1, 1);

            let do_inc = b.cmp(BvCmp::Eq, inc, one1);
            let lt_ten = b.cmp(BvCmp::Ult, count, ten);
            let will_inc = b.pred_and(do_inc, lt_ten);
            let plus1 = b.bv_bin(BvBinOp::Add, count, one8);
            let next_c = b.bv_ite(will_inc, plus1, count);
            b.cmp(BvCmp::Eq, next_spec[0], next_c)
        }
    }

    #[test]
    fn transition_refinement_proved_with_coinductive_pcc() {
        let alloc = test_alloc();
        let opts = BvOpts::default_fast();
        match prove_transition_refinement(&SaturatingCounterRefinement, opts, alloc) {
            CoindVerdict::Proved { name, init_cert, step_cert, envelope, verified } => {
                assert_eq!(name.as_str(), "refinement::saturating_counter");
                assert!(init_cert.fresh_verified);
                assert!(step_cert.fresh_verified);
                assert_eq!(envelope.kind, CertKind::CoinductiveLrat);
                assert_eq!(verified.kind(), CertKind::CoinductiveLrat);
            }
            other => panic!("expected refinement proved, got {other:?}"),
        }
    }

    #[test]
    fn k_induction_proves_2_step_pipeline_where_1_step_fails() {
        let alloc = test_alloc();
        let opts = BvOpts::default_fast();

        // 1-step coinduction MUST fail because unreachable state `stage == 4` transitions to `3`.
        match prove_coinductive_invariant(&PipelineStageMachine, opts, alloc) {
            CoindVerdict::StepViolated(ce) => {
                let mut stage_val: Option<u64> = None;
                for entry in ce.bv_values.as_slice() {
                    if entry.0.as_str() == "stage" {
                        stage_val = Some(entry.2);
                    }
                }
                assert_eq!(
                    stage_val,
                    Some(4),
                    "1-step induction counterexample must start at unreachable trap state 4"
                );
            }
            other => panic!("expected 1-step StepViolated on PipelineStageMachine, got {other:?}"),
        }

        // k-induction automatically proves `PipelineStageMachine` at `k == 2` with fresh LRAT + PCC.
        match prove_coinductive_k_induction(&PipelineStageMachine, 4, opts, alloc) {
            KIndVerdict::Proved { name, k, base_certs, step_cert, envelope, verified } => {
                assert_eq!(name.as_str(), "coind::pipeline_stage");
                assert_eq!(k, 2, "PipelineStageMachine must close at k == 2");
                assert_eq!(base_certs.len(), 2, "must collect base certs for steps 0 and 1");
                for cert in base_certs.as_slice() {
                    assert!(cert.fresh_verified, "each base LRAT cert must be fresh-verified");
                }
                assert!(step_cert.fresh_verified, "k=2 induction LRAT cert must be fresh-verified");
                assert_eq!(envelope.kind, CertKind::CoinductiveLrat);
                assert_eq!(verified.kind(), CertKind::CoinductiveLrat);
                assert_eq!(verified.item(), "coind::pipeline_stage");
                assert_eq!(verified.effects(), EffectManifest::pure_total());
                assert!(verified.checked_steps() >= 2);
            }
            other => panic!("expected k=2 proof for PipelineStageMachine, got {other:?}"),
        }
    }

    /// Machine whose safety invariant `cnt < 2` holds at step 0 (`cnt = 0`) and step 1 (`cnt = 1`),
    /// then fails at reachable step 2 (`cnt = 2`).
    struct DelayedFaultMachine;

    const DELAYED_STATE: [(&str, u8); 1] = [("cnt", 8)];
    const DELAYED_EVENT: [(&str, u8); 0] = [];

    impl TransitionSystem for DelayedFaultMachine {
        fn name(&self) -> &str {
            "coind::delayed_fault"
        }

        fn state_widths(&self) -> &[(&str, u8)] {
            &DELAYED_STATE
        }

        fn event_widths(&self) -> &[(&str, u8)] {
            &DELAYED_EVENT
        }

        fn init(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
            let zero = mk_const(b, 8, 0);
            b.cmp(BvCmp::Eq, state[0], zero)
        }

        fn invariant(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
            let two = mk_const(b, 8, 2);
            b.cmp(BvCmp::Ult, state[0], two)
        }

        fn step(
            &self,
            b: &mut BvBuilder<'_>,
            state: &[BvId],
            _event: &[BvId],
            next_state: &[BvId],
        ) -> PredId {
            let one = mk_const(b, 8, 1);
            let next = b.bv_bin(BvBinOp::Add, state[0], one);
            b.cmp(BvCmp::Eq, next_state[0], next)
        }
    }

    #[test]
    fn k_induction_finds_exact_reachable_multi_step_bug() {
        let alloc = test_alloc();
        let opts = BvOpts::default_fast();

        match prove_coinductive_k_induction(&DelayedFaultMachine, 5, opts, alloc) {
            KIndVerdict::ReachableViolation { violation_step, counterexample } => {
                assert_eq!(violation_step, 2, "bug is first reachable on step 2");
                let mut s0: Option<u64> = None;
                let mut s1: Option<u64> = None;
                let mut s2: Option<u64> = None;
                for entry in counterexample.bv_values.as_slice() {
                    if entry.0.as_str() == "s0::cnt" {
                        s0 = Some(entry.2);
                    } else if entry.0.as_str() == "s1::cnt" {
                        s1 = Some(entry.2);
                    } else if entry.0.as_str() == "s2::cnt" {
                        s2 = Some(entry.2);
                    }
                }
                assert_eq!(s0, Some(0));
                assert_eq!(s1, Some(1));
                assert_eq!(s2, Some(2));
            }
            other => panic!("expected ReachableViolation at step 2, got {other:?}"),
        }
    }

    /// Buggy countdown machine that stalls (`retries' = retries`) when `stall == 1` even before
    /// reaching `done`, creating a livelock.
    struct StallingCountdownMachine;

    const STALL_STATE: [(&str, u8); 2] = [("retries", 8), ("max_retries", 8)];
    const STALL_EVENT: [(&str, u8); 1] = [("stall", 1)];

    impl TransitionSystem for StallingCountdownMachine {
        fn name(&self) -> &str {
            "coind::stalling_countdown"
        }

        fn state_widths(&self) -> &[(&str, u8)] {
            &STALL_STATE
        }

        fn event_widths(&self) -> &[(&str, u8)] {
            &STALL_EVENT
        }

        fn init(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
            CountdownProgressMachine.init(b, state)
        }

        fn invariant(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
            CountdownProgressMachine.invariant(b, state)
        }

        fn step(
            &self,
            b: &mut BvBuilder<'_>,
            state: &[BvId],
            event: &[BvId],
            next_state: &[BvId],
        ) -> PredId {
            let retries = state[0];
            let max_retries = state[1];
            let stall = event[0];
            let one8 = mk_const(b, 8, 1);
            let one1 = mk_const(b, 1, 1);
            let is_stall = b.cmp(BvCmp::Eq, stall, one1);
            let can_inc = b.cmp(BvCmp::Ult, retries, max_retries);
            let inc_r = b.bv_bin(BvBinOp::Add, retries, one8);
            let normal_r = b.bv_ite(can_inc, inc_r, max_retries);
            let expected_r = b.bv_ite(is_stall, retries, normal_r);
            let eq_r = b.cmp(BvCmp::Eq, next_state[0], expected_r);
            let eq_m = b.cmp(BvCmp::Eq, next_state[1], max_retries);
            b.pred_and(eq_r, eq_m)
        }
    }

    impl LivenessSpec for StallingCountdownMachine {
        fn done(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
            b.cmp(BvCmp::Eq, state[0], state[1])
        }

        fn rank(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> BvId {
            b.bv_bin(BvBinOp::Sub, state[1], state[0])
        }
    }

    #[test]
    fn liveness_rank_proves_countdown_and_catches_livelock() {
        let alloc = test_alloc();
        let opts = BvOpts::default_fast();

        // Safety invariant of CountdownProgressMachine holds coinductively.
        match prove_coinductive_invariant(&CountdownProgressMachine, opts, alloc) {
            CoindVerdict::Proved { verified, .. } => {
                assert_eq!(verified.kind(), CertKind::CoinductiveLrat);
            }
            other => panic!("expected CountdownProgressMachine safety proved, got {other:?}"),
        }

        // Liveness ranking function strictly decreases until done -> Proved + PCC.
        match prove_liveness_rank(&CountdownProgressMachine, opts, alloc) {
            LivenessVerdict::Proved { name, rank_cert, envelope, verified } => {
                assert_eq!(name.as_str(), "coind::countdown_progress");
                assert!(rank_cert.fresh_verified, "liveness rank LRAT cert must be fresh-verified");
                assert_eq!(envelope.kind, CertKind::BitVecLrat);
                assert_eq!(verified.kind(), CertKind::BitVecLrat);
                assert_eq!(verified.item(), "coind::countdown_progress");
                assert_eq!(verified.effects(), EffectManifest::pure_total());
            }
            other => panic!("expected CountdownProgressMachine liveness proved, got {other:?}"),
        }

        // Buggy stalling machine is caught with an exact 1-step livelock counterexample.
        match prove_liveness_rank(&StallingCountdownMachine, opts, alloc) {
            LivenessVerdict::Livelock(ce) => {
                let mut stall_val: Option<u64> = None;
                let mut r_val: Option<u64> = None;
                let mut m_val: Option<u64> = None;
                for entry in ce.bv_values.as_slice() {
                    if entry.0.as_str() == "ev::stall" {
                        stall_val = Some(entry.2);
                    } else if entry.0.as_str() == "retries" {
                        r_val = Some(entry.2);
                    } else if entry.0.as_str() == "max_retries" {
                        m_val = Some(entry.2);
                    }
                }
                assert_eq!(stall_val, Some(1), "livelock must be witnessed by stall == 1");
                let rv = r_val.expect("livelock counterexample must include retries");
                let mv = m_val.expect("livelock counterexample must include max_retries");
                assert!(rv < mv, "livelock state must satisfy !done (retries < max_retries)");
            }
            other => panic!("expected Livelock on StallingCountdownMachine, got {other:?}"),
        }
    }

    #[test]
    fn dynamic_cegis_synthesizes_from_cic_fn_spec() {
        let alloc = test_alloc();
        let opts = CegisOpts::default_fast();

        // Build `fn max_u8(x: u8, y: u8) -> (r: u8) ensures r >= x && r >= y && (r == x || r == y) { 0 }`
        let mut func = CicFn::new_in("max_u8", CicTy::Uint(8), alloc);
        let px = func.add_param("x", CicTy::Uint(8));
        let py = func.add_param("y", CicTy::Uint(8));
        let dummy_body = func.push_expr(CicExpr::UintLit(0));
        func.set_body(dummy_body);

        let ex = func.push_expr(CicExpr::Param(px));
        let ey = func.push_expr(CicExpr::Param(py));
        let er = func.push_expr(CicExpr::Result);
        let ge_x = func.push_expr(CicExpr::BinOp { op: CicBinOp::Ge, lhs: er, rhs: ex });
        let ge_y = func.push_expr(CicExpr::BinOp { op: CicBinOp::Ge, lhs: er, rhs: ey });
        let eq_x = func.push_expr(CicExpr::BinOp { op: CicBinOp::Eq, lhs: er, rhs: ex });
        let eq_y = func.push_expr(CicExpr::BinOp { op: CicBinOp::Eq, lhs: er, rhs: ey });
        let is_one = func.push_expr(CicExpr::BinOp { op: CicBinOp::Or, lhs: eq_x, rhs: eq_y });
        let both_ge = func.push_expr(CicExpr::BinOp { op: CicBinOp::And, lhs: ge_x, rhs: ge_y });
        let post = func.push_expr(CicExpr::BinOp { op: CicBinOp::And, lhs: both_ge, rhs: is_one });
        func.add_ensures(post);

        match synthesize_cic_spec(&func, opts, alloc) {
            SynthVerdict::Synthesized {
                name,
                program,
                rust_source,
                cert,
                envelope,
                verified,
                cegis_rounds,
                ..
            } => {
                assert_eq!(name.as_str(), "max_u8");
                assert!(cert.fresh_verified, "dynamic CEGIS LRAT cert must be fresh-verified");
                assert_eq!(envelope.kind, CertKind::BitVecLrat);
                assert_eq!(verified.kind(), CertKind::BitVecLrat);
                assert_eq!(verified.item(), "max_u8");
                assert_eq!(verified.effects(), EffectManifest::pure_total());
                assert!(!rust_source.is_empty());
                assert!(cegis_rounds >= 1);
                assert_eq!(program.eval(&[0, 0]), 0);
                assert_eq!(program.eval(&[7, 42]), 42);
                assert_eq!(program.eval(&[250, 17]), 250);
            }
            other => panic!("expected max_u8 synthesized from CicFn, got {other:?}"),
        }

        // Also verify signed `Int(8)` comparisons lower to `Sge` and synthesize signed `max_i8`.
        let mut sfunc = CicFn::new_in("max_i8", CicTy::Int(8), alloc);
        let sx = sfunc.add_param("x", CicTy::Int(8));
        let sy = sfunc.add_param("y", CicTy::Int(8));
        let sdummy = sfunc.push_expr(CicExpr::IntLit(0));
        sfunc.set_body(sdummy);

        let sex = sfunc.push_expr(CicExpr::Param(sx));
        let sey = sfunc.push_expr(CicExpr::Param(sy));
        let ser = sfunc.push_expr(CicExpr::Result);
        let sge_x = sfunc.push_expr(CicExpr::BinOp { op: CicBinOp::Ge, lhs: ser, rhs: sex });
        let sge_y = sfunc.push_expr(CicExpr::BinOp { op: CicBinOp::Ge, lhs: ser, rhs: sey });
        let seq_x = sfunc.push_expr(CicExpr::BinOp { op: CicBinOp::Eq, lhs: ser, rhs: sex });
        let seq_y = sfunc.push_expr(CicExpr::BinOp { op: CicBinOp::Eq, lhs: ser, rhs: sey });
        let sis_one = sfunc.push_expr(CicExpr::BinOp { op: CicBinOp::Or, lhs: seq_x, rhs: seq_y });
        sfunc.add_ensures(sge_x);
        sfunc.add_ensures(sge_y);
        sfunc.add_ensures(sis_one);

        match synthesize_cic_spec(&sfunc, opts, alloc) {
            SynthVerdict::Synthesized { name, program, cert, verified, .. } => {
                assert_eq!(name.as_str(), "max_i8");
                assert!(cert.fresh_verified);
                assert_eq!(verified.kind(), CertKind::BitVecLrat);
                // Signed comparison: -1i8 (0xff = 255) < 1i8 (1), so max(-1, 1) == 1.
                assert_eq!(program.eval(&[0xff, 1]), 1);
                assert_eq!(program.eval(&[0xfe, 0xff]), 0xff);
            }
            other => panic!("expected signed max_i8 synthesized from CicFn, got {other:?}"),
        }
    }
}
