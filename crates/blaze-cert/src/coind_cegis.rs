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
use blaze_own::Alloc;

use crate::bv_lrat::{
    BvBinOp, BvBuilder, BvCmp, BvCounterexample, BvId, BvOpts, BvUnOp, BvVerdict, LratCert,
    PredId, eval_bin_bv, eval_cmp_bv, eval_un_bv, prove_bv, validate_builder, width_mask,
};
use crate::cic_ir::{CicBinOp, CicExpr, CicExprId, CicFn, CicTy, CicUnOp, max_signed, min_signed};
use crate::guarded::{Guarded, format_scratch, guard};
use crate::report::{and_all, lookup_bv};
use crate::pcc::{
    EffectManifest, K_INDUCTION_MAX_K, KInductionEnvelope, PccEnvelope, VerifiedArtifact,
    VerifiedKInduction, seal_bitvec_lrat, seal_coinductive_lrat, seal_k_induction_lrat,
    verify_k_induction_envelope, verify_pcc_envelope,
};

// ============================================================================
// Small Bitvector & Sibling-Interface Helpers
// ============================================================================

#[inline]
fn cert_cnf_lrat<'a>(cert: &'a LratCert<'_>) -> (&'a str, &'a str) {
    (cert.cnf_text.as_str(), cert.lrat_text.as_str())
}

struct InvalidWidth<'a> {
    system: &'a str,
    role: &'a str,
    field: &'a str,
    width: u8,
}

impl fmt::Display for InvalidWidth<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self { system, role, field, width } = self;
        write!(f, "coind `{system}` {role} field `{field}` has invalid bit-width {width} (must be 1..=64)")
    }
}

fn validate_widths<'a>(
    system: &'a str,
    schemas: &[(&'a str, &'a [(&'a str, u8)])],
) -> Result<(), InvalidWidth<'a>> {
    for &(role, fields) in schemas {
        for &(field, width) in fields {
            if width == 0 || width > 64 {
                return Err(InvalidWidth { system, role, field, width });
            }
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
        out.get_mut().push_str("coind:");
        out.get_mut().push_str(name);
        for (prefix, widths) in [("|state:[", state_widths), ("|event:[", event_widths)] {
            out.get_mut().push_str(prefix);
            for (i, &(field, width)) in widths.iter().enumerate() {
                if i > 0 {
                    out.get_mut().push(',');
                }
                let part = format_scratch(alloc, format_args!("{field}:u{width}"));
                out.get_mut().push_str(part.as_str());
            }
            out.get_mut().push(']');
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
        let mut out = guard(Vec::with_capacity(widths.len().min(1024)), alloc);
        append_named_vars(b, prefix, widths, out.get_mut());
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
            full.get_mut().clear();
            full.get_mut().push_str(prefix);
            full.get_mut().push_str(field);
            full.as_str()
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
            append_named_vars(b, prefix.as_str(), widths, frames.get_mut());
        }
    }
    frames
}

fn extract_ce_param_values<'a>(
    ce: &BvCounterexample<'_>,
    params: &[(&str, u8)],
    alloc: Alloc<'a>,
) -> Option<Guarded<'a, Vec<u64>>> {
    let mut vals = with alloc = alloc { guard(Vec::with_capacity(params.len().min(1024)), alloc) };
    for (pos, &(name, width)) in params.iter().enumerate() {
        let value = lookup_bv(ce, name)
            .or_else(|| ce.bv_values.as_slice().get(pos).map(|entry| entry.2))?
            & width_mask(width);
        with alloc = alloc {
            vals.get_mut().push(value);
        }
    }
    Some(vals)
}

// ============================================================================
// Part A: Coinductive Transition-System Verifier
// ============================================================================

/// Borrowed view of a reactive transition system's state and event schema.
#[derive(Debug)]
pub struct CoindMachine<'a> {
    pub name: &'a str,
    pub state_vars: &'a [(&'a str, u8)],
    pub event_vars: &'a [(&'a str, u8)],
}

impl<'a> CoindMachine<'a> {
    /// Capture the named state/event schema of any [`TransitionSystem`].
    pub fn from_system<S: TransitionSystem>(sys: &'a S) -> Self {
        Self {
            name: sys.name(),
            state_vars: sys.state_widths(),
            event_vars: sys.event_widths(),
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
        name: Guarded<'a, String>,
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
        reason: Guarded<'a, String>,
    },
}

fn coind_cert<'a>(
    verdict: BvVerdict<'a>,
    violation: impl FnOnce(BvCounterexample<'a>) -> CoindVerdict<'a>,
    phase: &'static str,
) -> Result<LratCert<'a>, CoindVerdict<'a>> {
    match verdict {
        BvVerdict::Proved(cert) => Ok(cert),
        BvVerdict::Refuted(ce) => Err(violation(ce)),
        BvVerdict::BudgetExceeded { conflicts } => Err(CoindVerdict::BudgetExceeded { phase, conflicts }),
        BvVerdict::Refused { reason } => Err(CoindVerdict::Refused { reason }),
    }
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
            reason: format_scratch(alloc, format_args!("coind `{sys_name}` has no state variables")),
        };
    }
    if let Err(reason) = validate_widths(
        sys_name,
        &[("state", state_widths), ("event", event_widths)],
    ) {
        return CoindVerdict::Refused { reason: format_scratch(alloc, format_args!("{reason}")) };
    }

    // Phase 1: Initiation (`Init(s) => Inv(s)`).
    let mut init_b = BvBuilder::new_in(alloc);
    let init_state = add_named_vars(&mut init_b, "", state_widths, alloc);
    let init_pred = sys.init(&mut init_b, init_state.as_slice());
    let init_inv = sys.invariant(&mut init_b, init_state.as_slice());
    init_b.add_assume(init_pred);
    init_b.set_goal(init_inv);

    let init_cert = match coind_cert(
        prove_bv(&init_b, opts, alloc), CoindVerdict::InitViolated, "init",
    ) {
        Ok(cert) => cert,
        Err(verdict) => return verdict,
    };

    // Phase 2: Consecution (`Inv(s) && Step(s, e, s') => Inv(s')`).
    let mut step_b = BvBuilder::new_in(alloc);
    let state = add_named_vars(&mut step_b, "", state_widths, alloc);
    let event = add_named_vars(&mut step_b, "ev::", event_widths, alloc);
    let next_state = add_named_vars(&mut step_b, "next::", state_widths, alloc);

    let inv_s = sys.invariant(&mut step_b, state.as_slice());
    let step_rel = sys.step(&mut step_b, state.as_slice(), event.as_slice(), next_state.as_slice());
    let inv_next = sys.invariant(&mut step_b, next_state.as_slice());
    step_b.add_assume(inv_s);
    step_b.add_assume(step_rel);
    step_b.set_goal(inv_next);

    let step_cert = match coind_cert(
        prove_bv(&step_b, opts, alloc), CoindVerdict::StepViolated, "step",
    ) {
        Ok(cert) => cert,
        Err(verdict) => return verdict,
    };

    // Phase 3: Seal both LRAT certificates into a canonical PCC envelope and verify it.
    let spec_desc = format_machine_spec_bytes(sys_name, state_widths, event_widths, alloc);
    let impl_desc = format_scratch(alloc, format_args!("coind_transition_system:{sys_name}"));
    seal_coinduction(
        "coind", sys_name, spec_desc.as_bytes(), impl_desc.as_bytes(), init_cert, step_cert, alloc,
    )
}

fn seal_coinduction<'a>(
    kind: &str,
    name: &str,
    spec_desc: &[u8],
    impl_desc: &[u8],
    init_cert: LratCert<'a>,
    step_cert: LratCert<'a>,
    alloc: Alloc<'a>,
) -> CoindVerdict<'a> {
    let manifest = EffectManifest::pure_total();
    let (init_cnf, init_lrat) = cert_cnf_lrat(&init_cert);
    let (step_cnf, step_lrat) = cert_cnf_lrat(&step_cert);
    let envelope = seal_coinductive_lrat(
        name,
        manifest,
        spec_desc,
        impl_desc,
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
                reason: format_scratch(
                    alloc,
                    format_args!(
                        "{kind} `{name}` failed PCC envelope audit: {}",
                        err.as_str()
                    ),
                ),
            };
        }
    };

    CoindVerdict::Proved {
        name: with alloc = alloc { Guarded::from_str(name) },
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
            reason: format_scratch(
                alloc,
                format_args!(
                    "refinement `{ref_name}` requires non-empty impl and spec state variables"
                ),
            ),
        };
    }
    if let Err(reason) = validate_widths(
        ref_name,
        &[("impl_state", impl_widths), ("spec_state", spec_widths), ("event", event_widths)],
    ) {
        return CoindVerdict::Refused { reason: format_scratch(alloc, format_args!("{reason}")) };
    }

    // Phase 1: Initial relation (`Init_impl(s_i) && Init_spec(s_s) => Rel(s_i, s_s)`).
    let mut init_b = BvBuilder::new_in(alloc);
    let s_impl0 = add_named_vars(&mut init_b, "impl::", impl_widths, alloc);
    let s_spec0 = add_named_vars(&mut init_b, "spec::", spec_widths, alloc);
    let init_i = spec.init_impl(&mut init_b, s_impl0.as_slice());
    let init_s = spec.init_spec(&mut init_b, s_spec0.as_slice());
    let rel0 = spec.relation(&mut init_b, s_impl0.as_slice(), s_spec0.as_slice());
    init_b.add_assume(init_i);
    init_b.add_assume(init_s);
    init_b.set_goal(rel0);

    let init_cert = match coind_cert(
        prove_bv(&init_b, opts, alloc), CoindVerdict::InitViolated, "refinement::init",
    ) {
        Ok(cert) => cert,
        Err(verdict) => return verdict,
    };

    // Phase 2: Lockstep preservation.
    let mut step_b = BvBuilder::new_in(alloc);
    let s_impl = add_named_vars(&mut step_b, "impl::", impl_widths, alloc);
    let s_spec = add_named_vars(&mut step_b, "spec::", spec_widths, alloc);
    let event = add_named_vars(&mut step_b, "ev::", event_widths, alloc);
    let next_impl = add_named_vars(&mut step_b, "next_impl::", impl_widths, alloc);
    let next_spec = add_named_vars(&mut step_b, "next_spec::", spec_widths, alloc);

    let rel = spec.relation(&mut step_b, s_impl.as_slice(), s_spec.as_slice());
    let step_i =
        spec.step_impl(&mut step_b, s_impl.as_slice(), event.as_slice(), next_impl.as_slice());
    let step_s =
        spec.step_spec(&mut step_b, s_spec.as_slice(), event.as_slice(), next_spec.as_slice());
    let rel_next = spec.relation(&mut step_b, next_impl.as_slice(), next_spec.as_slice());

    step_b.add_assume(rel);
    step_b.add_assume(step_i);
    step_b.add_assume(step_s);
    step_b.set_goal(rel_next);

    let step_cert = match coind_cert(
        prove_bv(&step_b, opts, alloc), CoindVerdict::StepViolated, "refinement::step",
    ) {
        Ok(cert) => cert,
        Err(verdict) => return verdict,
    };

    let spec_desc = format_machine_spec_bytes(ref_name, spec_widths, event_widths, alloc);
    let impl_desc = format_machine_spec_bytes(ref_name, impl_widths, event_widths, alloc);
    seal_coinduction(
        "refinement", ref_name, spec_desc.as_bytes(), impl_desc.as_bytes(), init_cert, step_cert, alloc,
    )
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
        let &[head, len, cap, ..] = state else { return b.invalid_pred() };
        let zero = b.bv_const(0, 8);
        let one = b.bv_const(1, 8);
        let max_cap = b.bv_const(128, 8);

        let head_zero = b.cmp(BvCmp::Eq, head, zero);
        let len_zero = b.cmp(BvCmp::Eq, len, zero);
        let cap_ge_1 = b.cmp(BvCmp::Uge, cap, one);
        let cap_le_max = b.cmp(BvCmp::Ule, cap, max_cap);
        and_all(b, &[head_zero, len_zero, cap_ge_1, cap_le_max])
    }

    fn invariant(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
        let &[head, len, cap, ..] = state else { return b.invalid_pred() };
        let one = b.bv_const(1, 8);
        let max_cap = b.bv_const(128, 8);

        let cap_ge_1 = b.cmp(BvCmp::Uge, cap, one);
        let cap_le_max = b.cmp(BvCmp::Ule, cap, max_cap);
        let head_lt_cap = b.cmp(BvCmp::Ult, head, cap);
        let len_le_cap = b.cmp(BvCmp::Ule, len, cap);
        and_all(b, &[cap_ge_1, cap_le_max, head_lt_cap, len_le_cap])
    }

    fn step(
        &self,
        b: &mut BvBuilder<'_>,
        state: &[BvId],
        event: &[BvId],
        next_state: &[BvId],
    ) -> PredId {
        let &[head, len, cap, ..] = state else { return b.invalid_pred() };
        let &[op, ..] = event else { return b.invalid_pred() };
        let &[n_head, n_len, n_cap, ..] = next_state else { return b.invalid_pred() };

        let zero8 = b.bv_const(0, 8);
        let one8 = b.bv_const(1, 8);
        let op_noop = b.bv_const(0, 2);
        let op_push = b.bv_const(1, 2);
        let op_pop = b.bv_const(2, 2);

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
        and_all(b, &[eq_head, eq_len, eq_cap])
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
        let &[retries, max_retries, phase, ..] = state else { return b.invalid_pred() };

        let zero8 = b.bv_const(0, 8);
        let one8 = b.bv_const(1, 8);
        let cap200 = b.bv_const(200, 8);
        let phase_idle = b.bv_const(0, 2);

        let r_zero = b.cmp(BvCmp::Eq, retries, zero8);
        let max_ge_1 = b.cmp(BvCmp::Uge, max_retries, one8);
        let max_le_200 = b.cmp(BvCmp::Ule, max_retries, cap200);
        let p_idle = b.cmp(BvCmp::Eq, phase, phase_idle);
        and_all(b, &[r_zero, max_ge_1, max_le_200, p_idle])
    }

    fn invariant(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
        let &[retries, max_retries, phase, ..] = state else { return b.invalid_pred() };

        let one8 = b.bv_const(1, 8);
        let cap200 = b.bv_const(200, 8);
        let phase_exhausted = b.bv_const(2, 2);

        let max_ge_1 = b.cmp(BvCmp::Uge, max_retries, one8);
        let max_le_200 = b.cmp(BvCmp::Ule, max_retries, cap200);
        let bounded = b.cmp(BvCmp::Ule, retries, max_retries);
        let is_exhausted = b.cmp(BvCmp::Eq, phase, phase_exhausted);
        let at_limit = b.cmp(BvCmp::Eq, retries, max_retries);
        let exhausted_at_limit = b.pred_implies(is_exhausted, at_limit);
        and_all(b, &[max_ge_1, max_le_200, bounded, exhausted_at_limit])
    }

    fn step(
        &self,
        b: &mut BvBuilder<'_>,
        state: &[BvId],
        event: &[BvId],
        next_state: &[BvId],
    ) -> PredId {
        let &[retries, max_retries, phase, ..] = state else { return b.invalid_pred() };
        let &[ev, ..] = event else { return b.invalid_pred() };
        let &[n_retries, n_max, n_phase, ..] = next_state else { return b.invalid_pred() };

        let zero8 = b.bv_const(0, 8);
        let one8 = b.bv_const(1, 8);
        let p_idle = b.bv_const(0, 2);
        let p_retrying = b.bv_const(1, 2);
        let p_exhausted = b.bv_const(2, 2);
        let p_succeeded = b.bv_const(3, 2);

        let ev_tick = b.bv_const(0, 2);
        let ev_reset = b.bv_const(1, 2);
        let ev_succeed = b.bv_const(2, 2);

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
        and_all(b, &[eq_r, eq_max, eq_phase])
    }
}

// ============================================================================
// Part A.2: k-Induction Coinductive Safety Prover
// ============================================================================

/// Outcome of proving a coinductive safety invariant via `k`-induction (`k = 1..=max_k`).
#[derive(Debug)]
pub enum KIndVerdict<'a> {
    Proved {
        name: Guarded<'a, String>,
        k: u32,
        base_certs: Guarded<'a, Vec<LratCert<'a>>>,
        step_cert: LratCert<'a>,
        envelope: KInductionEnvelope<'a>,
        verified: VerifiedKInduction<'a>,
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
        reason: Guarded<'a, String>,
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
///   `(AND_{0 <= j < k} (Inv(s_j) && Step(s_j, e_j, s_{j+1}))) => Inv(s_k)`.
///   If proved, [`seal_k_induction_lrat`] binds all base depths `0..k` and the induction
///   step in one [`KInductionEnvelope`]. Only [`verify_k_induction_envelope`] auditing
///   every proof against [`EffectManifest::pure_total`] permits [`KIndVerdict::Proved`].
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

    if max_k == 0 || max_k > K_INDUCTION_MAX_K {
        return KIndVerdict::Refused {
            reason: format_scratch(
                alloc,
                format_args!(
                    "k-induction `{sys_name}` requires 1 <= max_k <= {K_INDUCTION_MAX_K}, got {max_k}"
                ),
            ),
        };
    }
    if state_widths.is_empty() {
        return KIndVerdict::Refused {
            reason: format_scratch(alloc, format_args!("k-induction `{sys_name}` has no state variables")),
        };
    }
    if let Err(reason) = validate_widths(
        sys_name,
        &[("state", state_widths), ("event", event_widths)],
    ) {
        return KIndVerdict::Refused { reason: format_scratch(alloc, format_args!("{reason}")) };
    }

    let missing_frame = || KIndVerdict::Refused {
        reason: format_scratch(alloc, format_args!("k-induction `{sys_name}` missing state frame")),
    };
    let mut base_certs = with alloc = alloc { guard(Vec::with_capacity(idx(max_k)), alloc) };
    let mut k: u32 = 1;
    while k <= max_k {
        let base_depth = k - 1;

        // Base step `base_depth = k - 1`:
        // `Init(s_0) && Step(s_0, e_0, s_1) && ... && Step(s_{k-2}, e_{k-2}, s_{k-1}) => Inv(s_{k-1})`.
        let mut base_b = BvBuilder::new_in(alloc);
        let base_states = add_state_frames(&mut base_b, state_widths, k, alloc);
        let mut frames = base_states.as_slice().chunks_exact(state_widths.len());
        let Some(mut current) = frames.next() else { return missing_frame() };
        let init_pred = sys.init(&mut base_b, current);
        base_b.add_assume(init_pred);

        let mut step_j: u32 = 0;
        while step_j < base_depth {
            let ev_prefix = format_scratch(alloc, format_args!("e{step_j}::"));
            let ev_vars = add_named_vars(&mut base_b, ev_prefix.as_str(), event_widths, alloc);
            let Some(next) = frames.next() else { return missing_frame() };
            let step_rel = sys.step(&mut base_b, current, ev_vars.as_slice(), next);
            current = next;
            base_b.add_assume(step_rel);
            step_j += 1;
        }
        let base_goal = sys.invariant(&mut base_b, current);
        base_b.set_goal(base_goal);

        match prove_bv(&base_b, opts, alloc) {
            BvVerdict::Proved(cert) => {
                with alloc = alloc {
                    base_certs.get_mut().push(cert);
                }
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
        // `(AND_{0 <= j < k} (Inv(s_j) && Step(s_j, e_j, s_{j+1}))) => Inv(s_k)`.
        let mut ind_b = BvBuilder::new_in(alloc);
        let ind_states = add_state_frames(&mut ind_b, state_widths, k + 1, alloc);

        let mut frames = ind_states.as_slice().chunks_exact(state_widths.len());
        let Some(mut current) = frames.next() else { return missing_frame() };
        for j in 0..k {
            let Some(next) = frames.next() else { return missing_frame() };
            let inv_j = sys.invariant(&mut ind_b, current);
            ind_b.add_assume(inv_j);
            let ev_prefix = format_scratch(alloc, format_args!("e{j}::"));
            let ev_vars = add_named_vars(&mut ind_b, ev_prefix.as_str(), event_widths, alloc);
            let step_j = sys.step(&mut ind_b, current, ev_vars.as_slice(), next);
            ind_b.add_assume(step_j);
            current = next;
        }
        let ind_goal = sys.invariant(&mut ind_b, current);
        ind_b.set_goal(ind_goal);

        match prove_bv(&ind_b, opts, alloc) {
            BvVerdict::Proved(step_cert) => {
                let Ok(k_usize) = usize::try_from(k) else {
                    return KIndVerdict::Refused {
                        reason: format_scratch(alloc, format_args!(
                            "k-induction `{sys_name}` depth {k} does not fit usize"
                        )),
                    };
                };
                if base_certs.len() != k_usize {
                    return KIndVerdict::Refused {
                        reason: format_scratch(alloc, format_args!(
                            "k-induction `{sys_name}` needs {k} base proofs, got {}",
                            base_certs.len()
                        )),
                    };
                }
                let (step_cnf, step_lrat) = cert_cnf_lrat(&step_cert);
                let spec_desc =
                    format_machine_spec_bytes(sys_name, state_widths, event_widths, alloc);
                let impl_desc =
                    format_scratch(alloc, format_args!("coind_k_induction:{sys_name}:k={k}"));
                let manifest = EffectManifest::pure_total();
                let envelope = with alloc = alloc {
                    let mut bases = guard(Vec::with_capacity(k_usize), alloc);
                    for (depth, cert) in (0..k).zip(base_certs.as_slice()) {
                        let (cnf, lrat) = cert_cnf_lrat(cert);
                        bases.get_mut().push((depth, cnf, lrat));
                    }
                    seal_k_induction_lrat(
                        sys_name,
                        manifest,
                        spec_desc.as_bytes(),
                        impl_desc.as_bytes(),
                        k,
                        bases.as_slice(),
                        step_cnf,
                        step_lrat,
                        alloc,
                    )
                };
                let verified = match verify_k_induction_envelope(&envelope, &manifest, alloc) {
                    Ok(v) => v,
                    Err(err) => {
                        return KIndVerdict::Refused {
                            reason: format_scratch(
                                alloc,
                                format_args!(
                                    "k-induction `{sys_name}` (k={k}) failed PCC envelope audit: {}",
                                    err.as_str()
                                ),
                            ),
                        };
                    }
                };
                return KIndVerdict::Proved {
                    name: with alloc = alloc { Guarded::from_str(sys_name) },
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
        let &[stage, ..] = state else { return b.invalid_pred() };
        let zero = b.bv_const(0, 8);
        b.cmp(BvCmp::Eq, stage, zero)
    }

    fn invariant(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
        let &[stage, ..] = state else { return b.invalid_pred() };
        let fault = b.bv_const(3, 8);
        b.cmp(BvCmp::Ne, stage, fault)
    }

    fn step(
        &self,
        b: &mut BvBuilder<'_>,
        state: &[BvId],
        event: &[BvId],
        next_state: &[BvId],
    ) -> PredId {
        let &[stage, ..] = state else { return b.invalid_pred() };
        let &[advance, ..] = event else { return b.invalid_pred() };
        let &[n_stage, ..] = next_state else { return b.invalid_pred() };

        let c0 = b.bv_const(0, 8);
        let c1 = b.bv_const(1, 8);
        let c2 = b.bv_const(2, 8);
        let c3 = b.bv_const(3, 8);
        let c4 = b.bv_const(4, 8);
        let one1 = b.bv_const(1, 1);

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
        name: Guarded<'a, String>,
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
        reason: Guarded<'a, String>,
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
            reason: format_scratch(alloc, format_args!("liveness `{sys_name}` has no state variables")),
        };
    }
    if let Err(reason) = validate_widths(
        sys_name,
        &[("state", state_widths), ("event", event_widths)],
    ) {
        return LivenessVerdict::Refused { reason: format_scratch(alloc, format_args!("{reason}")) };
    }

    let mut b = BvBuilder::new_in(alloc);
    let state = add_named_vars(&mut b, "", state_widths, alloc);
    let event = add_named_vars(&mut b, "ev::", event_widths, alloc);
    let next_state = add_named_vars(&mut b, "next::", state_widths, alloc);

    let inv_s = sys.invariant(&mut b, state.as_slice());
    let done_s = sys.done(&mut b, state.as_slice());
    let not_done_s = b.pred_not(done_s);
    let step_rel = sys.step(&mut b, state.as_slice(), event.as_slice(), next_state.as_slice());

    let rank_s = sys.rank(&mut b, state.as_slice());
    let rank_next = sys.rank(&mut b, next_state.as_slice());
    let w_cur = b.term_width(rank_s);
    let w_nxt = b.term_width(rank_next);
    if w_cur == 0 || w_cur > 64 || w_cur != w_nxt {
        return LivenessVerdict::Refused {
            reason: format_scratch(
                alloc,
                format_args!(
                    "liveness `{sys_name}` rank bit-widths mismatch or invalid ({w_cur} vs {w_nxt})"
                ),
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
        spec_desc.as_bytes(),
        impl_desc.as_bytes(),
        cnf_text,
        lrat_text,
        alloc,
    );

    let verified = match verify_pcc_envelope(&envelope, &manifest, alloc) {
        Ok(v) => v,
        Err(err) => {
            return LivenessVerdict::Refused {
                reason: format_scratch(
                    alloc,
                    format_args!(
                        "liveness `{sys_name}` failed PCC envelope audit: {}",
                        err.as_str()
                    ),
                ),
            };
        }
    };

    LivenessVerdict::Proved {
        name: with alloc = alloc { Guarded::from_str(sys_name) },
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
        let &[retries, max_retries, ..] = state else { return b.invalid_pred() };
        let zero = b.bv_const(0, 8);
        let one = b.bv_const(1, 8);
        let cap = b.bv_const(200, 8);
        let r0 = b.cmp(BvCmp::Eq, retries, zero);
        let m_lo = b.cmp(BvCmp::Uge, max_retries, one);
        let m_hi = b.cmp(BvCmp::Ule, max_retries, cap);
        and_all(b, &[r0, m_lo, m_hi])
    }

    fn invariant(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
        let &[retries, max_retries, ..] = state else { return b.invalid_pred() };
        let one = b.bv_const(1, 8);
        let cap = b.bv_const(200, 8);
        let m_lo = b.cmp(BvCmp::Uge, max_retries, one);
        let m_hi = b.cmp(BvCmp::Ule, max_retries, cap);
        let bounded = b.cmp(BvCmp::Ule, retries, max_retries);
        and_all(b, &[m_lo, m_hi, bounded])
    }

    fn step(
        &self,
        b: &mut BvBuilder<'_>,
        state: &[BvId],
        _event: &[BvId],
        next_state: &[BvId],
    ) -> PredId {
        let &[retries, max_retries, ..] = state else { return b.invalid_pred() };
        let &[n_retries, n_max, ..] = next_state else { return b.invalid_pred() };

        let one = b.bv_const(1, 8);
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
        let &[retries, max, ..] = state else { return b.invalid_pred() };
        b.cmp(BvCmp::Eq, retries, max)
    }

    fn rank(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> BvId {
        let &[retries, max, ..] = state else { return b.invalid_term() };
        b.bv_bin(BvBinOp::Sub, max, retries)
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
    pub nodes: Guarded<'a, Vec<SynthExpr>>,
    pub root: u32,
    pub width: u8,
}

fn eval_node_rec(nodes: &[SynthExpr], node_id: u32, width: u8, env: &[u64]) -> u64 {
    let Some(&node) = nodes.get(idx(node_id)) else { return 0 };
    let mask = width_mask(width);
    match node {
        SynthExpr::Var(i) => env.get(idx(i)).copied().unwrap_or(0) & mask,
        SynthExpr::Const(v) => v & mask,
        SynthExpr::Un(op, a) => {
            let va = eval_node_rec(nodes, a, width, env);
            eval_un_bv(op, va, width)
        }
        SynthExpr::Bin(op, a, c) => {
            let va = eval_node_rec(nodes, a, width, env);
            let vc = eval_node_rec(nodes, c, width, env);
            eval_bin_bv::<false>(op, va, vc, width)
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
    let Some(&node) = nodes.get(idx(node_id)) else { return b.invalid_term() };
    match node {
        SynthExpr::Var(i) => match param_ids.get(idx(i)) {
            Some(&id) if b.term_width(id) == width => id,
            Some(_) | None => b.invalid_term(),
        },
        SynthExpr::Const(v) => b.bv_const(v, width),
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

fn write_node_rust(
    out: &mut impl Write,
    nodes: &[SynthExpr],
    node_id: u32,
    param_names: &[&str],
    width: u8,
) -> fmt::Result {
    let mask = width_mask(width);
    let sign = 1u64 << (width - 1);
    match *nodes.get(idx(node_id)).ok_or(fmt::Error)? {
        SynthExpr::Var(i) => {
            let &name = param_names.get(idx(i)).ok_or(fmt::Error)?;
            // Only unambiguous raw identifiers may enter the generated expression.
            if matches!(name, "" | "_" | "crate" | "self" | "Self" | "super")
                || name.as_bytes().first().is_some_and(u8::is_ascii_digit)
                || !name.bytes().all(|b| b == b'_' || b.is_ascii_alphanumeric())
                || param_names.iter().enumerate().any(|(j, &n)| j != idx(i) && n == name)
            {
                return Err(fmt::Error);
            }
            write!(out, "((r#{name} as u64) & {mask}u64)")
        }
        SynthExpr::Const(v) => write!(out, "{}u64", v & mask),
        SynthExpr::Un(op, a) => {
            let (prefix, suffix) = match op {
                BvUnOp::Not => ("(!", ""),
                BvUnOp::Neg => ("(", ".wrapping_neg()"),
            };
            out.write_str(prefix)?;
            write_node_rust(out, nodes, a, param_names, width)?;
            write!(out, "{suffix} & {mask}u64)")
        }
        SynthExpr::Bin(op, a, c) => {
            // Bind both operands together so neither name shadows a parameter
            // inside the other operand. Each subtree is emitted exactly once.
            out.write_str("({ let (__a, __b) = (")?;
            write_node_rust(out, nodes, a, param_names, width)?;
            out.write_str(", ")?;
            write_node_rust(out, nodes, c, param_names, width)?;
            out.write_str("); (")?;
            match op {
                BvBinOp::Add => out.write_str("__a.wrapping_add(__b)"),
                BvBinOp::Sub => out.write_str("__a.wrapping_sub(__b)"),
                BvBinOp::Mul => out.write_str("__a.wrapping_mul(__b)"),
                BvBinOp::BitAnd => out.write_str("__a & __b"),
                BvBinOp::BitOr => out.write_str("__a | __b"),
                BvBinOp::BitXor => out.write_str("__a ^ __b"),
                BvBinOp::UDiv => out.write_str("__a.checked_div(__b).unwrap_or(0)"),
                BvBinOp::URem => out.write_str("__a.checked_rem(__b).unwrap_or(__a)"),
                // Width-masking the operands and result handles shifts in [width, 64).
                BvBinOp::Shl => out.write_str("if __b < 64 { __a << __b } else { 0u64 }"),
                BvBinOp::LShr => out.write_str("if __b < 64 { __a >> __b } else { 0u64 }"),
                BvBinOp::AShr => write!(
                    out,
                    "u64::from_le_bytes((i64::from_le_bytes((__a ^ {sign}u64).wrapping_sub({sign}u64).to_le_bytes()) >> __b.min(63)).to_le_bytes())",
                ),
            }?;
            write!(out, ") & {mask}u64 }})")
        }
        SynthExpr::Ite { cmp, lhs, rhs, then_e, else_e } => {
            // Flipping the sign bit maps two's-complement order to unsigned order.
            let (sym, bias) = match cmp {
                BvCmp::Eq => ("==", 0),
                BvCmp::Ne => ("!=", 0),
                BvCmp::Ult => ("<", 0),
                BvCmp::Ule => ("<=", 0),
                BvCmp::Ugt => (">", 0),
                BvCmp::Uge => (">=", 0),
                BvCmp::Slt => ("<", sign),
                BvCmp::Sle => ("<=", sign),
                BvCmp::Sgt => (">", sign),
                BvCmp::Sge => (">=", sign),
            };
            out.write_str("(if (")?;
            write_node_rust(out, nodes, lhs, param_names, width)?;
            write!(out, " ^ {bias}u64) {sym} (")?;
            write_node_rust(out, nodes, rhs, param_names, width)?;
            write!(out, " ^ {bias}u64) {{ ")?;
            write_node_rust(out, nodes, then_e, param_names, width)?;
            out.write_str(" } else { ")?;
            write_node_rust(out, nodes, else_e, param_names, width)?;
            out.write_str(" })")
        }
    }
}

impl<'a> SynthProgram<'a> {
    // Public pools may contain cycles, deep chains or exponentially shared subtrees.
    // Validate before emitting any text or modifying a proof builder.
    fn can_expand(&self) -> bool {
        fn visit(nodes: &[SynthExpr], id: u32, depth: u16, fuel: &mut u32) -> bool {
            let Some(next) = depth.checked_sub(1) else { return false };
            let Some(left) = fuel.checked_sub(1) else { return false };
            *fuel = left;
            let pos = idx(id);
            let Some(&node) = nodes.get(pos) else { return false };
            let Some(children) = nodes.get(..pos) else { return false };
            match node {
                SynthExpr::Var(_) | SynthExpr::Const(_) => true,
                SynthExpr::Un(_, a) => visit(children, a, next, fuel),
                SynthExpr::Bin(_, a, b) => {
                    visit(children, a, next, fuel) && visit(children, b, next, fuel)
                }
                SynthExpr::Ite { lhs, rhs, then_e, else_e, .. } => {
                    visit(children, lhs, next, fuel)
                        && visit(children, rhs, next, fuel)
                        && visit(children, then_e, next, fuel)
                        && visit(children, else_e, next, fuel)
                }
            }
        }
        let mut fuel = 65_536;
        (1..=64).contains(&self.width)
            && visit(self.nodes.as_slice(), self.root, 256, &mut fuel)
    }

    /// Evaluate on concrete parameters. Invalid or oversized programs evaluate to zero.
    pub fn eval(&self, env: &[u64]) -> u64 {
        if !self.can_expand() {
            return 0;
        }
        eval_node_rec(self.nodes.as_slice(), self.root, self.width, env)
    }

    /// Lower the synthesized program into `b` over `param_ids`.
    pub fn lower_to_bv(&self, b: &mut BvBuilder<'_>, param_ids: &[BvId]) -> BvId {
        if !self.can_expand() {
            return b.invalid_term();
        }
        lower_node_rec(self.nodes.as_slice(), self.root, self.width, b, param_ids)
    }

    /// Render a Rust expression in a context with the expected result integer type.
    /// Intermediate values are masked u64 words, independent of host overflow checks.
    pub fn format_rust(&self, param_names: &[&str], out: &mut impl Write) -> fmt::Result {
        if !self.can_expand() {
            return Err(fmt::Error);
        }
        out.write_char('(')?;
        write_node_rust(out, self.nodes.as_slice(), self.root, param_names, self.width)?;
        out.write_str(" as _)")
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
        name: Guarded<'a, String>,
        program: SynthProgram<'a>,
        rust_source: Guarded<'a, String>,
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

fn remap_children(
    expr: SynthExpr,
    pool: &[SynthExpr],
    remap: &mut [u32],
    out: &mut Vec<SynthExpr>,
    depth: u8,
) -> Option<SynthExpr> using alloc: Alloc<'_> {
    Some(match expr {
        SynthExpr::Var(i) => SynthExpr::Var(i),
        SynthExpr::Const(v) => SynthExpr::Const(v),
        SynthExpr::Un(op, a) => {
            let ma = copy_reachable_node(pool, a, remap, out, depth)?;
            SynthExpr::Un(op, ma)
        }
        SynthExpr::Bin(op, a, c) => {
            let ma = copy_reachable_node(pool, a, remap, out, depth)?;
            let mc = copy_reachable_node(pool, c, remap, out, depth)?;
            SynthExpr::Bin(op, ma, mc)
        }
        SynthExpr::Ite { cmp, lhs, rhs, then_e, else_e } => {
            let ml = copy_reachable_node(pool, lhs, remap, out, depth)?;
            let mr = copy_reachable_node(pool, rhs, remap, out, depth)?;
            let mt = copy_reachable_node(pool, then_e, remap, out, depth)?;
            let me = copy_reachable_node(pool, else_e, remap, out, depth)?;
            SynthExpr::Ite { cmp, lhs: ml, rhs: mr, then_e: mt, else_e: me }
        }
    })
}

fn copy_reachable_node(
    pool: &[SynthExpr],
    node_id: u32,
    remap: &mut [u32],
    out: &mut Vec<SynthExpr>,
    depth: u8,
) -> Option<u32> using alloc: Alloc<'_> {
    let pos = idx(node_id);
    let saved = *remap.get(pos)?;
    if saved != u32::MAX {
        return Some(saved);
    }
    let mapped = remap_children(*pool.get(pos)?, pool, remap, out, depth.checked_sub(1)?)?;
    let Ok(new_id) = len32(out.len()) else { return None };
    out.push(mapped);
    *remap.get_mut(pos)? = new_id;
    Some(new_id)
}

fn extract_minimal_program<'a>(
    pool: &[SynthExpr],
    candidate: SynthExpr,
    width: u8,
) -> Option<SynthProgram<'a>> using alloc: Alloc<'a> {
    let mut remap = guard(Vec::from_elem(u32::MAX, pool.len()), alloc);
    let mut nodes = guard(Vec::new(), alloc);
    // Enumeration builds at most two edges from the candidate to a leaf.
    let root_expr = remap_children(candidate, pool, remap.get_mut().as_mut_slice(), nodes.get_mut(), 2)?;
    let Ok(root) = len32(nodes.len()) else { return None };
    nodes.get_mut().push(root_expr);
    Some(SynthProgram { nodes, root, width })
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
                sig_data: guard(Vec::with_capacity(512 * stride.min(128)), alloc),
                stride,
                buckets: guard(Vec::from_elem(0u32, cap), alloc),
            }
        }
    }

    fn sig_slice(&self, node_idx: usize) -> Option<&[u64]> {
        let start = node_idx.checked_mul(self.stride)?;
        self.sig_data.as_slice().get(start..start.checked_add(self.stride)?)
    }

    fn grow_buckets(&mut self, alloc: Alloc<'a>) -> Option<()> {
        let new_cap = self.buckets.len().checked_mul(2)?;
        let mask = new_cap.checked_sub(1)?;
        let mut next = with alloc = alloc { guard(Vec::from_elem(0u32, new_cap), alloc) };
        for i in 0..self.nodes.len() {
            let h = hash_signature(self.sig_slice(i)?);
            let mut slot = h.truncate_to::<usize>() & mask;
            while *next.as_slice().get(slot)? != 0 {
                slot = (slot + 1) & mask;
            }
            let Ok(entry) = len32(i + 1) else { return None };
            *next.get_mut().as_mut_slice().get_mut(slot)? = entry;
        }
        self.buckets = next;
        Some(())
    }

    /// Insert a distinct signature. None refuses an invalid or oversized table.
    fn try_insert(&mut self, expr: SynthExpr, outs: &[u64], alloc: Alloc<'a>) -> Option<bool> {
        if outs.len() != self.stride {
            return None;
        }
        if self.stride == 0 {
            with alloc = alloc {
                self.nodes.get_mut().push(expr);
            }
            return Some(true);
        }
        let count = self.nodes.len().checked_add(1)?;
        if count >= self.buckets.len() / 2 {
            self.grow_buckets(alloc)?;
        }
        let mask = self.buckets.len().checked_sub(1)?;
        let h = hash_signature(outs);
        let mut slot = h.truncate_to::<usize>() & mask;
        loop {
            let entry = *self.buckets.as_slice().get(slot)?;
            if entry == 0 {
                let Ok(id) = len32(count) else { return None };
                *self.buckets.get_mut().as_mut_slice().get_mut(slot)? = id;
                with alloc = alloc {
                    self.nodes.get_mut().push(expr);
                    self.sig_data.get_mut().extend_from_slice(outs);
                }
                return Some(true);
            }
            if self.sig_slice(idx(entry - 1))? == outs {
                return Some(false);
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
) -> Option<()> using alloc: Alloc<'_> {
    scratch_outs.clear();
    let mask = width_mask(width);
    match expr {
        SynthExpr::Var(p) => {
            for row in corpus.chunks_exact(num_params.max(1)) {
                let value = *row.get(idx(p))?;
                scratch_outs.push(value & mask);
            }
        }
        SynthExpr::Const(c) => {
            let masked = c & mask;
            for _ in 0..corpus_len {
                scratch_outs.push(masked);
            }
        }
        SynthExpr::Un(op, a) => {
            for &value in pool.sig_slice(idx(a))? {
                scratch_outs.push(eval_un_bv(op, value, width));
            }
        }
        SynthExpr::Bin(op, a, c) => {
            let sa = pool.sig_slice(idx(a))?;
            let sc = pool.sig_slice(idx(c))?;
            for (&left, &right) in sa.iter().zip(sc) {
                scratch_outs.push(eval_bin_bv::<false>(op, left, right, width));
            }
        }
        SynthExpr::Ite { cmp, lhs, rhs, then_e, else_e } => {
            let sl = pool.sig_slice(idx(lhs))?;
            let sr = pool.sig_slice(idx(rhs))?;
            let st = pool.sig_slice(idx(then_e))?;
            let se = pool.sig_slice(idx(else_e))?;
            for ((&left, &right), (&t, &e)) in sl.iter().zip(sr).zip(st.iter().zip(se)) {
                scratch_outs.push(if eval_cmp_bv(cmp, left, right, width) { t } else { e });
            }
        }
    }
    Some(())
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
    if cand_outs.len() != corpus_len {
        return false;
    }
    let mut remaining = corpus;
    for &candidate in cand_outs {
        if num_params > remaining.len() {
            return false;
        }
        let (row, rest) = remaining.split_at(num_params);
        let Some((result, args)) = eval_env.split_last_mut() else { return false };
        if args.len() != row.len() {
            return false;
        }
        args.copy_from_slice(row);
        *result = candidate;
        if !eval_b.eval_pred(ens_pred, eval_env, &[]) {
            return false;
        }
        remaining = rest;
    }
    remaining.is_empty()
}

fn corpus_contains(corpus: &[u64], num_params: usize, corpus_len: usize, tuple: &[u64]) -> bool {
    if num_params == 0 {
        return corpus_len != 0 && tuple.is_empty();
    }
    corpus.chunks_exact(num_params).any(|row| row == tuple)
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
        let Some((result, args)) = eval_env.split_last_mut() else { break };
        *result = 0;
        for ((arg, &(_, width)), &value) in args.iter_mut().zip(params).zip(pat.iter().cycle()) {
            *arg = value & width_mask(width);
        }
        let Some((_, row)) = eval_env.split_last() else { break };
        if eval_b.eval_pred(req_pred, eval_env, &[])
            && !corpus_contains(corpus.as_slice(), num_params, corpus_len, row)
        {
            with alloc = alloc {
                corpus.get_mut().extend_from_slice(row);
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
        guard(Vec::with_capacity(corpus_len.min(4096)), alloc)
    };
    let scratch_outs = scratch_storage.get_mut();
    let mut checked: u32 = 0;
    let mut pruned: u32 = 0;
    let store_d0 = opts.max_depth >= 1;
    let store_d1 = opts.max_depth >= 2;
    let mask = width_mask(out_width);

    // Every depth shares one corpus, pool, and budget. Stop at the first passing candidate.
    let mut consider = |expr, store: bool, pool: &mut ObsEquivPool<'a>, checked: &mut u32| {
        *checked = checked.checked_add(1)?;
        with alloc = alloc {
            eval_expr_across_corpus(expr, out_width, corpus, num_params, corpus_len, pool, scratch_outs)?;
        }
        if scratch_outs.len() != corpus_len {
            return None;
        }
        if passes_corpus(
            eval_b, ens_pred, corpus, num_params, corpus_len, scratch_outs.as_slice(), eval_env,
        ) {
            let prog = with alloc = alloc {
                extract_minimal_program(pool.nodes.as_slice(), expr, out_width)?
            };
            return Some(RoundSearchResult { candidate: Some(prog), checked: *checked, pruned });
        }
        pruned = pruned.saturating_add(1);
        // Each insertion costs one candidate. At MAX no later candidate can
        // consume this entry. This keeps both one-based bucket IDs and the
        // remapped program root (at most the pool length) strictly below MAX.
        if store && *checked < u32::MAX {
            let inserted = pool.try_insert(expr, scratch_outs.as_slice(), alloc)?;
            if !inserted {
                pruned = pruned.saturating_add(1);
            }
        }
        None
    };

    // ------------------------------------------------------------------------
    // Depth 0: parameters matching `out_width` + canonical constants `{0, 1, 2, mask}`.
    // ------------------------------------------------------------------------
    for (p, &(_, width)) in params.iter().enumerate() {
        if checked >= opts.max_candidates {
            break;
        }
        if width == out_width {
            let pid = len32(p).unwrap_or(0);
            if let Some(found) = consider(SynthExpr::Var(pid), store_d0, &mut pool, &mut checked) {
                return found;
            }
        }
    }

    let seed_consts: [u64; 4] = [0, 1, 2, mask];
    for &c in &seed_consts {
        if checked >= opts.max_candidates {
            break;
        }
        if let Some(found) = consider(SynthExpr::Const(c & mask), store_d0, &mut pool, &mut checked) {
            return found;
        }
    }

    if opts.max_depth == 0 {
        return RoundSearchResult { candidate: None, checked, pruned };
    }

    let d0_end = pool.nodes.len();

    // ------------------------------------------------------------------------
    // Depth 1: Unary + Binary over Depth 0 atoms.
    // ------------------------------------------------------------------------
    for &op in &UN_OPS_ORDERED {
        let mut i = 0usize;
        while i < d0_end && checked < opts.max_candidates {
            let id_i = len32(i).unwrap_or(0);
            if let Some(found) = consider(SynthExpr::Un(op, id_i), store_d1, &mut pool, &mut checked) {
                return found;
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
                if let Some(found) = consider(SynthExpr::Bin(op, id_i, id_j), store_d1, &mut pool, &mut checked) {
                    return found;
                }
                j += 1;
            }
            i += 1;
        }
    }

    if opts.max_depth == 1 {
        return RoundSearchResult { candidate: None, checked, pruned };
    }

    let d1_end = pool.nodes.len();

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
                        if let Some(found) = consider(expr, false, &mut pool, &mut checked) {
                            return found;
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
                if let Some(found) = consider(SynthExpr::Bin(op, id_i, id_j), false, &mut pool, &mut checked) {
                    return found;
                }
                if !comm && checked < opts.max_candidates {
                    if let Some(found) = consider(SynthExpr::Bin(op, id_j, id_i), false, &mut pool, &mut checked) {
                        return found;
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
            if let Some(found) = consider(SynthExpr::Un(op, id_j), false, &mut pool, &mut checked) {
                return found;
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

    if out_width == 0 || out_width > 64 || params.len() >= idx(u32::MAX) {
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
    let eval_req = spec.requires(&mut eval_b, eval_param_ids.as_slice());
    let eval_ens = spec.ensures(&mut eval_b, eval_param_ids.as_slice(), eval_res_id);
    eval_b.add_assume(eval_req);
    eval_b.set_goal(eval_ens);
    if validate_builder(&eval_b, |_| ()).is_err() {
        return SynthVerdict::NotFound { candidates_checked: 0, cegis_rounds: 0 };
    }

    let mut eval_storage = with alloc = alloc {
        guard(Vec::from_elem(0u64, num_params + 1), alloc)
    };
    let eval_env = eval_storage.get_mut().as_mut_slice();
    let (mut corpus, mut corpus_len) =
        seed_initial_corpus(&eval_b, eval_req, params, eval_env, alloc);

    let param_names = with alloc = alloc {
        let mut names = guard(Vec::with_capacity(num_params.min(1024)), alloc);
        names.get_mut().extend_from_iter(params.iter().map(|&(name, _)| name));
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
            corpus.as_slice(),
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
        let v_req = spec.requires(&mut verify_b, v_param_ids.as_slice());
        let v_res = program.lower_to_bv(&mut verify_b, v_param_ids.as_slice());
        let v_ens = spec.ensures(&mut verify_b, v_param_ids.as_slice(), v_res);
        verify_b.add_assume(v_req);
        verify_b.set_goal(v_ens);

        match prove_bv(&verify_b, opts.bv_opts, alloc) {
            BvVerdict::Proved(cert) => {
                let mut rust_source = guard(String::new(), alloc);
                if program.format_rust(param_names.as_slice(), &mut rust_source).is_err() {
                    return SynthVerdict::NotFound { candidates_checked: total_checked, cegis_rounds };
                }
                let spec_desc =
                    format_scratch(alloc, format_args!("cegis_spec:{spec_name}:u{out_width}"));
                let manifest = EffectManifest::pure_total();
                let (cnf_text, lrat_text) = cert_cnf_lrat(&cert);
                let envelope = seal_bitvec_lrat(
                    spec_name,
                    manifest,
                    spec_desc.as_bytes(),
                    rust_source.as_bytes(),
                    cnf_text,
                    lrat_text,
                    alloc,
                );
                match verify_pcc_envelope(&envelope, &manifest, alloc) {
                    Ok(verified) => {
                        return SynthVerdict::Synthesized {
                            name: with alloc = alloc { Guarded::from_str(spec_name) },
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
                    corpus.as_slice(),
                    num_params,
                    corpus_len,
                    ce_inputs.as_slice(),
                ) {
                    return SynthVerdict::NotFound {
                        candidates_checked: total_checked,
                        cegis_rounds,
                    };
                }
                with alloc = alloc {
                    corpus.get_mut().extend_from_slice(ce_inputs.as_slice());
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
        let &[x, y, ..] = params else { return b.invalid_pred() };
        let ge_x = b.cmp(BvCmp::Uge, result, x);
        let ge_y = b.cmp(BvCmp::Uge, result, y);
        let eq_x = b.cmp(BvCmp::Eq, result, x);
        let eq_y = b.cmp(BvCmp::Eq, result, y);
        let is_one = b.pred_or(eq_x, eq_y);
        and_all(b, &[ge_x, ge_y, is_one])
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
        let &[x, ..] = params else { return b.invalid_pred() };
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
        let &[x, y, ..] = params else { return b.invalid_pred() };
        let cancelled = b.bv_bin(BvBinOp::BitXor, result, y);
        b.cmp(BvCmp::Eq, cancelled, x)
    }
}

/// Run Blaze's built-in proof-carrying CEGIS synthesis demos (`max_u8`, `double_u16`, and
/// `branchless_xor_swap_cancel_u16`), returning each synthesized implementation together with
/// its independently verified LRAT certificate and Rule-74 [`VerifiedArtifact`].
pub fn run_builtin_cegis_demos<'a>() -> Guarded<'a, Vec<SynthVerdict<'a>>> using alloc: Alloc<'a> {
    let opts = CegisOpts::default_fast();
    let mut out = guard(Vec::with_capacity(3), alloc);
    out.get_mut().push(synthesize_verified_impl(&MaxU8Spec, opts, alloc));
    out.get_mut().push(synthesize_verified_impl(&DoubleU16Spec, opts, alloc));
    out.get_mut().push(synthesize_verified_impl(&XorSwapCancelU16Spec, opts, alloc));
    out
}

// ============================================================================
// Part B.2: Dynamic Spec CEGIS From Parsed `CicFn`
// ============================================================================

const MAX_CIC_LOWER_DEPTH: u32 = 256;

// A depth limit alone still permits exponential expansion of shared operands during
// type inference. Charge every edge once before starting the trial lowering.
fn fits_cic_budget(f: &CicFn<'_>, id: CicExprId, depth: u32, fuel: &mut u32) -> bool {
    if depth > MAX_CIC_LOWER_DEPTH || *fuel == 0 {
        return false;
    }
    *fuel -= 1;
    let Some(expr) = f.expr(id) else { return false };
    let mut child = |arg: CicExprId| {
        arg.0 < id.0 && fits_cic_budget(f, arg, depth + 1, fuel)
    };
    match expr {
        CicExpr::Param(_) | CicExpr::Result | CicExpr::BoolLit(_) | CicExpr::IntLit(_)
        | CicExpr::UintLit(_) => true,
        CicExpr::Trap | CicExpr::Ub => false,
        CicExpr::UnOp { arg, .. } => child(arg),
        CicExpr::BinOp { lhs, rhs, .. } => child(lhs) && child(rhs),
        CicExpr::Select { cond, then_val, else_val } => {
            child(cond) && child(then_val) && child(else_val)
        }
    }
}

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
    let zero = b.bv_const(0, width);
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
    expected: CicTy,
    b: &mut BvBuilder<'_>,
    params: &[BvId],
    result: Option<BvId>,
    depth: u32,
) -> Option<BvId> {
    if depth > MAX_CIC_LOWER_DEPTH {
        return None;
    }
    let width = expected.bit_width()?;
    let expr = spec_fn.expr(id)?;
    match expr {
        CicExpr::Param(p) => {
            if spec_fn.params.as_slice().get(idx(p))?.ty != expected {
                return None;
            }
            params.get(idx(p)).copied()
        }
        CicExpr::Result => result.filter(|_| spec_fn.ret_ty == expected),
        CicExpr::UintLit(v) => {
            if !expected.is_unsigned() || v > width_mask(width) {
                return None;
            }
            Some(b.bv_const(v, width))
        }
        CicExpr::IntLit(n) => {
            if !expected.is_signed() || n < min_signed(width) || n > max_signed(width) {
                return None;
            }
            Some(b.bv_const(low_u64_of_i128(n), width))
        }
        CicExpr::UnOp { op, arg } => match op {
            CicUnOp::Neg => {
                let inner = lower_cic_bv(spec_fn, arg, expected, b, params, result, depth + 1)?;
                Some(b.bv_un(BvUnOp::Neg, inner))
            }
            CicUnOp::BitNot => {
                let inner = lower_cic_bv(spec_fn, arg, expected, b, params, result, depth + 1)?;
                Some(b.bv_un(BvUnOp::Not, inner))
            }
            CicUnOp::Not => None,
        },
        CicExpr::BinOp { op, lhs, rhs } => {
            if op.returns_bool() {
                return None;
            }
            let is_signed = expected.is_signed();
            let lv = lower_cic_bv(spec_fn, lhs, expected, b, params, result, depth + 1)?;
            let rv = lower_cic_bv(spec_fn, rhs, expected, b, params, result, depth + 1)?;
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
            let tv = lower_cic_bv(spec_fn, then_val, expected, b, params, result, depth + 1)?;
            let ev = lower_cic_bv(spec_fn, else_val, expected, b, params, result, depth + 1)?;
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
            CicBinOp::And | CicBinOp::BitAnd => {
                let lp = lower_cic_pred(spec_fn, lhs, b, params, result, depth + 1)?;
                let rp = lower_cic_pred(spec_fn, rhs, b, params, result, depth + 1)?;
                Some(b.pred_and(lp, rp))
            }
            CicBinOp::Or | CicBinOp::BitOr => {
                let lp = lower_cic_pred(spec_fn, lhs, b, params, result, depth + 1)?;
                let rp = lower_cic_pred(spec_fn, rhs, b, params, result, depth + 1)?;
                Some(b.pred_or(lp, rp))
            }
            CicBinOp::Implies => {
                let lp = lower_cic_pred(spec_fn, lhs, b, params, result, depth + 1)?;
                let rp = lower_cic_pred(spec_fn, rhs, b, params, result, depth + 1)?;
                Some(b.pred_implies(lp, rp))
            }
            CicBinOp::BitXor => {
                let lp = lower_cic_pred(spec_fn, lhs, b, params, result, depth + 1)?;
                let rp = lower_cic_pred(spec_fn, rhs, b, params, result, depth + 1)?;
                Some(b.pred_xor(lp, rp))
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
                        CicBinOp::Add | CicBinOp::Sub | CicBinOp::Mul | CicBinOp::Div
                        | CicBinOp::Rem | CicBinOp::Shl | CicBinOp::Shr | CicBinOp::BitAnd
                        | CicBinOp::BitOr | CicBinOp::BitXor | CicBinOp::And | CicBinOp::Or
                        | CicBinOp::Implies => return None,
                    };
                    return Some(out);
                }

                let pair_ty = infer_cic_bv_ty(spec_fn, lhs, depth + 1)
                    .or_else(|| infer_cic_bv_ty(spec_fn, rhs, depth + 1))
                    .unwrap_or(spec_fn.ret_ty);
                let is_signed = pair_ty.is_signed();
                let lv = lower_cic_bv(spec_fn, lhs, pair_ty, b, params, result, depth + 1)?;
                let rv = lower_cic_bv(spec_fn, rhs, pair_ty, b, params, result, depth + 1)?;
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
                    CicBinOp::Add | CicBinOp::Sub | CicBinOp::Mul | CicBinOp::Div
                    | CicBinOp::Rem | CicBinOp::Shl | CicBinOp::Shr | CicBinOp::BitAnd
                    | CicBinOp::BitOr | CicBinOp::BitXor | CicBinOp::And | CicBinOp::Or
                    | CicBinOp::Implies => return None,
                };
                Some(b.cmp(cmp, lv, rv))
            }
            CicBinOp::Add | CicBinOp::Sub | CicBinOp::Mul | CicBinOp::Div
            | CicBinOp::Rem | CicBinOp::Shl | CicBinOp::Shr => None,
        },
        CicExpr::Param(_) | CicExpr::Result | CicExpr::IntLit(_) | CicExpr::UintLit(_)
        | CicExpr::UnOp { op: CicUnOp::Neg, .. } | CicExpr::Trap | CicExpr::Ub => None,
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
    pub fn try_from_cic(spec_fn: &'f CicFn<'s>) -> Result<Self, Guarded<'a, String>>
    using alloc: Alloc<'a>
    {
        let Some(out_width) = spec_fn.ret_ty.bit_width() else {
            return Err(format_scratch(alloc, format_args!(
                "dynamic cegis `{}` requires fixed-width integer return type, got {:?}",
                spec_fn.name.as_str(),
                spec_fn.ret_ty
            )));
        };
        if out_width == 0 || out_width > 64 {
            return Err(format_scratch(alloc, format_args!(
                "dynamic cegis `{}` return bit-width {out_width} out of range 1..=64",
                spec_fn.name.as_str()
            )));
        }
        if spec_fn.ensures.is_empty() {
            return Err(format_scratch(alloc, format_args!(
                "dynamic cegis `{}` requires at least one `ensures` postcondition",
                spec_fn.name.as_str()
            )));
        }

        let mut fuel = 65_536;
        for clauses in [spec_fn.requires.as_slice(), spec_fn.ensures.as_slice()] {
            for &id in clauses {
                if !fits_cic_budget(spec_fn, id, 0, &mut fuel) {
                    return Err(format_scratch(alloc, format_args!(
                        "dynamic cegis `{}` invalid or oversized contract expression {id:?}",
                        spec_fn.name.as_str()
                    )));
                }
            }
        }
        let mut params = guard(Vec::with_capacity(spec_fn.params.len().min(1024)), alloc);
        for param in spec_fn.params.as_slice() {
            let Some(w) = param.ty.bit_width() else {
                return Err(format_scratch(alloc, format_args!(
                    "dynamic cegis `{}` parameter `{}` must be fixed-width integer, got {:?}",
                    spec_fn.name.as_str(),
                    param.name,
                    param.ty
                )));
            };
            if w == 0 || w > 64 {
                return Err(format_scratch(alloc, format_args!(
                    "dynamic cegis `{}` parameter `{}` bit-width {w} out of range 1..=64",
                    spec_fn.name.as_str(),
                    param.name
                )));
            }
            params.get_mut().push((param.name, w));
        }

        // Check the actual conjunctions too. Individual clauses can fit even
        // when composing them exceeds the builder's depth or ID budget.
        let spec = Self { spec_fn, params, out_width };
        let mut trial_b = BvBuilder::new_in(alloc);
        let trial_params = add_named_vars(&mut trial_b, "", spec.params(), alloc);
        let trial_res = trial_b.add_bv_var("__result", out_width);
        let req = spec.requires(&mut trial_b, trial_params.as_slice());
        let ens = spec.ensures(&mut trial_b, trial_params.as_slice(), trial_res);
        trial_b.add_assume(req);
        trial_b.set_goal(ens);
        validate_builder(&trial_b, |why| format_scratch(alloc, format_args!(
            "dynamic cegis `{}` could not lower contract: {why}", spec_fn.name.as_str()
        )))?;
        Ok(spec)
    }
}

impl<'f, 's, 'a> SynthSpec for DynamicBvSpec<'f, 's, 'a> {
    fn name(&self) -> &str {
        self.spec_fn.name.as_str()
    }

    fn params(&self) -> &[(&str, u8)] {
        self.params.as_slice()
    }

    fn out_width(&self) -> u8 {
        self.out_width
    }

    fn requires(&self, b: &mut BvBuilder<'_>, params: &[BvId]) -> PredId {
        let Some((&first, rest)) = self.spec_fn.requires.as_slice().split_first() else {
            return b.pred_const(true);
        };
        let Some(mut acc) = lower_cic_pred(self.spec_fn, first, b, params, None, 0) else {
            return b.invalid_pred();
        };
        for &clause in rest {
            let Some(next) = lower_cic_pred(self.spec_fn, clause, b, params, None, 0) else {
                return b.invalid_pred();
            };
            acc = b.pred_and(acc, next);
        }
        acc
    }

    fn ensures(&self, b: &mut BvBuilder<'_>, params: &[BvId], result: BvId) -> PredId {
        let Some((&first, rest)) = self.spec_fn.ensures.as_slice().split_first() else {
            return b.pred_const(false);
        };
        let Some(mut acc) = lower_cic_pred(self.spec_fn, first, b, params, Some(result), 0) else {
            return b.invalid_pred();
        };
        for &clause in rest {
            let Some(next) = lower_cic_pred(self.spec_fn, clause, b, params, Some(result), 0) else {
                return b.invalid_pred();
            };
            acc = b.pred_and(acc, next);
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
    let checked = with alloc = alloc { DynamicBvSpec::try_from_cic(spec_fn) };
    let Ok(dyn_spec) = checked else {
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
            let zero = b.bv_const(0, 8);
            let one = b.bv_const(1, 8);
            let max_cap = b.bv_const(128, 8);
            let l0 = b.cmp(BvCmp::Eq, len, zero);
            let c1 = b.cmp(BvCmp::Uge, cap, one);
            let c2 = b.cmp(BvCmp::Ule, cap, max_cap);
            and_all(b, &[l0, c1, c2])
        }

        fn invariant(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
            let len = state[0];
            let cap = state[1];
            let one = b.bv_const(1, 8);
            let max_cap = b.bv_const(128, 8);
            let c1 = b.cmp(BvCmp::Uge, cap, one);
            let c2 = b.cmp(BvCmp::Ule, cap, max_cap);
            let le = b.cmp(BvCmp::Ule, len, cap);
            and_all(b, &[c1, c2, le])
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

            let one8 = b.bv_const(1, 8);
            let one1 = b.bv_const(1, 1);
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

        let ring_meta = CoindMachine::from_system(&RingBufferMachine);
        assert_eq!(ring_meta.name, "coind::ring_buffer");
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
            let z8 = b.bv_const(0, 8);
            let z1 = b.bv_const(0, 1);
            let c0 = b.cmp(BvCmp::Eq, s_impl[0], z8);
            let f0 = b.cmp(BvCmp::Eq, s_impl[1], z1);
            b.pred_and(c0, f0)
        }

        fn init_spec(&self, b: &mut BvBuilder<'_>, s_spec: &[BvId]) -> PredId {
            let z8 = b.bv_const(0, 8);
            b.cmp(BvCmp::Eq, s_spec[0], z8)
        }

        fn relation(&self, b: &mut BvBuilder<'_>, s_impl: &[BvId], s_spec: &[BvId]) -> PredId {
            let ten = b.bv_const(10, 8);
            let one1 = b.bv_const(1, 1);
            let same = b.cmp(BvCmp::Eq, s_impl[0], s_spec[0]);
            let bounded = b.cmp(BvCmp::Ule, s_impl[0], ten);
            let is_ten = b.cmp(BvCmp::Eq, s_impl[0], ten);
            let is_full = b.cmp(BvCmp::Eq, s_impl[1], one1);
            let flag_ok = b.pred_iff(is_full, is_ten);
            and_all(b, &[same, bounded, flag_ok])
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
            let one8 = b.bv_const(1, 8);
            let ten = b.bv_const(10, 8);
            let zero1 = b.bv_const(0, 1);
            let one1 = b.bv_const(1, 1);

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
            let one8 = b.bv_const(1, 8);
            let ten = b.bv_const(10, 8);
            let one1 = b.bv_const(1, 1);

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
                for (cert, base) in base_certs.as_slice().iter().zip(envelope.base_proofs.as_slice()) {
                    assert!(cert.fresh_verified, "each base LRAT cert must be fresh-verified");
                    assert_eq!(base.cnf.as_str(), cert.cnf_text.as_str());
                }
                assert!(step_cert.fresh_verified, "k=2 induction LRAT cert must be fresh-verified");
                assert_eq!(envelope.k, 2);
                assert_eq!(envelope.base_proofs.len(), 2);
                assert_eq!(verified.k(), 2);
                assert_eq!(verified.base_count(), 2);
                assert_eq!(verified.item(), "coind::pipeline_stage");
                assert_eq!(verified.effects(), EffectManifest::pure_total());
                assert!(verified.checked_steps() >= 3);
                let replay = crate::pcc::verify_k_induction_wire(
                    verified.wire(), &EffectManifest::pure_total(), alloc,
                ).unwrap_or_else(|err| panic!("pipeline replay failed: {err:?}"));
                assert_eq!(replay.envelope_blake3(), verified.envelope_blake3());
                assert_eq!(replay.checked_steps(), verified.checked_steps());
                crate::pcc::assert_k2_integrity(&envelope, alloc);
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
            let zero = b.bv_const(0, 8);
            b.cmp(BvCmp::Eq, state[0], zero)
        }

        fn invariant(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
            let two = b.bv_const(2, 8);
            b.cmp(BvCmp::Ult, state[0], two)
        }

        fn step(
            &self,
            b: &mut BvBuilder<'_>,
            state: &[BvId],
            _event: &[BvId],
            next_state: &[BvId],
        ) -> PredId {
            let one = b.bv_const(1, 8);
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
            let one8 = b.bv_const(1, 8);
            let one1 = b.bv_const(1, 1);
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
