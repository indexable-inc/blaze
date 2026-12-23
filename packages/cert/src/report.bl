use blaze_own::Alloc;
use blaze_own::cap::String;

use crate::guarded::{Guarded, format_into, format_scratch, guard};

use crate::bv_lrat::{BvBuilder, BvCounterexample, BvOpts, BvVerdict, PredId, prove_bv};
use crate::coind_cegis::{CoindVerdict, TransitionSystem, prove_coinductive_invariant};
use crate::pcc::{
    EffectManifest, VerifiedArtifact, seal_bitvec_lrat, serialize_envelope, verify_pcc_envelope,
};

#[inline]
pub(crate) fn and_all(b: &mut BvBuilder<'_>, preds: &[PredId]) -> PredId {
    preds.iter().copied().reduce(|x, y| b.pred_and(x, y)).unwrap_or_else(|| b.pred_const(true))
}

#[inline]
pub(crate) fn or_all(b: &mut BvBuilder<'_>, preds: &[PredId]) -> PredId {
    preds.iter().copied().reduce(|x, y| b.pred_or(x, y)).unwrap_or_else(|| b.pred_const(false))
}

pub(crate) fn lookup_bv(ce: &BvCounterexample<'_>, name: &str) -> Option<u64> {
    ce.bv_values.as_slice().iter().find(|entry| entry.0.as_str() == name).map(|entry| entry.2)
}

// These strings move directly into the report fields consumed by blaze-tool-prove.
pub(crate) fn format_counterexample<'a>(
    counterexample: &BvCounterexample<'_>,
) -> Guarded<'a, String> using alloc: Alloc<'a> {
    let mut out = guard(String::new(), alloc);
    for (name, width, value) in counterexample.bv_values.as_slice() {
        if !out.is_empty() {
            out.get_mut().push_str(", ");
        }
        format_into(out.get_mut(), format_args!("{}:u{}={}", name.as_str(), width, value));
    }
    for (name, value) in counterexample.bool_values.as_slice() {
        if !out.is_empty() {
            out.get_mut().push_str(", ");
        }
        format_into(out.get_mut(), format_args!("{}:bool={}", name.as_str(), value));
    }
    if out.is_empty() {
        out.get_mut().push_str("<empty counterexample>");
    }
    out
}

// Keep the public report types distinct while sharing proof and witness handling.
pub(crate) trait ProofKind<'a> {
    type Report;

    fn report(
        self,
        name: &str,
        passed: bool,
        summary: Guarded<'a, String>,
        evidence: Option<(VerifiedArtifact<'a>, Guarded<'a, String>)>,
        counterexample: Option<Guarded<'a, String>>,
    ) -> Self::Report using alloc: Alloc<'a>;
}

impl<'a> ProofKind<'a> for crate::backend_and_runtime_proofs::BackendRuntimeKind {
    type Report = crate::backend_and_runtime_proofs::BackendRuntimeReport<'a>;

    fn report(
        self,
        name: &str,
        passed: bool,
        summary: Guarded<'a, String>,
        evidence: Option<(VerifiedArtifact<'a>, Guarded<'a, String>)>,
        counterexample: Option<Guarded<'a, String>>,
    ) -> Self::Report using alloc: Alloc<'a> {
        let (verified, pcc_wire) = evidence.unzip();
        crate::backend_and_runtime_proofs::BackendRuntimeReport {
            name: Guarded::from_str(name),
            kind: self,
            passed,
            summary,
            verified,
            pcc_wire,
            counterexample,
        }
    }
}

impl<'a> ProofKind<'a> for crate::flow_soundness_proofs::FlowSoundnessKind {
    type Report = crate::flow_soundness_proofs::FlowSoundnessReport<'a>;

    fn report(
        self,
        name: &str,
        passed: bool,
        summary: Guarded<'a, String>,
        evidence: Option<(VerifiedArtifact<'a>, Guarded<'a, String>)>,
        counterexample: Option<Guarded<'a, String>>,
    ) -> Self::Report using alloc: Alloc<'a> {
        let (verified, pcc_wire) = evidence.unzip();
        crate::flow_soundness_proofs::FlowSoundnessReport {
            name: Guarded::from_str(name),
            kind: self,
            passed,
            summary,
            verified,
            pcc_wire,
            counterexample,
        }
    }
}

impl<'a> ProofKind<'a> for crate::lang_safety::LangPropertyKind {
    type Report = crate::lang_safety::LangPropertyReport<'a>;

    fn report(
        self,
        name: &str,
        passed: bool,
        summary: Guarded<'a, String>,
        evidence: Option<(VerifiedArtifact<'a>, Guarded<'a, String>)>,
        counterexample: Option<Guarded<'a, String>>,
    ) -> Self::Report using alloc: Alloc<'a> {
        let (verified, pcc_wire) = evidence.unzip();
        crate::lang_safety::LangPropertyReport {
            name: Guarded::from_str(name),
            kind: self,
            passed,
            summary,
            verified,
            pcc_wire,
            counterexample,
        }
    }
}

impl<'a> ProofKind<'a> for crate::memory_and_array_proofs::MemoryArrayKind {
    type Report = crate::memory_and_array_proofs::MemoryArrayReport<'a>;

    fn report(
        self,
        name: &str,
        passed: bool,
        summary: Guarded<'a, String>,
        evidence: Option<(VerifiedArtifact<'a>, Guarded<'a, String>)>,
        counterexample: Option<Guarded<'a, String>>,
    ) -> Self::Report using alloc: Alloc<'a> {
        let (verified, pcc_wire) = evidence.unzip();
        crate::memory_and_array_proofs::MemoryArrayReport {
            name: Guarded::from_str(name),
            kind: self,
            passed,
            summary,
            verified,
            pcc_wire,
            counterexample,
        }
    }
}

pub(crate) fn failed_report<'a, K: ProofKind<'a>>(
    name: &str,
    kind: K,
    summary: Guarded<'a, String>,
    counterexample: Option<Guarded<'a, String>>,
) -> K::Report using alloc: Alloc<'a> {
    kind.report(name, false, summary, None, counterexample)
}

pub(crate) fn prove_invariant<'a, K: ProofKind<'a>>(
    sys: &impl TransitionSystem,
    kind: K,
    success: impl FnOnce(u32, u32, u32) -> Guarded<'a, String>,
    violation: impl FnOnce(&str, &str) -> Guarded<'a, String>,
    budget: impl FnOnce(&str, u32) -> Guarded<'a, String>,
) -> K::Report using alloc: Alloc<'a> {
    let name = sys.name();
    let (phase, ce) = match prove_coinductive_invariant(sys, BvOpts::default_fast(), alloc) {
        CoindVerdict::Proved { init_cert, step_cert, envelope, verified, .. } => {
            let wire = serialize_envelope(&envelope);
            let summary = success(init_cert.num_proof_steps, step_cert.num_proof_steps, verified.checked_steps());
            return kind.report(name, true, summary, Some((verified, wire)), None);
        }
        CoindVerdict::InitViolated(ce) => ("init", ce),
        CoindVerdict::StepViolated(ce) => ("step", ce),
        CoindVerdict::BudgetExceeded { phase, conflicts } => {
            return failed_report(name, kind, budget(phase, conflicts), None);
        }
        CoindVerdict::Refused { reason } => return failed_report(name, kind, reason, None),
    };
    let ce = format_counterexample(&ce);
    failed_report(name, kind, violation(phase, ce.as_str()), Some(ce))
}

pub(crate) fn expect_step_violation<'a, K: ProofKind<'a>>(
    sys: &impl TransitionSystem,
    kind: K,
    caught: &str,
    expected: &str,
) -> K::Report using alloc: Alloc<'a> {
    let name = sys.name();
    match prove_coinductive_invariant(sys, BvOpts::default_fast(), alloc) {
        CoindVerdict::StepViolated(ce) => {
            let ce = format_counterexample(&ce);
            let summary = format_scratch(alloc, format_args!("{caught} ({})", ce.as_str()));
            kind.report(name, true, summary, None, Some(ce))
        }
        other @ (CoindVerdict::Proved { .. }
        | CoindVerdict::InitViolated(_)
        | CoindVerdict::BudgetExceeded { .. }
        | CoindVerdict::Refused { .. }) => {
            failed_report(name, kind, format_scratch(alloc, format_args!("{expected}, got {other:?}")), None)
        }
    }
}

pub(crate) fn seal_and_audit_bv_proof<'a, K: ProofKind<'a>>(
    name: &str,
    kind: K,
    spec_bytes: &[u8],
    impl_bytes: &[u8],
    bv: &BvBuilder<'a>,
    detail: &str,
) -> K::Report using alloc: Alloc<'a> {
    let opts = BvOpts { max_conflicts: 200_000, max_vars: 250_000, verify_fresh: true };
    let cert = match prove_bv(bv, opts, alloc) {
        BvVerdict::Proved(c) => c,
        BvVerdict::Refuted(ce) => {
            let ce_str = format_counterexample(&ce);
            return failed_report(
                name,
                kind,
                format_scratch(alloc, format_args!("{detail} refuted: {}", ce_str.as_str())),
                Some(ce_str),
            );
        }
        BvVerdict::BudgetExceeded { conflicts } => {
            return failed_report(
                name,
                kind,
                format_scratch(alloc, format_args!("{detail} exceeded SAT conflict budget ({conflicts} conflicts)")),
                None,
            );
        }
        BvVerdict::Refused { reason } => {
            return failed_report(name, kind, reason, None);
        }
    };

    if !cert.fresh_verified {
        return failed_report(
            name,
            kind,
            format_scratch(alloc, format_args!("{detail}: LRAT certificate was not fresh-verified by TCB")),
            None,
        );
    }

    let manifest = EffectManifest::pure_total();
    let pcc_env = seal_bitvec_lrat(
        name,
        manifest,
        spec_bytes,
        impl_bytes,
        cert.cnf_text.as_str(),
        cert.lrat_text.as_str(),
        alloc,
    );
    let verified = match verify_pcc_envelope(&pcc_env, &manifest, alloc) {
        Ok(v) => v,
        Err(err) => {
            return failed_report(
                name,
                kind,
                format_scratch(alloc, format_args!("{detail}: BLAZE-PCC-V1 audit failed: {}", err.as_str())),
                None,
            );
        }
    };
    let wire = serialize_envelope(&pcc_env);
    let summary = format_scratch(
        alloc,
        format_args!(
            "proved {detail} ({} vars, {} clauses, {} LRAT steps, {} conflicts, {} audited steps)",
            cert.num_vars,
            cert.num_orig_clauses,
            cert.num_proof_steps,
            cert.conflicts,
            verified.checked_steps()
        ),
    );

    kind.report(name, true, summary, Some((verified, wire)), None)
}
