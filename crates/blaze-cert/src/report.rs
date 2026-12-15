use blaze_own::{AString, Alloc, format_in, format_into};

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

pub(crate) fn format_counterexample<'a>(
    counterexample: &BvCounterexample<'_>,
    alloc: Alloc<'a>,
) -> AString<'a> {
    let mut out = AString::new_in(alloc);
    for (name, width, value) in counterexample.bv_values.as_slice() {
        if !out.is_empty() {
            out.push_str(", ");
        }
        format_into!(&mut out, "{}:u{}={}", name.as_str(), width, value);
    }
    for (name, value) in counterexample.bool_values.as_slice() {
        if !out.is_empty() {
            out.push_str(", ");
        }
        format_into!(&mut out, "{}:bool={}", name.as_str(), value);
    }
    if out.is_empty() {
        out.push_str("<empty counterexample>");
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
        summary: AString<'a>,
        evidence: Option<(VerifiedArtifact<'a>, AString<'a>)>,
        counterexample: Option<AString<'a>>,
        alloc: Alloc<'a>,
    ) -> Self::Report;
}

macro_rules! proof_kind {
    ($module:ident, $kind:ident, $report:ident) => {
        impl<'a> ProofKind<'a> for crate::$module::$kind {
            type Report = crate::$module::$report<'a>;

            fn report(
                self,
                name: &str,
                passed: bool,
                summary: AString<'a>,
                evidence: Option<(VerifiedArtifact<'a>, AString<'a>)>,
                counterexample: Option<AString<'a>>,
                alloc: Alloc<'a>,
            ) -> Self::Report {
                let (verified, pcc_wire) = evidence.unzip();
                crate::$module::$report {
                    name: AString::from_str_in(name, alloc),
                    kind: self,
                    passed,
                    summary,
                    verified,
                    pcc_wire,
                    counterexample,
                }
            }
        }
    };
}

proof_kind!(backend_and_runtime_proofs, BackendRuntimeKind, BackendRuntimeReport);
proof_kind!(flow_soundness_proofs, FlowSoundnessKind, FlowSoundnessReport);
proof_kind!(lang_safety, LangPropertyKind, LangPropertyReport);
proof_kind!(memory_and_array_proofs, MemoryArrayKind, MemoryArrayReport);

pub(crate) fn failed_report<'a, K: ProofKind<'a>>(
    name: &str,
    kind: K,
    summary: AString<'a>,
    counterexample: Option<AString<'a>>,
    alloc: Alloc<'a>,
) -> K::Report {
    kind.report(name, false, summary, None, counterexample, alloc)
}

pub(crate) fn prove_invariant<'a, K: ProofKind<'a>>(
    sys: &impl TransitionSystem,
    kind: K,
    alloc: Alloc<'a>,
    success: impl FnOnce(u32, u32, u32) -> AString<'a>,
    violation: impl FnOnce(&str, &str) -> AString<'a>,
    budget: impl FnOnce(&str, u32) -> AString<'a>,
) -> K::Report {
    let name = sys.name();
    let (phase, ce) = match prove_coinductive_invariant(sys, BvOpts::default_fast(), alloc) {
        CoindVerdict::Proved { init_cert, step_cert, envelope, verified, .. } => {
            let wire = serialize_envelope(&envelope, alloc);
            let summary = success(init_cert.num_proof_steps, step_cert.num_proof_steps, verified.checked_steps());
            return kind.report(name, true, summary, Some((verified, wire)), None, alloc);
        }
        CoindVerdict::InitViolated(ce) => ("init", ce),
        CoindVerdict::StepViolated(ce) => ("step", ce),
        CoindVerdict::BudgetExceeded { phase, conflicts } => {
            return failed_report(name, kind, budget(phase, conflicts), None, alloc);
        }
        CoindVerdict::Refused { reason } => return failed_report(name, kind, reason, None, alloc),
    };
    let ce = format_counterexample(&ce, alloc);
    failed_report(name, kind, violation(phase, ce.as_str()), Some(ce), alloc)
}

pub(crate) fn expect_step_violation<'a, K: ProofKind<'a>>(
    sys: &impl TransitionSystem,
    kind: K,
    alloc: Alloc<'a>,
    caught: &str,
    expected: &str,
) -> K::Report {
    let name = sys.name();
    match prove_coinductive_invariant(sys, BvOpts::default_fast(), alloc) {
        CoindVerdict::StepViolated(ce) => {
            let ce = format_counterexample(&ce, alloc);
            let summary = format_in!(alloc, "{caught} ({})", ce.as_str());
            kind.report(name, true, summary, None, Some(ce), alloc)
        }
        other => failed_report(name, kind, format_in!(alloc, "{expected}, got {other:?}"), None, alloc),
    }
}

pub(crate) fn seal_and_audit_bv_proof<'a, K: ProofKind<'a>>(
    name: &str,
    kind: K,
    spec_bytes: &[u8],
    impl_bytes: &[u8],
    bv: &BvBuilder<'a>,
    detail: &str,
    alloc: Alloc<'a>,
) -> K::Report {
    let opts = BvOpts { max_conflicts: 200_000, max_vars: 250_000, verify_fresh: true };
    let cert = match prove_bv(bv, opts, alloc) {
        BvVerdict::Proved(c) => c,
        BvVerdict::Refuted(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            return failed_report(
                name,
                kind,
                format_in!(alloc, "{detail} refuted: {}", ce_str.as_str()),
                Some(ce_str),
                alloc,
            );
        }
        BvVerdict::BudgetExceeded { conflicts } => {
            return failed_report(
                name,
                kind,
                format_in!(alloc, "{detail} exceeded SAT conflict budget ({conflicts} conflicts)"),
                None,
                alloc,
            );
        }
        BvVerdict::Refused { reason } => {
            return failed_report(name, kind, reason, None, alloc);
        }
    };

    if !cert.fresh_verified {
        return failed_report(
            name,
            kind,
            format_in!(alloc, "{detail}: LRAT certificate was not fresh-verified by TCB"),
            None,
            alloc,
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
                format_in!(alloc, "{detail}: BLAZE-PCC-V1 audit failed: {}", err.as_str()),
                None,
                alloc,
            );
        }
    };
    let wire = serialize_envelope(&pcc_env, alloc);
    let summary = format_in!(
        alloc,
        "proved {detail} ({} vars, {} clauses, {} LRAT steps, {} conflicts, {} audited steps)",
        cert.num_vars,
        cert.num_orig_clauses,
        cert.num_proof_steps,
        cert.conflicts,
        verified.checked_steps()
    );

    kind.report(name, true, summary, Some((verified, wire)), None, alloc)
}
