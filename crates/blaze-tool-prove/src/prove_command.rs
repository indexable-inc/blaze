//! `blaze prove [path...] [--fuel N] [--seed S] [--validate-lir] [--validate-worlds]
//! [--synthesize] [--verify-language] [--verify-pcc <file>] [--export-certs <dir>]
//! [--emit-pcc <dir>] [--no-round-trip] [--view person|agent|json]
//! [--color auto|always|never] [--stats]`:
//!
//! End-to-end 2040 in-process formal verification driver over Blaze's `#![no_std]`
//! `#![forbid(unsafe_code)]` Native Bitvector CDCL+LRAT kernel (`blaze_cert::bv_lrat`),
//! Coinductive Transition-System Verifier (1-step, k-induction, liveness rank) & Proof-Carrying
//! CEGIS Synthesizer (`blaze_cert::coind_cegis`), Language Safety Metatheorems
//! (`blaze_cert::lang_safety`), Canonical `BLAZE-PCC-V1` Load-Time Gate (`blaze_cert::pcc`),
//! Lean 4 CIC kernel (`blaze-cert`), and proof-carrying symbolic LIR translation validator
//! (`blaze-lir::simplify::cert_validate`), with zero external `lean` binary and zero `.lean`
//! glue files.
//!
//! All filesystem and output effects go strictly through `bstd::fs` and `bstd::out` (zero
//! `std::fs` or `std::println!`).

#![forbid(unsafe_code)]

use blaze_cert::backend_and_runtime_proofs::{
    BackendRuntimeKind, verify_backend_and_runtime_suite,
};
use blaze_cert::bv_lrat::{
    BvBinOp, BvBuilder, BvCmp, BvCounterexample, BvId, BvOpts, BvUnOp, BvVerdict, LratCert, PredId,
    prove_bv,
};
use blaze_cert::cic_ir::{CicBinOp, CicExpr, CicExprId, CicFn, CicParam, CicTy, CicUnOp};
use blaze_cert::cic_solver::{ProveOpts, ProveVerdict, prove_fn};
use blaze_cert::cic_world::{WorldMachineSpec, prove_world_machine};
use blaze_cert::coind_cegis::{
    BoundedRetryMachine, CegisOpts, CoindVerdict, CountdownProgressMachine, KIndVerdict,
    LivenessVerdict, PipelineStageMachine, RingBufferMachine, SynthVerdict,
    prove_coinductive_invariant, prove_coinductive_k_induction, prove_liveness_rank,
    run_builtin_cegis_demos, synthesize_cic_spec,
};
use blaze_cert::flow_soundness_proofs::{FlowSoundnessKind, verify_flow_soundness_suite};
use blaze_cert::lang_safety::{LangPropertyKind, verify_language_safety_suite};
use blaze_cert::memory_and_array_proofs::{MemoryArrayKind, verify_memory_and_array_suite};
use blaze_cert::pcc::{
    EffectManifest, VerifiedArtifact, seal_bitvec_lrat, seal_cic_export, serialize_envelope,
    verify_pcc_envelope, verify_pcc_wire,
};
use blaze_lir::builder::{Builder, Full, Param, Variadic};
use blaze_lir::func::{BlockKind, Conv, Func};
use blaze_lir::simplify::cert_validate::{
    BvTranslationVerdict, CertValidateOpts, LirCertOutcome, certify_lir_equivalence,
    validate_pass_bv_lrat,
};
use blaze_lir::simplify::certified_opt::verify_optimizer_rewrite_suite;
use blaze_lir::{Flags as LirFlags, IntCond, Op, Ty as LirTy};
use blaze_manifest::layout::{
    Entry as LayoutEntry, Layout, Need as LayoutNeed, Pass as LayoutPass, Units as LayoutUnits,
};
use blaze_own::cap::String as CapString;
#[cfg(test)]
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, BrandedAlloc, Erased, LinearGuard, with_brand};
use blaze_verify::{
    BodyDigest, CmpOp, EntryParamFacts, EntryParamKind, ExprId as VerifyExprId, IntSort, ItemId,
    Model, ModelKey, PredId as VerifyPredId, ProofDb, ProofDbLimits, ProofKey, SpecDigest,
    UnsafeCachedDischarge, UnsafeObligation, UnsafeObligationKind, VarId, VerifyIr, VerifyLimits,
    prove_or_reuse_unsafe_obligation, synthesize_valid_entry_assumptions,
};
use blaze_report::frame::Choice;
use blaze_report::frame::plain::View;
use bstd::args::Args;
use bstd::cx::Cx;
use bstd::entry::Status;
use bstd::fs::{
    Content, Dir, Durable, Entries, EntryKind, Fs, FsKind, Look, ReadWrite, Stamp, Unsynced,
    WalkLimits,
};
use bstd::mem::{Bytes, Frame};
use bstd::out::Out;
use bstd::path::Path;
use parser::{Edition, LexedStr, StrStep, SyntaxKind, TopEntryPoint};

use crate::CliError;
use crate::guarded::{Guarded, Scratch, dedup_sorted, format_into, format_scratch, guard};

/// Default LCF proof search step budget for `blaze prove`.
const DEFAULT_FUEL: u32 = 8_000;

/// Default deterministic SplitMix64 seed for falsify-first sampling.
const DEFAULT_SEED: u64 = 0;

/// Maximum directories visited during a single `blaze prove` walk (Rule 18).
const WALK_LIMITS: WalkLimits = WalkLimits {
    folders: 4_096,
    entries: 65_536,
    depth: 32,
};

/// Maximum size of a single `.rs` source file read for formal verification (4 MiB, Rule 18).
const MAX_SOURCE_FILE_BYTES: usize = 4 * 1024 * 1024;
const MAX_SOURCE_FILE_BYTES_U64: u64 = 4 * 1024 * 1024;

/// Maximum passes for workspace `Layout` resolution during scoped verify discovery (Rule 18).
const MAX_MANIFEST_PASSES: usize = 64;

/// Maximum stamp entries persisted in a `.blaze/answer` clean-verify receipt (Rule 18).
const MAX_RECEIPT_ENTRIES: usize = 16_384;

/// Maximum byte size accepted when reading a `.blaze/answer` clean-verify receipt (Rule 18).
const MAX_RECEIPT_BYTES: usize = 2 * 1024 * 1024;
const MAX_RECEIPT_BYTES_U64: u64 = 2 * 1024 * 1024;

/// Header line for `.blaze/answer` clean zero-obligation verification receipts.
const VERIFY_RECEIPT_HEADER: &str = "verify-clean-v2";

/// Maximum AST recursion depth when lowering expressions into `CicExpr` (Rule 18).
const MAX_EXPR_DEPTH: u32 = 128;

/// Sentinel index for empty child/sibling links in the flat CST arena.
const NO_NODE: u32 = u32::MAX;

const SUFFIXES: &[(&str, CicTy)] = &[
    ("u8", CicTy::Uint(8)),
    ("u16", CicTy::Uint(16)),
    ("u32", CicTy::Uint(32)),
    ("u64", CicTy::Uint(64)),
    ("usize", CicTy::Uint(64)),
    ("i8", CicTy::Int(8)),
    ("i16", CicTy::Int(16)),
    ("i32", CicTy::Int(32)),
    ("i64", CicTy::Int(64)),
    ("isize", CicTy::Int(64)),
];

const HEX: &[u8; 16] = b"0123456789abcdef";

/// Copies legacy axiom strings into guarded capability storage.
fn copy_axioms<'a>(axioms: &[impl AsRef<str>], alloc: Alloc<'a>) -> Scratch<'a, Guarded<'a, CapString>> {
    with alloc = alloc {
        let mut copied = Scratch::with_capacity(axioms.len());
        for axiom in axioms {
            copied.push(copy_text(axiom.as_ref(), alloc));
        }
        copied
    }
}

/// Copies text across a legacy API boundary into guarded capability storage.
fn copy_text<'a>(text: &str, alloc: Alloc<'a>) -> Guarded<'a, CapString> {
    with alloc = alloc {
        guard(CapString::from_str(text), alloc)
    }
}

/// Parsed CLI options for `blaze prove`.
struct ProveCliArgs<'a, 'f> {
    paths: Scratch<'f, &'a str>,
    fuel: u32,
    seed: u64,
    validate_lir: bool,
    validate_worlds: bool,
    synthesize: bool,
    verify_language: bool,
    verify_all: bool,
    tcb_audit: bool,
    verify_pcc: Option<&'a str>,
    export_certs: Option<&'a str>,
    emit_pcc: Option<&'a str>,
    round_trip: bool,
    view: View,
    color: Choice,
    stats: bool,
}

/// Kind of verification obligation reported by `blaze prove`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ObligationKind {
    Theorem,
    Contract,
    LirPass,
    LirControl,
    WorldMachine,
    Synthesized,
    UnsafeProof,
    OverflowSafety,
    ConstantTime,
    LanguageSafety,
    LanguageControl,
    FlowSoundness,
    FlowControl,
    BackendRuntime,
    BackendControl,
    MemoryArray,
    MemoryControl,
    CertifiedOpt,
    CertifiedOptControl,
    PccAudit,
}

impl ObligationKind {
    const fn as_str(self) -> &'static str {
        match self {
            ObligationKind::Theorem => "theorem",
            ObligationKind::Contract => "contract",
            ObligationKind::LirPass => "lir-pass",
            ObligationKind::LirControl => "lir-control",
            ObligationKind::WorldMachine => "world-machine",
            ObligationKind::Synthesized => "synthesized",
            ObligationKind::UnsafeProof => "unsafe_proof",
            ObligationKind::OverflowSafety => "overflow_safety",
            ObligationKind::ConstantTime => "constant_time",
            ObligationKind::LanguageSafety => "language_safety",
            ObligationKind::LanguageControl => "language_control",
            ObligationKind::FlowSoundness => "flow_soundness",
            ObligationKind::FlowControl => "flow_control",
            ObligationKind::BackendRuntime => "backend_runtime",
            ObligationKind::BackendControl => "backend_control",
            ObligationKind::MemoryArray => "memory_array",
            ObligationKind::MemoryControl => "memory_control",
            ObligationKind::CertifiedOpt => "certified_opt",
            ObligationKind::CertifiedOptControl => "certified_opt_control",
            ObligationKind::PccAudit => "pcc_audit",
        }
    }
}

/// Outcome status of one verification obligation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ProveStatus {
    Proved,
    Refuted,
    Vacuous,
    Open,
    Refused,
}

impl ProveStatus {
    const fn label_upper(self) -> &'static str {
        match self {
            ProveStatus::Proved => "PROVED",
            ProveStatus::Refuted => "REFUTED",
            ProveStatus::Vacuous => "VACUOUS",
            ProveStatus::Open => "OPEN",
            ProveStatus::Refused => "REFUSED",
        }
    }

    const fn label_lower(self) -> &'static str {
        match self {
            ProveStatus::Proved => "proved",
            ProveStatus::Refuted => "refuted",
            ProveStatus::Vacuous => "vacuous",
            ProveStatus::Open => "open",
            ProveStatus::Refused => "refused",
        }
    }
}

/// Structured result for a single obligation (theorem, contract, LIR pass, world machine,
/// CEGIS-synthesized implementation, proof-carrying unsafe, overflow safety, constant-time
/// 2-safety, language metatheorem, or PCC audit).
pub struct ObligationReport<'a> {
    pub item: Guarded<'a, CapString>,
    pub kind: ObligationKind,
    pub status: ProveStatus,
    pub axioms: Scratch<'a, Guarded<'a, CapString>>,
    pub round_trip_verified: bool,
    pub fuel_used: u32,
    pub proof_steps: u32,
    pub cert_blake3: Option<Guarded<'a, CapString>>,
    pub export_text: Option<Guarded<'a, CapString>>,
    pub pcc_wire: Option<Guarded<'a, CapString>>,
    pub synthesized_expr: Option<Guarded<'a, CapString>>,
    pub counterexample: Option<Guarded<'a, CapString>>,
    pub reason: Option<Guarded<'a, CapString>>,
}

/// Aggregate counts across all obligations in one run.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct SummaryCounts {
    pub total: usize,
    pub proved: usize,
    pub refuted: usize,
    pub vacuous: usize,
    pub open: usize,
    pub refused: usize,
    pub total_steps: u64,
    pub total_fuel: u64,
}

impl SummaryCounts {
    fn record(&mut self, report: &ObligationReport<'_>) {
        self.total += 1;
        self.total_steps = self.total_steps.saturating_add(u64::from(report.proof_steps));
        self.total_fuel = self.total_fuel.saturating_add(u64::from(report.fuel_used));
        match report.status {
            ProveStatus::Proved => self.proved += 1,
            ProveStatus::Refuted => self.refuted += 1,
            ProveStatus::Vacuous => self.vacuous += 1,
            ProveStatus::Open => self.open += 1,
            ProveStatus::Refused => self.refused += 1,
        }
    }

    fn all_proved(&self) -> bool {
        self.refuted == 0 && self.vacuous == 0 && self.open == 0 && self.refused == 0
    }
}

/// Parses `blaze prove` arguments through the one canonical CLI parser (`BLAZE_APP`, Rule 30).
fn parse_prove_args<'a, 'f>(
    args: &'a Args,
    frame: &'f Frame,
) -> Result<ProveCliArgs<'a, 'f>, CliError> {
    let mut argv: Scratch<'f, &'a str> = with alloc = Alloc::of(frame) { Scratch::with_capacity(args.len()) };
    with alloc = Alloc::of(frame) { argv.extend_from_iter(args.each()) };
    let erased = Erased::new(frame);
    let parsed = match bstd::cli::parse_in(
        &blaze_cli_spec::blaze_app::BLAZE_APP,
        argv.as_slice().get(1..).unwrap_or(&[]),
        erased.handle(),
    ) {
        Ok(bstd::cli::ParseOutcome::Matched(cmd)) => cmd,
        Ok(
            bstd::cli::ParseOutcome::Help { .. }
            | bstd::cli::ParseOutcome::Version { .. },
        ) => {
            return Err(CliError::Usage(
                "internal dispatch error: help/version handled before prove_command",
            ));
        }
        Err(error) => return Err(crate::parse_error_to_cli(error)),
    };

    let fuel = match parsed.opt("fuel") {
        Some(raw) => raw
            .parse::<u32>()
            .map_err(|_| CliError::Usage("`blaze prove --fuel` takes a non-negative integer"))?,
        None => DEFAULT_FUEL,
    };
    let seed = match parsed.opt("seed") {
        Some(raw) => raw
            .parse::<u64>()
            .map_err(|_| CliError::Usage("`blaze prove --seed` takes an unsigned 64-bit integer"))?,
        None => DEFAULT_SEED,
    };
    let view = match parsed.opt("view") {
        Some(word) => match View::parse(word) {
            Some(v) => v,
            None => return Err(CliError::Usage("--view is person, agent or json")),
        },
        None => View::Person,
    };
    let color = match parsed.opt("color") {
        Some(word) => crate::choice(word)?,
        None => Choice::Auto,
    };

    let positionals = parsed.pre_passthrough_positionals();
    let mut paths: Scratch<'f, &'a str> =
        with alloc = Alloc::of(frame) { Scratch::with_capacity(positionals.len()) };
    for &p in positionals {
        with alloc = Alloc::of(frame) { paths.push(p) };
    }

    Ok(ProveCliArgs {
        paths,
        fuel,
        seed,
        validate_lir: parsed.flag("validate-lir"),
        validate_worlds: parsed.flag("validate-worlds"),
        synthesize: parsed.flag("synthesize"),
        verify_language: parsed.flag("verify-language"),
        verify_all: parsed.flag("verify-all"),
        tcb_audit: parsed.flag("tcb-audit"),
        verify_pcc: parsed.opt("verify-pcc"),
        export_certs: parsed.opt("export-certs"),
        emit_pcc: parsed.opt("emit-pcc"),
        round_trip: !parsed.flag("no-round-trip"),
        view,
        color,
        stats: parsed.flag("stats"),
    })
}

/// Formats 32 raw bytes as lowercase 64-character hex in `alloc`.
fn bytes_to_hex<'a>(digest: &[u8; 32], alloc: Alloc<'a>) -> Guarded<'a, CapString> {
    let mut out = with alloc = alloc { guard(CapString::with_capacity(64), alloc) };
    for &b in digest {
        with alloc = out.1 { out.0.push(char::from(HEX[usize::from(b >> 4)])) };
        with alloc = out.1 { out.0.push(char::from(HEX[usize::from(b & 0x0f)])) };
    }
    out
}

/// Formats a 32-byte BLAKE3 digest as lowercase 64-character hex in `alloc`.
fn blake3_hex<'a>(bytes: &[u8], alloc: Alloc<'a>) -> Guarded<'a, CapString> {
    let digest = blaze_blake3::hash(bytes);
    bytes_to_hex(&digest, alloc)
}

/// Converts a `ProveVerdict` (in any scratch allocator lifetime `'v`) into a structured
/// `ObligationReport` owned in `alloc` (`'a`), sealing proved CIC `.export` certificates
/// into canonical `BLAZE-PCC-V1` envelopes audited through [`verify_pcc_envelope`].
fn report_from_verdict<'v, 'a>(
    item: &str,
    kind: ObligationKind,
    verdict: ProveVerdict<'v>,
    alloc: Alloc<'a>,
) -> ObligationReport<'a> {
    match verdict {
        ProveVerdict::Proved(cert) => {
            let mut axioms = with alloc = alloc { Scratch::with_capacity(cert.axioms.len()) };
            for ax in cert.axioms.as_slice() {
                with alloc = alloc { axioms.push(copy_text(ax.as_str(), alloc)) };
            }

            let mut spec_desc = copy_text("cic-spec:", alloc);
            with alloc = spec_desc.1 { spec_desc.0.push_str(item) };
            let mut impl_desc = copy_text("cic-thm:", alloc);
            with alloc = impl_desc.1 { impl_desc.0.push_str(cert.theorem_name.as_str()) };
            let policy = EffectManifest::pure_total();
            let env = seal_cic_export(
                item,
                policy,
                spec_desc.0.as_bytes(),
                impl_desc.0.as_bytes(),
                cert.theorem_name.as_str(),
                cert.export_text.as_str(),
                alloc,
            );
            let verified = match verify_pcc_envelope(&env, &policy, alloc) {
                Ok(v) => v,
                Err(err) => {
                    return report_refused(item, kind, copy_text(err.as_str(), alloc), alloc);
                }
            };
            let pcc_wire = copy_text(serialize_envelope(&env, alloc).as_str(), alloc);
            let digest = copy_text(verified.envelope_hex(alloc).as_str(), alloc);
            let export_text = copy_text(cert.export_text.as_str(), alloc);

            ObligationReport {
                item: copy_text(item, alloc),
                kind,
                status: ProveStatus::Proved,
                axioms,
                round_trip_verified: true,
                fuel_used: cert.fuel_used,
                proof_steps: cert.proof_steps,
                cert_blake3: Some(digest),
                export_text: Some(export_text),
                pcc_wire: Some(pcc_wire),
                synthesized_expr: None,
                counterexample: None,
                reason: None,
            }
        }
        ProveVerdict::Refuted(ce) => {
            let mut ce_text = guard(CapString::new(), alloc);
            with alloc = ce_text.1 { ce_text.0.push_str("inputs=[") };
            for (i, val) in ce.inputs.as_slice().iter().enumerate() {
                if i > 0 {
                    with alloc = ce_text.1 { ce_text.0.push_str(", ") };
                }
                with alloc = ce_text.1 { format_into(&mut ce_text.0, format_args!("{val:?}")); }
            }
            with alloc = ce_text.1 { format_into(&mut ce_text.0, format_args!("] -> {:?}", ce.output)); }
            ObligationReport {
                item: copy_text(item, alloc),
                kind,
                status: ProveStatus::Refuted,
                axioms: with alloc = alloc { Scratch::new() },
                round_trip_verified: false,
                fuel_used: 0,
                proof_steps: 0,
                cert_blake3: None,
                export_text: None,
                pcc_wire: None,
                synthesized_expr: None,
                counterexample: Some(ce_text),
                reason: Some(copy_text(ce.reason.as_str(), alloc)),
            }
        }
        ProveVerdict::Vacuous { reason } => ObligationReport {
            item: copy_text(item, alloc),
            kind,
            status: ProveStatus::Vacuous,
            axioms: with alloc = alloc { Scratch::new() },
            round_trip_verified: false,
            fuel_used: 0,
            proof_steps: 0,
            cert_blake3: None,
            export_text: None,
            pcc_wire: None,
            synthesized_expr: None,
            counterexample: None,
            reason: Some(copy_text(reason.as_str(), alloc)),
        },
        ProveVerdict::Open { remaining_goals, fuel_used } => ObligationReport {
            item: copy_text(item, alloc),
            kind,
            status: ProveStatus::Open,
            axioms: with alloc = alloc { Scratch::new() },
            round_trip_verified: false,
            fuel_used,
            proof_steps: 0,
            cert_blake3: None,
            export_text: None,
            pcc_wire: None,
            synthesized_expr: None,
            counterexample: None,
            reason: Some(copy_text(remaining_goals.as_str(), alloc)),
        },
        ProveVerdict::Refused { reason } => ObligationReport {
            item: copy_text(item, alloc),
            kind,
            status: ProveStatus::Refused,
            axioms: with alloc = alloc { Scratch::new() },
            round_trip_verified: false,
            fuel_used: 0,
            proof_steps: 0,
            cert_blake3: None,
            export_text: None,
            pcc_wire: None,
            synthesized_expr: None,
            counterexample: None,
            reason: Some(copy_text(reason.as_str(), alloc)),
        },
    }
}

/// Converts a refused lowering error into an `ObligationReport`.
fn report_refused<'a>(
    item: &str,
    kind: ObligationKind,
    reason: Guarded<'a, CapString>,
    alloc: Alloc<'a>,
) -> ObligationReport<'a> {
    ObligationReport {
        item: copy_text(item, alloc),
        kind,
        status: ProveStatus::Refused,
        axioms: with alloc = alloc { Scratch::new() },
        round_trip_verified: false,
        fuel_used: 0,
        proof_steps: 0,
        cert_blake3: None,
        export_text: None,
        pcc_wire: None,
        synthesized_expr: None,
        counterexample: None,
        reason: Some(reason),
    }
}

// ============================================================================
// Part A0: 2040 Exact Fixed-Width Bitvector CDCL+LRAT Lowering & PCC Sealing
// ============================================================================

#[inline]
const fn bv_mask_u64(width: u8) -> u64 {
    if width == 0 {
        0
    } else if width >= 64 {
        u64::MAX
    } else {
        (1u64 << width) - 1
    }
}

#[inline]
const fn min_signed_i128(width: u8) -> i128 {
    if width == 0 {
        0
    } else if width >= 128 {
        i128::MIN
    } else {
        -(1i128 << (width - 1))
    }
}

#[inline]
const fn max_signed_i128(width: u8) -> i128 {
    if width == 0 {
        0
    } else if width >= 128 {
        i128::MAX
    } else {
        (1i128 << (width - 1)) - 1
    }
}

#[inline]
const fn low_u64_of_i128(val: i128) -> u64 {
    let b = val.to_le_bytes();
    u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]])
}

#[inline]
const fn sign_extend_u64(val: u64, width: u8) -> i64 {
    if width == 0 {
        return 0;
    }
    let mask = bv_mask_u64(width);
    let masked = val & mask;
    if width >= 64 {
        return masked.cast_signed();
    }
    let sign_bit = 1u64 << (width - 1);
    if (masked & sign_bit) != 0 {
        (masked | !mask).cast_signed()
    } else {
        masked.cast_signed()
    }
}

/// Formats an exact bit-level `BvCounterexample` into a concise human/JSON counterexample string.
fn format_bv_counterexample<'a>(
    ce: &BvCounterexample<'_>,
    params: Option<&[CicParam<'_>]>,
    alloc: Alloc<'a>,
) -> Guarded<'a, CapString> {
    let mut out = copy_text("inputs=[", alloc);
    let mut first = true;
    for (name, width, raw_val) in ce.bv_values.as_slice() {
        if !first {
            with alloc = out.1 { out.0.push_str(", ") };
        }
        first = false;
        let raw_name = name.as_str();
        let base_name = raw_name
            .strip_suffix("_1")
            .or_else(|| raw_name.strip_suffix("_2"))
            .unwrap_or(raw_name);
        let is_signed = params.is_some_and(|ps| {
            ps.iter().any(|p| {
                (p.name == raw_name || p.name == base_name) && matches!(p.ty, CicTy::Int(_))
            })
        });
        if is_signed {
            let sv = sign_extend_u64(*raw_val, *width);
            with alloc = out.1 { format_into(&mut out.0, format_args!("{}={sv}", name.as_str())); }
        } else {
            let masked = *raw_val & bv_mask_u64(*width);
            with alloc = out.1 { format_into(&mut out.0, format_args!("{}={masked}", name.as_str())); }
        }
    }
    for (name, bval) in ce.bool_values.as_slice() {
        if !first {
            with alloc = out.1 { out.0.push_str(", ") };
        }
        first = false;
        with alloc = out.1 { format_into(&mut out.0, format_args!("{}={bval}", name.as_str())); }
    }
    with alloc = out.1 { out.0.push(']') };
    out
}

#[derive(Clone, Copy)]
enum LoweredBv {
    Bool(PredId),
    Bv { id: BvId, width: u8, signed: bool },
}

impl LoweredBv {
    #[inline]
    const fn cic_ty(self) -> CicTy {
        match self {
            LoweredBv::Bool(_) => CicTy::Bool,
            LoweredBv::Bv { width, signed: true, .. } => CicTy::Int(width),
            LoweredBv::Bv { width, signed: false, .. } => CicTy::Uint(width),
        }
    }
}

struct CicToBvLowerer<'r, 's, 'a> {
    func: &'r CicFn<'s>,
    b: BvBuilder<'a>,
    param_vals: Scratch<'a, LoweredBv>,
    result_val: Option<LoweredBv>,
    safety_goals: Scratch<'a, PredId>,
    check_overflow: bool,
    branch_conds: Scratch<'a, (Option<PredId>, PredId)>,
    alloc: Alloc<'a>,
}

impl<'r, 's, 'a> CicToBvLowerer<'r, 's, 'a> {
    fn is_int_literal(&self, id: CicExprId) -> bool {
        matches!(
            self.func.expr(id),
            Some(CicExpr::IntLit(_) | CicExpr::UintLit(_))
        )
    }

    fn is_nonzero_literal(&self, id: CicExprId) -> Option<bool> {
        match self.func.expr(id)? {
            CicExpr::UintLit(n) => Some(n != 0),
            CicExpr::IntLit(n) => Some(n != 0),
            _ => None,
        }
    }

    fn record_safety_goal(&mut self, path_cond: Option<PredId>, cond: PredId) {
        let obl = match path_cond {
            Some(pc) => self.b.pred_implies(pc, cond),
            None => cond,
        };
        with alloc = self.alloc { self.safety_goals.push(obl) };
    }

    fn record_bin_no_overflow(
        &mut self,
        op: CicBinOp,
        lhs: BvId,
        rhs: BvId,
        res: BvId,
        width: u8,
        signed: bool,
        path_cond: Option<PredId>,
    ) {
        if !self.check_overflow || width == 0 || width > 64 {
            return;
        }
        let no_ovf = match (op, signed) {
            (CicBinOp::Add, false) => self.b.cmp(BvCmp::Uge, res, lhs),
            (CicBinOp::Sub, false) => self.b.cmp(BvCmp::Uge, lhs, rhs),
            (CicBinOp::Add, true) => {
                if width < 2 {
                    return;
                }
                let zero = self.b.bv_const(0, width);
                let l_neg = self.b.cmp(BvCmp::Slt, lhs, zero);
                let r_neg = self.b.cmp(BvCmp::Slt, rhs, zero);
                let s_neg = self.b.cmp(BvCmp::Slt, res, zero);
                let same_sign = self.b.pred_iff(l_neg, r_neg);
                let sign_flip = self.b.pred_xor(s_neg, l_neg);
                let ovf = self.b.pred_and(same_sign, sign_flip);
                self.b.pred_not(ovf)
            }
            (CicBinOp::Sub, true) => {
                if width < 2 {
                    return;
                }
                let zero = self.b.bv_const(0, width);
                let l_neg = self.b.cmp(BvCmp::Slt, lhs, zero);
                let r_neg = self.b.cmp(BvCmp::Slt, rhs, zero);
                let d_neg = self.b.cmp(BvCmp::Slt, res, zero);
                let diff_sign = self.b.pred_xor(l_neg, r_neg);
                let sign_flip = self.b.pred_xor(d_neg, l_neg);
                let ovf = self.b.pred_and(diff_sign, sign_flip);
                self.b.pred_not(ovf)
            }
            (CicBinOp::Mul, false) => {
                if width <= 32 {
                    let wide_w = width * 2;
                    let lw = self.b.bv_zext(lhs, wide_w);
                    let rw = self.b.bv_zext(rhs, wide_w);
                    let prod = self.b.bv_bin(BvBinOp::Mul, lw, rw);
                    let max_v = self.b.bv_const(bv_mask_u64(width), wide_w);
                    self.b.cmp(BvCmp::Ule, prod, max_v)
                } else {
                    let zero = self.b.bv_const(0, width);
                    let r_zero = self.b.cmp(BvCmp::Eq, rhs, zero);
                    let max_v = self.b.bv_const(bv_mask_u64(width), width);
                    let limit = self.b.bv_bin(BvBinOp::UDiv, max_v, rhs);
                    let fits = self.b.cmp(BvCmp::Ule, lhs, limit);
                    self.b.pred_or(r_zero, fits)
                }
            }
            (CicBinOp::Mul, true) => {
                if width <= 32 {
                    let wide_w = width * 2;
                    let lw = self.b.bv_sext(lhs, wide_w);
                    let rw = self.b.bv_sext(rhs, wide_w);
                    let prod = self.b.bv_bin(BvBinOp::Mul, lw, rw);
                    let trunc = self.b.bv_trunc(prod, width);
                    let re_ext = self.b.bv_sext(trunc, wide_w);
                    self.b.cmp(BvCmp::Eq, re_ext, prod)
                } else {
                    let zero = self.b.bv_const(0, width);
                    let l_zero = self.b.cmp(BvCmp::Eq, lhs, zero);
                    let r_zero = self.b.cmp(BvCmp::Eq, rhs, zero);
                    let any_zero = self.b.pred_or(l_zero, r_zero);
                    let l_neg = self.b.cmp(BvCmp::Slt, lhs, zero);
                    let r_neg = self.b.cmp(BvCmp::Slt, rhs, zero);
                    let neg_l = self.b.bv_un(BvUnOp::Neg, lhs);
                    let neg_r = self.b.bv_un(BvUnOp::Neg, rhs);
                    let abs_l = self.b.bv_ite(l_neg, neg_l, lhs);
                    let abs_r = self.b.bv_ite(r_neg, neg_r, rhs);
                    let sign_diff = self.b.pred_xor(l_neg, r_neg);
                    let max_pos = self.b.bv_const((1u64 << (width - 1)) - 1, width);
                    let max_neg_mag = self.b.bv_const(1u64 << (width - 1), width);
                    let mag_bound = self.b.bv_ite(sign_diff, max_neg_mag, max_pos);
                    let limit = self.b.bv_bin(BvBinOp::UDiv, mag_bound, abs_r);
                    let fits = self.b.cmp(BvCmp::Ule, abs_l, limit);
                    self.b.pred_or(any_zero, fits)
                }
            }
            _ => return,
        };
        self.record_safety_goal(path_cond, no_ovf);
    }

    fn lower_pred(
        &mut self,
        id: CicExprId,
        in_requires: bool,
        path_cond: Option<PredId>,
        depth: u32,
    ) -> Option<PredId> {
        match self.lower_expr(id, Some(CicTy::Bool), in_requires, path_cond, depth)? {
            LoweredBv::Bool(p) => Some(p),
            LoweredBv::Bv { .. } => None,
        }
    }

    fn lower_expr(
        &mut self,
        id: CicExprId,
        expected_ty: Option<CicTy>,
        in_requires: bool,
        path_cond: Option<PredId>,
        depth: u32,
    ) -> Option<LoweredBv> {
        if depth >= MAX_EXPR_DEPTH {
            return None;
        }
        let expr = self.func.expr(id)?;
        match expr {
            CicExpr::Param(idx_u32) => {
                let pos = usize::try_from(idx_u32).ok()?;
                self.param_vals.as_slice().get(pos).copied()
            }
            CicExpr::Result => self.result_val,
            CicExpr::BoolLit(v) => {
                let p = self.b.pred_const(v);
                Some(LoweredBv::Bool(p))
            }
            CicExpr::UintLit(n) => match expected_ty {
                Some(CicTy::Uint(w)) if (1..=64).contains(&w) => {
                    if w < 64 && n > bv_mask_u64(w) {
                        return None;
                    }
                    let cid = self.b.bv_const(n, w);
                    Some(LoweredBv::Bv { id: cid, width: w, signed: false })
                }
                Some(CicTy::Int(w)) if (1..=64).contains(&w) => {
                    if i128::from(n) > max_signed_i128(w) {
                        return None;
                    }
                    let cid = self.b.bv_const(n, w);
                    Some(LoweredBv::Bv { id: cid, width: w, signed: true })
                }
                None => {
                    let cid = self.b.bv_const(n, 64);
                    Some(LoweredBv::Bv { id: cid, width: 64, signed: false })
                }
                _ => None,
            },
            CicExpr::IntLit(n) => match expected_ty {
                Some(CicTy::Int(w)) if (1..=64).contains(&w) => {
                    if n < min_signed_i128(w) || n > max_signed_i128(w) {
                        return None;
                    }
                    let bits = low_u64_of_i128(n) & bv_mask_u64(w);
                    let cid = self.b.bv_const(bits, w);
                    Some(LoweredBv::Bv { id: cid, width: w, signed: true })
                }
                Some(CicTy::Uint(w)) if (1..=64).contains(&w) => {
                    let u = u64::try_from(n).ok()?;
                    if w < 64 && u > bv_mask_u64(w) {
                        return None;
                    }
                    let cid = self.b.bv_const(u, w);
                    Some(LoweredBv::Bv { id: cid, width: w, signed: false })
                }
                None => {
                    if n < i128::from(i64::MIN) || n > i128::from(i64::MAX) {
                        return None;
                    }
                    let bits = low_u64_of_i128(n);
                    let cid = self.b.bv_const(bits, 64);
                    Some(LoweredBv::Bv { id: cid, width: 64, signed: true })
                }
                _ => None,
            },
            CicExpr::UnOp { op, arg } => match op {
                CicUnOp::Not => {
                    let inner = self.lower_pred(arg, in_requires, path_cond, depth + 1)?;
                    let p = self.b.pred_not(inner);
                    Some(LoweredBv::Bool(p))
                }
                CicUnOp::BitNot => {
                    let inner =
                        self.lower_expr(arg, expected_ty, in_requires, path_cond, depth + 1)?;
                    match inner {
                        LoweredBv::Bool(p) => {
                            let np = self.b.pred_not(p);
                            Some(LoweredBv::Bool(np))
                        }
                        LoweredBv::Bv { id: bv, width, signed } => {
                            let nbv = self.b.bv_un(BvUnOp::Not, bv);
                            Some(LoweredBv::Bv { id: nbv, width, signed })
                        }
                    }
                }
                CicUnOp::Neg => {
                    let inner =
                        self.lower_expr(arg, expected_ty, in_requires, path_cond, depth + 1)?;
                    match inner {
                        LoweredBv::Bv { id: bv, width, signed } => {
                            if self.check_overflow && !in_requires && signed && width >= 2 && width <= 64 {
                                let min_bits = 1u64 << (width - 1);
                                let min_c = self.b.bv_const(min_bits, width);
                                let not_min = self.b.cmp(BvCmp::Ne, bv, min_c);
                                self.record_safety_goal(path_cond, not_min);
                            }
                            let nbv = self.b.bv_un(BvUnOp::Neg, bv);
                            Some(LoweredBv::Bv { id: nbv, width, signed })
                        }
                        LoweredBv::Bool(_) => None,
                    }
                }
            },
            CicExpr::BinOp { op, lhs, rhs } => {
                self.lower_bin_op(op, lhs, rhs, expected_ty, in_requires, path_cond, depth)
            }
            CicExpr::Select { cond, then_val, else_val } => {
                let cp = self.lower_pred(cond, in_requires, path_cond, depth + 1)?;
                if !in_requires {
                    with alloc = self.alloc { self.branch_conds.push((path_cond, cp)) };
                }
                let then_pc = match path_cond {
                    Some(pc) => Some(self.b.pred_and(pc, cp)),
                    None => Some(cp),
                };
                let not_cp = self.b.pred_not(cp);
                let else_pc = match path_cond {
                    Some(pc) => Some(self.b.pred_and(pc, not_cp)),
                    None => Some(not_cp),
                };

                let then_is_lit = self.is_int_literal(then_val);
                let else_is_lit = self.is_int_literal(else_val);
                let (tv, ev) = if then_is_lit && !else_is_lit {
                    let ev =
                        self.lower_expr(else_val, expected_ty, in_requires, else_pc, depth + 1)?;
                    let tv = self.lower_expr(
                        then_val,
                        Some(ev.cic_ty()),
                        in_requires,
                        then_pc,
                        depth + 1,
                    )?;
                    (tv, ev)
                } else {
                    let tv =
                        self.lower_expr(then_val, expected_ty, in_requires, then_pc, depth + 1)?;
                    let rhs_expected = if else_is_lit { Some(tv.cic_ty()) } else { expected_ty };
                    let ev =
                        self.lower_expr(else_val, rhs_expected, in_requires, else_pc, depth + 1)?;
                    (tv, ev)
                };

                match (tv, ev) {
                    (LoweredBv::Bool(tp), LoweredBv::Bool(ep)) => {
                        let t_arm = self.b.pred_and(cp, tp);
                        let e_arm = self.b.pred_and(not_cp, ep);
                        let out = self.b.pred_or(t_arm, e_arm);
                        Some(LoweredBv::Bool(out))
                    }
                    (
                        LoweredBv::Bv { id: ti, width: tw, signed: ts },
                        LoweredBv::Bv { id: ei, width: ew, signed: es },
                    ) => {
                        if tw != ew || ts != es {
                            return None;
                        }
                        let ite = self.b.bv_ite(cp, ti, ei);
                        Some(LoweredBv::Bv { id: ite, width: tw, signed: ts })
                    }
                    _ => None,
                }
            }
            CicExpr::Trap | CicExpr::Ub => None,
        }
    }

    fn lower_bin_op(
        &mut self,
        op: CicBinOp,
        lhs: CicExprId,
        rhs: CicExprId,
        expected_ty: Option<CicTy>,
        in_requires: bool,
        path_cond: Option<PredId>,
        depth: u32,
    ) -> Option<LoweredBv> {
        match op {
            CicBinOp::And => {
                let lp = self.lower_pred(lhs, in_requires, path_cond, depth + 1)?;
                let rhs_pc = match path_cond {
                    Some(pc) => Some(self.b.pred_and(pc, lp)),
                    None => Some(lp),
                };
                let rp = self.lower_pred(rhs, in_requires, rhs_pc, depth + 1)?;
                let out = self.b.pred_and(lp, rp);
                return Some(LoweredBv::Bool(out));
            }
            CicBinOp::Or => {
                let lp = self.lower_pred(lhs, in_requires, path_cond, depth + 1)?;
                let not_lp = self.b.pred_not(lp);
                let rhs_pc = match path_cond {
                    Some(pc) => Some(self.b.pred_and(pc, not_lp)),
                    None => Some(not_lp),
                };
                let rp = self.lower_pred(rhs, in_requires, rhs_pc, depth + 1)?;
                let out = self.b.pred_or(lp, rp);
                return Some(LoweredBv::Bool(out));
            }
            CicBinOp::Implies => {
                let lp = self.lower_pred(lhs, in_requires, path_cond, depth + 1)?;
                let rhs_pc = match path_cond {
                    Some(pc) => Some(self.b.pred_and(pc, lp)),
                    None => Some(lp),
                };
                let rp = self.lower_pred(rhs, in_requires, rhs_pc, depth + 1)?;
                let out = self.b.pred_implies(lp, rp);
                return Some(LoweredBv::Bool(out));
            }
            _ => {}
        }

        let operand_hint = if op.is_comparison() { None } else { expected_ty };
        let lhs_is_lit = self.is_int_literal(lhs);
        let rhs_is_lit = self.is_int_literal(rhs);

        let (lv, rv) = if lhs_is_lit && !rhs_is_lit {
            let rv = self.lower_expr(rhs, operand_hint, in_requires, path_cond, depth + 1)?;
            let lv = self.lower_expr(lhs, Some(rv.cic_ty()), in_requires, path_cond, depth + 1)?;
            (lv, rv)
        } else {
            let lv = self.lower_expr(lhs, operand_hint, in_requires, path_cond, depth + 1)?;
            let rhs_hint = if rhs_is_lit || operand_hint.is_none() {
                Some(lv.cic_ty())
            } else {
                operand_hint
            };
            let rv = self.lower_expr(rhs, rhs_hint, in_requires, path_cond, depth + 1)?;
            (lv, rv)
        };

        match (lv, rv) {
            (LoweredBv::Bool(lp), LoweredBv::Bool(rp)) => {
                let pred = match op {
                    CicBinOp::Eq => self.b.pred_iff(lp, rp),
                    CicBinOp::Ne => self.b.pred_xor(lp, rp),
                    CicBinOp::Lt => {
                        let nl = self.b.pred_not(lp);
                        self.b.pred_and(nl, rp)
                    }
                    CicBinOp::Le => self.b.pred_implies(lp, rp),
                    CicBinOp::Gt => {
                        let nr = self.b.pred_not(rp);
                        self.b.pred_and(lp, nr)
                    }
                    CicBinOp::Ge => self.b.pred_implies(rp, lp),
                    CicBinOp::BitAnd => self.b.pred_and(lp, rp),
                    CicBinOp::BitOr => self.b.pred_or(lp, rp),
                    CicBinOp::BitXor => self.b.pred_xor(lp, rp),
                    _ => return None,
                };
                Some(LoweredBv::Bool(pred))
            }
            (
                LoweredBv::Bv { id: li, width: lw, signed: ls },
                LoweredBv::Bv { id: ri, width: rw, signed: rs },
            ) => {
                if lw != rw {
                    return None;
                }
                if op.is_comparison() {
                    if ls != rs {
                        return None;
                    }
                    let cmp = match op {
                        CicBinOp::Eq => BvCmp::Eq,
                        CicBinOp::Ne => BvCmp::Ne,
                        CicBinOp::Lt => {
                            if ls {
                                BvCmp::Slt
                            } else {
                                BvCmp::Ult
                            }
                        }
                        CicBinOp::Le => {
                            if ls {
                                BvCmp::Sle
                            } else {
                                BvCmp::Ule
                            }
                        }
                        CicBinOp::Gt => {
                            if ls {
                                BvCmp::Sgt
                            } else {
                                BvCmp::Ugt
                            }
                        }
                        CicBinOp::Ge => {
                            if ls {
                                BvCmp::Sge
                            } else {
                                BvCmp::Uge
                            }
                        }
                        _ => return None,
                    };
                    let pred = self.b.cmp(cmp, li, ri);
                    return Some(LoweredBv::Bool(pred));
                }

                if !matches!(op, CicBinOp::Shl | CicBinOp::Shr) && ls != rs {
                    return None;
                }

                let bv_op = match op {
                    CicBinOp::Add => BvBinOp::Add,
                    CicBinOp::Sub => BvBinOp::Sub,
                    CicBinOp::Mul => BvBinOp::Mul,
                    CicBinOp::BitAnd => BvBinOp::BitAnd,
                    CicBinOp::BitOr => BvBinOp::BitOr,
                    CicBinOp::BitXor => BvBinOp::BitXor,
                    CicBinOp::Shl => BvBinOp::Shl,
                    CicBinOp::Shr => {
                        if ls {
                            BvBinOp::AShr
                        } else {
                            BvBinOp::LShr
                        }
                    }
                    CicBinOp::Div | CicBinOp::Rem => {
                        if ls {
                            // `bv_lrat` supports unsigned `UDiv`/`URem`; signed division falls
                            // through to the CIC kernel.
                            return None;
                        }
                        match self.is_nonzero_literal(rhs) {
                            Some(true) => {}
                            Some(false) => return None,
                            None => {
                                if in_requires {
                                    return None;
                                }
                                let zero = self.b.bv_const(0, rw);
                                let nonzero = self.b.cmp(BvCmp::Ne, ri, zero);
                                self.record_safety_goal(path_cond, nonzero);
                            }
                        }
                        if op == CicBinOp::Div {
                            BvBinOp::UDiv
                        } else {
                            BvBinOp::URem
                        }
                    }
                    _ => return None,
                };
                let res = self.b.bv_bin(bv_op, li, ri);
                if self.check_overflow && !in_requires {
                    self.record_bin_no_overflow(op, li, ri, res, lw, ls, path_cond);
                }
                Some(LoweredBv::Bv { id: res, width: lw, signed: ls })
            }
            _ => None,
        }
    }
}

/// Seals a proved `LratCert` into a canonical `BLAZE-PCC-V1` envelope, audits it through the
/// zero-trust load-time verifier (`verify_pcc_envelope`), and returns an `ObligationReport`.
fn seal_bv_lrat_report<'a>(
    qual: &str,
    kind: ObligationKind,
    spec_prefix: &str,
    impl_name: &str,
    lrat: LratCert<'_>,
    alloc: Alloc<'a>,
) -> ObligationReport<'a> {
    let mut spec_desc = copy_text(spec_prefix, alloc);
    with alloc = spec_desc.1 { spec_desc.0.push_str(qual) };
    let mut impl_desc = copy_text("bv-fn:", alloc);
    with alloc = impl_desc.1 { impl_desc.0.push_str(impl_name) };
    let policy = EffectManifest::pure_total();
    let env = seal_bitvec_lrat(
        qual,
        policy,
        spec_desc.0.as_bytes(),
        impl_desc.0.as_bytes(),
        lrat.cnf_text.as_str(),
        lrat.lrat_text.as_str(),
        alloc,
    );
    match verify_pcc_envelope(&env, &policy, alloc) {
        Ok(verified) => {
            let pcc_wire = copy_text(serialize_envelope(&env, alloc).as_str(), alloc);
            let export_text = copy_text(pcc_wire.0.as_str(), alloc);
            let digest = copy_text(verified.envelope_hex(alloc).as_str(), alloc);
            ObligationReport {
                item: copy_text(qual, alloc),
                kind,
                status: ProveStatus::Proved,
                axioms: with alloc = alloc { Scratch::new() },
                round_trip_verified: true,
                fuel_used: lrat.conflicts,
                proof_steps: lrat.num_proof_steps.max(1),
                cert_blake3: Some(digest),
                export_text: Some(export_text),
                pcc_wire: Some(pcc_wire),
                synthesized_expr: None,
                counterexample: None,
                reason: None,
            }
        }
        Err(err) => report_refused(qual, kind, copy_text(err.as_str(), alloc), alloc),
    }
}

/// Internal driver for lowering a `CicFn` into a fixed-width `BvBuilder`:
/// - `vacuity_check == false`: lowers the full proof obligation `requires => goal`.
/// - `vacuity_check == true`: lowers `requires => false` to detect unsatisfiable preconditions.
fn lower_cic_fn_to_bv_mode<'a>(
    func: &CicFn<'_>,
    vacuity_check: bool,
    alloc: Alloc<'a>,
) -> Option<BvBuilder<'a>> {
    match func.ret_ty {
        CicTy::Bool => {}
        CicTy::Uint(w) | CicTy::Int(w) if (1..=64).contains(&w) => {}
        CicTy::Nat | CicTy::Unit | CicTy::Uint(_) | CicTy::Int(_) => return None,
    }
    if func.is_theorem && func.ret_ty != CicTy::Bool {
        return None;
    }
    if !func.is_theorem && func.ensures.is_empty() {
        return None;
    }

    let mut b = BvBuilder::new_in(alloc);
    let mut param_vals = with alloc = alloc { Scratch::with_capacity(func.params.len()) };
    for param in func.params.as_slice() {
        match param.ty {
            CicTy::Bool => {
                let p = b.add_bool_var(param.name);
                with alloc = alloc { param_vals.push(LoweredBv::Bool(p)) };
            }
            CicTy::Uint(w) if (1..=64).contains(&w) => {
                let id = b.add_bv_var(param.name, w);
                with alloc = alloc { param_vals.push(LoweredBv::Bv { id, width: w, signed: false }) };
            }
            CicTy::Int(w) if (1..=64).contains(&w) => {
                let id = b.add_bv_var(param.name, w);
                with alloc = alloc { param_vals.push(LoweredBv::Bv { id, width: w, signed: true }) };
            }
            CicTy::Nat | CicTy::Unit | CicTy::Uint(_) | CicTy::Int(_) => return None,
        }
    }

    let mut lowerer = CicToBvLowerer {
        func,
        b,
        param_vals,
        result_val: None,
        safety_goals: with alloc = alloc { Scratch::new() },
        check_overflow: false,
        branch_conds: with alloc = alloc { Scratch::new() },
        alloc,
    };

    for &req in func.requires.as_slice() {
        let req_pred = lowerer.lower_pred(req, true, None, 0)?;
        lowerer.b.add_assume(req_pred);
    }

    if vacuity_check {
        let f_pred = lowerer.b.pred_const(false);
        lowerer.b.set_goal(f_pred);
        return Some(lowerer.b);
    }

    let mut goal_opt: Option<PredId> = None;
    if func.is_theorem {
        let body_pred = lowerer.lower_pred(func.body, false, None, 0)?;
        lowerer.result_val = Some(LoweredBv::Bool(body_pred));
        goal_opt = Some(body_pred);
        for &ens in func.ensures.as_slice() {
            let ens_pred = lowerer.lower_pred(ens, false, None, 0)?;
            goal_opt = Some(match goal_opt {
                Some(prev) => lowerer.b.pred_and(prev, ens_pred),
                None => ens_pred,
            });
        }
    } else {
        let body_val = lowerer.lower_expr(func.body, Some(func.ret_ty), false, None, 0)?;
        if body_val.cic_ty() != func.ret_ty {
            return None;
        }
        lowerer.result_val = Some(body_val);
        for &ens in func.ensures.as_slice() {
            let ens_pred = lowerer.lower_pred(ens, false, None, 0)?;
            goal_opt = Some(match goal_opt {
                Some(prev) => lowerer.b.pred_and(prev, ens_pred),
                None => ens_pred,
            });
        }
    }

    let mut goal = goal_opt?;
    for i in 0..lowerer.safety_goals.len() {
        let sg = lowerer.safety_goals[i];
        goal = lowerer.b.pred_and(goal, sg);
    }
    lowerer.b.set_goal(goal);
    Some(lowerer.b)
}

/// Lowers a fixed-width `CicFn` (`Uint(w)` / `Int(w)` / `Bool`) into a `BvBuilder` for
/// exact 2's-complement bitvector CDCL+LRAT proving, returning `None` when the function uses
/// unbounded `Nat` or an operator outside `bv_lrat` so callers fall through to CIC.
pub(crate) fn lower_cic_fn_to_bv<'a>(func: &CicFn<'_>, alloc: Alloc<'a>) -> Option<BvBuilder<'a>> {
    lower_cic_fn_to_bv_mode(func, false, alloc)
}

/// Verifies a lowered `CicFn` via the 2040 Bitvector CDCL+LRAT kernel first when possible,
/// sealing proved LRAT certificates into canonical `BLAZE-PCC-V1` envelopes, and falling
/// through cleanly to the CIC kernel (`prove_fn`) when unbounded or over budget.
fn prove_cic_fn_bv_or_cic<'a, 's>(
    qual: &str,
    kind: ObligationKind,
    cic_fn: &CicFn<'s>,
    opts: ProveOpts,
    alloc: Alloc<'a>,
    cic_alloc: Alloc<'s>,
) -> ObligationReport<'a> {
    if let Some(bv_builder) = lower_cic_fn_to_bv(cic_fn, alloc) {
        let bv_opts = BvOpts {
            max_conflicts: BvOpts::default_fast().max_conflicts,
            max_vars: BvOpts::default_fast().max_vars,
            verify_fresh: opts.round_trip_export,
        };

        // Exact SAT vacuity check for contracts/theorems with preconditions.
        let mut vacuity_ok = true;
        if opts.check_vacuity && !cic_fn.requires.is_empty() {
            if let Some(vac_builder) = lower_cic_fn_to_bv_mode(cic_fn, true, alloc) {
                match prove_bv(&vac_builder, bv_opts, alloc) {
                    BvVerdict::Proved(_) => {
                        let mut reason =
                            copy_text("preconditions of `", alloc);
                        with alloc = reason.1 { reason.0.push_str(cic_fn.name.as_str()) };
                        with alloc = reason.1 { reason.0.push_str("` are provably unsatisfiable (exact BV SAT)") };
                        return ObligationReport {
                            item: copy_text(qual, alloc),
                            kind,
                            status: ProveStatus::Vacuous,
                            axioms: with alloc = alloc { Scratch::new() },
                            round_trip_verified: false,
                            fuel_used: 0,
                            proof_steps: 0,
                            cert_blake3: None,
                            export_text: None,
                            pcc_wire: None,
                            synthesized_expr: None,
                            counterexample: None,
                            reason: Some(reason),
                        };
                    }
                    BvVerdict::Refuted(_) => {}
                    BvVerdict::BudgetExceeded { .. } | BvVerdict::Refused { .. } => {
                        vacuity_ok = false;
                    }
                }
            } else {
                vacuity_ok = false;
            }
        }

        if vacuity_ok {
            match prove_bv(&bv_builder, bv_opts, alloc) {
                BvVerdict::Refuted(ce) => {
                    let ce_text =
                        format_bv_counterexample(&ce, Some(cic_fn.params.as_slice()), alloc);
                    return ObligationReport {
                        item: copy_text(qual, alloc),
                        kind,
                        status: ProveStatus::Refuted,
                        axioms: with alloc = alloc { Scratch::new() },
                        round_trip_verified: false,
                        fuel_used: 0,
                        proof_steps: 0,
                        cert_blake3: None,
                        export_text: None,
                        pcc_wire: None,
                        synthesized_expr: None,
                        counterexample: Some(ce_text),
                        reason: Some(copy_text("exact bitvector CDCL counterexample", alloc)),
                    };
                }
                BvVerdict::Proved(lrat) => {
                    return seal_bv_lrat_report(
                        qual,
                        kind,
                        "bv-spec:",
                        cic_fn.name.as_str(),
                        lrat,
                        alloc,
                    );
                }
                BvVerdict::BudgetExceeded { .. } | BvVerdict::Refused { .. } => {
                    // Fall through cleanly to the CIC kernel.
                }
            }
        }
    }

    let verdict = prove_fn(cic_fn, opts, cic_alloc);
    report_from_verdict(qual, kind, verdict, alloc)
}

/// Verifies exact 2's-complement non-overflow of every `+`, `-`, `*`, and signed unary `-` in
/// `cic_fn.body` under `cic_fn.requires` (`#![deny(blaze::implicit_overflow)]`).
fn prove_cic_fn_overflow<'a>(
    qual: &str,
    cic_fn: &CicFn<'_>,
    opts: ProveOpts,
    alloc: Alloc<'a>,
) -> ObligationReport<'a> {
    let kind = ObligationKind::OverflowSafety;
    let mut b = BvBuilder::new_in(alloc);
    let mut param_vals = with alloc = alloc { Scratch::with_capacity(cic_fn.params.len()) };
    for param in cic_fn.params.as_slice() {
        match param.ty {
            CicTy::Bool => {
                let p = b.add_bool_var(param.name);
                with alloc = alloc { param_vals.push(LoweredBv::Bool(p)) };
            }
            CicTy::Uint(w) if (1..=64).contains(&w) => {
                let id = b.add_bv_var(param.name, w);
                with alloc = alloc { param_vals.push(LoweredBv::Bv { id, width: w, signed: false }) };
            }
            CicTy::Int(w) if (1..=64).contains(&w) => {
                let id = b.add_bv_var(param.name, w);
                with alloc = alloc { param_vals.push(LoweredBv::Bv { id, width: w, signed: true }) };
            }
            other => {
                let mut msg = guard(CapString::new(), alloc);
                with alloc = msg.1 { format_into(&mut msg.0, format_args!("implicit_overflow check does not support parameter type `{other:?}`")); }
                return report_refused(qual, kind, msg, alloc);
            }
        }
    }

    let mut lowerer = CicToBvLowerer {
        func: cic_fn,
        b,
        param_vals,
        result_val: None,
        safety_goals: with alloc = alloc { Scratch::new() },
        check_overflow: true,
        branch_conds: with alloc = alloc { Scratch::new() },
        alloc,
    };

    for &req in cic_fn.requires.as_slice() {
        let Some(req_pred) = lowerer.lower_pred(req, true, None, 0) else {
            return report_refused(
                qual,
                kind,
                copy_text("implicit_overflow check could not lower precondition into BV", alloc),
                alloc,
            );
        };
        lowerer.b.add_assume(req_pred);
    }

    let body_hint = match cic_fn.ret_ty {
        CicTy::Bool | CicTy::Uint(_) | CicTy::Int(_) => Some(cic_fn.ret_ty),
        _ => None,
    };
    if lowerer.lower_expr(cic_fn.body, body_hint, false, None, 0).is_none() {
        return report_refused(
            qual,
            kind,
            copy_text("implicit_overflow check could not lower function body into BV", alloc),
            alloc,
        );
    }

    let goal = if lowerer.safety_goals.is_empty() {
        lowerer.b.pred_const(true)
    } else {
        let mut acc = lowerer.safety_goals[0];
        for i in 1..lowerer.safety_goals.len() {
            let next = lowerer.safety_goals[i];
            acc = lowerer.b.pred_and(acc, next);
        }
        acc
    };
    lowerer.b.set_goal(goal);

    let bv_opts = BvOpts {
        max_conflicts: BvOpts::default_fast().max_conflicts,
        max_vars: BvOpts::default_fast().max_vars,
        verify_fresh: opts.round_trip_export,
    };
    match prove_bv(&lowerer.b, bv_opts, alloc) {
        BvVerdict::Proved(lrat) => seal_bv_lrat_report(
            qual,
            kind,
            "bv-no-overflow:",
            cic_fn.name.as_str(),
            lrat,
            alloc,
        ),
        BvVerdict::Refuted(ce) => {
            let ce_text =
                format_bv_counterexample(&ce, Some(cic_fn.params.as_slice()), alloc);
            ObligationReport {
                item: copy_text(qual, alloc),
                kind,
                status: ProveStatus::Refuted,
                axioms: with alloc = alloc { Scratch::new() },
                round_trip_verified: false,
                fuel_used: 0,
                proof_steps: 0,
                cert_blake3: None,
                export_text: None,
                pcc_wire: None,
                synthesized_expr: None,
                counterexample: Some(ce_text),
                reason: Some(copy_text("implicit integer overflow counterexample", alloc)),
            }
        }
        BvVerdict::BudgetExceeded { conflicts } => {
            let mut msg = guard(CapString::new(), alloc);
            with alloc = msg.1 { format_into(&mut msg.0, format_args!("implicit_overflow check exceeded CDCL conflict budget ({conflicts})")); }
            ObligationReport {
                item: copy_text(qual, alloc),
                kind,
                status: ProveStatus::Open,
                axioms: with alloc = alloc { Scratch::new() },
                round_trip_verified: false,
                fuel_used: conflicts,
                proof_steps: 0,
                cert_blake3: None,
                export_text: None,
                pcc_wire: None,
                synthesized_expr: None,
                counterexample: None,
                reason: Some(msg),
            }
        }
        BvVerdict::Refused { reason } => report_refused(qual, kind, copy_text(reason.as_str(), alloc), alloc),
    }
}

/// Verifies 2-safety constant-time branch non-interference for functions annotated with
/// `#[blaze::secret]` parameters or `#[blaze::constant_time]` via self-composition in `bv_lrat`.
fn prove_cic_fn_constant_time<'a>(
    qual: &str,
    cic_fn: &CicFn<'_>,
    secret_mask: &[bool],
    opts: ProveOpts,
    alloc: Alloc<'a>,
) -> ObligationReport<'a> {
    let kind = ObligationKind::ConstantTime;
    let mut b = BvBuilder::new_in(alloc);
    let mut params_1 = with alloc = alloc { Scratch::with_capacity(cic_fn.params.len()) };
    let mut params_2 = with alloc = alloc { Scratch::with_capacity(cic_fn.params.len()) };

    for (i, param) in cic_fn.params.as_slice().iter().enumerate() {
        let is_secret = secret_mask.get(i).copied().unwrap_or(false);
        match param.ty {
            CicTy::Bool => {
                if is_secret {
                    let mut n1 = copy_text(param.name, alloc);
                    with alloc = n1.1 { n1.0.push_str("_1") };
                    let mut n2 = copy_text(param.name, alloc);
                    with alloc = n2.1 { n2.0.push_str("_2") };
                    let p1 = b.add_bool_var(n1.0.as_str());
                    let p2 = b.add_bool_var(n2.0.as_str());
                    with alloc = alloc { params_1.push(LoweredBv::Bool(p1)) };
                    with alloc = alloc { params_2.push(LoweredBv::Bool(p2)) };
                } else {
                    let p = b.add_bool_var(param.name);
                    with alloc = alloc { params_1.push(LoweredBv::Bool(p)) };
                    with alloc = alloc { params_2.push(LoweredBv::Bool(p)) };
                }
            }
            CicTy::Uint(w) if (1..=64).contains(&w) => {
                if is_secret {
                    let mut n1 = copy_text(param.name, alloc);
                    with alloc = n1.1 { n1.0.push_str("_1") };
                    let mut n2 = copy_text(param.name, alloc);
                    with alloc = n2.1 { n2.0.push_str("_2") };
                    let id1 = b.add_bv_var(n1.0.as_str(), w);
                    let id2 = b.add_bv_var(n2.0.as_str(), w);
                    with alloc = alloc { params_1.push(LoweredBv::Bv { id: id1, width: w, signed: false }) };
                    with alloc = alloc { params_2.push(LoweredBv::Bv { id: id2, width: w, signed: false }) };
                } else {
                    let id = b.add_bv_var(param.name, w);
                    with alloc = alloc { params_1.push(LoweredBv::Bv { id, width: w, signed: false }) };
                    with alloc = alloc { params_2.push(LoweredBv::Bv { id, width: w, signed: false }) };
                }
            }
            CicTy::Int(w) if (1..=64).contains(&w) => {
                if is_secret {
                    let mut n1 = copy_text(param.name, alloc);
                    with alloc = n1.1 { n1.0.push_str("_1") };
                    let mut n2 = copy_text(param.name, alloc);
                    with alloc = n2.1 { n2.0.push_str("_2") };
                    let id1 = b.add_bv_var(n1.0.as_str(), w);
                    let id2 = b.add_bv_var(n2.0.as_str(), w);
                    with alloc = alloc { params_1.push(LoweredBv::Bv { id: id1, width: w, signed: true }) };
                    with alloc = alloc { params_2.push(LoweredBv::Bv { id: id2, width: w, signed: true }) };
                } else {
                    let id = b.add_bv_var(param.name, w);
                    with alloc = alloc { params_1.push(LoweredBv::Bv { id, width: w, signed: true }) };
                    with alloc = alloc { params_2.push(LoweredBv::Bv { id, width: w, signed: true }) };
                }
            }
            other => {
                let mut msg = guard(CapString::new(), alloc);
                with alloc = msg.1 { format_into(&mut msg.0, format_args!("constant-time check does not support parameter type `{other:?}`")); }
                return report_refused(qual, kind, msg, alloc);
            }
        }
    }

    let body_hint = match cic_fn.ret_ty {
        CicTy::Bool | CicTy::Uint(_) | CicTy::Int(_) => Some(cic_fn.ret_ty),
        _ => None,
    };

    // Run 1: lower requires + body over `(pub, secret_1)`.
    let mut lowerer1 = CicToBvLowerer {
        func: cic_fn,
        b,
        param_vals: params_1,
        result_val: None,
        safety_goals: with alloc = alloc { Scratch::new() },
        check_overflow: false,
        branch_conds: with alloc = alloc { Scratch::new() },
        alloc,
    };
    for &req in cic_fn.requires.as_slice() {
        let Some(rp) = lowerer1.lower_pred(req, true, None, 0) else {
            return report_refused(
                qual,
                kind,
                copy_text("constant-time check could not lower precondition (run 1)", alloc),
                alloc,
            );
        };
        lowerer1.b.add_assume(rp);
    }
    if lowerer1.lower_expr(cic_fn.body, body_hint, false, None, 0).is_none() {
        return report_refused(
            qual,
            kind,
            copy_text("constant-time check could not lower body (run 1)", alloc),
            alloc,
        );
    }
    let conds_1 = lowerer1.branch_conds;
    let b_after_1 = lowerer1.b;

    // Run 2: lower requires + body over `(pub, secret_2)` into the SAME `BvBuilder`.
    let mut lowerer2 = CicToBvLowerer {
        func: cic_fn,
        b: b_after_1,
        param_vals: params_2,
        result_val: None,
        safety_goals: with alloc = alloc { Scratch::new() },
        check_overflow: false,
        branch_conds: with alloc = alloc { Scratch::new() },
        alloc,
    };
    for &req in cic_fn.requires.as_slice() {
        let Some(rp) = lowerer2.lower_pred(req, true, None, 0) else {
            return report_refused(
                qual,
                kind,
                copy_text("constant-time check could not lower precondition (run 2)", alloc),
                alloc,
            );
        };
        lowerer2.b.add_assume(rp);
    }
    if lowerer2.lower_expr(cic_fn.body, body_hint, false, None, 0).is_none() {
        return report_refused(
            qual,
            kind,
            copy_text("constant-time check could not lower body (run 2)", alloc),
            alloc,
        );
    }
    let conds_2 = lowerer2.branch_conds;
    let mut b_final = lowerer2.b;

    if conds_1.len() != conds_2.len() {
        return report_refused(
            qual,
            kind,
            copy_text("internal error: self-composition branch count mismatch", alloc),
            alloc,
        );
    }

    let goal = if conds_1.is_empty() {
        b_final.pred_const(true)
    } else {
        let mut acc: Option<PredId> = None;
        for i in 0..conds_1.len() {
            let (pc1, c1) = conds_1[i];
            let (pc2, c2) = conds_2[i];
            let same_branch = b_final.pred_iff(c1, c2);
            let obl = match (pc1, pc2) {
                (Some(p1), Some(p2)) => {
                    let both = b_final.pred_and(p1, p2);
                    b_final.pred_implies(both, same_branch)
                }
                _ => same_branch,
            };
            acc = Some(match acc {
                Some(prev) => b_final.pred_and(prev, obl),
                None => obl,
            });
        }
        acc.unwrap_or_else(|| b_final.pred_const(true))
    };
    b_final.set_goal(goal);

    let bv_opts = BvOpts {
        max_conflicts: BvOpts::default_fast().max_conflicts,
        max_vars: BvOpts::default_fast().max_vars,
        verify_fresh: opts.round_trip_export,
    };
    match prove_bv(&b_final, bv_opts, alloc) {
        BvVerdict::Proved(lrat) => seal_bv_lrat_report(
            qual,
            kind,
            "bv-2safety-ct:",
            cic_fn.name.as_str(),
            lrat,
            alloc,
        ),
        BvVerdict::Refuted(ce) => {
            let ce_text =
                format_bv_counterexample(&ce, Some(cic_fn.params.as_slice()), alloc);
            ObligationReport {
                item: copy_text(qual, alloc),
                kind,
                status: ProveStatus::Refuted,
                axioms: with alloc = alloc { Scratch::new() },
                round_trip_verified: false,
                fuel_used: 0,
                proof_steps: 0,
                cert_blake3: None,
                export_text: None,
                pcc_wire: None,
                synthesized_expr: None,
                counterexample: Some(ce_text),
                reason: Some(copy_text("secret-dependent branch timing side-channel (2-safety violation)", alloc)),
            }
        }
        BvVerdict::BudgetExceeded { conflicts } => {
            let mut msg = guard(CapString::new(), alloc);
            with alloc = msg.1 { format_into(&mut msg.0, format_args!("constant-time check exceeded CDCL conflict budget ({conflicts})")); }
            ObligationReport {
                item: copy_text(qual, alloc),
                kind,
                status: ProveStatus::Open,
                axioms: with alloc = alloc { Scratch::new() },
                round_trip_verified: false,
                fuel_used: conflicts,
                proof_steps: 0,
                cert_blake3: None,
                export_text: None,
                pcc_wire: None,
                synthesized_expr: None,
                counterexample: None,
                reason: Some(msg),
            }
        }
        BvVerdict::Refused { reason } => report_refused(qual, kind, copy_text(reason.as_str(), alloc), alloc),
    }
}

// ============================================================================
// Part A: Flat Arena CST Construction & Rust/Blaze -> CicFn AST Lowering
// ============================================================================

/// One node in the flat arena concrete syntax tree built from `parser::Output`.
struct CstNode<'s> {
    kind: SyntaxKind,
    text: &'s str,
    start: u32,
    end: u32,
    first_child: u32,
    last_child: u32,
    next_sibling: u32,
}

/// Arena-allocated concrete syntax tree with O(1) child/sibling traversal.
struct CstTree<'s, 'a> {
    source: &'s str,
    nodes: Scratch<'a, CstNode<'s>>,
    parse_errors: usize,
}

impl<'s, 'a> CstTree<'s, 'a> {
    /// Parses `source` with Blaze's `parser` crate into a flat arena CST (skipping trivia).
    fn parse(source: &'s str, alloc: Alloc<'a>) -> Self {
        Self::parse_with_entry(source, TopEntryPoint::SourceFile, alloc)
    }

    /// Parses `source` with an arbitrary `TopEntryPoint` into a flat arena CST (skipping trivia).
    fn parse_with_entry(source: &'s str, entry: TopEntryPoint, alloc: Alloc<'a>) -> Self {
        let lexed = LexedStr::new(Edition::CURRENT, source);
        let input = lexed.to_input(Edition::CURRENT);
        let output = entry.parse(&input);

        let mut nodes: Scratch<'a, CstNode<'s>> = with alloc = alloc { Scratch::new() };
        let mut stack: Scratch<'a, u32> = with alloc = alloc { Scratch::new() };
        let mut parse_errors = 0usize;
        let mut offset = 0usize;

        lexed.intersperse_trivia(&output, &mut |step| match step {
            StrStep::Enter { kind } => {
                let Ok(id) = u32::try_from(nodes.len()) else {
                    return;
                };
                let start_u32 = u32::try_from(offset).unwrap_or(u32::MAX);
                with alloc = alloc { nodes.push(CstNode {
                    kind,
                    text: "",
                    start: start_u32,
                    end: start_u32,
                    first_child: NO_NODE,
                    last_child: NO_NODE,
                    next_sibling: NO_NODE,
                }) };
                if let Some(&parent) = stack.as_slice().last() {
                    attach_child(nodes.as_mut_slice(), parent, id);
                }
                with alloc = alloc { stack.push(id) };
            }
            StrStep::Token { kind, text } => {
                let start = offset;
                let end = start.saturating_add(text.len());
                offset = end;
                if kind.is_trivia()
                    || matches!(
                        kind,
                        SyntaxKind::OUTER_DOC_COMMENT | SyntaxKind::INNER_DOC_COMMENT
                    )
                {
                    return;
                }
                let Ok(id) = u32::try_from(nodes.len()) else {
                    return;
                };
                let slice: &'s str = source.get(start..end).unwrap_or("");
                with alloc = alloc { nodes.push(CstNode {
                    kind,
                    text: slice,
                    start: u32::try_from(start).unwrap_or(u32::MAX),
                    end: u32::try_from(end).unwrap_or(u32::MAX),
                    first_child: NO_NODE,
                    last_child: NO_NODE,
                    next_sibling: NO_NODE,
                }) };
                if let Some(&parent) = stack.as_slice().last() {
                    attach_child(nodes.as_mut_slice(), parent, id);
                }
            }
            StrStep::Exit => {
                if let Some(popped) = stack.pop()
                    && let Ok(p_idx) = usize::try_from(popped)
                    && let Some(n) = nodes.get_mut(p_idx)
                {
                    n.end = u32::try_from(offset).unwrap_or(u32::MAX);
                }
            }
            StrStep::Error { .. } => {
                parse_errors += 1;
            }
        });

        CstTree { source, nodes, parse_errors }
    }

    #[inline]
    fn get(&self, id: u32) -> Option<&CstNode<'s>> {
        self.nodes.get(usize::try_from(id).ok()?)
    }

    /// Iterates direct non-doc-comment child node IDs of `parent`.
    fn children(&self, parent: u32) -> ChildIter<'_, 's, 'a> {
        let next = self.get(parent).map_or(NO_NODE, |n| n.first_child);
        ChildIter { tree: self, next }
    }

    /// Returns the first direct child of `parent` matching `kind`.
    fn first_child_of_kind(&self, parent: u32, kind: SyntaxKind) -> Option<u32> {
        self.children(parent)
            .find(|&c| self.get(c).is_some_and(|n| n.kind == kind))
    }

    /// Collects all non-empty leaf token texts beneath `node` (bounded depth).
    fn collect_text(&self, node: u32, out: &mut Guarded<'_, CapString>, depth: u32) {
        if depth >= MAX_EXPR_DEPTH {
            return;
        }
        let Some(n) = self.get(node) else { return };
        if !n.text.is_empty() {
            with alloc = out.1 { out.0.push_str(n.text) };
        }
        for c in self.children(node) {
            self.collect_text(c, out, depth + 1);
        }
    }

    /// Finds the first leaf token of `kind` beneath `node` (bounded depth).
    fn find_token(&self, node: u32, kind: SyntaxKind, depth: u32) -> Option<&'s str> {
        if depth >= MAX_EXPR_DEPTH {
            return None;
        }
        let n = self.get(node)?;
        if n.kind == kind && !n.text.is_empty() {
            return Some(n.text);
        }
        for c in self.children(node) {
            if let Some(found) = self.find_token(c, kind, depth + 1) {
                return Some(found);
            }
        }
        None
    }
}

struct ChildIter<'t, 's, 'a> {
    tree: &'t CstTree<'s, 'a>,
    next: u32,
}

impl Iterator for ChildIter<'_, '_, '_> {
    type Item = u32;

    fn next(&mut self) -> Option<u32> {
        while self.next != NO_NODE {
            let cur = self.next;
            let node = self.tree.get(cur)?;
            self.next = node.next_sibling;
            if node.kind == SyntaxKind::DOC_COMMENT {
                continue;
            }
            return Some(cur);
        }
        None
    }
}

fn attach_child(nodes: &mut [CstNode<'_>], parent: u32, child: u32) {
    let Ok(p_idx) = usize::try_from(parent) else {
        return;
    };
    let Some(last) = nodes.get(p_idx).map(|n| n.last_child) else {
        return;
    };
    if last == NO_NODE {
        if let Some(p) = nodes.get_mut(p_idx) {
            p.first_child = child;
            p.last_child = child;
        }
    } else {
        if let Ok(l_idx) = usize::try_from(last)
            && let Some(prev) = nodes.get_mut(l_idx)
        {
            prev.next_sibling = child;
        }
        if let Some(p) = nodes.get_mut(p_idx) {
            p.last_child = child;
        }
    }
}

/// Checks whether an `ATTR` node's non-trivia text equals `expected`.
fn is_exact_attr(tree: &CstTree<'_, '_>, attr: u32, expected: &str, alloc: Alloc<'_>) -> bool {
    let mut text = guard(CapString::new(), alloc);
    tree.collect_text(attr, &mut text, 0);
    text.0.as_str() == expected
}

/// Checks whether an `ATTR` node is `#[blaze::theorem]`.
fn is_blaze_theorem_attr(tree: &CstTree<'_, '_>, attr: u32, alloc: Alloc<'_>) -> bool {
    is_exact_attr(tree, attr, "#[blaze::theorem]", alloc)
}

/// Checks whether an `ATTR` node is `#[blaze::synthesize]`.
fn is_blaze_synthesize_attr(tree: &CstTree<'_, '_>, attr: u32, alloc: Alloc<'_>) -> bool {
    is_exact_attr(tree, attr, "#[blaze::synthesize]", alloc)
}

/// Checks whether an `ATTR` node is `#[blaze::secret]`.
fn is_blaze_secret_attr(tree: &CstTree<'_, '_>, attr: u32, alloc: Alloc<'_>) -> bool {
    is_exact_attr(tree, attr, "#[blaze::secret]", alloc)
}

/// Checks whether an `ATTR` node is `#[blaze::constant_time]`.
fn is_blaze_constant_time_attr(tree: &CstTree<'_, '_>, attr: u32, alloc: Alloc<'_>) -> bool {
    is_exact_attr(tree, attr, "#[blaze::constant_time]", alloc)
}

/// Unquotes a Rust string literal (`"..."`, `r"..."`, `r#"..."#`), returning its inner text.
fn unquote_rust_str(lit: &str) -> Option<&str> {
    let trimmed = lit.trim();
    let rest = if let Some(after_r) = trimmed.strip_prefix('r') {
        after_r.trim_matches('#')
    } else {
        trimmed
    };
    rest.strip_prefix('"')?.strip_suffix('"')
}

/// Canonical parser for outer `#[blaze::trust(unsafe, reason = "<non-empty>")]` attributes
/// (matching `blaze-lint`'s `trust_unsafe_well_formed` with zero spelling drift, Rule 30).
///
/// Rejects inner `#![blaze::trust(..)]`, missing `unsafe`, missing `reason`, and empty `reason`.
fn extract_blaze_trust_reason<'a>(
    tree: &CstTree<'_, '_>,
    attr: u32,
    alloc: Alloc<'a>,
) -> Option<Guarded<'a, CapString>> {
    // Inner `#![blaze::trust(..)]` is crate-level only and does not discharge local unsafe sites.
    if tree.first_child_of_kind(attr, SyntaxKind::BANG).is_some() {
        return None;
    }
    let meta = tree.first_child_of_kind(attr, SyntaxKind::TOKEN_TREE_META)?;
    let path = tree.first_child_of_kind(meta, SyntaxKind::PATH)?;
    let mut path_text = guard(CapString::new(), alloc);
    tree.collect_text(path, &mut path_text, 0);
    if path_text.0.as_str() != "blaze::trust" {
        return None;
    }
    let tt = tree.first_child_of_kind(meta, SyntaxKind::TOKEN_TREE)?;
    let mut toks: Scratch<'_, (SyntaxKind, &str)> = with alloc = alloc { Scratch::new() };
    for ch in tree.children(tt) {
        let Some(nd) = tree.get(ch) else { continue };
        if matches!(nd.kind, SyntaxKind::L_PAREN | SyntaxKind::R_PAREN) {
            continue;
        }
        with alloc = alloc { toks.push((nd.kind, nd.text)) };
    }
    let slice = toks.as_slice();
    let mut j = 0usize;
    let mut has_unsafe = false;
    let mut reason_str: Option<&str> = None;
    while j < slice.len() {
        let (k, text) = slice[j];
        if (k == SyntaxKind::UNSAFE_KW || (k == SyntaxKind::IDENT && text == "unsafe")) && !has_unsafe {
            has_unsafe = true;
            j += 1;
        } else if k == SyntaxKind::IDENT && text == "reason" && reason_str.is_none() {
            let Some(&(SyntaxKind::EQ, _)) = slice.get(j + 1) else {
                return None;
            };
            let Some(&(val_k, val_text)) = slice.get(j + 2) else {
                return None;
            };
            if val_k != SyntaxKind::STRING {
                return None;
            }
            let inner = unquote_rust_str(val_text)?.trim();
            if inner.is_empty() {
                return None;
            }
            reason_str = Some(inner);
            j += 3;
        } else {
            return None;
        }
        if j < slice.len() {
            if slice[j].0 == SyntaxKind::COMMA {
                j += 1;
            } else {
                return None;
            }
        }
    }
    if has_unsafe {
        reason_str.map(|r| copy_text(r, alloc))
    } else {
        None
    }
}

/// Checks whether an `ATTR` node is a canonical outer `#[blaze::trust(unsafe, reason = "<non-empty>")]`.
fn is_blaze_trust_attr(tree: &CstTree<'_, '_>, attr: u32, alloc: Alloc<'_>) -> bool {
    extract_blaze_trust_reason(tree, attr, alloc).is_some()
}

/// Checks whether an `ATTR` node enables `#![deny(blaze::implicit_overflow)]` / `forbid`.
fn is_deny_implicit_overflow_attr(tree: &CstTree<'_, '_>, attr: u32, alloc: Alloc<'_>) -> bool {
    let mut text = guard(CapString::new(), alloc);
    tree.collect_text(attr, &mut text, 0);
    let s = text.0.as_str();
    let is_deny = s.starts_with("#![deny(")
        || s.starts_with("#![forbid(")
        || s.starts_with("#[deny(")
        || s.starts_with("#[forbid(");
    is_deny && s.contains("blaze::implicit_overflow")
}

/// Checks whether an `ATTR` node enables `#![feature(...blaze_verify...)]`.
fn is_feature_blaze_verify_attr(tree: &CstTree<'_, '_>, attr: u32, alloc: Alloc<'_>) -> bool {
    let mut text = guard(CapString::new(), alloc);
    tree.collect_text(attr, &mut text, 0);
    let s = text.0.as_str();
    s.starts_with("#![feature(") && s.contains("blaze_verify")
}

/// If `attr` is `#[blaze::proof(<pred>)]`, returns the exact source slice `<pred>`.
fn extract_blaze_proof_pred<'s>(
    tree: &CstTree<'s, '_>,
    attr: u32,
    alloc: Alloc<'_>,
) -> Option<&'s str> {
    let meta = tree.first_child_of_kind(attr, SyntaxKind::TOKEN_TREE_META)?;
    let path = tree.first_child_of_kind(meta, SyntaxKind::PATH)?;
    let mut path_text = guard(CapString::new(), alloc);
    tree.collect_text(path, &mut path_text, 0);
    if path_text.0.as_str() != "blaze::proof" {
        return None;
    }
    let tt = tree.first_child_of_kind(meta, SyntaxKind::TOKEN_TREE)?;
    let mut first_end: Option<usize> = None;
    let mut last_start: Option<usize> = None;
    for ch in tree.children(tt) {
        let Some(nd) = tree.get(ch) else { continue };
        if first_end.is_none() {
            first_end = usize::try_from(nd.end).ok();
        }
        last_start = usize::try_from(nd.start).ok();
    }
    let (Some(start), Some(end)) = (first_end, last_start) else {
        return None;
    };
    if start >= end {
        return None;
    }
    tree.source.get(start..end).map(str::trim)
}

/// Parses a Rust primitive (or pattern/refinement-wrapped primitive) type node into `CicTy`.
fn lower_type<'a>(
    tree: &CstTree<'_, '_>,
    ty_node: u32,
    alloc: Alloc<'a>,
) -> Result<CicTy, Guarded<'a, CapString>> {
    let Some(node) = tree.get(ty_node) else {
        return Err(copy_text("missing type node", alloc));
    };
    match node.kind {
        SyntaxKind::PATTERN_TYPE => {
            let base = tree
                .children(ty_node)
                .find(|&c| tree.get(c).is_some_and(|n| is_type_kind(n.kind)))
                .ok_or_else(|| copy_text("pattern type missing base type", alloc))?;
            lower_type(tree, base, alloc)
        }
        SyntaxKind::TUPLE_TYPE => {
            let has_inner_ty = tree.children(ty_node).any(|c| {
                tree.get(c).is_some_and(|n| {
                    !matches!(
                        n.kind,
                        SyntaxKind::L_PAREN | SyntaxKind::R_PAREN | SyntaxKind::COMMA
                    )
                })
            });
            if !has_inner_ty {
                Ok(CicTy::Unit)
            } else {
                let mut msg = copy_text("unsupported tuple type `", alloc);
                tree.collect_text(ty_node, &mut msg, 0);
                with alloc = msg.1 { msg.0.push('`') };
                Err(msg)
            }
        }
        SyntaxKind::PATH_TYPE => {
            let mut text = guard(CapString::new(), alloc);
            tree.collect_text(ty_node, &mut text, 0);
            match text.0.as_str() {
                "bool" => Ok(CicTy::Bool),
                "u8" => Ok(CicTy::Uint(8)),
                "u16" => Ok(CicTy::Uint(16)),
                "u32" => Ok(CicTy::Uint(32)),
                "u64" | "usize" => Ok(CicTy::Uint(64)),
                "i8" => Ok(CicTy::Int(8)),
                "i16" => Ok(CicTy::Int(16)),
                "i32" => Ok(CicTy::Int(32)),
                "i64" | "isize" => Ok(CicTy::Int(64)),
                other => {
                    let mut msg = copy_text("unsupported type `", alloc);
                    with alloc = msg.1 { msg.0.push_str(other) };
                    with alloc = msg.1 { msg.0.push('`') };
                    Err(msg)
                }
            }
        }
        other => {
            let mut msg = guard(CapString::new(), alloc);
            with alloc = msg.1 { format_into(&mut msg.0, format_args!("unsupported type syntax `{other:?}`")); }
            Err(msg)
        }
    }
}

/// Returns `true` if `kind` is a type AST node.
fn is_type_kind(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        SyntaxKind::PATH_TYPE
            | SyntaxKind::TUPLE_TYPE
            | SyntaxKind::ARRAY_TYPE
            | SyntaxKind::SLICE_TYPE
            | SyntaxKind::REF_TYPE
            | SyntaxKind::PTR_TYPE
            | SyntaxKind::FN_PTR_TYPE
            | SyntaxKind::NEVER_TYPE
            | SyntaxKind::INFER_TYPE
            | SyntaxKind::PAREN_TYPE
            | SyntaxKind::IMPL_TRAIT_TYPE
            | SyntaxKind::DYN_TRAIT_TYPE
            | SyntaxKind::PATTERN_TYPE
            | SyntaxKind::UNION_TYPE
            | SyntaxKind::RECORD_TYPE
    )
}

/// Returns `true` if `kind` is an expression AST node.
fn is_expr_kind(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        SyntaxKind::LITERAL
            | SyntaxKind::PATH_EXPR
            | SyntaxKind::BIN_EXPR
            | SyntaxKind::PREFIX_EXPR
            | SyntaxKind::PAREN_EXPR
            | SyntaxKind::IF_EXPR
            | SyntaxKind::BLOCK_EXPR
            | SyntaxKind::RETURN_EXPR
            | SyntaxKind::CALL_EXPR
            | SyntaxKind::METHOD_CALL_EXPR
            | SyntaxKind::FIELD_EXPR
            | SyntaxKind::INDEX_EXPR
            | SyntaxKind::CAST_EXPR
            | SyntaxKind::REF_EXPR
            | SyntaxKind::TUPLE_EXPR
            | SyntaxKind::ARRAY_EXPR
            | SyntaxKind::RECORD_EXPR
            | SyntaxKind::RANGE_EXPR
            | SyntaxKind::CLOSURE_EXPR
            | SyntaxKind::MATCH_EXPR
            | SyntaxKind::LOOP_EXPR
            | SyntaxKind::WHILE_EXPR
            | SyntaxKind::FOR_EXPR
            | SyntaxKind::BREAK_EXPR
            | SyntaxKind::CONTINUE_EXPR
            | SyntaxKind::TRY_EXPR
            | SyntaxKind::AWAIT_EXPR
            | SyntaxKind::MACRO_EXPR
            | SyntaxKind::UNDERSCORE_EXPR
            | SyntaxKind::LET_EXPR
    )
}

/// Binding of `self` inside an inline refinement or `PATTERN_TYPE` predicate.
#[derive(Clone, Copy)]
enum SelfBinding {
    Param(u32, CicTy),
    Result(CicTy),
}

/// Stateful expression lowerer from `CstTree` into `CicFn`.
struct ExprLowerer<'t, 's, 'a> {
    tree: &'t CstTree<'s, 'a>,
    cic_fn: CicFn<'s>,
    params: Scratch<'a, (&'s str, u32, CicTy)>,
    locals: Scratch<'a, (&'s str, CicExprId, CicTy)>,
    ret_name: Option<&'s str>,
    ret_ty: CicTy,
    self_binding: Option<SelfBinding>,
    default_signed: bool,
    alloc: Alloc<'a>,
}

impl<'t, 's, 'a> ExprLowerer<'t, 's, 'a> {
    fn lower_expr(
        &mut self,
        node_id: u32,
        allow_result: bool,
        prefer_signed: bool,
        depth: u32,
    ) -> Result<(CicExprId, CicTy), Guarded<'a, CapString>> {
        if depth >= MAX_EXPR_DEPTH {
            return Err(copy_text("expression nesting exceeds maximum depth (128)", self.alloc));
        }
        let Some(node) = self.tree.get(node_id) else {
            return Err(copy_text("missing expression node", self.alloc));
        };
        match node.kind {
            SyntaxKind::PAREN_EXPR => {
                let inner = self
                    .tree
                    .children(node_id)
                    .find(|&c| self.tree.get(c).is_some_and(|n| is_expr_kind(n.kind)))
                    .ok_or_else(|| {
                        copy_text("empty parenthesized expression", self.alloc)
                    })?;
                self.lower_expr(inner, allow_result, prefer_signed, depth + 1)
            }
            SyntaxKind::LITERAL => self.lower_literal(node_id, prefer_signed),
            SyntaxKind::PATH_EXPR => self.lower_path_expr(node_id, allow_result),
            SyntaxKind::PREFIX_EXPR => {
                self.lower_prefix_expr(node_id, allow_result, prefer_signed, depth + 1)
            }
            SyntaxKind::BIN_EXPR => {
                self.lower_bin_expr(node_id, allow_result, prefer_signed, depth + 1)
            }
            SyntaxKind::IF_EXPR => {
                self.lower_if_expr(node_id, allow_result, prefer_signed, depth + 1)
            }
            SyntaxKind::BLOCK_EXPR => {
                self.lower_block_expr(node_id, allow_result, prefer_signed, depth + 1)
            }
            SyntaxKind::RETURN_EXPR => {
                let inner = self
                    .tree
                    .children(node_id)
                    .find(|&c| self.tree.get(c).is_some_and(|n| is_expr_kind(n.kind)))
                    .ok_or_else(|| {
                        copy_text("bare `return` without value is unsupported in theorem/contract", self.alloc)
                    })?;
                self.lower_expr(inner, allow_result, prefer_signed, depth + 1)
            }
            other => {
                let mut msg = guard(CapString::new(), self.alloc);
                with alloc = msg.1 { format_into(&mut msg.0, format_args!("unsupported expression `{other:?}` in theorem/contract")); }
                Err(msg)
            }
        }
    }

    fn lower_literal(
        &mut self,
        node_id: u32,
        prefer_signed: bool,
    ) -> Result<(CicExprId, CicTy), Guarded<'a, CapString>> {
        let tok_id = self
            .tree
            .children(node_id)
            .next()
            .ok_or_else(|| copy_text("empty literal node", self.alloc))?;
        let tok = self
            .tree
            .get(tok_id)
            .ok_or_else(|| copy_text("missing literal token", self.alloc))?;
        match tok.kind {
            SyntaxKind::TRUE_KW => {
                let id = self.cic_fn.push_expr(CicExpr::BoolLit(true));
                Ok((id, CicTy::Bool))
            }
            SyntaxKind::FALSE_KW => {
                let id = self.cic_fn.push_expr(CicExpr::BoolLit(false));
                Ok((id, CicTy::Bool))
            }
            SyntaxKind::INT_NUMBER => {
                let (val, suffix_ty) = parse_int_literal(tok.text, self.alloc)?;
                match suffix_ty {
                    Some(CicTy::Int(bits)) => {
                        let id = self.cic_fn.push_expr(CicExpr::IntLit(i128::from(val)));
                        Ok((id, CicTy::Int(bits)))
                    }
                    Some(CicTy::Uint(bits)) => {
                        let id = self.cic_fn.push_expr(CicExpr::UintLit(val));
                        Ok((id, CicTy::Uint(bits)))
                    }
                    _ if prefer_signed => {
                        let id = self.cic_fn.push_expr(CicExpr::IntLit(i128::from(val)));
                        Ok((id, CicTy::Int(64)))
                    }
                    _ => {
                        let id = self.cic_fn.push_expr(CicExpr::UintLit(val));
                        Ok((id, CicTy::Uint(64)))
                    }
                }
            }
            other => {
                let mut msg = guard(CapString::new(), self.alloc);
                with alloc = msg.1 { format_into(&mut msg.0, format_args!("unsupported literal `{other:?}` (`{}`)", tok.text)); }
                Err(msg)
            }
        }
    }

    fn lower_path_expr(
        &mut self,
        node_id: u32,
        allow_result: bool,
    ) -> Result<(CicExprId, CicTy), Guarded<'a, CapString>> {
        let mut full = guard(CapString::new(), self.alloc);
        self.tree.collect_text(node_id, &mut full, 0);
        if full.0.as_str().contains("::") {
            let mut msg = copy_text("unsupported path expression `", self.alloc);
            with alloc = msg.1 { msg.0.push_str(full.0.as_str()) };
            with alloc = msg.1 { msg.0.push('`') };
            return Err(msg);
        }
        let name = full.0.as_str();
        if name == "self"
            && let Some(binding) = self.self_binding
        {
            return match binding {
                SelfBinding::Param(idx, ty) => {
                    let id = self.cic_fn.push_expr(CicExpr::Param(idx));
                    Ok((id, ty))
                }
                SelfBinding::Result(ty) => {
                    let id = self.cic_fn.push_expr(CicExpr::Result);
                    Ok((id, ty))
                }
            };
        }
        // Check innermost local binding first (returns existing DAG CicExprId directly).
        for &(loc_name, id, ty) in self.locals.as_slice().iter().rev() {
            if loc_name == name {
                return Ok((id, ty));
            }
        }
        if allow_result && self.ret_name == Some(name) {
            let id = self.cic_fn.push_expr(CicExpr::Result);
            return Ok((id, self.ret_ty));
        }
        for &(param_name, idx, ty) in self.params.as_slice() {
            if param_name == name {
                let id = self.cic_fn.push_expr(CicExpr::Param(idx));
                return Ok((id, ty));
            }
        }
        let mut msg = copy_text("unresolved identifier `", self.alloc);
        with alloc = msg.1 { msg.0.push_str(name) };
        with alloc = msg.1 { msg.0.push_str("` in theorem/contract") };
        Err(msg)
    }

    fn lower_prefix_expr(
        &mut self,
        node_id: u32,
        allow_result: bool,
        prefer_signed: bool,
        depth: u32,
    ) -> Result<(CicExprId, CicTy), Guarded<'a, CapString>> {
        let mut op_kind = None;
        let mut arg_node = None;
        for c in self.tree.children(node_id) {
            let Some(n) = self.tree.get(c) else { continue };
            if op_kind.is_none()
                && matches!(
                    n.kind,
                    SyntaxKind::BANG | SyntaxKind::MINUS | SyntaxKind::STAR | SyntaxKind::AMP
                )
            {
                op_kind = Some(n.kind);
            } else if is_expr_kind(n.kind) {
                arg_node = Some(c);
            }
        }
        let op_kind = op_kind.ok_or_else(|| {
            copy_text("unsupported prefix operator in theorem/contract", self.alloc)
        })?;
        let arg_node = arg_node.ok_or_else(|| {
            copy_text("missing operand in prefix expression", self.alloc)
        })?;

        // Special-case negative integer literal `-42` directly into `CicExpr::IntLit(-42)`.
        if op_kind == SyntaxKind::MINUS
            && self
                .tree
                .get(arg_node)
                .is_some_and(|n| n.kind == SyntaxKind::LITERAL)
            && let Some(tok_id) = self.tree.children(arg_node).next()
            && let Some(tok) = self.tree.get(tok_id)
            && tok.kind == SyntaxKind::INT_NUMBER
        {
            let (val, suffix_ty) = parse_int_literal(tok.text, self.alloc)?;
            let ty = match suffix_ty {
                Some(CicTy::Int(bits)) => CicTy::Int(bits),
                _ => CicTy::Int(64),
            };
            let id = self.cic_fn.push_expr(CicExpr::IntLit(-i128::from(val)));
            return Ok((id, ty));
        }

        let (arg_id, arg_ty) = self.lower_expr(
            arg_node,
            allow_result,
            if op_kind == SyntaxKind::MINUS {
                true
            } else {
                prefer_signed
            },
            depth + 1,
        )?;
        match op_kind {
            SyntaxKind::BANG => {
                let op = if arg_ty == CicTy::Bool {
                    CicUnOp::Not
                } else {
                    CicUnOp::BitNot
                };
                let id = self.cic_fn.push_expr(CicExpr::UnOp { op, arg: arg_id });
                Ok((id, arg_ty))
            }
            SyntaxKind::MINUS => {
                let id = self.cic_fn.push_expr(CicExpr::UnOp {
                    op: CicUnOp::Neg,
                    arg: arg_id,
                });
                Ok((id, arg_ty))
            }
            other => {
                let mut msg = guard(CapString::new(), self.alloc);
                with alloc = msg.1 { format_into(&mut msg.0, format_args!("unsupported unary operator `{other:?}`")); }
                Err(msg)
            }
        }
    }

    fn lower_bin_expr(
        &mut self,
        node_id: u32,
        allow_result: bool,
        prefer_signed: bool,
        depth: u32,
    ) -> Result<(CicExprId, CicTy), Guarded<'a, CapString>> {
        let mut lhs_node = None;
        let mut rhs_node = None;
        let mut op_tok = None;
        for c in self.tree.children(node_id) {
            let Some(n) = self.tree.get(c) else { continue };
            if is_expr_kind(n.kind) {
                if lhs_node.is_none() {
                    lhs_node = Some(c);
                } else {
                    rhs_node = Some(c);
                }
            } else if op_tok.is_none() && !n.text.is_empty() {
                op_tok = Some((n.kind, n.text));
            }
        }
        let (Some(lhs_node), Some((op_kind, op_text)), Some(rhs_node)) =
            (lhs_node, op_tok, rhs_node)
        else {
            return Err(copy_text("malformed binary expression in theorem/contract", self.alloc));
        };

        let op = match op_kind {
            SyntaxKind::PLUS => CicBinOp::Add,
            SyntaxKind::MINUS => CicBinOp::Sub,
            SyntaxKind::STAR => CicBinOp::Mul,
            SyntaxKind::SLASH => CicBinOp::Div,
            SyntaxKind::PERCENT => CicBinOp::Rem,
            SyntaxKind::AMP => CicBinOp::BitAnd,
            SyntaxKind::PIPE => CicBinOp::BitOr,
            SyntaxKind::CARET => CicBinOp::BitXor,
            SyntaxKind::SHL => CicBinOp::Shl,
            SyntaxKind::SHR => CicBinOp::Shr,
            SyntaxKind::EQ2 => CicBinOp::Eq,
            SyntaxKind::NEQ => CicBinOp::Ne,
            SyntaxKind::L_ANGLE => CicBinOp::Lt,
            SyntaxKind::LTEQ => CicBinOp::Le,
            SyntaxKind::R_ANGLE => CicBinOp::Gt,
            SyntaxKind::GTEQ => CicBinOp::Ge,
            SyntaxKind::AMP2 => CicBinOp::And,
            SyntaxKind::PIPE2 => CicBinOp::Or,
            _ => {
                let mut msg = copy_text("unsupported binary operator `", self.alloc);
                with alloc = msg.1 { msg.0.push_str(op_text) };
                with alloc = msg.1 { msg.0.push('`') };
                return Err(msg);
            }
        };

        // Propagate signedness from non-literal operand to unsuffixed literal sibling.
        let lhs_is_lit = self
            .tree
            .get(lhs_node)
            .is_some_and(|n| n.kind == SyntaxKind::LITERAL);
        let rhs_is_lit = self
            .tree
            .get(rhs_node)
            .is_some_and(|n| n.kind == SyntaxKind::LITERAL);

        let (lhs_id, lhs_ty, rhs_id, rhs_ty) = if lhs_is_lit && !rhs_is_lit {
            let (r_id, r_ty) = self.lower_expr(rhs_node, allow_result, prefer_signed, depth + 1)?;
            let signed_hint = matches!(r_ty, CicTy::Int(_));
            let (l_id, l_ty) = self.lower_expr(lhs_node, allow_result, signed_hint, depth + 1)?;
            (l_id, l_ty, r_id, r_ty)
        } else {
            let (l_id, l_ty) = self.lower_expr(lhs_node, allow_result, prefer_signed, depth + 1)?;
            let signed_hint = match l_ty {
                CicTy::Int(_) => true,
                CicTy::Uint(_) => false,
                _ => prefer_signed,
            };
            let (r_id, r_ty) = self.lower_expr(rhs_node, allow_result, signed_hint, depth + 1)?;
            (l_id, l_ty, r_id, r_ty)
        };

        let result_ty = match op {
            CicBinOp::Eq
            | CicBinOp::Ne
            | CicBinOp::Lt
            | CicBinOp::Le
            | CicBinOp::Gt
            | CicBinOp::Ge
            | CicBinOp::And
            | CicBinOp::Or
            | CicBinOp::Implies => CicTy::Bool,
            _ => {
                if matches!(lhs_ty, CicTy::Int(_) | CicTy::Uint(_)) {
                    lhs_ty
                } else {
                    rhs_ty
                }
            }
        };

        let id = self.cic_fn.push_expr(CicExpr::BinOp {
            op,
            lhs: lhs_id,
            rhs: rhs_id,
        });
        Ok((id, result_ty))
    }

    fn lower_if_expr(
        &mut self,
        node_id: u32,
        allow_result: bool,
        prefer_signed: bool,
        depth: u32,
    ) -> Result<(CicExprId, CicTy), Guarded<'a, CapString>> {
        let mut exprs = [NO_NODE; 3];
        let mut count = 0usize;
        for c in self.tree.children(node_id) {
            if self.tree.get(c).is_some_and(|n| is_expr_kind(n.kind)) {
                if count < 3 {
                    exprs[count] = c;
                }
                count += 1;
            }
        }
        if count != 3 {
            return Err(copy_text("`if` expression without `else` branch is unsupported in theorem/contract", self.alloc));
        }
        let (cond, _) = self.lower_expr(exprs[0], allow_result, self.default_signed, depth + 1)?;
        let (then_val, then_ty) =
            self.lower_expr(exprs[1], allow_result, prefer_signed, depth + 1)?;
        let (else_val, _) = self.lower_expr(exprs[2], allow_result, prefer_signed, depth + 1)?;
        let id = self.cic_fn.push_expr(CicExpr::Select {
            cond,
            then_val,
            else_val,
        });
        Ok((id, then_ty))
    }

    fn lower_block_expr(
        &mut self,
        node_id: u32,
        allow_result: bool,
        prefer_signed: bool,
        depth: u32,
    ) -> Result<(CicExprId, CicTy), Guarded<'a, CapString>> {
        for c in self.tree.children(node_id) {
            if let Some(n) = self.tree.get(c)
                && matches!(
                    n.kind,
                    SyntaxKind::UNSAFE_KW
                        | SyntaxKind::ASYNC_KW
                        | SyntaxKind::CONST_KW
                        | SyntaxKind::GEN_KW
                )
            {
                let mut msg = guard(CapString::new(), self.alloc);
                with alloc = msg.1 { format_into(&mut msg.0, format_args!("unsupported `{}` block in theorem/contract", n.text)); }
                return Err(msg);
            }
        }
        let stmt_list = self
            .tree
            .first_child_of_kind(node_id, SyntaxKind::STMT_LIST)
            .ok_or_else(|| copy_text("block missing statement list", self.alloc))?;

        let saved_locals = self.locals.len();
        let mut tail: Option<(CicExprId, CicTy)> = None;

        for c in self.tree.children(stmt_list) {
            let Some(n) = self.tree.get(c) else { continue };
            match n.kind {
                SyntaxKind::L_CURLY | SyntaxKind::R_CURLY | SyntaxKind::SEMICOLON => {}
                SyntaxKind::LET_STMT => {
                    if let Err(err) = self.lower_let_stmt(c, allow_result, depth + 1) {
                        self.locals.truncate(saved_locals);
                        return Err(err);
                    }
                }
                SyntaxKind::EXPR_STMT => {
                    // Accept a terminal `return expr;` statement; refuse general side-effect stmts.
                    let ret_child = self.tree.first_child_of_kind(c, SyntaxKind::RETURN_EXPR);
                    if let Some(ret_node) = ret_child {
                        match self.lower_expr(ret_node, allow_result, prefer_signed, depth + 1) {
                            Ok(val) => tail = Some(val),
                            Err(err) => {
                                self.locals.truncate(saved_locals);
                                return Err(err);
                            }
                        }
                    } else {
                        self.locals.truncate(saved_locals);
                        return Err(copy_text("unsupported statement expression in theorem/contract block", self.alloc));
                    }
                }
                kind if is_expr_kind(kind) => {
                    match self.lower_expr(c, allow_result, prefer_signed, depth + 1) {
                        Ok(val) => tail = Some(val),
                        Err(err) => {
                            self.locals.truncate(saved_locals);
                            return Err(err);
                        }
                    }
                }
                other => {
                    self.locals.truncate(saved_locals);
                    let mut msg = guard(CapString::new(), self.alloc);
                    with alloc = msg.1 { format_into(&mut msg.0, format_args!("unsupported item/statement `{other:?}` in block")); }
                    return Err(msg);
                }
            }
        }

        self.locals.truncate(saved_locals);
        tail.ok_or_else(|| {
            copy_text("function/block body has no return expression", self.alloc)
        })
    }

    fn lower_let_stmt(
        &mut self,
        let_node: u32,
        allow_result: bool,
        depth: u32,
    ) -> Result<(), Guarded<'a, CapString>> {
        if self
            .tree
            .first_child_of_kind(let_node, SyntaxKind::LET_ELSE)
            .is_some()
        {
            return Err(copy_text("unsupported `let ... else` statement in theorem/contract", self.alloc));
        }

        let mut binding_name: Option<&'s str> = None;
        let mut annotated_ty: Option<CicTy> = None;
        let mut saw_eq = false;
        let mut init_node: Option<u32> = None;

        for c in self.tree.children(let_node) {
            let Some(n) = self.tree.get(c) else { continue };
            match n.kind {
                SyntaxKind::IDENT_PAT if !saw_eq => {
                    binding_name = self.tree.find_token(c, SyntaxKind::IDENT, 0);
                }
                SyntaxKind::WILDCARD_PAT if !saw_eq => {
                    binding_name = Some("_");
                }
                SyntaxKind::EQ => {
                    saw_eq = true;
                }
                kind if !saw_eq && is_type_kind(kind) => {
                    annotated_ty = Some(lower_type(self.tree, c, self.alloc)?);
                }
                kind if saw_eq && is_expr_kind(kind) => {
                    init_node = Some(c);
                }
                _ => {}
            }
        }

        let name = binding_name.ok_or_else(|| {
            copy_text("unsupported `let` pattern in theorem/contract (expected identifier)", self.alloc)
        })?;
        let init = init_node.ok_or_else(|| {
            copy_text("uninitialized `let` binding is unsupported in theorem/contract", self.alloc)
        })?;
        let prefer_signed = match annotated_ty {
            Some(CicTy::Int(_)) => true,
            Some(CicTy::Uint(_)) => false,
            _ => self.default_signed,
        };
        let (init_id, inferred_ty) =
            self.lower_expr(init, allow_result, prefer_signed, depth + 1)?;
        let ty = annotated_ty.unwrap_or(inferred_ty);
        if name != "_" {
            with alloc = self.alloc { self.locals.push((name, init_id, ty)) };
        }
        Ok(())
    }

    /// Lowers a `PATTERN_TYPE` (`T is where <expr>` or `T is lo..` / `T is lo..=hi` / `T is k`)
    /// into a boolean `CicExprId` over `binding` (`self` or named parameter/result).
    fn lower_pattern_type_refinement(
        &mut self,
        pat_ty_node: u32,
        binding: SelfBinding,
        allow_result: bool,
    ) -> Result<Option<CicExprId>, Guarded<'a, CapString>> {
        let Some(node) = self.tree.get(pat_ty_node) else {
            return Ok(None);
        };
        if node.kind != SyntaxKind::PATTERN_TYPE {
            return Ok(None);
        }
        let target_ty = match binding {
            SelfBinding::Param(_, ty) | SelfBinding::Result(ty) => ty,
        };
        let prefer_signed = matches!(target_ty, CicTy::Int(_));
        let prev_self = self.self_binding;
        self.self_binding = Some(binding);

        let mut saw_is = false;
        let mut saw_where = false;

        for c in self.tree.children(pat_ty_node) {
            let Some(n) = self.tree.get(c) else { continue };
            if !saw_is {
                if n.kind == SyntaxKind::IS_KW {
                    saw_is = true;
                }
                continue;
            }
            if n.kind == SyntaxKind::WHERE_KW {
                saw_where = true;
                continue;
            }
            if saw_where {
                if is_expr_kind(n.kind) {
                    let res = self.lower_expr(c, allow_result, prefer_signed, 0);
                    self.self_binding = prev_self;
                    return res.map(|(id, _)| Some(id));
                }
                continue;
            }
            match n.kind {
                SyntaxKind::RANGE_PAT
                | SyntaxKind::LITERAL_PAT
                | SyntaxKind::OR_PAT
                | SyntaxKind::PAREN_PAT => {
                    let target_expr = match binding {
                        SelfBinding::Param(idx, _) => self.cic_fn.push_expr(CicExpr::Param(idx)),
                        SelfBinding::Result(_) => self.cic_fn.push_expr(CicExpr::Result),
                    };
                    let res = self.lower_pat_pred(c, target_expr, prefer_signed, 0);
                    self.self_binding = prev_self;
                    return res.map(Some);
                }
                _ => {}
            }
        }

        self.self_binding = prev_self;
        Ok(None)
    }

    fn lower_lit_pat_expr(
        &mut self,
        pat_node: u32,
        prefer_signed: bool,
    ) -> Result<CicExprId, Guarded<'a, CapString>> {
        let mut negated = false;
        let mut lit_node: Option<u32> = None;
        for c in self.tree.children(pat_node) {
            let Some(n) = self.tree.get(c) else { continue };
            if n.kind == SyntaxKind::MINUS {
                negated = true;
            } else if n.kind == SyntaxKind::LITERAL {
                lit_node = Some(c);
            }
        }
        let lit_node = lit_node.ok_or_else(|| {
            copy_text("unsupported pattern bound in refinement type", self.alloc)
        })?;
        let tok_id = self
            .tree
            .children(lit_node)
            .next()
            .ok_or_else(|| copy_text("empty literal in pattern type", self.alloc))?;
        let tok = self
            .tree
            .get(tok_id)
            .ok_or_else(|| copy_text("missing literal token in pattern type", self.alloc))?;
        if tok.kind != SyntaxKind::INT_NUMBER {
            return Err(copy_text("non-integer literal in pattern type refinement", self.alloc));
        }
        let (val, suffix_ty) = parse_int_literal(tok.text, self.alloc)?;
        if negated {
            Ok(self.cic_fn.push_expr(CicExpr::IntLit(-i128::from(val))))
        } else if prefer_signed || matches!(suffix_ty, Some(CicTy::Int(_))) {
            Ok(self.cic_fn.push_expr(CicExpr::IntLit(i128::from(val))))
        } else {
            Ok(self.cic_fn.push_expr(CicExpr::UintLit(val)))
        }
    }

    fn lower_pat_pred(
        &mut self,
        pat_node: u32,
        target: CicExprId,
        prefer_signed: bool,
        depth: u32,
    ) -> Result<CicExprId, Guarded<'a, CapString>> {
        if depth >= MAX_EXPR_DEPTH {
            return Err(copy_text("pattern type nesting exceeds maximum depth", self.alloc));
        }
        let Some(node) = self.tree.get(pat_node) else {
            return Err(copy_text("missing pattern node", self.alloc));
        };
        match node.kind {
            SyntaxKind::PAREN_PAT => {
                for c in self.tree.children(pat_node) {
                    if let Some(n) = self.tree.get(c)
                        && matches!(
                            n.kind,
                            SyntaxKind::RANGE_PAT
                                | SyntaxKind::LITERAL_PAT
                                | SyntaxKind::OR_PAT
                                | SyntaxKind::PAREN_PAT
                        )
                    {
                        return self.lower_pat_pred(c, target, prefer_signed, depth + 1);
                    }
                }
                Err(copy_text("empty parenthesized pattern type", self.alloc))
            }
            SyntaxKind::OR_PAT => {
                let mut acc: Option<CicExprId> = None;
                for c in self.tree.children(pat_node) {
                    if let Some(n) = self.tree.get(c)
                        && matches!(
                            n.kind,
                            SyntaxKind::RANGE_PAT
                                | SyntaxKind::LITERAL_PAT
                                | SyntaxKind::OR_PAT
                                | SyntaxKind::PAREN_PAT
                        )
                    {
                        let p = self.lower_pat_pred(c, target, prefer_signed, depth + 1)?;
                        acc = Some(match acc {
                            Some(prev) => self.cic_fn.push_expr(CicExpr::BinOp {
                                op: CicBinOp::Or,
                                lhs: prev,
                                rhs: p,
                            }),
                            None => p,
                        });
                    }
                }
                acc.ok_or_else(|| copy_text("empty or-pattern in pattern type", self.alloc))
            }
            SyntaxKind::LITERAL_PAT => {
                let lit = self.lower_lit_pat_expr(pat_node, prefer_signed)?;
                Ok(self.cic_fn.push_expr(CicExpr::BinOp {
                    op: CicBinOp::Eq,
                    lhs: target,
                    rhs: lit,
                }))
            }
            SyntaxKind::RANGE_PAT => {
                let mut lo_node: Option<u32> = None;
                let mut hi_node: Option<u32> = None;
                let mut op_kind: Option<SyntaxKind> = None;
                for c in self.tree.children(pat_node) {
                    let Some(n) = self.tree.get(c) else { continue };
                    match n.kind {
                        SyntaxKind::DOT2 | SyntaxKind::DOT2EQ | SyntaxKind::DOT3 => {
                            op_kind = Some(n.kind);
                        }
                        SyntaxKind::LITERAL_PAT => {
                            if op_kind.is_none() {
                                lo_node = Some(c);
                            } else {
                                hi_node = Some(c);
                            }
                        }
                        _ => {}
                    }
                }
                let mut acc: Option<CicExprId> = None;
                if let Some(lo_n) = lo_node {
                    let lo_e = self.lower_lit_pat_expr(lo_n, prefer_signed)?;
                    let ge = self.cic_fn.push_expr(CicExpr::BinOp {
                        op: CicBinOp::Ge,
                        lhs: target,
                        rhs: lo_e,
                    });
                    acc = Some(ge);
                }
                if let Some(hi_n) = hi_node {
                    let hi_e = self.lower_lit_pat_expr(hi_n, prefer_signed)?;
                    let cmp_op = if op_kind == Some(SyntaxKind::DOT2) {
                        CicBinOp::Lt
                    } else {
                        CicBinOp::Le
                    };
                    let bound = self.cic_fn.push_expr(CicExpr::BinOp {
                        op: cmp_op,
                        lhs: target,
                        rhs: hi_e,
                    });
                    acc = Some(match acc {
                        Some(prev) => self.cic_fn.push_expr(CicExpr::BinOp {
                            op: CicBinOp::And,
                            lhs: prev,
                            rhs: bound,
                        }),
                        None => bound,
                    });
                }
                acc.ok_or_else(|| {
                    copy_text("empty range pattern in pattern type", self.alloc)
                })
            }
            other => {
                let mut msg = guard(CapString::new(), self.alloc);
                with alloc = msg.1 { format_into(&mut msg.0, format_args!("unsupported pattern `{other:?}` in pattern type")); }
                Err(msg)
            }
        }
    }
}

/// Parses a Rust integer literal (`42`, `1_000u32`, `0xff`, `0b1010`, `0o77`) into `(u64, Option<CicTy>)`.
fn parse_int_literal<'a>(raw: &str, alloc: Alloc<'a>) -> Result<(u64, Option<CicTy>), Guarded<'a, CapString>> {
    let mut digits = raw;
    let mut suffix_ty = None;
    for &(suf, ty) in SUFFIXES {
        if let Some(prefix) = raw.strip_suffix(suf)
            && !prefix.is_empty()
        {
            digits = prefix;
            suffix_ty = Some(ty);
            break;
        }
    }
    let (radix, body) = if let Some(rest) = digits
        .strip_prefix("0x")
        .or_else(|| digits.strip_prefix("0X"))
    {
        (16u32, rest)
    } else if let Some(rest) = digits
        .strip_prefix("0b")
        .or_else(|| digits.strip_prefix("0B"))
    {
        (2u32, rest)
    } else if let Some(rest) = digits
        .strip_prefix("0o")
        .or_else(|| digits.strip_prefix("0O"))
    {
        (8u32, rest)
    } else {
        (10u32, digits)
    };

    let mut acc = 0u64;
    let mut saw_digit = false;
    for ch in body.chars() {
        if ch == '_' {
            continue;
        }
        let Some(d) = ch.to_digit(radix) else {
            let mut msg = copy_text("invalid integer literal `", alloc);
            with alloc = msg.1 { msg.0.push_str(raw) };
            with alloc = msg.1 { msg.0.push('`') };
            return Err(msg);
        };
        saw_digit = true;
        acc = acc
            .checked_mul(u64::from(radix))
            .and_then(|v| v.checked_add(u64::from(d)))
            .ok_or_else(|| {
                let mut msg = copy_text("integer literal overflow `", alloc);
                with alloc = msg.1 { msg.0.push_str(raw) };
                with alloc = msg.1 { msg.0.push('`') };
                msg
            })?;
    }
    if !saw_digit {
        let mut msg = copy_text("empty integer literal `", alloc);
        with alloc = msg.1 { msg.0.push_str(raw) };
        with alloc = msg.1 { msg.0.push('`') };
        return Err(msg);
    }
    Ok((acc, suffix_ty))
}

/// Extracted parameter metadata from a `FN`'s `PARAM_LIST`.
struct ParamInfo {
    idx: u32,
    ty: CicTy,
    param_node: u32,
    ty_node: u32,
}

/// Lowers one discovered `FN` CST node into a `CicFn` (including inline `where` and
/// `PATTERN_TYPE` refinements on parameters and return types).
///
/// When `skip_body` is `true`, inserts a dummy literal body (`0`) so `#[blaze::synthesize]`
/// specs with `todo!()` bodies lower cleanly.
fn lower_fn_node_with_options<'s, 'a>(
    tree: &CstTree<'s, 'a>,
    fn_node: u32,
    fn_name: &str,
    is_theorem: bool,
    skip_body: bool,
    alloc: Alloc<'a>,
    cic_alloc: Alloc<'s>,
) -> (ObligationKind, Result<CicFn<'s>, Guarded<'a, CapString>>) {
    let kind = if is_theorem {
        ObligationKind::Theorem
    } else {
        ObligationKind::Contract
    };

    // 1. Return type, optional named return `-> (r: T)` / `-> (r: T where <expr>)`, and `PATTERN_TYPE`.
    let mut ret_ty = CicTy::Unit;
    let mut ret_name: Option<&'s str> = None;
    let mut ret_node_opt: Option<u32> = None;
    let mut ret_ty_node_opt: Option<u32> = None;
    if let Some(ret_node) = tree.first_child_of_kind(fn_node, SyntaxKind::RET_TYPE) {
        ret_node_opt = Some(ret_node);
        if let Some(pat) = tree.first_child_of_kind(ret_node, SyntaxKind::IDENT_PAT) {
            ret_name = tree.find_token(pat, SyntaxKind::IDENT, 0);
        }
        if let Some(ty_node) = tree
            .children(ret_node)
            .find(|&c| tree.get(c).is_some_and(|n| is_type_kind(n.kind)))
        {
            ret_ty_node_opt = Some(ty_node);
            match lower_type(tree, ty_node, alloc) {
                Ok(ty) => ret_ty = ty,
                Err(reason) => return (kind, Err(reason)),
            }
        }
    }

    if is_theorem && ret_ty != CicTy::Bool {
        return (
            kind,
            Err(copy_text("#[blaze::theorem] function must return `bool`", alloc)),
        );
    }

    // 2. Parameters.
    let mut cic_fn = CicFn::new_in(fn_name, ret_ty, cic_alloc);
    cic_fn.set_theorem(is_theorem);
    let mut params: Scratch<'a, (&'s str, u32, CicTy)> = with alloc = alloc { Scratch::new() };
    let mut param_infos: Scratch<'a, ParamInfo> = with alloc = alloc { Scratch::new() };
    let mut any_signed = matches!(ret_ty, CicTy::Int(_));
    let mut any_unsigned = matches!(ret_ty, CicTy::Uint(_));

    if let Some(param_list) = tree.first_child_of_kind(fn_node, SyntaxKind::PARAM_LIST) {
        for c in tree.children(param_list) {
            let Some(n) = tree.get(c) else { continue };
            match n.kind {
                SyntaxKind::SELF_PARAM => {
                    return (
                        kind,
                        Err(copy_text("unsupported `self` receiver in theorem/contract", alloc)),
                    );
                }
                SyntaxKind::PARAM => {
                    let pname = if let Some(pat) =
                        tree.first_child_of_kind(c, SyntaxKind::IDENT_PAT)
                    {
                        tree.find_token(pat, SyntaxKind::IDENT, 0)
                    } else if tree
                        .first_child_of_kind(c, SyntaxKind::WILDCARD_PAT)
                        .is_some()
                    {
                        Some("_")
                    } else {
                        None
                    };
                    let Some(pname) = pname else {
                        return (
                            kind,
                            Err(copy_text("unsupported parameter pattern in theorem/contract", alloc)),
                        );
                    };
                    let Some(ty_node) = tree
                        .children(c)
                        .find(|&ch| tree.get(ch).is_some_and(|nd| is_type_kind(nd.kind)))
                    else {
                        return (
                            kind,
                            Err(copy_text("parameter missing type annotation in theorem/contract", alloc)),
                        );
                    };
                    let pty = match lower_type(tree, ty_node, alloc) {
                        Ok(ty) => ty,
                        Err(reason) => return (kind, Err(reason)),
                    };
                    if matches!(pty, CicTy::Int(_)) {
                        any_signed = true;
                    }
                    if matches!(pty, CicTy::Uint(_)) {
                        any_unsigned = true;
                    }
                    let idx = cic_fn.add_param(pname, pty);
                    with alloc = alloc { params.push((pname, idx, pty)) };
                    with alloc = alloc { param_infos.push(ParamInfo {
                        idx,
                        ty: pty,
                        param_node: c,
                        ty_node,
                    }) };
                }
                _ => {}
            }
        }
    }

    // Refuse generics on theorems/contracts explicitly (Rule 3).
    if tree
        .first_child_of_kind(fn_node, SyntaxKind::GENERIC_PARAM_LIST)
        .is_some()
    {
        return (
            kind,
            Err(copy_text("generic type/const parameters on theorem/contract functions are not yet supported", alloc)),
        );
    }

    let default_signed = any_signed && !any_unsigned;

    let mut lowerer = ExprLowerer {
        tree,
        cic_fn,
        params,
        locals: with alloc = alloc { Scratch::new() },
        ret_name,
        ret_ty,
        self_binding: None,
        default_signed,
        alloc,
    };

    // 3a. Lower inline parameter refinements (`x: T where <expr>` and `x: T is ...`).
    for info in param_infos.as_slice() {
        let binding = SelfBinding::Param(info.idx, info.ty);
        let p_signed = matches!(info.ty, CicTy::Int(_));
        match lowerer.lower_pattern_type_refinement(info.ty_node, binding, false) {
            Ok(Some(pred_id)) => lowerer.cic_fn.add_requires(pred_id),
            Ok(None) => {}
            Err(reason) => return (kind, Err(reason)),
        }
        lowerer.self_binding = Some(binding);
        for pc in tree.children(info.param_node) {
            let Some(pn) = tree.get(pc) else { continue };
            if pn.kind != SyntaxKind::SPEC_CLAUSE {
                continue;
            }
            for expr_node in tree.children(pc) {
                if tree.get(expr_node).is_some_and(|nd| is_expr_kind(nd.kind)) {
                    match lowerer.lower_expr(expr_node, false, p_signed, 0) {
                        Ok((id, _)) => lowerer.cic_fn.add_requires(id),
                        Err(reason) => return (kind, Err(reason)),
                    }
                }
            }
        }
        lowerer.self_binding = None;
    }

    // 3b. Lower inline return refinements (`-> (r: T where <expr>)` and `-> T is ...`).
    if let Some(ret_ty_node) = ret_ty_node_opt {
        let binding = SelfBinding::Result(ret_ty);
        match lowerer.lower_pattern_type_refinement(ret_ty_node, binding, true) {
            Ok(Some(pred_id)) => lowerer.cic_fn.add_ensures(pred_id),
            Ok(None) => {}
            Err(reason) => return (kind, Err(reason)),
        }
    }
    if let Some(ret_node) = ret_node_opt {
        let r_signed = matches!(ret_ty, CicTy::Int(_));
        lowerer.self_binding = Some(SelfBinding::Result(ret_ty));
        for rc in tree.children(ret_node) {
            let Some(rn) = tree.get(rc) else { continue };
            if rn.kind != SyntaxKind::SPEC_CLAUSE {
                continue;
            }
            for expr_node in tree.children(rc) {
                if tree.get(expr_node).is_some_and(|nd| is_expr_kind(nd.kind)) {
                    match lowerer.lower_expr(expr_node, true, r_signed, 0) {
                        Ok((id, _)) => lowerer.cic_fn.add_ensures(id),
                        Err(reason) => return (kind, Err(reason)),
                    }
                }
            }
        }
        lowerer.self_binding = None;
    }

    // 3c. Lower function-level `SPEC_CLAUSE` (`requires`, `ensures`) clauses.
    for c in tree.children(fn_node) {
        let Some(n) = tree.get(c) else { continue };
        if n.kind != SyntaxKind::SPEC_CLAUSE {
            continue;
        }
        let Some(kw_id) = tree.children(c).next() else {
            continue;
        };
        let Some(kw_kind) = tree.get(kw_id).map(|k| k.kind) else {
            continue;
        };
        match kw_kind {
            SyntaxKind::REQUIRES_KW => {
                for expr_node in tree.children(c) {
                    if tree.get(expr_node).is_some_and(|nd| is_expr_kind(nd.kind)) {
                        match lowerer.lower_expr(expr_node, false, default_signed, 0) {
                            Ok((id, _)) => lowerer.cic_fn.add_requires(id),
                            Err(reason) => return (kind, Err(reason)),
                        }
                    }
                }
            }
            SyntaxKind::ENSURES_KW => {
                for expr_node in tree.children(c) {
                    if tree.get(expr_node).is_some_and(|nd| is_expr_kind(nd.kind)) {
                        match lowerer.lower_expr(expr_node, true, default_signed, 0) {
                            Ok((id, _)) => lowerer.cic_fn.add_ensures(id),
                            Err(reason) => return (kind, Err(reason)),
                        }
                    }
                }
            }
            SyntaxKind::RECOMMENDS_KW => {
                return (
                    kind,
                    Err(copy_text("unsupported spec clause `recommends` in CIC prover", alloc)),
                );
            }
            SyntaxKind::DECREASES_KW => {
                return (
                    kind,
                    Err(copy_text("unsupported spec clause `decreases` in CIC prover", alloc)),
                );
            }
            _ => {}
        }
    }

    // 4. Lower function body (`BLOCK_EXPR`) or synthesize dummy body.
    if skip_body {
        let dummy = match ret_ty {
            CicTy::Bool => lowerer.cic_fn.push_expr(CicExpr::BoolLit(false)),
            CicTy::Int(_) => lowerer.cic_fn.push_expr(CicExpr::IntLit(0)),
            _ => lowerer.cic_fn.push_expr(CicExpr::UintLit(0)),
        };
        lowerer.cic_fn.set_body(dummy);
        return (kind, Ok(lowerer.cic_fn));
    }

    let Some(body_node) = tree.first_child_of_kind(fn_node, SyntaxKind::BLOCK_EXPR) else {
        return (
            kind,
            Err(copy_text("theorem/contract function has no body", alloc)),
        );
    };
    let body_signed = match ret_ty {
        CicTy::Int(_) => true,
        CicTy::Uint(_) => false,
        _ => default_signed,
    };
    let (body_id, _) = match lowerer.lower_expr(body_node, false, body_signed, 0) {
        Ok(res) => res,
        Err(reason) => return (kind, Err(reason)),
    };
    lowerer.cic_fn.set_body(body_id);

    (kind, Ok(lowerer.cic_fn))
}

/// Returns `true` if `node` (inside a function body, excluding nested `FN` items) contains any
/// `+`, `-`, or `*` binary arithmetic expression (or unary `-`).
fn body_has_arith_ops(tree: &CstTree<'_, '_>, node: u32, depth: u32) -> bool {
    if depth >= MAX_EXPR_DEPTH {
        return false;
    }
    let Some(n) = tree.get(node) else {
        return false;
    };
    if n.kind == SyntaxKind::FN {
        return false;
    }
    if n.kind == SyntaxKind::BIN_EXPR {
        for c in tree.children(node) {
            if let Some(ch) = tree.get(c)
                && matches!(ch.kind, SyntaxKind::PLUS | SyntaxKind::MINUS | SyntaxKind::STAR)
            {
                return true;
            }
        }
    }
    for c in tree.children(node) {
        if body_has_arith_ops(tree, c, depth + 1) {
            return true;
        }
    }
    false
}

/// Returns the trimmed source slice covered by `node_id`.
fn node_source<'s>(tree: &CstTree<'s, '_>, node_id: u32) -> &'s str {
    let Some(nd) = tree.get(node_id) else { return "" };
    let Ok(start) = usize::try_from(nd.start) else { return "" };
    let Ok(end) = usize::try_from(nd.end) else { return "" };
    tree.source.get(start..end).unwrap_or("").trim()
}

/// Telemetry counters for `blaze-verify` modular unsafe-proof discharge (Rule 23).
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub(crate) struct UnsafeProveTelemetry {
    pub(crate) fresh_proofs: usize,
    pub(crate) cache_hits: usize,
}

/// Returns `true` iff a `#[blaze::proof(<pred>)]` predicate is a vacuous literal `true`
/// (even wrapped in redundant parentheses/whitespace).
fn is_vacuous_proof_pred(pred_src: &str) -> bool {
    let mut s = pred_src.trim();
    loop {
        if let Some(inner) = s.strip_prefix('(').and_then(|r| r.strip_suffix(')')) {
            s = inner.trim();
            continue;
        }
        break;
    }
    s == "true"
}

/// Modular specification summary of an `unsafe fn` declared in the current source file/module.
///
/// `spec_digest` is computed strictly over `(name, signature, requires, ensures)` and **never**
/// hashes the callee's body (Rule 21), so editing a callee body preserves caller `ProofKey`s.
struct UnsafeCalleeEntry<'s, 'a> {
    name: &'s str,
    param_names: Scratch<'a, &'s str>,
    requires_srcs: Scratch<'a, Guarded<'a, CapString>>,
    spec_digest: SpecDigest,
}

/// Collects every `unsafe fn` declaration in `tree` together with its parameter names,
/// `requires(...)` / inline parameter refinement predicates, and body-independent [`SpecDigest`].
fn collect_unsafe_callees<'s, 'a>(
    tree: &CstTree<'s, 'a>,
    alloc: Alloc<'a>,
) -> Scratch<'a, UnsafeCalleeEntry<'s, 'a>> {
    let mut out: Scratch<'a, UnsafeCalleeEntry<'s, 'a>> = with alloc = alloc { Scratch::new() };
    for (idx, node) in tree.nodes.as_slice().iter().enumerate() {
        if node.kind != SyntaxKind::FN {
            continue;
        }
        let Ok(fn_id) = u32::try_from(idx) else {
            continue;
        };
        if tree.first_child_of_kind(fn_id, SyntaxKind::UNSAFE_KW).is_none() {
            continue;
        }
        let Some(name) = tree
            .first_child_of_kind(fn_id, SyntaxKind::NAME)
            .and_then(|n| tree.find_token(n, SyntaxKind::IDENT, 0))
        else {
            continue;
        };

        let mut param_names: Scratch<'a, &'s str> = with alloc = alloc { Scratch::new() };
        let mut requires_srcs: Scratch<'a, Guarded<'a, CapString>> = with alloc = alloc { Scratch::new() };
        let mut spec_buf = copy_text("unsafe_fn:", alloc);
        with alloc = spec_buf.1 { spec_buf.0.push_str(name) };

        if let Some(param_list) = tree.first_child_of_kind(fn_id, SyntaxKind::PARAM_LIST) {
            with alloc = spec_buf.1 { spec_buf.0.push('(') };
            with alloc = spec_buf.1 { spec_buf.0.push_str(node_source(tree, param_list)) };
            with alloc = spec_buf.1 { spec_buf.0.push(')') };
            for c in tree.children(param_list) {
                if !tree.get(c).is_some_and(|nd| nd.kind == SyntaxKind::PARAM) {
                    continue;
                }
                let pname = tree
                    .first_child_of_kind(c, SyntaxKind::IDENT_PAT)
                    .and_then(|pat| tree.find_token(pat, SyntaxKind::IDENT, 0))
                    .unwrap_or("_");
                with alloc = alloc { param_names.push(pname) };
                for pc in tree.children(c) {
                    let Some(pn) = tree.get(pc) else { continue };
                    if pn.kind == SyntaxKind::SPEC_CLAUSE {
                        for expr_node in tree.children(pc) {
                            if tree.get(expr_node).is_some_and(|nd| is_expr_kind(nd.kind)) {
                                let src = node_source(tree, expr_node);
                                if !src.is_empty() {
                                    with alloc = alloc { requires_srcs.push(copy_text(src, alloc)) };
                                }
                            }
                        }
                    }
                }
            }
        }
        if let Some(ret_node) = tree.first_child_of_kind(fn_id, SyntaxKind::RET_TYPE) {
            with alloc = spec_buf.1 { spec_buf.0.push_str("->") };
            with alloc = spec_buf.1 { spec_buf.0.push_str(node_source(tree, ret_node)) };
        }
        for c in tree.children(fn_id) {
            let Some(ch) = tree.get(c) else { continue };
            if ch.kind != SyntaxKind::SPEC_CLAUSE {
                continue;
            }
            with alloc = spec_buf.1 { spec_buf.0.push('|') };
            with alloc = spec_buf.1 { spec_buf.0.push_str(node_source(tree, c)) };
            let Some(kw_id) = tree.children(c).next() else { continue };
            if tree.get(kw_id).is_some_and(|k| k.kind == SyntaxKind::REQUIRES_KW) {
                for expr_node in tree.children(c) {
                    if tree.get(expr_node).is_some_and(|nd| is_expr_kind(nd.kind)) {
                        let src = node_source(tree, expr_node);
                        if !src.is_empty() {
                            with alloc = alloc { requires_srcs.push(copy_text(src, alloc)) };
                        }
                    }
                }
            }
        }
        let spec_digest = SpecDigest::from_bytes(spec_buf.0.as_bytes());
        with alloc = alloc {
            out.push(UnsafeCalleeEntry { name, param_names, requires_srcs, spec_digest })
        };
    }
    out
}

/// Active path-sensitive branch or early-return guard dominating an `unsafe { ... }` block.
#[derive(Clone, Copy)]
struct PathGuard<'s> {
    cond_src: &'s str,
    negated: bool,
}

/// Local `let name = init_src;` binding visible at an `unsafe { ... }` block.
#[derive(Clone, Copy)]
struct LocalBinding<'s> {
    name: &'s str,
    init_src: &'s str,
}

/// Concrete unsafe operation extracted from inside an `unsafe { ... }` block.
enum ExtractedUnsafeOp<'s, 'a> {
    /// Call to a local `unsafe fn` with `requires(...)` safety preconditions.
    CalleeRequires {
        callee_idx: usize,
        args: Scratch<'a, &'s str>,
        span_offset: u32,
    },
    /// Raw pointer dereference (`*p`).
    RawDeref {
        ptr_expr: &'s str,
        span_offset: u32,
    },
    /// Pointer intrinsic/method (`ptr::read`, `ptr::write`, `ptr::copy`, `ptr::copy_nonoverlapping`,
    /// `ptr::add`, `ptr::offset`, `as_ref`, `as_mut`, `read_volatile`, `write_volatile`,
    /// `Atomic*::from_ptr`).
    PtrOp {
        op_name: &'s str,
        ptr_expr: &'s str,
        offset_expr: Option<&'s str>,
        dst_expr: Option<&'s str>,
        needs_non_null: bool,
        needs_aligned: bool,
        needs_in_bounds: bool,
        needs_valid_bits: bool,
        needs_no_mut_alias: bool,
        span_offset: u32,
    },
    /// `slice.get_unchecked(idx)` or `slice.get_unchecked_mut(idx)`.
    SliceUnchecked {
        recv_expr: &'s str,
        idx_expr: &'s str,
        is_mut: bool,
        span_offset: u32,
    },
    /// `slice::from_raw_parts(ptr, len)` or `slice::from_raw_parts_mut(ptr, len)`.
    SliceFromRawParts {
        ptr_expr: &'s str,
        len_expr: &'s str,
        is_mut: bool,
        span_offset: u32,
    },
    /// `core::mem::transmute(...)` / `transmute(...)`.
    Transmute {
        span_offset: u32,
    },
    /// `core::intrinsics::assume(cond)` / `assume(cond)` or `unreachable_unchecked()`.
    Assume {
        cond_expr: Option<&'s str>,
        span_offset: u32,
    },
}

/// Discovered `unsafe { ... }` block inside a function body together with any attached
/// `#[blaze::proof(<pred>)]` predicate, `#[blaze::trust(unsafe, reason = "..")]` marker,
/// dominating path guards, local bindings, and extracted unsafe operations.
struct DiscoveredUnsafe<'s, 'a> {
    span_offset: u32,
    proof_pred: Option<&'s str>,
    has_trust: bool,
    path_guards: Scratch<'a, PathGuard<'s>>,
    locals: Scratch<'a, LocalBinding<'s>>,
    ops: Scratch<'a, ExtractedUnsafeOp<'s, 'a>>,
}

/// Returns `true` if `block_node` unconditionally diverges (`return`, `break`, `continue`,
/// or `panic!`/`unreachable!`), allowing an enclosing `if cond { ... }` statement to contribute
/// `!cond` to subsequent statements in the same block.
fn block_unconditionally_diverges(tree: &CstTree<'_, '_>, block_node: u32) -> bool {
    let Some(stmt_list) = tree.first_child_of_kind(block_node, SyntaxKind::STMT_LIST) else {
        return false;
    };
    for c in tree.children(stmt_list) {
        let Some(nd) = tree.get(c) else { continue };
        match nd.kind {
            SyntaxKind::RETURN_EXPR | SyntaxKind::BREAK_EXPR | SyntaxKind::CONTINUE_EXPR => {
                return true;
            }
            SyntaxKind::EXPR_STMT => {
                if tree.first_child_of_kind(c, SyntaxKind::RETURN_EXPR).is_some()
                    || tree.first_child_of_kind(c, SyntaxKind::BREAK_EXPR).is_some()
                    || tree.first_child_of_kind(c, SyntaxKind::CONTINUE_EXPR).is_some()
                {
                    return true;
                }
                if let Some(mac) = tree.first_child_of_kind(c, SyntaxKind::MACRO_EXPR) {
                    let src = node_source(tree, mac);
                    if src.starts_with("panic!")
                        || src.starts_with("unreachable!")
                        || src.starts_with("todo!")
                    {
                        return true;
                    }
                }
            }
            SyntaxKind::MACRO_EXPR => {
                let src = node_source(tree, c);
                if src.starts_with("panic!")
                    || src.starts_with("unreachable!")
                    || src.starts_with("todo!")
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// Collects direct expression arguments from an `ARG_LIST` node.
fn collect_arg_slices<'s, 'a>(
    tree: &CstTree<'s, 'a>,
    call_or_method: u32,
    alloc: Alloc<'a>,
) -> Scratch<'a, &'s str> {
    let mut args: Scratch<'a, &'s str> = with alloc = alloc { Scratch::new() };
    let Some(arg_list) = tree.first_child_of_kind(call_or_method, SyntaxKind::ARG_LIST) else {
        return args;
    };
    for c in tree.children(arg_list) {
        if tree.get(c).is_some_and(|nd| is_expr_kind(nd.kind)) {
            let s = node_source(tree, c);
            if !s.is_empty() {
                with alloc = alloc { args.push(s) };
            }
        }
    }
    args
}

/// Returns the final path segment (e.g. `core::ptr::read` -> `"read"`).
fn last_path_segment(path: &str) -> &str {
    let trimmed = path.trim();
    let without_turbo = match trimmed.find("::<") {
        Some(pos) => trimmed.get(..pos).unwrap_or(trimmed),
        None => trimmed,
    };
    without_turbo.rsplit("::").next().unwrap_or(without_turbo).trim()
}

/// Returns `true` if `expr_node` is a call/method returning a safe reference whose immediate `*`
/// deref should not be double-counted as a raw pointer dereference.
fn is_safe_ref_returning_expr(
    tree: &CstTree<'_, '_>,
    expr_node: u32,
    callees: &[UnsafeCalleeEntry<'_, '_>],
) -> bool {
    let Some(nd) = tree.get(expr_node) else { return false };
    match nd.kind {
        SyntaxKind::METHOD_CALL_EXPR => {
            let method = tree
                .first_child_of_kind(expr_node, SyntaxKind::NAME_REF)
                .and_then(|nr| tree.find_token(nr, SyntaxKind::IDENT, 0))
                .unwrap_or("");
            matches!(method, "get_unchecked" | "get_unchecked_mut" | "as_ref" | "as_mut")
        }
        SyntaxKind::CALL_EXPR => {
            if let Some(callee_expr) = tree
                .children(expr_node)
                .find(|&c| tree.get(c).is_some_and(|ch| is_expr_kind(ch.kind)))
            {
                let callee_name = last_path_segment(node_source(tree, callee_expr));
                callees.iter().any(|entry| entry.name == callee_name)
            } else {
                false
            }
        }
        SyntaxKind::PAREN_EXPR => tree
            .children(expr_node)
            .find(|&c| tree.get(c).is_some_and(|ch| is_expr_kind(ch.kind)))
            .is_some_and(|inner| is_safe_ref_returning_expr(tree, inner, callees)),
        _ => false,
    }
}

/// Extracts concrete unsafe operations inside an `unsafe { ... }` block (item-relative offsets).
fn extract_unsafe_ops_rec<'s, 'a>(
    tree: &CstTree<'s, 'a>,
    node: u32,
    fn_start: u32,
    callees: &[UnsafeCalleeEntry<'s, 'a>],
    depth: u32,
    alloc: Alloc<'a>,
    out: &mut Scratch<'a, ExtractedUnsafeOp<'s, 'a>>,
) {
    if depth >= MAX_EXPR_DEPTH {
        return;
    }
    let Some(nd) = tree.get(node) else {
        return;
    };
    if nd.kind == SyntaxKind::FN {
        return;
    }
    let span_offset = nd.start.saturating_sub(fn_start);

    match nd.kind {
        SyntaxKind::CALL_EXPR => {
            if let Some(callee_expr) = tree
                .children(node)
                .find(|&c| tree.get(c).is_some_and(|ch| is_expr_kind(ch.kind)))
            {
                let callee_raw = node_source(tree, callee_expr);
                let callee_seg = last_path_segment(callee_raw);
                let args = collect_arg_slices(tree, node, alloc);

                if let Some(callee_idx) = callees.iter().position(|e| e.name == callee_seg) {
                    with alloc = alloc {
                        out.push(ExtractedUnsafeOp::CalleeRequires {
                            callee_idx,
                            args,
                            span_offset,
                        })
                    };
                } else if callee_seg == "transmute" {
                    with alloc = alloc { out.push(ExtractedUnsafeOp::Transmute { span_offset }) };
                } else if callee_seg == "assume" {
                    let cond_expr = args.as_slice().first().copied();
                    with alloc = alloc {
                        out.push(ExtractedUnsafeOp::Assume { cond_expr, span_offset })
                    };
                } else if callee_seg == "unreachable_unchecked" {
                    with alloc = alloc {
                        out.push(ExtractedUnsafeOp::Assume { cond_expr: None, span_offset })
                    };
                } else if callee_seg == "from_raw_parts" || callee_seg == "from_raw_parts_mut" {
                    if let (Some(&ptr_expr), Some(&len_expr)) =
                        (args.as_slice().first(), args.as_slice().get(1))
                    {
                        with alloc = alloc {
                            out.push(ExtractedUnsafeOp::SliceFromRawParts {
                                ptr_expr,
                                len_expr,
                                is_mut: callee_seg == "from_raw_parts_mut",
                                span_offset,
                            })
                        };
                    }
                } else if callee_seg == "from_ptr" && callee_raw.contains("Atomic") {
                    if let Some(&ptr_expr) = args.as_slice().first() {
                        with alloc = alloc {
                            out.push(ExtractedUnsafeOp::PtrOp {
                                op_name: "Atomic::from_ptr",
                                ptr_expr,
                                offset_expr: None,
                                dst_expr: None,
                                needs_non_null: true,
                                needs_aligned: true,
                                needs_in_bounds: true,
                                needs_valid_bits: false,
                                needs_no_mut_alias: false,
                                span_offset,
                            })
                        };
                    }
                } else if matches!(
                    callee_seg,
                    "read" | "read_unaligned" | "read_volatile" | "write" | "write_unaligned"
                        | "write_volatile" | "copy" | "copy_nonoverlapping"
                ) {
                    if let Some(&ptr_expr) = args.as_slice().first() {
                        let is_write = matches!(
                            callee_seg,
                            "write" | "write_unaligned" | "write_volatile"
                        );
                        let is_copy = matches!(callee_seg, "copy" | "copy_nonoverlapping");
                        let is_unaligned = matches!(callee_seg, "read_unaligned" | "write_unaligned");
                        let dst_expr = if is_copy { args.as_slice().get(1).copied() } else { None };
                        let offset_expr = if is_copy { args.as_slice().get(2).copied() } else { None };
                        with alloc = alloc {
                            out.push(ExtractedUnsafeOp::PtrOp {
                                op_name: callee_seg,
                                ptr_expr,
                                offset_expr,
                                dst_expr,
                                needs_non_null: true,
                                needs_aligned: !is_unaligned,
                                needs_in_bounds: true,
                                needs_valid_bits: callee_seg == "read" || callee_seg == "read_unaligned",
                                needs_no_mut_alias: is_write || callee_seg == "copy_nonoverlapping",
                                span_offset,
                            })
                        };
                    }
                }
            }
        }
        SyntaxKind::METHOD_CALL_EXPR => {
            let recv_expr = tree
                .children(node)
                .find(|&c| tree.get(c).is_some_and(|ch| is_expr_kind(ch.kind)))
                .map(|c| node_source(tree, c))
                .unwrap_or("");
            let method = tree
                .first_child_of_kind(node, SyntaxKind::NAME_REF)
                .and_then(|nr| tree.find_token(nr, SyntaxKind::IDENT, 0))
                .unwrap_or("");
            let args = collect_arg_slices(tree, node, alloc);

            if !recv_expr.is_empty() {
                match method {
                    "get_unchecked" | "get_unchecked_mut" => {
                        if let Some(&idx_expr) = args.as_slice().first() {
                            with alloc = alloc {
                                out.push(ExtractedUnsafeOp::SliceUnchecked {
                                    recv_expr,
                                    idx_expr,
                                    is_mut: method == "get_unchecked_mut",
                                    span_offset,
                                })
                            };
                        }
                    }
                    "read" | "read_unaligned" | "read_volatile" | "as_ref" => {
                        with alloc = alloc {
                            out.push(ExtractedUnsafeOp::PtrOp {
                                op_name: method,
                                ptr_expr: recv_expr,
                                offset_expr: None,
                                dst_expr: None,
                                needs_non_null: true,
                                needs_aligned: method != "read_unaligned",
                                needs_in_bounds: true,
                                needs_valid_bits: method != "read_volatile",
                                needs_no_mut_alias: false,
                                span_offset,
                            })
                        };
                    }
                    "write" | "write_unaligned" | "write_volatile" | "as_mut" => {
                        with alloc = alloc {
                            out.push(ExtractedUnsafeOp::PtrOp {
                                op_name: method,
                                ptr_expr: recv_expr,
                                offset_expr: None,
                                dst_expr: None,
                                needs_non_null: true,
                                needs_aligned: method != "write_unaligned",
                                needs_in_bounds: true,
                                needs_valid_bits: false,
                                needs_no_mut_alias: true,
                                span_offset,
                            })
                        };
                    }
                    "add" | "offset" | "sub" => {
                        if let Some(&offset_expr) = args.as_slice().first() {
                            with alloc = alloc {
                                out.push(ExtractedUnsafeOp::PtrOp {
                                    op_name: method,
                                    ptr_expr: recv_expr,
                                    offset_expr: Some(offset_expr),
                                    dst_expr: None,
                                    needs_non_null: true,
                                    needs_aligned: false,
                                    needs_in_bounds: true,
                                    needs_valid_bits: false,
                                    needs_no_mut_alias: false,
                                    span_offset,
                                })
                            };
                        }
                    }
                    "copy_to" | "copy_to_nonoverlapping" | "copy_from" | "copy_from_nonoverlapping" => {
                        let dst_expr = args.as_slice().first().copied();
                        let count_expr = args.as_slice().get(1).copied();
                        with alloc = alloc {
                            out.push(ExtractedUnsafeOp::PtrOp {
                                op_name: method,
                                ptr_expr: recv_expr,
                                offset_expr: count_expr,
                                dst_expr,
                                needs_non_null: true,
                                needs_aligned: true,
                                needs_in_bounds: true,
                                needs_valid_bits: false,
                                needs_no_mut_alias: method.contains("nonoverlapping") || method.contains("copy_from"),
                                span_offset,
                            })
                        };
                    }
                    _ => {}
                }
            }
        }
        SyntaxKind::PREFIX_EXPR => {
            if tree.first_child_of_kind(node, SyntaxKind::STAR).is_some()
                && let Some(inner) = tree
                    .children(node)
                    .find(|&c| tree.get(c).is_some_and(|ch| is_expr_kind(ch.kind)))
                && !is_safe_ref_returning_expr(tree, inner, callees)
            {
                let ptr_expr = node_source(tree, inner);
                if !ptr_expr.is_empty() {
                    with alloc = alloc {
                        out.push(ExtractedUnsafeOp::RawDeref { ptr_expr, span_offset })
                    };
                }
            }
        }
        _ => {}
    }

    for c in tree.children(node) {
        extract_unsafe_ops_rec(tree, c, fn_start, callees, depth + 1, alloc, out);
    }
}

fn collect_unsafe_blocks_rec<'s, 'a>(
    tree: &CstTree<'s, 'a>,
    node: u32,
    parent: Option<u32>,
    fn_start: u32,
    callees: &[UnsafeCalleeEntry<'s, 'a>],
    guards: &mut Scratch<'a, PathGuard<'s>>,
    locals: &mut Scratch<'a, LocalBinding<'s>>,
    depth: u32,
    alloc: Alloc<'a>,
    out: &mut Scratch<'a, DiscoveredUnsafe<'s, 'a>>,
) {
    if depth >= MAX_EXPR_DEPTH {
        return;
    }
    let Some(n) = tree.get(node) else {
        return;
    };
    if n.kind == SyntaxKind::FN {
        return;
    }

    // Track `if cond { ... } else { ... }` branch conditions cleanly.
    if n.kind == SyntaxKind::IF_EXPR {
        let mut exprs = [NO_NODE; 3];
        let mut count = 0usize;
        for c in tree.children(node) {
            if tree.get(c).is_some_and(|ch| is_expr_kind(ch.kind)) {
                if count < 3 {
                    exprs[count] = c;
                }
                count += 1;
            }
        }
        if count >= 2 {
            let cond_src = node_source(tree, exprs[0]);
            collect_unsafe_blocks_rec(
                tree, exprs[0], Some(node), fn_start, callees, guards, locals, depth + 1, alloc, out,
            );
            let saved_g = guards.len();
            if !cond_src.is_empty() {
                with alloc = alloc { guards.push(PathGuard { cond_src, negated: false }) };
            }
            collect_unsafe_blocks_rec(
                tree, exprs[1], Some(node), fn_start, callees, guards, locals, depth + 1, alloc, out,
            );
            guards.truncate(saved_g);
            if count >= 3 && exprs[2] != NO_NODE {
                let saved_else = guards.len();
                if !cond_src.is_empty() {
                    with alloc = alloc { guards.push(PathGuard { cond_src, negated: true }) };
                }
                collect_unsafe_blocks_rec(
                    tree, exprs[2], Some(node), fn_start, callees, guards, locals, depth + 1, alloc, out,
                );
                guards.truncate(saved_else);
            }
            return;
        }
    }

    if n.kind == SyntaxKind::BLOCK_EXPR
        && tree.first_child_of_kind(node, SyntaxKind::UNSAFE_KW).is_some()
    {
        let mut proof_pred: Option<&'s str> = None;
        let mut has_trust = false;
        for c in tree.children(node) {
            if tree.get(c).is_some_and(|ch| ch.kind == SyntaxKind::ATTR) {
                if proof_pred.is_none() {
                    proof_pred = extract_blaze_proof_pred(tree, c, alloc);
                }
                if is_blaze_trust_attr(tree, c, alloc) {
                    has_trust = true;
                }
            }
        }
        if let Some(p) = parent
            && tree
                .get(p)
                .is_some_and(|pn| matches!(pn.kind, SyntaxKind::EXPR_STMT | SyntaxKind::LET_STMT))
        {
            for c in tree.children(p) {
                if tree.get(c).is_some_and(|ch| ch.kind == SyntaxKind::ATTR) {
                    if proof_pred.is_none() {
                        proof_pred = extract_blaze_proof_pred(tree, c, alloc);
                    }
                    if is_blaze_trust_attr(tree, c, alloc) {
                        has_trust = true;
                    }
                }
            }
        }
        let mut snapped_guards: Scratch<'a, PathGuard<'s>> =
            with alloc = alloc { Scratch::with_capacity(guards.len()) };
        for &g in guards.as_slice() {
            with alloc = alloc { snapped_guards.push(g) };
        }
        let mut snapped_locals: Scratch<'a, LocalBinding<'s>> =
            with alloc = alloc { Scratch::with_capacity(locals.len()) };
        for &lb in locals.as_slice() {
            with alloc = alloc { snapped_locals.push(lb) };
        }
        let mut ops: Scratch<'a, ExtractedUnsafeOp<'s, 'a>> = with alloc = alloc { Scratch::new() };
        extract_unsafe_ops_rec(tree, node, fn_start, callees, depth + 1, alloc, &mut ops);
        let span_offset = n.start.saturating_sub(fn_start);
        with alloc = alloc {
            out.push(DiscoveredUnsafe {
                span_offset,
                proof_pred,
                has_trust,
                path_guards: snapped_guards,
                locals: snapped_locals,
                ops,
            })
        };
        return;
    }

    if n.kind == SyntaxKind::STMT_LIST {
        let saved_g = guards.len();
        let saved_l = locals.len();
        for c in tree.children(node) {
            let Some(ch) = tree.get(c) else { continue };
            collect_unsafe_blocks_rec(
                tree, c, Some(node), fn_start, callees, guards, locals, depth + 1, alloc, out,
            );
            // Record `let name = init;` bindings for subsequent statements.
            if ch.kind == SyntaxKind::LET_STMT {
                let mut bname: Option<&'s str> = None;
                let mut saw_eq = false;
                let mut init_src: Option<&'s str> = None;
                for lc in tree.children(c) {
                    let Some(lnd) = tree.get(lc) else { continue };
                    match lnd.kind {
                        SyntaxKind::IDENT_PAT if !saw_eq => {
                            bname = tree.find_token(lc, SyntaxKind::IDENT, 0);
                        }
                        SyntaxKind::EQ => saw_eq = true,
                        k if saw_eq && is_expr_kind(k) => {
                            init_src = Some(node_source(tree, lc));
                        }
                        _ => {}
                    }
                }
                if let (Some(name), Some(init_src)) = (bname, init_src)
                    && !init_src.is_empty()
                {
                    with alloc = alloc { locals.push(LocalBinding { name, init_src }) };
                }
            }
            // Record early-return guard `if cond { return ...; }` as `!cond` for subsequent stmts.
            let if_node = if ch.kind == SyntaxKind::IF_EXPR {
                Some(c)
            } else if ch.kind == SyntaxKind::EXPR_STMT {
                tree.first_child_of_kind(c, SyntaxKind::IF_EXPR)
            } else {
                None
            };
            if let Some(if_id) = if_node {
                let mut exprs = [NO_NODE; 3];
                let mut count = 0usize;
                for ic in tree.children(if_id) {
                    if tree.get(ic).is_some_and(|ind| is_expr_kind(ind.kind)) {
                        if count < 3 {
                            exprs[count] = ic;
                        }
                        count += 1;
                    }
                }
                if count == 2 && block_unconditionally_diverges(tree, exprs[1]) {
                    let cond_src = node_source(tree, exprs[0]);
                    if !cond_src.is_empty() {
                        with alloc = alloc { guards.push(PathGuard { cond_src, negated: true }) };
                    }
                }
            }
        }
        guards.truncate(saved_g);
        locals.truncate(saved_l);
        return;
    }

    for c in tree.children(node) {
        collect_unsafe_blocks_rec(
            tree, c, Some(node), fn_start, callees, guards, locals, depth + 1, alloc, out,
        );
    }
}

/// Symbolic parameter descriptor inside one `VerifyIr` session (for `ValidEntryArgs` + lowering).
struct FnParamModel<'s> {
    name: &'s str,
    val_var: Option<VarId>,
    non_null: Option<VarId>,
    aligned: Option<VarId>,
    live: Option<VarId>,
    valid_bits: Option<VarId>,
    no_mut_alias: Option<VarId>,
    slice_len: Option<VarId>,
}

/// Classifies a Rust parameter type string into its [`EntryParamKind`] and optional [`IntSort`].
fn classify_param_type_str(raw: &str) -> (EntryParamKind, Option<IntSort>) {
    let s = raw.trim();
    // Strip leading pattern/refinement wrapper `T is ...`.
    let base = match s.find(" is ") {
        Some(pos) => s.get(..pos).unwrap_or(s).trim(),
        None => s,
    };
    if base == "()" {
        return (EntryParamKind::Zst, None);
    }
    if base.starts_with("*mut") {
        return (EntryParamKind::RawPtr { is_mut: true }, None);
    }
    if base.starts_with("*const") {
        return (EntryParamKind::RawPtr { is_mut: false }, None);
    }
    if let Some(rest) = base.strip_prefix('&') {
        let rest = rest.trim();
        // Strip optional lifetime `'a `.
        let rest = if rest.starts_with('\'') {
            match rest.find(|c: char| c.is_ascii_whitespace()) {
                Some(pos) => rest.get(pos..).unwrap_or("").trim(),
                None => rest,
            }
        } else {
            rest
        };
        let (is_mut, inner) = if let Some(after_mut) = rest.strip_prefix("mut")
            && after_mut.chars().next().is_some_and(|c| c.is_ascii_whitespace() || c == '[' || c == '(')
        {
            (true, after_mut.trim())
        } else {
            (false, rest)
        };
        if inner.starts_with('[') && inner.ends_with(']') {
            let kind = if is_mut {
                EntryParamKind::MutSlice { elem_align: 1 }
            } else {
                EntryParamKind::SharedSlice { elem_align: 1 }
            };
            return (kind, None);
        }
        if !is_mut && (inner.starts_with("UnsafeCell<") || inner.contains("::UnsafeCell<")) {
            return (EntryParamKind::UnsafeCellRef { align: 1 }, None);
        }
        let is_zst = inner == "()";
        let kind = if is_mut {
            EntryParamKind::MutRef { align: 1, is_zst }
        } else {
            EntryParamKind::SharedRef { align: 1, is_zst }
        };
        return (kind, None);
    }
    if base.starts_with("NonNull<") || base.contains("::NonNull<") {
        return (EntryParamKind::NonNullPtr { align: 1 }, None);
    }
    let sort = match base {
        "u8" => Some(IntSort::Range { min: 0, max: 255 }),
        "u16" => Some(IntSort::Range { min: 0, max: 65_535 }),
        "u32" => Some(IntSort::Range { min: 0, max: 4_294_967_295 }),
        "u64" => Some(IntSort::U64),
        "usize" => Some(IntSort::Nat),
        "i8" => Some(IntSort::Range { min: -128, max: 127 }),
        "i16" => Some(IntSort::Range { min: -32_768, max: 32_767 }),
        "i32" => Some(IntSort::Range { min: -2_147_483_648, max: 2_147_483_647 }),
        "i64" | "isize" => Some(IntSort::I64),
        "bool" => Some(IntSort::Range { min: 0, max: 1 }),
        _ => None,
    };
    (EntryParamKind::Scalar, sort)
}

/// Allocates symbolic variables in `ir` for every parameter of `fn_node` and synthesizes
/// automatic `ValidEntryArgs` entry assumptions.
fn build_fn_verify_params<'id, 's, 'a>(
    tree: &CstTree<'s, 'a>,
    fn_node: u32,
    ir: &mut VerifyIr<'id>,
    branded: &BrandedAlloc<'id, Alloc<'_>>,
    alloc: Alloc<'a>,
) -> Option<(Scratch<'a, FnParamModel<'s>>, VerifyPredId)> {
    let mut models: Scratch<'a, FnParamModel<'s>> = with alloc = alloc { Scratch::new() };
    let mut facts: Scratch<'a, EntryParamFacts> = with alloc = alloc { Scratch::new() };
    let bool_sort = IntSort::Range { min: 0, max: 1 };

    if let Some(param_list) = tree.first_child_of_kind(fn_node, SyntaxKind::PARAM_LIST) {
        for c in tree.children(param_list) {
            if !tree.get(c).is_some_and(|nd| nd.kind == SyntaxKind::PARAM) {
                continue;
            }
            let pname = tree
                .first_child_of_kind(c, SyntaxKind::IDENT_PAT)
                .and_then(|pat| tree.find_token(pat, SyntaxKind::IDENT, 0))
                .unwrap_or("_");
            let ty_src = tree
                .children(c)
                .find(|&ch| tree.get(ch).is_some_and(|nd| is_type_kind(nd.kind)))
                .map(|ty_n| node_source(tree, ty_n))
                .unwrap_or("");
            let (kind, opt_sort) = classify_param_type_str(ty_src);

            match kind {
                EntryParamKind::Scalar => {
                    let sort = opt_sort.unwrap_or(IntSort::Int);
                    let val_var = ir.add_var(pname, sort, branded).ok()?;
                    with alloc = alloc {
                        models.push(FnParamModel {
                            name: pname,
                            val_var: Some(val_var),
                            non_null: None,
                            aligned: None,
                            live: None,
                            valid_bits: None,
                            no_mut_alias: None,
                            slice_len: None,
                        })
                    };
                }
                EntryParamKind::SharedRef { .. }
                | EntryParamKind::MutRef { .. }
                | EntryParamKind::SharedSlice { .. }
                | EntryParamKind::MutSlice { .. }
                | EntryParamKind::NonNullPtr { .. }
                | EntryParamKind::UnsafeCellRef { .. }
                | EntryParamKind::RawPtr { .. }
                | EntryParamKind::Zst => {
                    let mk_name = |suffix: &str| {
                        let mut s = copy_text(pname, alloc);
                        with alloc = s.1 { s.0.push_str(suffix) };
                        s
                    };
                    let nn = ir.add_var(mk_name("_non_null").0.as_str(), bool_sort, branded).ok()?;
                    let al = ir.add_var(mk_name("_aligned").0.as_str(), bool_sort, branded).ok()?;
                    let lv = ir.add_var(mk_name("_live").0.as_str(), bool_sort, branded).ok()?;
                    let vb = ir.add_var(mk_name("_valid_bits").0.as_str(), bool_sort, branded).ok()?;
                    let nma = ir.add_var(mk_name("_no_mut_alias").0.as_str(), bool_sort, branded).ok()?;
                    let slen = if matches!(
                        kind,
                        EntryParamKind::SharedSlice { .. } | EntryParamKind::MutSlice { .. }
                    ) {
                        Some(ir.add_var(mk_name("_len").0.as_str(), IntSort::Nat, branded).ok()?)
                    } else {
                        None
                    };
                    with alloc = alloc {
                        facts.push(EntryParamFacts {
                            kind,
                            non_null: Some(nn),
                            aligned: Some(al),
                            live: Some(lv),
                            valid_bits: Some(vb),
                            no_mut_alias: Some(nma),
                            slice_len: slen,
                        })
                    };
                    with alloc = alloc {
                        models.push(FnParamModel {
                            name: pname,
                            val_var: None,
                            non_null: Some(nn),
                            aligned: Some(al),
                            live: Some(lv),
                            valid_bits: Some(vb),
                            no_mut_alias: Some(nma),
                            slice_len: slen,
                        })
                    };
                }
            }
        }
    }

    let entry_pred = synthesize_valid_entry_assumptions(ir, facts.as_slice(), branded).ok()?;
    Some((models, entry_pred))
}

/// Lowers Rust expressions and predicates into `blaze_verify::VerifyIr` with structural AST-level
/// parameter substitution, slice `.len()`, pointer `.is_null()` / `.is_aligned()`, and local
/// pointer provenance aliases (`c.get()`, `s.as_ptr()`, `r as *const _`).
struct VerifyLowerCtx<'id, 'r, 's, 'a> {
    ir: &'r mut VerifyIr<'id>,
    branded: &'r BrandedAlloc<'id, Alloc<'a>>,
    params: &'r [FnParamModel<'s>],
    locals: &'r [LocalBinding<'s>],
    local_vars: Scratch<'a, (&'s str, VarId)>,
    extra_vars: Scratch<'a, (Guarded<'a, CapString>, VarId)>,
    alloc: Alloc<'a>,
}

impl<'id, 'r, 's, 'a> VerifyLowerCtx<'id, 'r, 's, 'a> {
    fn find_param(&self, name: &str) -> Option<&'r FnParamModel<'s>> {
        self.params.iter().find(|p| p.name == name)
    }

    /// Resolves a pointer/slice/ref expression (including `c.get()`, `s.as_ptr()`, casts, and
    /// local aliases) back to its originating [`FnParamModel`].
    fn resolve_ptr_param(&self, expr_src: &str, depth: u32) -> Option<&'r FnParamModel<'s>> {
        if depth >= 16 {
            return None;
        }
        let mut s = expr_src.trim();
        loop {
            if let Some(inner) = s.strip_prefix('(').and_then(|r| r.strip_suffix(')')) {
                s = inner.trim();
                continue;
            }
            if let Some(inner) = s.strip_prefix("&mut ") {
                s = inner.trim();
                continue;
            }
            if let Some(inner) = s.strip_prefix('&') {
                s = inner.trim();
                continue;
            }
            if let Some(pos) = s.rfind(" as ") {
                s = s.get(..pos).unwrap_or(s).trim();
                continue;
            }
            break;
        }
        // `c.get()`, `s.as_ptr()`, `s.as_mut_ptr()`, `nn.as_ptr()`
        for suffix in [".get()", ".as_ptr()", ".as_mut_ptr()"] {
            if let Some(recv) = s.strip_suffix(suffix) {
                return self.resolve_ptr_param(recv, depth + 1);
            }
        }
        // `UnsafeCell::get(c)`, `core::ptr::from_ref(r)`, `core::ptr::from_mut(r)`, `NonNull::from(r)`
        if let Some(open) = s.find('(')
            && s.ends_with(')')
        {
            let raw_head = s.get(..open).unwrap_or("").trim();
            let head = last_path_segment(raw_head);
            if raw_head.ends_with("NonNull::from")
                || matches!(head, "get" | "from_ref" | "from_mut")
            {
                let inner = s.get(open + 1..s.len().saturating_sub(1)).unwrap_or("");
                return self.resolve_ptr_param(inner, depth + 1);
            }
        }
        if let Some(p) = self.find_param(s) {
            return Some(p);
        }
        for lb in self.locals.iter().rev() {
            if lb.name == s {
                return self.resolve_ptr_param(lb.init_src, depth + 1);
            }
        }
        None
    }

    fn lookup_var(&mut self, name: &str) -> Option<VarId> {
        if let Some(p) = self.find_param(name)
            && let Some(v) = p.val_var
        {
            return Some(v);
        }
        if let Some(&(_, v)) = self.local_vars.as_slice().iter().rev().find(|&&(n, _)| n == name) {
            return Some(v);
        }
        if let Some((_, v)) = self
            .extra_vars
            .as_slice()
            .iter()
            .find(|(n, _)| n.0.as_str() == name)
        {
            return Some(*v);
        }
        let v = self.ir.add_var(name, IntSort::Int, self.branded).ok()?;
        let stored = copy_text(name, self.alloc);
        with alloc = self.alloc { self.extra_vars.push((stored, v)) };
        Some(v)
    }

    fn lower_expr_src(
        &mut self,
        src: &str,
        subst: &[(&str, &str)],
        depth: u32,
    ) -> Option<VerifyExprId> {
        if depth >= 32 {
            return None;
        }
        let tree = CstTree::parse_with_entry(src, TopEntryPoint::Expr, self.alloc);
        let root = tree.nodes.as_slice().iter().enumerate().find_map(|(i, nd)| {
            if is_expr_kind(nd.kind) && nd.kind != SyntaxKind::MACRO_EXPR {
                u32::try_from(i).ok()
            } else {
                None
            }
        })?;
        self.lower_expr_node(&tree, root, subst, depth + 1)
    }

    fn lower_pred_src(
        &mut self,
        src: &str,
        subst: &[(&str, &str)],
        depth: u32,
    ) -> Option<VerifyPredId> {
        if depth >= 32 {
            return None;
        }
        let tree = CstTree::parse_with_entry(src, TopEntryPoint::Expr, self.alloc);
        let root = tree.nodes.as_slice().iter().enumerate().find_map(|(i, nd)| {
            if is_expr_kind(nd.kind) && nd.kind != SyntaxKind::MACRO_EXPR {
                u32::try_from(i).ok()
            } else {
                None
            }
        })?;
        self.lower_pred_node(&tree, root, subst, depth + 1)
    }

    fn lower_expr_node(
        &mut self,
        tree: &CstTree<'_, '_>,
        node: u32,
        subst: &[(&str, &str)],
        depth: u32,
    ) -> Option<VerifyExprId> {
        if depth >= 32 {
            return None;
        }
        let nd = tree.get(node)?;
        match nd.kind {
            SyntaxKind::PAREN_EXPR => {
                let inner = tree
                    .children(node)
                    .find(|&c| tree.get(c).is_some_and(|ch| is_expr_kind(ch.kind)))?;
                self.lower_expr_node(tree, inner, subst, depth + 1)
            }
            SyntaxKind::LITERAL => {
                let tok_id = tree.children(node).next()?;
                let tok = tree.get(tok_id)?;
                match tok.kind {
                    SyntaxKind::INT_NUMBER => {
                        let (val, _) = parse_int_literal(tok.text, self.alloc).ok()?;
                        self.ir.const_int(i128::from(val), self.branded).ok()
                    }
                    SyntaxKind::TRUE_KW => self.ir.const_int(1, self.branded).ok(),
                    SyntaxKind::FALSE_KW => self.ir.const_int(0, self.branded).ok(),
                    _ => None,
                }
            }
            SyntaxKind::PATH_EXPR => {
                let name = node_source(tree, node);
                if let Some(&(_, arg_src)) = subst.iter().find(|&&(p, _)| p == name) {
                    return self.lower_expr_src(arg_src, &[], depth + 1);
                }
                let var = self.lookup_var(name)?;
                self.ir.var(var, self.branded).ok()
            }
            SyntaxKind::METHOD_CALL_EXPR => {
                let recv = tree
                    .children(node)
                    .find(|&c| tree.get(c).is_some_and(|ch| is_expr_kind(ch.kind)))?;
                let method = tree
                    .first_child_of_kind(node, SyntaxKind::NAME_REF)
                    .and_then(|nr| tree.find_token(nr, SyntaxKind::IDENT, 0))?;
                if method == "len" {
                    let recv_raw = node_source(tree, recv);
                    let resolved_recv = subst
                        .iter()
                        .find(|&&(p, _)| p == recv_raw)
                        .map(|&(_, arg)| arg)
                        .unwrap_or(recv_raw);
                    if let Some(param) = self.resolve_ptr_param(resolved_recv, 0)
                        && let Some(len_var) = param.slice_len
                    {
                        return self.ir.var(len_var, self.branded).ok();
                    }
                }
                None
            }
            SyntaxKind::PREFIX_EXPR => {
                let is_minus = tree.first_child_of_kind(node, SyntaxKind::MINUS).is_some();
                if !is_minus {
                    return None;
                }
                let inner = tree
                    .children(node)
                    .find(|&c| tree.get(c).is_some_and(|ch| is_expr_kind(ch.kind)))?;
                let inner_e = self.lower_expr_node(tree, inner, subst, depth + 1)?;
                self.ir.neg(inner_e, self.branded).ok()
            }
            SyntaxKind::BIN_EXPR => {
                let mut exprs = [NO_NODE; 2];
                let mut ecount = 0usize;
                let mut op_kind = None;
                for c in tree.children(node) {
                    let Some(ch) = tree.get(c) else { continue };
                    if is_expr_kind(ch.kind) {
                        if ecount < 2 {
                            exprs[ecount] = c;
                        }
                        ecount += 1;
                    } else if matches!(ch.kind, SyntaxKind::PLUS | SyntaxKind::MINUS | SyntaxKind::STAR) {
                        op_kind = Some(ch.kind);
                    }
                }
                if ecount != 2 {
                    return None;
                }
                let lhs = self.lower_expr_node(tree, exprs[0], subst, depth + 1)?;
                let rhs = self.lower_expr_node(tree, exprs[1], subst, depth + 1)?;
                match op_kind? {
                    SyntaxKind::PLUS => self.ir.add(lhs, rhs, self.branded).ok(),
                    SyntaxKind::MINUS => self.ir.sub(lhs, rhs, self.branded).ok(),
                    SyntaxKind::STAR => self.ir.mul(lhs, rhs, self.branded).ok(),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn lower_pred_node(
        &mut self,
        tree: &CstTree<'_, '_>,
        node: u32,
        subst: &[(&str, &str)],
        depth: u32,
    ) -> Option<VerifyPredId> {
        if depth >= 32 {
            return None;
        }
        let nd = tree.get(node)?;
        match nd.kind {
            SyntaxKind::PAREN_EXPR => {
                let inner = tree
                    .children(node)
                    .find(|&c| tree.get(c).is_some_and(|ch| is_expr_kind(ch.kind)))?;
                self.lower_pred_node(tree, inner, subst, depth + 1)
            }
            SyntaxKind::LITERAL => {
                let tok_id = tree.children(node).next()?;
                let tok = tree.get(tok_id)?;
                match tok.kind {
                    SyntaxKind::TRUE_KW => self.ir.pred_true(self.branded).ok(),
                    SyntaxKind::FALSE_KW => self.ir.pred_false(self.branded).ok(),
                    _ => None,
                }
            }
            SyntaxKind::PREFIX_EXPR => {
                if tree.first_child_of_kind(node, SyntaxKind::BANG).is_some() {
                    let inner = tree
                        .children(node)
                        .find(|&c| tree.get(c).is_some_and(|ch| is_expr_kind(ch.kind)))?;
                    let inner_p = self.lower_pred_node(tree, inner, subst, depth + 1)?;
                    return self.ir.not(inner_p, self.branded).ok();
                }
                None
            }
            SyntaxKind::METHOD_CALL_EXPR => {
                let recv = tree
                    .children(node)
                    .find(|&c| tree.get(c).is_some_and(|ch| is_expr_kind(ch.kind)))?;
                let method = tree
                    .first_child_of_kind(node, SyntaxKind::NAME_REF)
                    .and_then(|nr| tree.find_token(nr, SyntaxKind::IDENT, 0))?;
                let recv_raw = node_source(tree, recv);
                let resolved_recv = subst
                    .iter()
                    .find(|&&(p, _)| p == recv_raw)
                    .map(|&(_, arg)| arg)
                    .unwrap_or(recv_raw);
                let param = self.resolve_ptr_param(resolved_recv, 0)?;
                match method {
                    "is_null" => {
                        let nn = param.non_null?;
                        let lhs = self.ir.var(nn, self.branded).ok()?;
                        let zero = self.ir.const_int(0, self.branded).ok()?;
                        self.ir.eq(lhs, zero, self.branded).ok()
                    }
                    "is_aligned" => {
                        let al = param.aligned?;
                        let lhs = self.ir.var(al, self.branded).ok()?;
                        let one = self.ir.const_int(1, self.branded).ok()?;
                        self.ir.eq(lhs, one, self.branded).ok()
                    }
                    _ => None,
                }
            }
            SyntaxKind::BIN_EXPR => {
                let mut exprs = [NO_NODE; 2];
                let mut ecount = 0usize;
                let mut op_kind = None;
                for c in tree.children(node) {
                    let Some(ch) = tree.get(c) else { continue };
                    if is_expr_kind(ch.kind) {
                        if ecount < 2 {
                            exprs[ecount] = c;
                        }
                        ecount += 1;
                    } else if op_kind.is_none()
                        && matches!(
                            ch.kind,
                            SyntaxKind::AMP2
                                | SyntaxKind::PIPE2
                                | SyntaxKind::L_ANGLE
                                | SyntaxKind::LTEQ
                                | SyntaxKind::EQ2
                                | SyntaxKind::NEQ
                                | SyntaxKind::R_ANGLE
                                | SyntaxKind::GTEQ
                        )
                    {
                        op_kind = Some(ch.kind);
                    }
                }
                if ecount != 2 {
                    return None;
                }
                match op_kind? {
                    SyntaxKind::AMP2 => {
                        let l = self.lower_pred_node(tree, exprs[0], subst, depth + 1)?;
                        let r = self.lower_pred_node(tree, exprs[1], subst, depth + 1)?;
                        self.ir.and(l, r, self.branded).ok()
                    }
                    SyntaxKind::PIPE2 => {
                        let l = self.lower_pred_node(tree, exprs[0], subst, depth + 1)?;
                        let r = self.lower_pred_node(tree, exprs[1], subst, depth + 1)?;
                        self.ir.or(l, r, self.branded).ok()
                    }
                    SyntaxKind::L_ANGLE
                    | SyntaxKind::LTEQ
                    | SyntaxKind::EQ2
                    | SyntaxKind::NEQ
                    | SyntaxKind::R_ANGLE
                    | SyntaxKind::GTEQ => {
                        let cmp = match op_kind? {
                            SyntaxKind::L_ANGLE => CmpOp::Lt,
                            SyntaxKind::LTEQ => CmpOp::Le,
                            SyntaxKind::EQ2 => CmpOp::Eq,
                            SyntaxKind::NEQ => CmpOp::Ne,
                            SyntaxKind::R_ANGLE => CmpOp::Gt,
                            _ => CmpOp::Ge,
                        };
                        let lhs = self.lower_expr_node(tree, exprs[0], subst, depth + 1)?;
                        let rhs = self.lower_expr_node(tree, exprs[1], subst, depth + 1)?;
                        self.ir.cmp(cmp, lhs, rhs, self.branded).ok()
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }
}

/// Formats a `blaze_verify::Model` counterexample into `"inputs=[a=0, b=1]"`.
fn format_verify_model<'a>(
    ir: &VerifyIr<'_>,
    model: &Model<'_>,
    alloc: Alloc<'a>,
) -> Guarded<'a, CapString> {
    let mut out = copy_text("inputs=[", alloc);
    for (idx, binding) in model.bindings().iter().enumerate() {
        if idx > 0 {
            with alloc = out.1 { out.0.push_str(", ") };
        }
        match binding.key {
            ModelKey::Var(v) => {
                with alloc = out.1 {
                    format_into(&mut out.0, format_args!("{}={}", ir.var_name(v), binding.value));
                }
            }
            ModelKey::Len(v) => {
                with alloc = out.1 {
                    format_into(&mut out.0, format_args!("len({})={}", ir.var_name(v), binding.value));
                }
            }
            ModelKey::App { func, arg } => {
                with alloc = out.1 {
                    format_into(
                        &mut out.0,
                        format_args!("{}({arg})={}", ir.func_name(func), binding.value),
                    );
                }
            }
            ModelKey::App2 { func, lhs, rhs } => {
                with alloc = out.1 {
                    format_into(
                        &mut out.0,
                        format_args!("{}({lhs},{rhs})={}", ir.func_name(func), binding.value),
                    );
                }
            }
        }
    }
    with alloc = out.1 { out.0.push(']') };
    out
}

/// Discharges every extracted unsafe operation obligation inside `blk` using `blaze-verify`'s
/// `ValidEntryArgs` synthesis, unbounded deductive solver, `ProofKernel`, and modular `ProofDb`
/// (keyed strictly by caller body + caller spec + callee specs, never callee bodies).
fn discharge_extracted_unsafe_ops<'id, 'a, 's>(
    tree: &CstTree<'s, 'a>,
    fn_node: u32,
    item_name: &str,
    blk: &DiscoveredUnsafe<'s, 'a>,
    callees: &[UnsafeCalleeEntry<'s, 'a>],
    alloc: Alloc<'a>,
    branded: &BrandedAlloc<'id, Alloc<'a>>,
    proof_db: &mut ProofDb<'id>,
    telemetry: &mut UnsafeProveTelemetry,
) -> ObligationReport<'a> {
    let mut ir = LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), move |v: VerifyIr<'_>| {
        v.free(branded);
    });

    let Some((params, entry_pred)) = build_fn_verify_params(tree, fn_node, &mut ir, branded, alloc)
    else {
        return report_refused(
            item_name,
            ObligationKind::UnsafeProof,
            copy_text("failed to initialize `blaze-verify` parameter model for unsafe block", alloc),
            alloc,
        );
    };

    let mut caller_ctx = entry_pred;

    // 1. Collect caller spec text (for modular ProofKey) and conjoin `requires` + param refinements
    //    + dominating path guards + local `let` equalities into `caller_ctx`.
    let mut caller_spec_buf = copy_text(item_name, alloc);
    let mut lower = VerifyLowerCtx {
        ir: &mut ir,
        branded,
        params: params.as_slice(),
        locals: blk.locals.as_slice(),
        local_vars: with alloc = alloc { Scratch::new() },
        extra_vars: with alloc = alloc { Scratch::new() },
        alloc,
    };

    if let Some(param_list) = tree.first_child_of_kind(fn_node, SyntaxKind::PARAM_LIST) {
        with alloc = caller_spec_buf.1 { caller_spec_buf.0.push_str(node_source(tree, param_list)) };
        for c in tree.children(param_list) {
            if !tree.get(c).is_some_and(|nd| nd.kind == SyntaxKind::PARAM) {
                continue;
            }
            for pc in tree.children(c) {
                if tree.get(pc).is_some_and(|nd| nd.kind == SyntaxKind::SPEC_CLAUSE) {
                    for expr_node in tree.children(pc) {
                        if tree.get(expr_node).is_some_and(|nd| is_expr_kind(nd.kind))
                            && let Some(p) = lower.lower_pred_src(node_source(tree, expr_node), &[], 0)
                            && let Ok(next) = lower.ir.and(caller_ctx, p, branded)
                        {
                            caller_ctx = next;
                        }
                    }
                }
            }
        }
    }
    for c in tree.children(fn_node) {
        if tree.get(c).is_some_and(|nd| nd.kind == SyntaxKind::SPEC_CLAUSE) {
            with alloc = caller_spec_buf.1 { caller_spec_buf.0.push('|') };
            with alloc = caller_spec_buf.1 { caller_spec_buf.0.push_str(node_source(tree, c)) };
            if let Some(kw_id) = tree.children(c).next()
                && tree.get(kw_id).is_some_and(|k| k.kind == SyntaxKind::REQUIRES_KW)
            {
                for expr_node in tree.children(c) {
                    if tree.get(expr_node).is_some_and(|nd| is_expr_kind(nd.kind))
                        && let Some(p) = lower.lower_pred_src(node_source(tree, expr_node), &[], 0)
                        && let Ok(next) = lower.ir.and(caller_ctx, p, branded)
                    {
                        caller_ctx = next;
                    }
                }
            }
        }
    }
    // Conjoin scalar local `let x = expr;` equalities (e.g. `let n = s.len();`).
    for lb in blk.locals.as_slice() {
        if let Some(rhs) = lower.lower_expr_src(lb.init_src, &[], 0)
            && let Ok(var) = lower.ir.add_var(lb.name, IntSort::Int, branded)
        {
            with alloc = alloc { lower.local_vars.push((lb.name, var)) };
            if let Ok(lhs) = lower.ir.var(var, branded)
                && let Ok(eq) = lower.ir.eq(lhs, rhs, branded)
                && let Ok(next) = lower.ir.and(caller_ctx, eq, branded)
            {
                caller_ctx = next;
            }
        }
    }
    // Conjoin dominating `if` / early-return path guards.
    for g in blk.path_guards.as_slice() {
        if let Some(mut p) = lower.lower_pred_src(g.cond_src, &[], 0) {
            if g.negated {
                if let Ok(np) = lower.ir.not(p, branded) {
                    p = np;
                } else {
                    continue;
                }
            }
            if let Ok(next) = lower.ir.and(caller_ctx, p, branded) {
                caller_ctx = next;
            }
        }
    }

    // 2. Build concrete `(UnsafeObligationKind, VerifyPredId, label, optional callee spec digest)` list.
    struct PendingObligation<'a> {
        kind: UnsafeObligationKind,
        span_offset: u32,
        goal: Option<VerifyPredId>,
        label: Guarded<'a, CapString>,
        callee_spec: Option<SpecDigest>,
    }

    let mut pending: Scratch<'a, PendingObligation<'a>> = with alloc = alloc { Scratch::new() };

    let push_ptr_flag = |pending: &mut Scratch<'a, PendingObligation<'a>>,
                         lower: &mut VerifyLowerCtx<'id, '_, 's, 'a>,
                         ptr_expr: &str,
                         kind: UnsafeObligationKind,
                         flag_label: &str,
                         span_offset: u32| {
        let mut label = copy_text(flag_label, alloc);
        with alloc = label.1 { label.0.push_str(" on `") };
        with alloc = label.1 { label.0.push_str(ptr_expr) };
        with alloc = label.1 { label.0.push('`') };
        let flag_var = lower.resolve_ptr_param(ptr_expr, 0).and_then(|param| match kind {
            UnsafeObligationKind::PtrNonNull => param.non_null,
            UnsafeObligationKind::PtrAligned => param.aligned,
            UnsafeObligationKind::PtrInBounds => param.live,
            UnsafeObligationKind::ValidBitPattern => param.valid_bits,
            UnsafeObligationKind::NoMutableAlias => param.no_mut_alias,
            UnsafeObligationKind::CustomInvariant => None,
        });
        let goal = flag_var.and_then(|var| {
            let lhs = lower.ir.var(var, branded).ok()?;
            let one = lower.ir.const_int(1, branded).ok()?;
            lower.ir.eq(lhs, one, branded).ok()
        });
        with alloc = alloc {
            pending.push(PendingObligation {
                kind,
                span_offset,
                goal,
                label,
                callee_spec: None,
            })
        };
    };

    // If a non-vacuous `#[blaze::proof(Q)]` was explicitly attached, verify `caller_ctx => Q`
    // as well (vacuous `#[blaze::proof(true)]` never suppresses extracted obligations!).
    if let Some(pred_src) = blk.proof_pred
        && !is_vacuous_proof_pred(pred_src)
    {
        let mut label = copy_text("#[blaze::proof(", alloc);
        with alloc = label.1 { label.0.push_str(pred_src) };
        with alloc = label.1 { label.0.push_str(")]") };
        let goal = lower.lower_pred_src(pred_src, &[], 0);
        with alloc = alloc {
            pending.push(PendingObligation {
                kind: UnsafeObligationKind::CustomInvariant,
                span_offset: blk.span_offset,
                goal,
                label,
                callee_spec: None,
            })
        };
    }

    for op in blk.ops.as_slice() {
        match op {
            ExtractedUnsafeOp::CalleeRequires { callee_idx, args, span_offset } => {
                let Some(callee) = callees.get(*callee_idx) else {
                    continue;
                };
                if callee.requires_srcs.is_empty() {
                    let mut label = copy_text("unsafe fn `", alloc);
                    with alloc = label.1 { label.0.push_str(callee.name) };
                    with alloc = label.1 { label.0.push_str("` has no `requires(...)` safety contract") };
                    with alloc = alloc {
                        pending.push(PendingObligation {
                            kind: UnsafeObligationKind::CustomInvariant,
                            span_offset: *span_offset,
                            goal: None,
                            label,
                            callee_spec: Some(callee.spec_digest),
                        })
                    };
                    continue;
                }
                let mut subst: Scratch<'a, (&str, &str)> = with alloc = alloc { Scratch::new() };
                for (p, a) in callee.param_names.as_slice().iter().zip(args.as_slice().iter()) {
                    with alloc = alloc { subst.push((*p, *a)) };
                }
                for req in callee.requires_srcs.as_slice() {
                    let goal = lower.lower_pred_src(req.0.as_str(), subst.as_slice(), 0);
                    let mut label = copy_text("unsafe fn `", alloc);
                    with alloc = label.1 { label.0.push_str(callee.name) };
                    with alloc = label.1 { label.0.push_str("` requires `") };
                    with alloc = label.1 { label.0.push_str(req.0.as_str()) };
                    with alloc = label.1 { label.0.push('`') };
                    with alloc = alloc {
                        pending.push(PendingObligation {
                            kind: UnsafeObligationKind::CustomInvariant,
                            span_offset: *span_offset,
                            goal,
                            label,
                            callee_spec: Some(callee.spec_digest),
                        })
                    };
                }
            }
            ExtractedUnsafeOp::SliceUnchecked { recv_expr, idx_expr, is_mut, span_offset } => {
                let slice_len_var = lower
                    .resolve_ptr_param(recv_expr, 0)
                    .and_then(|param| param.slice_len);
                let bounds_goal = slice_len_var.and_then(|len_var| {
                    let idx_e = lower.lower_expr_src(idx_expr, &[], 0)?;
                    let zero = lower.ir.const_int(0, branded).ok()?;
                    let len_e = lower.ir.var(len_var, branded).ok()?;
                    let ge_zero = lower.ir.le(zero, idx_e, branded).ok()?;
                    let lt_len = lower.ir.lt(idx_e, len_e, branded).ok()?;
                    lower.ir.and(ge_zero, lt_len, branded).ok()
                });
                let mut label = copy_text("slice bounds `0 <= ", alloc);
                with alloc = label.1 { label.0.push_str(idx_expr) };
                with alloc = label.1 { label.0.push_str(" < ") };
                with alloc = label.1 { label.0.push_str(recv_expr) };
                with alloc = label.1 { label.0.push_str(".len()`") };
                with alloc = alloc {
                    pending.push(PendingObligation {
                        kind: UnsafeObligationKind::PtrInBounds,
                        span_offset: *span_offset,
                        goal: bounds_goal,
                        label,
                        callee_spec: None,
                    })
                };
                if *is_mut {
                    push_ptr_flag(
                        &mut pending,
                        &mut lower,
                        recv_expr,
                        UnsafeObligationKind::NoMutableAlias,
                        "no mutable alias",
                        *span_offset,
                    );
                }
            }
            ExtractedUnsafeOp::SliceFromRawParts { ptr_expr, len_expr, is_mut, span_offset } => {
                push_ptr_flag(
                    &mut pending,
                    &mut lower,
                    ptr_expr,
                    UnsafeObligationKind::PtrNonNull,
                    "from_raw_parts non-null",
                    *span_offset,
                );
                push_ptr_flag(
                    &mut pending,
                    &mut lower,
                    ptr_expr,
                    UnsafeObligationKind::PtrAligned,
                    "from_raw_parts aligned",
                    *span_offset,
                );
                let raw_parts_vars = lower
                    .resolve_ptr_param(ptr_expr, 0)
                    .and_then(|param| Some((param.live?, param.slice_len)));
                let len_goal = raw_parts_vars.and_then(|(live, opt_slen)| {
                    let live_e = lower.ir.var(live, branded).ok()?;
                    let one = lower.ir.const_int(1, branded).ok()?;
                    let live_ok = lower.ir.eq(live_e, one, branded).ok()?;
                    let len_e = lower.lower_expr_src(len_expr, &[], 0)?;
                    let zero = lower.ir.const_int(0, branded).ok()?;
                    let nonneg = lower.ir.le(zero, len_e, branded).ok()?;
                    let base_ok = lower.ir.and(live_ok, nonneg, branded).ok()?;
                    if let Some(slen) = opt_slen {
                        let slen_e = lower.ir.var(slen, branded).ok()?;
                        let within = lower.ir.le(len_e, slen_e, branded).ok()?;
                        lower.ir.and(base_ok, within, branded).ok()
                    } else {
                        Some(base_ok)
                    }
                });
                let mut label = copy_text("from_raw_parts in-bounds `", alloc);
                with alloc = label.1 { label.0.push_str(ptr_expr) };
                with alloc = label.1 { label.0.push_str(", ") };
                with alloc = label.1 { label.0.push_str(len_expr) };
                with alloc = label.1 { label.0.push('`') };
                with alloc = alloc {
                    pending.push(PendingObligation {
                        kind: UnsafeObligationKind::PtrInBounds,
                        span_offset: *span_offset,
                        goal: len_goal,
                        label,
                        callee_spec: None,
                    })
                };
                if *is_mut {
                    push_ptr_flag(
                        &mut pending,
                        &mut lower,
                        ptr_expr,
                        UnsafeObligationKind::NoMutableAlias,
                        "from_raw_parts_mut no mutable alias",
                        *span_offset,
                    );
                }
            }
            ExtractedUnsafeOp::RawDeref { ptr_expr, span_offset } => {
                push_ptr_flag(&mut pending, &mut lower, ptr_expr, UnsafeObligationKind::PtrNonNull, "raw deref non-null", *span_offset);
                push_ptr_flag(&mut pending, &mut lower, ptr_expr, UnsafeObligationKind::PtrAligned, "raw deref aligned", *span_offset);
                push_ptr_flag(&mut pending, &mut lower, ptr_expr, UnsafeObligationKind::PtrInBounds, "raw deref live/in-bounds", *span_offset);
                push_ptr_flag(&mut pending, &mut lower, ptr_expr, UnsafeObligationKind::ValidBitPattern, "raw deref valid bit pattern", *span_offset);
            }
            ExtractedUnsafeOp::PtrOp {
                op_name,
                ptr_expr,
                offset_expr,
                dst_expr,
                needs_non_null,
                needs_aligned,
                needs_in_bounds,
                needs_valid_bits,
                needs_no_mut_alias,
                span_offset,
            } => {
                if *needs_non_null {
                    push_ptr_flag(&mut pending, &mut lower, ptr_expr, UnsafeObligationKind::PtrNonNull, op_name, *span_offset);
                }
                if *needs_aligned {
                    push_ptr_flag(&mut pending, &mut lower, ptr_expr, UnsafeObligationKind::PtrAligned, op_name, *span_offset);
                }
                if *needs_in_bounds {
                    if let Some(off) = offset_expr {
                        let off_vars = lower
                            .resolve_ptr_param(ptr_expr, 0)
                            .and_then(|param| Some((param.live?, param.slice_len)));
                        let off_goal = off_vars.and_then(|(live, opt_slen)| {
                            let live_e = lower.ir.var(live, branded).ok()?;
                            let one = lower.ir.const_int(1, branded).ok()?;
                            let live_ok = lower.ir.eq(live_e, one, branded).ok()?;
                            let off_e = lower.lower_expr_src(off, &[], 0)?;
                            let zero = lower.ir.const_int(0, branded).ok()?;
                            let ge_zero = lower.ir.le(zero, off_e, branded).ok()?;
                            let base_ok = lower.ir.and(live_ok, ge_zero, branded).ok()?;
                            if let Some(slen) = opt_slen {
                                let slen_e = lower.ir.var(slen, branded).ok()?;
                                let within = lower.ir.le(off_e, slen_e, branded).ok()?;
                                lower.ir.and(base_ok, within, branded).ok()
                            } else {
                                Some(base_ok)
                            }
                        });
                        let mut label = copy_text(op_name, alloc);
                        with alloc = label.1 { label.0.push_str(" offset in-bounds `") };
                        with alloc = label.1 { label.0.push_str(off) };
                        with alloc = label.1 { label.0.push('`') };
                        with alloc = alloc {
                            pending.push(PendingObligation {
                                kind: UnsafeObligationKind::PtrInBounds,
                                span_offset: *span_offset,
                                goal: off_goal,
                                label,
                                callee_spec: None,
                            })
                        };
                    } else {
                        push_ptr_flag(&mut pending, &mut lower, ptr_expr, UnsafeObligationKind::PtrInBounds, op_name, *span_offset);
                    }
                }
                if *needs_valid_bits {
                    push_ptr_flag(&mut pending, &mut lower, ptr_expr, UnsafeObligationKind::ValidBitPattern, op_name, *span_offset);
                }
                if *needs_no_mut_alias {
                    let target = dst_expr.unwrap_or(ptr_expr);
                    push_ptr_flag(&mut pending, &mut lower, target, UnsafeObligationKind::NoMutableAlias, op_name, *span_offset);
                }
                if let Some(dst) = dst_expr {
                    push_ptr_flag(&mut pending, &mut lower, dst, UnsafeObligationKind::PtrNonNull, op_name, *span_offset);
                    push_ptr_flag(&mut pending, &mut lower, dst, UnsafeObligationKind::PtrAligned, op_name, *span_offset);
                    push_ptr_flag(&mut pending, &mut lower, dst, UnsafeObligationKind::PtrInBounds, op_name, *span_offset);
                }
            }
            ExtractedUnsafeOp::Transmute { span_offset } => {
                // `transmute` bit-pattern validity cannot be discharged without explicit proof or trust.
                let goal = lower.ir.pred_false(branded).ok();
                with alloc = alloc {
                    pending.push(PendingObligation {
                        kind: UnsafeObligationKind::ValidBitPattern,
                        span_offset: *span_offset,
                        goal,
                        label: copy_text("transmute requires proved bit-pattern validity or #[blaze::trust(unsafe, reason = \"..\")]", alloc),
                        callee_spec: None,
                    })
                };
            }
            ExtractedUnsafeOp::Assume { cond_expr, span_offset } => {
                let (goal, label) = match cond_expr {
                    Some(cond) => {
                        let mut l = copy_text("assume(`", alloc);
                        with alloc = l.1 { l.0.push_str(cond) };
                        with alloc = l.1 { l.0.push_str("`)") };
                        (lower.lower_pred_src(cond, &[], 0), l)
                    }
                    None => (
                        lower.ir.pred_false(branded).ok(),
                        copy_text("unreachable_unchecked() path must be provably unreachable", alloc),
                    ),
                };
                with alloc = alloc {
                    pending.push(PendingObligation {
                        kind: UnsafeObligationKind::CustomInvariant,
                        span_offset: *span_offset,
                        goal,
                        label,
                        callee_spec: None,
                    })
                };
            }
        }
    }

    // 3. Discharge every pending obligation through `blaze-verify`'s solver + `ProofKernel` + `ProofDb`.
    let caller_body_src = tree
        .first_child_of_kind(fn_node, SyntaxKind::BLOCK_EXPR)
        .map(|b| node_source(tree, b))
        .unwrap_or("");
    let caller_spec_digest = SpecDigest::from_bytes(caller_spec_buf.0.as_bytes());
    let mut cert_hasher = blaze_blake3::Hasher::new();
    let mut total_steps: u32 = 0;

    for (ob_idx, pend) in pending.as_slice().iter().enumerate() {
        let Some(goal_pred) = pend.goal else {
            let mut msg = copy_text("unproven unsafe obligation: ", alloc);
            with alloc = msg.1 { msg.0.push_str(pend.label.0.as_str()) };
            return report_refused(item_name, ObligationKind::UnsafeProof, msg, alloc);
        };
        let Ok(implication) = lower.ir.implies(caller_ctx, goal_pred, branded) else {
            return report_refused(
                item_name,
                ObligationKind::UnsafeProof,
                copy_text("failed to build implication predicate in `blaze-verify`", alloc),
                alloc,
            );
        };

        // Mix obligation identity into caller body digest (still strictly independent of callee bodies!).
        let mut body_key_buf = copy_text(caller_body_src, alloc);
        with alloc = body_key_buf.1 {
            format_into(
                &mut body_key_buf.0,
                format_args!("|ob:{}:{}:{}", pend.span_offset, pend.kind.wire_tag(), ob_idx),
            );
        }
        let ob_body_digest = BodyDigest::from_bytes(body_key_buf.0.as_bytes());
        let callee_specs_arr = pend.callee_spec.map(|d| [d]);
        let callee_specs_slice: &[SpecDigest] = match callee_specs_arr.as_ref() {
            Some(a) => a,
            None => &[],
        };
        let proof_key = ProofKey::derive(ob_body_digest, caller_spec_digest, callee_specs_slice);
        let mut ob = UnsafeObligation::new(
            ItemId(fn_node),
            pend.span_offset,
            pend.kind,
            implication,
        );

        match prove_or_reuse_unsafe_obligation(&mut ob, lower.ir, proof_key, proof_db, branded) {
            Ok(UnsafeCachedDischarge::CacheHit { cert }) => {
                telemetry.cache_hits += 1;
                cert_hasher.update(cert.cert_digest().as_bytes());
                total_steps = total_steps.saturating_add(1);
            }
            Ok(UnsafeCachedDischarge::ProvedAndCached { cert, backing_proof }) => {
                telemetry.fresh_proofs += 1;
                cert_hasher.update(cert.cert_digest().as_bytes());
                total_steps = total_steps.saturating_add(backing_proof.vc_count().max(1));
            }
            Ok(UnsafeCachedDischarge::Counterexample { model, .. }) => {
                let ce_text = format_verify_model(lower.ir, &model, alloc);
                model.free(branded);
                let mut reason = copy_text("violated unsafe obligation: ", alloc);
                with alloc = reason.1 { reason.0.push_str(pend.label.0.as_str()) };
                return ObligationReport {
                    item: copy_text(item_name, alloc),
                    kind: ObligationKind::UnsafeProof,
                    status: ProveStatus::Refuted,
                    axioms: with alloc = alloc { Scratch::new() },
                    round_trip_verified: false,
                    fuel_used: 0,
                    proof_steps: 0,
                    cert_blake3: None,
                    export_text: None,
                    pcc_wire: None,
                    synthesized_expr: None,
                    counterexample: Some(ce_text),
                    reason: Some(reason),
                };
            }
            Ok(UnsafeCachedDischarge::Unknown { steps_used, .. }) => {
                let mut reason = copy_text("could not discharge unsafe obligation: ", alloc);
                with alloc = reason.1 { reason.0.push_str(pend.label.0.as_str()) };
                return ObligationReport {
                    item: copy_text(item_name, alloc),
                    kind: ObligationKind::UnsafeProof,
                    status: ProveStatus::Open,
                    axioms: with alloc = alloc { Scratch::new() },
                    round_trip_verified: false,
                    fuel_used: steps_used,
                    proof_steps: 0,
                    cert_blake3: None,
                    export_text: None,
                    pcc_wire: None,
                    synthesized_expr: None,
                    counterexample: None,
                    reason: Some(reason),
                };
            }
            Err(_) => {
                let mut reason = copy_text("proof kernel rejected unsafe obligation: ", alloc);
                with alloc = reason.1 { reason.0.push_str(pend.label.0.as_str()) };
                return report_refused(item_name, ObligationKind::UnsafeProof, reason, alloc);
            }
        }
    }

    let combined_digest = cert_hasher.finalize();
    let digest_hex = bytes_to_hex(&combined_digest, alloc);
    let mut note = guard(CapString::new(), alloc);
    with alloc = note.1 {
        format_into(
            &mut note.0,
            format_args!(
                "discharged {} unsafe obligation(s) via blaze-verify ProofKernel + ProofDb (fresh={}, cached={})",
                pending.len(),
                telemetry.fresh_proofs,
                telemetry.cache_hits,
            ),
        );
    }
    ObligationReport {
        item: copy_text(item_name, alloc),
        kind: ObligationKind::UnsafeProof,
        status: ProveStatus::Proved,
        axioms: with alloc = alloc { Scratch::new() },
        round_trip_verified: true,
        fuel_used: 0,
        proof_steps: total_steps.max(1),
        cert_blake3: Some(digest_hex),
        export_text: None,
        pcc_wire: None,
        synthesized_expr: None,
        counterexample: None,
        reason: Some(note),
    }
}

/// Lowers `requires ∧ param_wheres → <pred>` for a `#[blaze::proof(<pred>)] unsafe { ... }`
/// obligation into a theorem `CicFn`.
fn lower_unsafe_proof_obligation<'s, 'a>(
    tree: &CstTree<'s, 'a>,
    fn_node: u32,
    fn_name: &str,
    pred_src: &'s str,
    alloc: Alloc<'a>,
    cic_alloc: Alloc<'s>,
) -> Result<CicFn<'s>, Guarded<'a, CapString>> {
    let (_, base_res) =
        lower_fn_node_with_options(tree, fn_node, fn_name, false, true, alloc, cic_alloc);
    let base_fn = base_res?;

    let mut thm = CicFn::new_in(fn_name, CicTy::Bool, cic_alloc);
    thm.set_theorem(true);
    let mut params: Scratch<'a, (&'s str, u32, CicTy)> = with alloc = alloc { Scratch::new() };
    let mut any_signed = false;
    let mut any_unsigned = false;
    for param in base_fn.params.as_slice() {
        if matches!(param.ty, CicTy::Int(_)) {
            any_signed = true;
        }
        if matches!(param.ty, CicTy::Uint(_)) {
            any_unsigned = true;
        }
        let pidx = thm.add_param(param.name, param.ty);
        with alloc = alloc { params.push((param.name, pidx, param.ty)) };
    }
    // Copy existing expression pool & requires from `base_fn` into `thm`.
    for &expr in base_fn.exprs.as_slice() {
        let _ = thm.push_expr(expr);
    }
    for &req in base_fn.requires.as_slice() {
        thm.add_requires(req);
    }

    let pred_tree = CstTree::parse_with_entry(pred_src, TopEntryPoint::Expr, alloc);
    let pred_root = pred_tree
        .nodes
        .as_slice()
        .iter()
        .enumerate()
        .find_map(|(i, nd)| {
            if is_expr_kind(nd.kind) && nd.kind != SyntaxKind::MACRO_EXPR {
                u32::try_from(i).ok()
            } else {
                None
            }
        })
        .ok_or_else(|| {
            let mut msg = copy_text("could not parse #[blaze::proof(...)] predicate `", alloc);
            with alloc = msg.1 { msg.0.push_str(pred_src) };
            with alloc = msg.1 { msg.0.push('`') };
            msg
        })?;

    let default_signed = any_signed && !any_unsigned;
    let mut pred_lowerer = ExprLowerer {
        tree: &pred_tree,
        cic_fn: thm,
        params,
        locals: with alloc = alloc { Scratch::new() },
        ret_name: None,
        ret_ty: CicTy::Bool,
        self_binding: None,
        default_signed,
        alloc,
    };
    let (pred_id, _) = pred_lowerer.lower_expr(pred_root, false, default_signed, 0)?;
    pred_lowerer.cic_fn.set_body(pred_id);
    Ok(pred_lowerer.cic_fn)
}

/// Audits every `unsafe { ... }` block inside `fn_node`:
/// - When concrete unsafe operations or local `unsafe fn` calls with `requires(...)` are present
///   (and not explicitly covered by `#[blaze::trust(unsafe, reason = "..")]`), discharges EVERY
///   extracted obligation via `blaze-verify` (`ValidEntryArgs` + unbounded solver + `ProofKernel` +
///   modular `ProofDb`), rejecting vacuous `#[blaze::proof(true)]` proofs!
/// - Otherwise, for `#[blaze::proof(P)]`: proves `requires ∧ param_wheres → P` via `bv_lrat` + `BLAZE-PCC-V1`.
/// - Unproven `unsafe` with no `#[blaze::proof]`, no fn contract, and no `#[blaze::trust]`:
///   when `crate_has_blaze_verify` is enabled (`#![feature(blaze_verify)]`), emits an explicit
///   `ObligationKind::UnsafeProof` `Refused` diagnostic; ordinary Rust files without
///   `#![feature(blaze_verify)]` are left unchanged (Rule 4 `superset-of-rust`).
fn prove_unsafe_blocks_in_fn<'id, 'a, 's>(
    tree: &CstTree<'s, 'a>,
    fn_node: u32,
    fn_name: &'s str,
    qual: &str,
    body_node: u32,
    callees: &[UnsafeCalleeEntry<'s, 'a>],
    crate_has_blaze_verify: bool,
    fn_has_contract: bool,
    fn_has_trust: bool,
    opts: ProveOpts,
    alloc: Alloc<'a>,
    cic_alloc: Alloc<'s>,
    branded: &BrandedAlloc<'id, Alloc<'a>>,
    proof_db: &mut ProofDb<'id>,
    telemetry: &mut UnsafeProveTelemetry,
    reports: &mut Scratch<'a, ObligationReport<'a>>,
) {
    let fn_start = tree.get(fn_node).map_or(0, |n| n.start);
    let mut guards: Scratch<'a, PathGuard<'s>> = with alloc = alloc { Scratch::new() };
    let mut locals: Scratch<'a, LocalBinding<'s>> = with alloc = alloc { Scratch::new() };
    let mut blocks: Scratch<'a, DiscoveredUnsafe<'s, 'a>> = with alloc = alloc { Scratch::new() };
    collect_unsafe_blocks_rec(
        tree,
        body_node,
        None,
        fn_start,
        callees,
        &mut guards,
        &mut locals,
        0,
        alloc,
        &mut blocks,
    );
    if blocks.is_empty() {
        return;
    }

    let multiple = blocks.len() > 1;
    for (idx, blk) in blocks.as_slice().iter().enumerate() {
        let mut item_name = copy_text(qual, alloc);
        with alloc = item_name.1 { item_name.0.push_str("::unsafe_proof") };
        if multiple {
            with alloc = item_name.1 { format_into(&mut item_name.0, format_args!("#{idx}")); }
        }

        if blk.has_trust || fn_has_trust {
            continue;
        }

        // If concrete unsafe operations (including modular `unsafe fn` calls with `requires(...)`,
        // `slice::get_unchecked`, `ptr::read/write/copy/add`, raw `*p`, `transmute`, `assume`)
        // were extracted, discharge EVERY obligation through `blaze-verify` + `ProofDb`!
        let has_callee_op = blk.ops.as_slice().iter().any(|op| {
            matches!(op, ExtractedUnsafeOp::CalleeRequires { .. })
        });
        let should_discharge_ops = !blk.ops.is_empty()
            && (has_callee_op || crate_has_blaze_verify || blk.proof_pred.is_some() || fn_has_contract);

        if should_discharge_ops {
            let rep = discharge_extracted_unsafe_ops(
                tree,
                fn_node,
                item_name.0.as_str(),
                blk,
                callees,
                alloc,
                branded,
                proof_db,
                telemetry,
            );
            with alloc = alloc { reports.push(rep) };
            continue;
        }

        if let Some(pred_src) = blk.proof_pred {
            if is_vacuous_proof_pred(pred_src) {
                with alloc = alloc {
                    reports.push(report_refused(
                        item_name.0.as_str(),
                        ObligationKind::UnsafeProof,
                        copy_text(
                            "vacuous #[blaze::proof(true)] is refused: state a concrete safety invariant or mark an irreducible boundary with #[blaze::trust(unsafe, reason = \"..\")]",
                            alloc,
                        ),
                        alloc,
                    ))
                };
                continue;
            }
            match lower_unsafe_proof_obligation(tree, fn_node, fn_name, pred_src, alloc, cic_alloc) {
                Ok(thm_fn) => {
                    with alloc = alloc { reports.push(prove_cic_fn_bv_or_cic(
                        item_name.0.as_str(),
                        ObligationKind::UnsafeProof,
                        &thm_fn,
                        opts,
                        alloc,
                        cic_alloc,
                    )) };
                }
                Err(reason) => {
                    with alloc = alloc { reports.push(report_refused(
                        item_name.0.as_str(),
                        ObligationKind::UnsafeProof,
                        reason,
                        alloc,
                    )) };
                }
            }
        } else if crate_has_blaze_verify && !fn_has_contract {
            with alloc = alloc { reports.push(report_refused(
                item_name.0.as_str(),
                ObligationKind::UnsafeProof,
                copy_text("unproven unsafe block: attach #[blaze::proof(<invariant>)] for LRAT verification or #[blaze::trust(unsafe, reason = \"..\")] for an irreducible hardware/FFI boundary", alloc),
                alloc,
            )) };
        }
    }
}

/// Zero-allocation, single-pass lexical pre-filter returning `true` iff `source` contains any
/// non-comment, non-string token that could possibly produce a verification obligation in
/// [`prove_source_text`]:
/// - `blaze_verify` (`#![feature(blaze_verify)]`, including proof-carrying `unsafe` enforcement)
/// - `blaze::theorem`, `blaze::synthesize`, `blaze::proof`, `blaze::secret`,
///   `blaze::constant_time`, `blaze::implicit_overflow`, `blaze::contract_test`
/// - `ensures`, `recommends`, `decreases` specification keywords
/// - `is` pattern-type refinement keyword (`-> T is ...`)
/// - `-> (ident:` named return type (`-> (r: T where ...)`)
///
/// Guarantees zero false negatives while allowing ordinary Rust files (including comments
/// mentioning `requires`/`ensures`/`is`) to skip full CST parsing in O(N) byte time.
pub(crate) fn source_may_have_verification_obligations(source: &str) -> bool {
    let bytes = source.as_bytes();
    let mut i = 0usize;

    let is_ident_start = |b: u8| b.is_ascii_alphabetic() || b == b'_';
    let is_ident_cont = |b: u8| b.is_ascii_alphanumeric() || b == b'_';

    while let Some(&b) = bytes.get(i) {
        if let Some(next_i) = skip_rust_comment_or_literal(bytes, i) {
            i = next_i;
            continue;
        }

        // 6. Named return type: `-> (ident:` (for `-> (r: T where ...)`)
        if b == b'-' && bytes.get(i + 1) == Some(&b'>') {
            let mut j = i + 2;
            while bytes.get(j).is_some_and(u8::is_ascii_whitespace) {
                j += 1;
            }
            if bytes.get(j) == Some(&b'(') {
                j += 1;
                while bytes.get(j).is_some_and(u8::is_ascii_whitespace) {
                    j += 1;
                }
                if bytes.get(j).is_some_and(|&c| is_ident_start(c)) {
                    while bytes.get(j).is_some_and(|&c| is_ident_cont(c)) {
                        j += 1;
                    }
                    while bytes.get(j).is_some_and(u8::is_ascii_whitespace) {
                        j += 1;
                    }
                    if bytes.get(j) == Some(&b':') && bytes.get(j + 1) != Some(&b':') {
                        return true;
                    }
                }
            }
            i += 2;
            continue;
        }

        // 7. Identifier tokens & `blaze::<attr>` paths
        if is_ident_start(b) {
            let start = i;
            i += 1;
            while bytes.get(i).is_some_and(|&c| is_ident_cont(c)) {
                i += 1;
            }
            let word = bytes.get(start..i).unwrap_or_default();
            if matches!(
                word,
                b"blaze_verify" | b"requires" | b"ensures" | b"recommends" | b"decreases" | b"is"
            ) {
                return true;
            }
            if word == b"blaze" {
                let mut j = i;
                while bytes.get(j).is_some_and(u8::is_ascii_whitespace) {
                    j += 1;
                }
                if bytes.get(j) == Some(&b':') && bytes.get(j + 1) == Some(&b':') {
                    j += 2;
                    while bytes.get(j).is_some_and(u8::is_ascii_whitespace) {
                        j += 1;
                    }
                    if bytes.get(j).is_some_and(|&c| is_ident_start(c)) {
                        let s2 = j;
                        j += 1;
                        while bytes.get(j).is_some_and(|&c| is_ident_cont(c)) {
                            j += 1;
                        }
                        if matches!(
                            bytes.get(s2..j).unwrap_or_default(),
                            b"theorem"
                                | b"synthesize"
                                | b"proof"
                                | b"secret"
                                | b"constant_time"
                                | b"implicit_overflow"
                                | b"contract_test"
                        ) {
                            return true;
                        }
                    }
                }
            }
            continue;
        }

        i += 1;
    }

    false
}

/// Discovers, lowers, and proves every `#[blaze::theorem]`, `requires`/`ensures` / inline
/// refinement contract, `#[blaze::synthesize]` spec, `#[blaze::proof]` / unproven `unsafe`,
/// `#![deny(blaze::implicit_overflow)]` arithmetic obligation, and `#[blaze::secret]` /
/// `#[blaze::constant_time]` 2-safety non-interference obligation inside `source`.
pub(crate) fn prove_source_text<'a, 's>(
    display_path: &str,
    source: &'s str,
    opts: ProveOpts,
    alloc: Alloc<'a>,
    reports: &mut Scratch<'a, ObligationReport<'a>>,
) where
    'a: 's,
{
    with_brand(|brand| {
        let branded = BrandedAlloc::new(alloc, brand);
        let mut proof_db = LinearGuard::new(ProofDb::new(ProofDbLimits::SHIPPED), |db: ProofDb<'_>| {
            db.free(&branded);
        });
        let mut telemetry = UnsafeProveTelemetry::default();
        prove_source_text_with_db(
            display_path,
            source,
            opts,
            alloc,
            &branded,
            &mut proof_db,
            &mut telemetry,
            reports,
        );
    });
}

/// Same as [`prove_source_text`], threading a caller-owned modular [`ProofDb`] and telemetry
/// sink so callers and Rule-23 tests can reuse cached certificates across callee body edits.
pub(crate) fn prove_source_text_with_db<'id, 'a, 's>(
    display_path: &str,
    source: &'s str,
    opts: ProveOpts,
    alloc: Alloc<'a>,
    branded: &BrandedAlloc<'id, Alloc<'a>>,
    proof_db: &mut ProofDb<'id>,
    telemetry: &mut UnsafeProveTelemetry,
    reports: &mut Scratch<'a, ObligationReport<'a>>,
) where
    'a: 's,
{
    if !source_may_have_verification_obligations(source) {
        return;
    }
    let cic_alloc: Alloc<'s> = alloc;
    let tree = CstTree::parse(source, alloc);
    let _ = tree.parse_errors;
    let callees = collect_unsafe_callees(&tree, alloc);

    // Detect crate-level `#![deny(blaze::implicit_overflow)]` and `#![feature(blaze_verify)]`.
    let mut crate_deny_overflow = false;
    let mut crate_has_blaze_verify = false;
    if !tree.nodes.is_empty() {
        for c in tree.children(0) {
            if tree.get(c).is_some_and(|nd| nd.kind == SyntaxKind::ATTR) {
                if is_deny_implicit_overflow_attr(&tree, c, alloc) {
                    crate_deny_overflow = true;
                }
                if is_feature_blaze_verify_attr(&tree, c, alloc) {
                    crate_has_blaze_verify = true;
                }
            }
        }
    }

    for (idx, node) in tree.nodes.as_slice().iter().enumerate() {
        if node.kind != SyntaxKind::FN {
            continue;
        }
        let Ok(fn_id) = u32::try_from(idx) else {
            continue;
        };

        let mut is_theorem = false;
        let mut is_synthesize = false;
        let mut has_ct_attr = false;
        let mut fn_has_trust = false;
        let mut fn_deny_overflow = crate_deny_overflow;
        let mut has_fn_requires = false;
        let mut has_fn_ensures_or_refused = false;

        for c in tree.children(fn_id) {
            let Some(ch) = tree.get(c) else { continue };
            if ch.kind == SyntaxKind::ATTR {
                if is_blaze_theorem_attr(&tree, c, alloc) {
                    is_theorem = true;
                }
                if is_blaze_synthesize_attr(&tree, c, alloc) {
                    is_synthesize = true;
                }
                if is_blaze_constant_time_attr(&tree, c, alloc) {
                    has_ct_attr = true;
                }
                if is_blaze_trust_attr(&tree, c, alloc) {
                    fn_has_trust = true;
                }
                if is_deny_implicit_overflow_attr(&tree, c, alloc) {
                    fn_deny_overflow = true;
                }
            } else if ch.kind == SyntaxKind::SPEC_CLAUSE {
                if let Some(kw_id) = tree.children(c).next()
                    && let Some(kw) = tree.get(kw_id).map(|k| k.kind)
                {
                    match kw {
                        SyntaxKind::REQUIRES_KW => has_fn_requires = true,
                        SyntaxKind::ENSURES_KW
                        | SyntaxKind::RECOMMENDS_KW
                        | SyntaxKind::DECREASES_KW => has_fn_ensures_or_refused = true,
                        _ => {}
                    }
                }
            }
        }

        // Inspect parameters for inline refinements (`where` / `PATTERN_TYPE`) and `#[blaze::secret]`.
        let mut has_param_refinement = false;
        let mut secret_mask: Scratch<'a, bool> = with alloc = alloc { Scratch::new() };
        let mut has_secret_param = false;
        if let Some(param_list) = tree.first_child_of_kind(fn_id, SyntaxKind::PARAM_LIST) {
            for c in tree.children(param_list) {
                if !tree.get(c).is_some_and(|nd| nd.kind == SyntaxKind::PARAM) {
                    continue;
                }
                let mut param_is_secret = false;
                for pc in tree.children(c) {
                    let Some(pn) = tree.get(pc) else { continue };
                    if pn.kind == SyntaxKind::ATTR && is_blaze_secret_attr(&tree, pc, alloc) {
                        param_is_secret = true;
                        has_secret_param = true;
                    } else if pn.kind == SyntaxKind::SPEC_CLAUSE
                        || pn.kind == SyntaxKind::PATTERN_TYPE
                    {
                        has_param_refinement = true;
                    }
                }
                with alloc = alloc { secret_mask.push(param_is_secret) };
            }
        }

        // Inspect return type for inline refinements (`-> (r: T where <expr>)` or `-> T is ...`).
        let mut has_ret_refinement = false;
        if let Some(ret_node) = tree.first_child_of_kind(fn_id, SyntaxKind::RET_TYPE) {
            for rc in tree.children(ret_node) {
                if tree
                    .get(rc)
                    .is_some_and(|rn| matches!(rn.kind, SyntaxKind::SPEC_CLAUSE | SyntaxKind::PATTERN_TYPE))
                {
                    has_ret_refinement = true;
                }
            }
        }

        let fn_name = tree
            .first_child_of_kind(fn_id, SyntaxKind::NAME)
            .and_then(|n| tree.find_token(n, SyntaxKind::IDENT, 0))
            .unwrap_or("<anonymous>");

        let mut qual = with alloc = alloc { guard(CapString::with_capacity(display_path.len() + 2 + fn_name.len()), alloc) };
        with alloc = qual.1 { qual.0.push_str(display_path) };
        with alloc = qual.1 { qual.0.push_str("::") };
        with alloc = qual.1 { qual.0.push_str(fn_name) };

        // 1. Inline `#[blaze::synthesize]` CEGIS spec-to-code synthesis.
        if is_synthesize {
            let (_, lowered) = lower_fn_node_with_options(
                &tree,
                fn_id,
                qual.0.as_str(),
                false,
                true,
                alloc,
                cic_alloc,
            );
            match lowered {
                Ok(cic_fn) => {
                    let verdict = synthesize_cic_spec(&cic_fn, CegisOpts::default_fast(), alloc);
                    with alloc = alloc { reports.push(report_from_synth_verdict(qual.0.as_str(), verdict, alloc)) };
                }
                Err(reason) => {
                    with alloc = alloc { reports.push(report_refused(
                        qual.0.as_str(),
                        ObligationKind::Synthesized,
                        reason,
                        alloc,
                    )) };
                }
            }
            continue;
        }

        // 2. Theorems, `requires`/`ensures` contracts, and inline refinement contracts.
        if is_theorem || has_fn_ensures_or_refused || has_ret_refinement {
            let (kind, lowered) = lower_fn_node_with_options(
                &tree,
                fn_id,
                fn_name,
                is_theorem,
                false,
                alloc,
                cic_alloc,
            );
            match lowered {
                Ok(cic_fn) => {
                    with alloc = alloc { reports.push(prove_cic_fn_bv_or_cic(
                        qual.0.as_str(),
                        kind,
                        &cic_fn,
                        opts,
                        alloc,
                        cic_alloc,
                    )) };
                }
                Err(reason) => {
                    with alloc = alloc { reports.push(report_refused(qual.0.as_str(), kind, reason, alloc)) };
                }
            }
        }

        let Some(body_node) = tree.first_child_of_kind(fn_id, SyntaxKind::BLOCK_EXPR) else {
            continue;
        };

        // 3. Proof-carrying `unsafe` (`#[blaze::proof(P)] unsafe { ... }`) & unproven `unsafe`.
        let fn_has_contract =
            has_fn_requires || has_fn_ensures_or_refused || has_param_refinement || has_ret_refinement;
        prove_unsafe_blocks_in_fn(
            &tree,
            fn_id,
            fn_name,
            qual.0.as_str(),
            body_node,
            callees.as_slice(),
            crate_has_blaze_verify,
            fn_has_contract,
            fn_has_trust,
            opts,
            alloc,
            cic_alloc,
            branded,
            proof_db,
            telemetry,
            reports,
        );

        // 4. Static no-overflow checking under `#![deny(blaze::implicit_overflow)]`.
        if fn_deny_overflow && body_has_arith_ops(&tree, body_node, 0) {
            let mut ovf_item = copy_text(qual.0.as_str(), alloc);
            with alloc = ovf_item.1 { ovf_item.0.push_str("::no_overflow") };
            let (_, lowered) = lower_fn_node_with_options(
                &tree,
                fn_id,
                fn_name,
                false,
                false,
                alloc,
                cic_alloc,
            );
            match lowered {
                Ok(cic_fn) => {
                    with alloc = alloc { reports.push(prove_cic_fn_overflow(ovf_item.0.as_str(), &cic_fn, opts, alloc)) };
                }
                Err(reason) => {
                    with alloc = alloc { reports.push(report_refused(
                        ovf_item.0.as_str(),
                        ObligationKind::OverflowSafety,
                        reason,
                        alloc,
                    )) };
                }
            }
        }

        // 5. Inline `#[blaze::secret]` / `#[blaze::constant_time]` 2-safety non-interference.
        if has_secret_param || has_ct_attr {
            if has_ct_attr && !has_secret_param {
                for slot in secret_mask.as_mut_slice() {
                    *slot = true;
                }
            }
            let mut ct_item = copy_text(qual.0.as_str(), alloc);
            with alloc = ct_item.1 { ct_item.0.push_str("::constant_time") };
            let (_, lowered) = lower_fn_node_with_options(
                &tree,
                fn_id,
                fn_name,
                false,
                false,
                alloc,
                cic_alloc,
            );
            match lowered {
                Ok(cic_fn) => {
                    with alloc = alloc { reports.push(prove_cic_fn_constant_time(
                        ct_item.0.as_str(),
                        &cic_fn,
                        secret_mask.as_slice(),
                        opts,
                        alloc,
                    )) };
                }
                Err(reason) => {
                    with alloc = alloc { reports.push(report_refused(
                        ct_item.0.as_str(),
                        ObligationKind::ConstantTime,
                        reason,
                        alloc,
                    )) };
                }
            }
        }
    }
}

// ============================================================================
// Part B: Built-in Live LIR Optimization Certification (`--validate-lir`)
// ============================================================================

fn build_lir_i64_unary<'a>(
    alloc: Alloc<'a>,
    f: impl FnOnce(&mut Builder<Alloc<'a>, Full>, blaze_lir::Value) -> blaze_lir::Value,
) -> Result<Func<Alloc<'a>>, Guarded<'a, CapString>> {
    let mut b = Builder::<Alloc<'a>, Full>::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(LirTy::I64)],
        &[Param::of(LirTy::I64)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(LirTy::I64);
    let out = f(&mut b, x);
    b.ret(&[out]);
    b.finish_checked().map_err(|e| {
        format_scratch(alloc, format_args!("failed to construct LIR fixture: {e}"))
    })
}

fn build_lir_i64_binary<'a>(
    alloc: Alloc<'a>,
    f: impl FnOnce(
        &mut Builder<Alloc<'a>, Full>,
        blaze_lir::Value,
        blaze_lir::Value,
    ) -> blaze_lir::Value,
) -> Result<Func<Alloc<'a>>, Guarded<'a, CapString>> {
    let mut b = Builder::<Alloc<'a>, Full>::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(LirTy::I64), Param::of(LirTy::I64)],
        &[Param::of(LirTy::I64)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(LirTy::I64);
    let y = b.param(LirTy::I64);
    let out = f(&mut b, x, y);
    b.ret(&[out]);
    b.finish_checked().map_err(|e| {
        format_scratch(alloc, format_args!("failed to construct LIR fixture: {e}"))
    })
}

fn build_lir_select<'a>(
    alloc: Alloc<'a>,
    f: impl FnOnce(
        &mut Builder<Alloc<'a>, Full>,
        blaze_lir::Value,
        blaze_lir::Value,
    ) -> blaze_lir::Value,
) -> Result<Func<Alloc<'a>>, Guarded<'a, CapString>> {
    let mut b = Builder::<Alloc<'a>, Full>::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(LirTy::I1), Param::of(LirTy::I64)],
        &[Param::of(LirTy::I64)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let c = b.param(LirTy::I1);
    let a = b.param(LirTy::I64);
    let out = f(&mut b, c, a);
    b.ret(&[out]);
    b.finish_checked().map_err(|e| {
        format_scratch(alloc, format_args!("failed to construct LIR fixture: {e}"))
    })
}

fn record_lir_pair<'a>(
    pass_name: &str,
    before: Result<Func<Alloc<'a>>, Guarded<'a, CapString>>,
    after: Result<Func<Alloc<'a>>, Guarded<'a, CapString>>,
    expect_refuted_control: bool,
    opts: CertValidateOpts,
    alloc: Alloc<'a>,
    reports: &mut Scratch<'a, ObligationReport<'a>>,
) {
    let kind = if expect_refuted_control {
        ObligationKind::LirControl
    } else {
        ObligationKind::LirPass
    };
    let (before, after) = match (before, after) {
        (Ok(b), Ok(a)) => (b, a),
        (Err(e), _) | (_, Err(e)) => {
            with alloc = alloc { reports.push(report_refused(pass_name, kind, e, alloc)) };
            return;
        }
    };

    let outcome = certify_lir_equivalence(pass_name, before.view(), after.view(), opts, alloc);

    if expect_refuted_control {
        match outcome {
            LirCertOutcome::Refuted { reason } => {
                let digest = blake3_hex(reason.as_bytes(), alloc);
                let mut note = copy_text("planted bug caught as Refuted: ", alloc);
                with alloc = note.1 { note.0.push_str(reason.as_str()) };
                with alloc = alloc { reports.push(ObligationReport {
                    item: copy_text(pass_name, alloc),
                    kind,
                    status: ProveStatus::Proved,
                    axioms: with alloc = alloc { Scratch::new() },
                    round_trip_verified: true,
                    fuel_used: 0,
                    proof_steps: 1,
                    cert_blake3: Some(digest),
                    export_text: None,
                    pcc_wire: None,
                    synthesized_expr: None,
                    counterexample: None,
                    reason: Some(note),
                }) };
            }
            LirCertOutcome::Certified(_) => {
                with alloc = alloc { reports.push(report_refused(
                    pass_name,
                    kind,
                    copy_text("SOUNDNESS BUG: planted miscompilation was falsely certified!", alloc),
                    alloc,
                )) };
            }
            LirCertOutcome::Open { remaining_goals, fuel_used } => {
                with alloc = alloc { reports.push(ObligationReport {
                    item: copy_text(pass_name, alloc),
                    kind,
                    status: ProveStatus::Open,
                    axioms: with alloc = alloc { Scratch::new() },
                    round_trip_verified: false,
                    fuel_used,
                    proof_steps: 0,
                    cert_blake3: None,
                    export_text: None,
                    pcc_wire: None,
                    synthesized_expr: None,
                    counterexample: None,
                    reason: Some(copy_text(remaining_goals.as_str(), alloc)),
                }) };
            }
            LirCertOutcome::Unsupported { reason } => {
                with alloc = alloc { reports.push(report_refused(pass_name, kind, copy_text(reason.as_str(), alloc), alloc)) };
            }
        }
        return;
    }

    match outcome {
        LirCertOutcome::Certified(cert) => {
            let digest = blake3_hex(cert.export_text.as_bytes(), alloc);
            with alloc = alloc { reports.push(ObligationReport {
                item: copy_text(pass_name, alloc),
                kind,
                status: ProveStatus::Proved,
                axioms: copy_axioms(cert.axioms.as_slice(), alloc),
                round_trip_verified: cert.round_trip_verified,
                fuel_used: cert.fuel_used,
                proof_steps: cert.proof_steps,
                cert_blake3: Some(digest),
                export_text: Some(copy_text(cert.export_text.as_str(), alloc)),
                pcc_wire: None,
                synthesized_expr: None,
                counterexample: None,
                reason: None,
            }) };
        }
        LirCertOutcome::Refuted { reason } => {
            with alloc = alloc { reports.push(ObligationReport {
                item: copy_text(pass_name, alloc),
                kind,
                status: ProveStatus::Refuted,
                axioms: with alloc = alloc { Scratch::new() },
                round_trip_verified: false,
                fuel_used: 0,
                proof_steps: 0,
                cert_blake3: None,
                export_text: None,
                pcc_wire: None,
                synthesized_expr: None,
                counterexample: None,
                reason: Some(copy_text(reason.as_str(), alloc)),
            }) };
        }
        LirCertOutcome::Open { remaining_goals, fuel_used } => {
            with alloc = alloc { reports.push(ObligationReport {
                item: copy_text(pass_name, alloc),
                kind,
                status: ProveStatus::Open,
                axioms: with alloc = alloc { Scratch::new() },
                round_trip_verified: false,
                fuel_used,
                proof_steps: 0,
                cert_blake3: None,
                export_text: None,
                pcc_wire: None,
                synthesized_expr: None,
                counterexample: None,
                reason: Some(copy_text(remaining_goals.as_str(), alloc)),
            }) };
        }
        LirCertOutcome::Unsupported { reason } => {
            with alloc = alloc { reports.push(report_refused(pass_name, kind, copy_text(reason.as_str(), alloc), alloc)) };
        }
    }
}

fn build_lir_i32_unary<'a>(
    alloc: Alloc<'a>,
    f: impl FnOnce(&mut Builder<Alloc<'a>, Full>, blaze_lir::Value) -> blaze_lir::Value,
) -> Result<Func<Alloc<'a>>, Guarded<'a, CapString>> {
    let mut b = Builder::<Alloc<'a>, Full>::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(LirTy::I32)],
        &[Param::of(LirTy::I32)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(LirTy::I32);
    let out = f(&mut b, x);
    b.ret(&[out]);
    b.finish_checked().map_err(|e| {
        format_scratch(alloc, format_args!("failed to construct LIR fixture: {e}"))
    })
}

fn record_bv_lir_pair<'a>(
    pass_name: &str,
    before: Result<Func<Alloc<'a>>, Guarded<'a, CapString>>,
    after: Result<Func<Alloc<'a>>, Guarded<'a, CapString>>,
    expect_miscompiled_control: bool,
    bv_opts: BvOpts,
    alloc: Alloc<'a>,
    reports: &mut Scratch<'a, ObligationReport<'a>>,
) {
    let kind = if expect_miscompiled_control {
        ObligationKind::LirControl
    } else {
        ObligationKind::LirPass
    };
    let (before, after) = match (before, after) {
        (Ok(b), Ok(a)) => (b, a),
        (Err(e), _) | (_, Err(e)) => {
            with alloc = alloc { reports.push(report_refused(pass_name, kind, e, alloc)) };
            return;
        }
    };

    let verdict = validate_pass_bv_lrat(pass_name, before.view(), after.view(), bv_opts, alloc);

    if expect_miscompiled_control {
        match verdict {
            BvTranslationVerdict::Miscompiled(ce) => {
                let ce_text = format_bv_counterexample(&ce, None, alloc);
                let digest = blake3_hex(ce_text.0.as_bytes(), alloc);
                let mut note = copy_text("planted BV overflow miscompile caught by exact CDCL+LRAT: ", alloc);
                with alloc = note.1 { note.0.push_str(ce_text.0.as_str()) };
                with alloc = alloc { reports.push(ObligationReport {
                    item: copy_text(pass_name, alloc),
                    kind,
                    status: ProveStatus::Proved,
                    axioms: with alloc = alloc { Scratch::new() },
                    round_trip_verified: true,
                    fuel_used: 0,
                    proof_steps: 1,
                    cert_blake3: Some(digest),
                    export_text: None,
                    pcc_wire: None,
                    synthesized_expr: None,
                    counterexample: Some(ce_text),
                    reason: Some(note),
                }) };
            }
            BvTranslationVerdict::Certified(_) => {
                with alloc = alloc { reports.push(report_refused(
                    pass_name,
                    kind,
                    copy_text("SOUNDNESS BUG: planted BV overflow miscompilation was falsely certified!", alloc),
                    alloc,
                )) };
            }
            BvTranslationVerdict::BudgetExceeded { conflicts } => {
                let mut msg = guard(CapString::new(), alloc);
                with alloc = msg.1 { format_into(&mut msg.0, format_args!("BV LIR control exceeded conflict budget ({conflicts})")); }
                with alloc = alloc { reports.push(ObligationReport {
                    item: copy_text(pass_name, alloc),
                    kind,
                    status: ProveStatus::Open,
                    axioms: with alloc = alloc { Scratch::new() },
                    round_trip_verified: false,
                    fuel_used: conflicts,
                    proof_steps: 0,
                    cert_blake3: None,
                    export_text: None,
                    pcc_wire: None,
                    synthesized_expr: None,
                    counterexample: None,
                    reason: Some(msg),
                }) };
            }
            BvTranslationVerdict::Refused { reason } => {
                with alloc = alloc { reports.push(report_refused(pass_name, kind, copy_text(reason.as_str(), alloc), alloc)) };
            }
        }
        return;
    }

    match verdict {
        BvTranslationVerdict::Certified(cert) => {
            let pcc_wire = copy_text(serialize_envelope(&cert.envelope, alloc).as_str(), alloc);
            let export_text = copy_text(pcc_wire.0.as_str(), alloc);
            let digest = copy_text(cert.verified.envelope_hex(alloc).as_str(), alloc);
            with alloc = alloc { reports.push(ObligationReport {
                item: copy_text(cert.pass_name.as_str(), alloc),
                kind,
                status: ProveStatus::Proved,
                axioms: with alloc = alloc { Scratch::new() },
                round_trip_verified: true,
                fuel_used: cert.lrat_cert.conflicts,
                proof_steps: cert.lrat_cert.num_proof_steps.max(1),
                cert_blake3: Some(digest),
                export_text: Some(export_text),
                pcc_wire: Some(pcc_wire),
                synthesized_expr: None,
                counterexample: None,
                reason: None,
            }) };
        }
        BvTranslationVerdict::Miscompiled(ce) => {
            let ce_text = format_bv_counterexample(&ce, None, alloc);
            with alloc = alloc { reports.push(ObligationReport {
                item: copy_text(pass_name, alloc),
                kind,
                status: ProveStatus::Refuted,
                axioms: with alloc = alloc { Scratch::new() },
                round_trip_verified: false,
                fuel_used: 0,
                proof_steps: 0,
                cert_blake3: None,
                export_text: None,
                pcc_wire: None,
                synthesized_expr: None,
                counterexample: Some(ce_text),
                reason: Some(copy_text("BV translation validation caught miscompilation", alloc)),
            }) };
        }
        BvTranslationVerdict::BudgetExceeded { conflicts } => {
            let mut msg = guard(CapString::new(), alloc);
            with alloc = msg.1 { format_into(&mut msg.0, format_args!("BV LIR validation exceeded conflict budget ({conflicts})")); }
            with alloc = alloc { reports.push(ObligationReport {
                item: copy_text(pass_name, alloc),
                kind,
                status: ProveStatus::Open,
                axioms: with alloc = alloc { Scratch::new() },
                round_trip_verified: false,
                fuel_used: conflicts,
                proof_steps: 0,
                cert_blake3: None,
                export_text: None,
                pcc_wire: None,
                synthesized_expr: None,
                counterexample: None,
                reason: Some(msg),
            }) };
        }
        BvTranslationVerdict::Refused { reason } => {
            with alloc = alloc { reports.push(report_refused(pass_name, kind, copy_text(reason.as_str(), alloc), alloc)) };
        }
    }
}

/// Runs Blaze's built-in live symbolic LIR translation validation suite (`--validate-lir`).
pub(crate) fn run_lir_validation_suite<'a>(
    opts: CertValidateOpts,
    alloc: Alloc<'a>,
    reports: &mut Scratch<'a, ObligationReport<'a>>,
) {
    // 1. Algebraic identity: `x + 0 -> x`
    let before = build_lir_i64_unary(alloc, |b, x| {
        let zero = b.iconst(LirTy::I64, 0);
        b.binary(Op::Add, LirFlags::NONE, x, zero)
    });
    let after = build_lir_i64_unary(alloc, |_b, x| x);
    record_lir_pair("lir::add_zero_identity", before, after, false, opts, alloc, reports);

    // 2. Bitwise self-xor cancellation: `x ^ x -> 0`
    let before = build_lir_i64_unary(alloc, |b, x| b.binary(Op::Xor, LirFlags::NONE, x, x));
    let after = build_lir_i64_unary(alloc, |b, _x| b.iconst(LirTy::I64, 0));
    record_lir_pair("lir::xor_self_zero", before, after, false, opts, alloc, reports);

    // 3. Commutativity: `x + y -> y + x`
    let before =
        build_lir_i64_binary(alloc, |b, x, y| b.binary(Op::Add, LirFlags::NONE, x, y));
    let after =
        build_lir_i64_binary(alloc, |b, x, y| b.binary(Op::Add, LirFlags::NONE, y, x));
    record_lir_pair("lir::add_commutativity", before, after, false, opts, alloc, reports);

    // 4. Redundant select elision: `select(c, a, a) -> a`
    let before = build_lir_select(alloc, |b, c, a| b.select(LirFlags::NONE, c, a, a));
    let after = build_lir_select(alloc, |_b, _c, a| a);
    record_lir_pair("lir::select_same_arms", before, after, false, opts, alloc, reports);

    // 5. Constant folding: `17 + 25 -> 42`
    let before = build_lir_i64_unary(alloc, |b, _x| {
        let a = b.iconst(LirTy::I64, 17);
        let c = b.iconst(LirTy::I64, 25);
        b.binary(Op::Add, LirFlags::NONE, a, c)
    });
    let after = build_lir_i64_unary(alloc, |b, _x| b.iconst(LirTy::I64, 42));
    record_lir_pair("lir::const_fold_add", before, after, false, opts, alloc, reports);

    // 6. Semantic guard elision (`semproof` reflexive/NonZero guard fold):
    //    `select(icmp_eq(x, x), x, 0) -> x`
    let before = build_lir_i64_unary(alloc, |b, x| {
        let eq = b.icmp(IntCond::Eq, x, x);
        let zero = b.iconst(LirTy::I64, 0);
        b.select(LirFlags::NONE, eq, x, zero)
    });
    let after = build_lir_i64_unary(alloc, |_b, x| x);
    record_lir_pair(
        "lir::semproof_guard_elision",
        before,
        after,
        false,
        opts,
        alloc,
        reports,
    );

    // 7. Planted-bug control (Rule 23): `x + 1 -> x + 2` MUST be caught as `Refuted`!
    let before = build_lir_i64_unary(alloc, |b, x| {
        let one = b.iconst(LirTy::I64, 1);
        b.binary(Op::Add, LirFlags::NONE, x, one)
    });
    let after = build_lir_i64_unary(alloc, |b, x| {
        let two = b.iconst(LirTy::I64, 2);
        b.binary(Op::Add, LirFlags::NONE, x, two)
    });
    record_lir_pair("lir::planted_bug_control", before, after, true, opts, alloc, reports);

    let bv_opts = BvOpts {
        max_conflicts: BvOpts::default_fast().max_conflicts,
        max_vars: BvOpts::default_fast().max_vars,
        verify_fresh: opts.round_trip_export,
    };

    // 8. Exact 2's-complement 64-bit BV+LRAT certification: `(x + y) - y -> x`
    let before = build_lir_i64_binary(alloc, |b, x, y| {
        let sum = b.binary(Op::Add, LirFlags::NONE, x, y);
        b.binary(Op::Sub, LirFlags::NONE, sum, y)
    });
    let after = build_lir_i64_binary(alloc, |_b, x, _y| x);
    record_bv_lir_pair(
        "lir::bv_add_sub_cancel_i64",
        before,
        after,
        false,
        bv_opts,
        alloc,
        reports,
    );

    // 9. Exact 2's-complement BV+LRAT planted `u32::MAX` overflow miscompile control:
    //    `select(icmp_ugt(x + 1, x), 1, 0) -> 1` MUST be caught at `x = u32::MAX`!
    let before = build_lir_i32_unary(alloc, |b, x| {
        let one = b.iconst(LirTy::I32, 1);
        let zero = b.iconst(LirTy::I32, 0);
        let inc = b.binary(Op::Add, LirFlags::NONE, x, one);
        let gt = b.icmp(IntCond::Ugt, inc, x);
        b.select(LirFlags::NONE, gt, one, zero)
    });
    let after = build_lir_i32_unary(alloc, |b, _x| b.iconst(LirTy::I32, 1));
    record_bv_lir_pair(
        "lir::bv_planted_u32_overflow_control",
        before,
        after,
        true,
        bv_opts,
        alloc,
        reports,
    );
}

// ============================================================================
// Part C: Built-in Live World/State-Machine Induction (`--validate-worlds`)
// ============================================================================

/// Builds a bounded-retry sans-IO state machine specification:
/// - `init_holds_wf`: `retries == 0 => retries <= limit`
/// - `step_preserves_wf`: `retries < limit => retries + 1 <= limit`
/// - `wf_implies_prop`: `retries <= limit => retries <= limit`
fn build_bounded_retry_world<'a>(alloc: Alloc<'a>) -> WorldMachineSpec<'a> {
    let mut init_holds_wf = CicFn::new_in("bounded_retry::init_holds_wf", CicTy::Bool, alloc);
    init_holds_wf.set_theorem(true);
    let r0 = init_holds_wf.add_param("retries", CicTy::Uint(32));
    let l0 = init_holds_wf.add_param("limit", CicTy::Uint(32));
    let p_r0 = init_holds_wf.push_expr(CicExpr::Param(r0));
    let p_l0 = init_holds_wf.push_expr(CicExpr::Param(l0));
    let zero = init_holds_wf.push_expr(CicExpr::UintLit(0));
    let req_init = init_holds_wf.push_expr(CicExpr::BinOp {
        op: CicBinOp::Eq,
        lhs: p_r0,
        rhs: zero,
    });
    init_holds_wf.add_requires(req_init);
    let wf_init = init_holds_wf.push_expr(CicExpr::BinOp {
        op: CicBinOp::Le,
        lhs: p_r0,
        rhs: p_l0,
    });
    init_holds_wf.set_body(wf_init);

    let mut step_preserves_wf =
        CicFn::new_in("bounded_retry::step_preserves_wf", CicTy::Bool, alloc);
    step_preserves_wf.set_theorem(true);
    let r1 = step_preserves_wf.add_param("retries", CicTy::Uint(32));
    let l1 = step_preserves_wf.add_param("limit", CicTy::Uint(32));
    let p_r1 = step_preserves_wf.push_expr(CicExpr::Param(r1));
    let p_l1 = step_preserves_wf.push_expr(CicExpr::Param(l1));
    let one = step_preserves_wf.push_expr(CicExpr::UintLit(1));
    let req_step = step_preserves_wf.push_expr(CicExpr::BinOp {
        op: CicBinOp::Lt,
        lhs: p_r1,
        rhs: p_l1,
    });
    step_preserves_wf.add_requires(req_step);
    let next_r = step_preserves_wf.push_expr(CicExpr::BinOp {
        op: CicBinOp::Add,
        lhs: p_r1,
        rhs: one,
    });
    let wf_next = step_preserves_wf.push_expr(CicExpr::BinOp {
        op: CicBinOp::Le,
        lhs: next_r,
        rhs: p_l1,
    });
    step_preserves_wf.set_body(wf_next);

    let mut wf_implies_prop =
        CicFn::new_in("bounded_retry::wf_implies_prop", CicTy::Bool, alloc);
    wf_implies_prop.set_theorem(true);
    let r2 = wf_implies_prop.add_param("retries", CicTy::Uint(32));
    let l2 = wf_implies_prop.add_param("limit", CicTy::Uint(32));
    let p_r2 = wf_implies_prop.push_expr(CicExpr::Param(r2));
    let p_l2 = wf_implies_prop.push_expr(CicExpr::Param(l2));
    let wf = wf_implies_prop.push_expr(CicExpr::BinOp {
        op: CicBinOp::Le,
        lhs: p_r2,
        rhs: p_l2,
    });
    wf_implies_prop.add_requires(wf);
    wf_implies_prop.set_body(wf);

    WorldMachineSpec {
        // The dependency owns this concrete legacy string; keep its type inferred here.
        name: with alloc = alloc {
            blaze_own::text::format(alloc, format_args!("world::bounded_retry"))
        },
        init_holds_wf,
        step_preserves_wf,
        wf_implies_prop,
    }
}

/// Converts a `CoindVerdict` into a structured `ObligationReport` carrying its `BLAZE-PCC-V1`
/// envelope wire text and 64-hex `envelope_blake3` digest.
fn report_from_coind_verdict<'a>(
    fallback_name: &str,
    verdict: CoindVerdict<'a>,
    alloc: Alloc<'a>,
) -> ObligationReport<'a> {
    match verdict {
        CoindVerdict::Proved { name, init_cert, step_cert, envelope, verified } => {
            let pcc_wire = copy_text(serialize_envelope(&envelope, alloc).as_str(), alloc);
            let export_text = copy_text(pcc_wire.0.as_str(), alloc);
            let digest = copy_text(verified.envelope_hex(alloc).as_str(), alloc);
            let proof_steps = init_cert
                .num_proof_steps
                .saturating_add(step_cert.num_proof_steps)
                .max(1);
            let fuel_used = init_cert.conflicts.saturating_add(step_cert.conflicts);
            ObligationReport {
                item: copy_text(name.as_str(), alloc),
                kind: ObligationKind::WorldMachine,
                status: ProveStatus::Proved,
                axioms: with alloc = alloc { Scratch::new() },
                round_trip_verified: true,
                fuel_used,
                proof_steps,
                cert_blake3: Some(digest),
                export_text: Some(export_text),
                pcc_wire: Some(pcc_wire),
                synthesized_expr: None,
                counterexample: None,
                reason: None,
            }
        }
        CoindVerdict::InitViolated(ce) => {
            let ce_text = format_bv_counterexample(&ce, None, alloc);
            ObligationReport {
                item: copy_text(fallback_name, alloc),
                kind: ObligationKind::WorldMachine,
                status: ProveStatus::Refuted,
                axioms: with alloc = alloc { Scratch::new() },
                round_trip_verified: false,
                fuel_used: 0,
                proof_steps: 0,
                cert_blake3: None,
                export_text: None,
                pcc_wire: None,
                synthesized_expr: None,
                counterexample: Some(ce_text),
                reason: Some(copy_text("coinductive initiation invariant violated", alloc)),
            }
        }
        CoindVerdict::StepViolated(ce) => {
            let ce_text = format_bv_counterexample(&ce, None, alloc);
            ObligationReport {
                item: copy_text(fallback_name, alloc),
                kind: ObligationKind::WorldMachine,
                status: ProveStatus::Refuted,
                axioms: with alloc = alloc { Scratch::new() },
                round_trip_verified: false,
                fuel_used: 0,
                proof_steps: 0,
                cert_blake3: None,
                export_text: None,
                pcc_wire: None,
                synthesized_expr: None,
                counterexample: Some(ce_text),
                reason: Some(copy_text("coinductive consecution step violated invariant", alloc)),
            }
        }
        CoindVerdict::BudgetExceeded { phase, conflicts } => {
            let mut msg = guard(CapString::new(), alloc);
            with alloc = msg.1 { format_into(&mut msg.0, format_args!("coinductive phase `{phase}` exceeded CDCL conflict budget ({conflicts})")); }
            ObligationReport {
                item: copy_text(fallback_name, alloc),
                kind: ObligationKind::WorldMachine,
                status: ProveStatus::Open,
                axioms: with alloc = alloc { Scratch::new() },
                round_trip_verified: false,
                fuel_used: conflicts,
                proof_steps: 0,
                cert_blake3: None,
                export_text: None,
                pcc_wire: None,
                synthesized_expr: None,
                counterexample: None,
                reason: Some(msg),
            }
        }
        CoindVerdict::Refused { reason } => {
            report_refused(fallback_name, ObligationKind::WorldMachine, copy_text(reason.as_str(), alloc), alloc)
        }
    }
}

/// Converts a `KIndVerdict` into a structured `ObligationReport`.
fn report_from_kind_verdict<'a>(
    item_name: &str,
    verdict: KIndVerdict<'a>,
    alloc: Alloc<'a>,
) -> ObligationReport<'a> {
    match verdict {
        KIndVerdict::Proved { name: _, k, base_certs, step_cert, envelope, verified } => {
            let pcc_wire = copy_text(serialize_envelope(&envelope, alloc).as_str(), alloc);
            let export_text = copy_text(pcc_wire.0.as_str(), alloc);
            let digest = copy_text(verified.envelope_hex(alloc).as_str(), alloc);
            let mut proof_steps = step_cert.num_proof_steps;
            let mut fuel_used = step_cert.conflicts;
            for bc in base_certs.as_slice() {
                proof_steps = proof_steps.saturating_add(bc.num_proof_steps);
                fuel_used = fuel_used.saturating_add(bc.conflicts);
            }
            let mut note = guard(CapString::new(), alloc);
            with alloc = note.1 { format_into(&mut note.0, format_args!("k-induction proved at k={k} ({} base cert(s))",
                base_certs.len())); }
            ObligationReport {
                item: copy_text(item_name, alloc),
                kind: ObligationKind::WorldMachine,
                status: ProveStatus::Proved,
                axioms: with alloc = alloc { Scratch::new() },
                round_trip_verified: true,
                fuel_used,
                proof_steps: proof_steps.max(1),
                cert_blake3: Some(digest),
                export_text: Some(export_text),
                pcc_wire: Some(pcc_wire),
                synthesized_expr: None,
                counterexample: None,
                reason: Some(note),
            }
        }
        KIndVerdict::ReachableViolation { violation_step, counterexample } => {
            let ce_text = format_bv_counterexample(&counterexample, None, alloc);
            let mut msg = guard(CapString::new(), alloc);
            with alloc = msg.1 { format_into(&mut msg.0, format_args!("k-induction reachable safety violation at step {violation_step}")); }
            ObligationReport {
                item: copy_text(item_name, alloc),
                kind: ObligationKind::WorldMachine,
                status: ProveStatus::Refuted,
                axioms: with alloc = alloc { Scratch::new() },
                round_trip_verified: false,
                fuel_used: 0,
                proof_steps: 0,
                cert_blake3: None,
                export_text: None,
                pcc_wire: None,
                synthesized_expr: None,
                counterexample: Some(ce_text),
                reason: Some(msg),
            }
        }
        KIndVerdict::BudgetExceeded { k_tried, conflicts } => {
            let mut msg = guard(CapString::new(), alloc);
            with alloc = msg.1 { format_into(&mut msg.0, format_args!("k-induction exceeded budget at k={k_tried} ({conflicts} conflicts)")); }
            ObligationReport {
                item: copy_text(item_name, alloc),
                kind: ObligationKind::WorldMachine,
                status: ProveStatus::Open,
                axioms: with alloc = alloc { Scratch::new() },
                round_trip_verified: false,
                fuel_used: conflicts,
                proof_steps: 0,
                cert_blake3: None,
                export_text: None,
                pcc_wire: None,
                synthesized_expr: None,
                counterexample: None,
                reason: Some(msg),
            }
        }
        KIndVerdict::Refused { reason } => {
            report_refused(item_name, ObligationKind::WorldMachine, copy_text(reason.as_str(), alloc), alloc)
        }
    }
}

/// Converts a `LivenessVerdict` into a structured `ObligationReport`.
fn report_from_liveness_verdict<'a>(
    item_name: &str,
    verdict: LivenessVerdict<'a>,
    alloc: Alloc<'a>,
) -> ObligationReport<'a> {
    match verdict {
        LivenessVerdict::Proved { name: _, rank_cert, envelope, verified } => {
            let pcc_wire = copy_text(serialize_envelope(&envelope, alloc).as_str(), alloc);
            let export_text = copy_text(pcc_wire.0.as_str(), alloc);
            let digest = copy_text(verified.envelope_hex(alloc).as_str(), alloc);
            ObligationReport {
                item: copy_text(item_name, alloc),
                kind: ObligationKind::WorldMachine,
                status: ProveStatus::Proved,
                axioms: with alloc = alloc { Scratch::new() },
                round_trip_verified: true,
                fuel_used: rank_cert.conflicts,
                proof_steps: rank_cert.num_proof_steps.max(1),
                cert_blake3: Some(digest),
                export_text: Some(export_text),
                pcc_wire: Some(pcc_wire),
                synthesized_expr: None,
                counterexample: None,
                reason: Some(copy_text("well-founded unsigned ranking function strictly decreases on every non-done step", alloc)),
            }
        }
        LivenessVerdict::Livelock(ce) => {
            let ce_text = format_bv_counterexample(&ce, None, alloc);
            ObligationReport {
                item: copy_text(item_name, alloc),
                kind: ObligationKind::WorldMachine,
                status: ProveStatus::Refuted,
                axioms: with alloc = alloc { Scratch::new() },
                round_trip_verified: false,
                fuel_used: 0,
                proof_steps: 0,
                cert_blake3: None,
                export_text: None,
                pcc_wire: None,
                synthesized_expr: None,
                counterexample: Some(ce_text),
                reason: Some(copy_text("livelock counterexample: rank failed to decrease on non-done transition", alloc)),
            }
        }
        LivenessVerdict::BudgetExceeded { conflicts } => {
            let mut msg = guard(CapString::new(), alloc);
            with alloc = msg.1 { format_into(&mut msg.0, format_args!("liveness rank proof exceeded budget ({conflicts} conflicts)")); }
            ObligationReport {
                item: copy_text(item_name, alloc),
                kind: ObligationKind::WorldMachine,
                status: ProveStatus::Open,
                axioms: with alloc = alloc { Scratch::new() },
                round_trip_verified: false,
                fuel_used: conflicts,
                proof_steps: 0,
                cert_blake3: None,
                export_text: None,
                pcc_wire: None,
                synthesized_expr: None,
                counterexample: None,
                reason: Some(msg),
            }
        }
        LivenessVerdict::Refused { reason } => {
            report_refused(item_name, ObligationKind::WorldMachine, copy_text(reason.as_str(), alloc), alloc)
        }
    }
}

/// Runs Blaze's built-in sans-IO world/state-machine induction, coinductive 1-step & k-induction,
/// and well-founded liveness ranking proof suite (`--validate-worlds`).
pub(crate) fn run_world_validation_suite<'a>(
    opts: ProveOpts,
    alloc: Alloc<'a>,
    reports: &mut Scratch<'a, ObligationReport<'a>>,
) {
    let retry = build_bounded_retry_world(alloc);
    let verdict = prove_world_machine(&retry, opts, alloc);
    with alloc = alloc { reports.push(report_from_verdict(
        retry.name.as_str(),
        ObligationKind::WorldMachine,
        verdict,
        alloc,
    )) };

    let bv_opts = BvOpts {
        max_conflicts: BvOpts::default_fast().max_conflicts,
        max_vars: BvOpts::default_fast().max_vars,
        verify_fresh: opts.round_trip_export,
    };

    let ring_verdict = prove_coinductive_invariant(&RingBufferMachine, bv_opts, alloc);
    with alloc = alloc { reports.push(report_from_coind_verdict(
        "coind::ring_buffer",
        ring_verdict,
        alloc,
    )) };

    let retry_coind_verdict = prove_coinductive_invariant(&BoundedRetryMachine, bv_opts, alloc);
    with alloc = alloc { reports.push(report_from_coind_verdict(
        "coind::bounded_retry",
        retry_coind_verdict,
        alloc,
    )) };

    let pipeline_k_verdict = prove_coinductive_k_induction(&PipelineStageMachine, 4, bv_opts, alloc);
    with alloc = alloc { reports.push(report_from_kind_verdict(
        "coind::pipeline_k2",
        pipeline_k_verdict,
        alloc,
    )) };

    let countdown_live_verdict = prove_liveness_rank(&CountdownProgressMachine, bv_opts, alloc);
    with alloc = alloc { reports.push(report_from_liveness_verdict(
        "liveness::countdown",
        countdown_live_verdict,
        alloc,
    )) };
}

// ============================================================================
// Part C2: Built-in & Inline Proof-Carrying CEGIS Synthesis Suite (`--synthesize`)
// ============================================================================

/// Converts a `SynthVerdict` into a structured `ObligationReport`.
fn report_from_synth_verdict<'a>(
    fallback_name: &str,
    verdict: SynthVerdict<'a>,
    alloc: Alloc<'a>,
) -> ObligationReport<'a> {
    match verdict {
        SynthVerdict::Synthesized {
            name,
            program: _,
            rust_source,
            cert,
            envelope,
            verified,
            cegis_rounds,
            candidates_pruned,
        } => {
            let pcc_wire = copy_text(serialize_envelope(&envelope, alloc).as_str(), alloc);
            let export_text = copy_text(pcc_wire.0.as_str(), alloc);
            let digest = copy_text(verified.envelope_hex(alloc).as_str(), alloc);
            let mut reason = guard(CapString::new(), alloc);
            with alloc = reason.1 { format_into(&mut reason.0, format_args!("cegis rounds={cegis_rounds} pruned={candidates_pruned}")); }
            ObligationReport {
                item: copy_text(name.as_str(), alloc),
                kind: ObligationKind::Synthesized,
                status: ProveStatus::Proved,
                axioms: with alloc = alloc { Scratch::new() },
                round_trip_verified: cert.fresh_verified,
                fuel_used: cert.conflicts,
                proof_steps: cert.num_proof_steps.max(1),
                cert_blake3: Some(digest),
                export_text: Some(export_text),
                pcc_wire: Some(pcc_wire),
                synthesized_expr: Some(copy_text(rust_source.as_str(), alloc)),
                counterexample: None,
                reason: Some(reason),
            }
        }
        SynthVerdict::NotFound { candidates_checked, cegis_rounds } => {
            let mut reason = guard(CapString::new(), alloc);
            with alloc = reason.1 { format_into(&mut reason.0, format_args!("CEGIS did not find a verified implementation (checked={candidates_checked}, rounds={cegis_rounds})")); }
            ObligationReport {
                item: copy_text(fallback_name, alloc),
                kind: ObligationKind::Synthesized,
                status: ProveStatus::Open,
                axioms: with alloc = alloc { Scratch::new() },
                round_trip_verified: false,
                fuel_used: candidates_checked,
                proof_steps: 0,
                cert_blake3: None,
                export_text: None,
                pcc_wire: None,
                synthesized_expr: None,
                counterexample: None,
                reason: Some(reason),
            }
        }
    }
}

/// Runs Blaze's built-in Proof-Carrying CEGIS synthesis demos (`max_u8`, `double_u16`,
/// `branchless_xor_swap_cancel_u16`), appending verified `ObligationKind::Synthesized` reports
/// carrying synthesized Rust expressions and `BLAZE-PCC-V1` envelopes.
pub(crate) fn run_synthesis_suite<'a>(
    alloc: Alloc<'a>,
    reports: &mut Scratch<'a, ObligationReport<'a>>,
) {
    for verdict in run_builtin_cegis_demos(alloc) {
        with alloc = alloc { reports.push(report_from_synth_verdict("cegis::<unsynthesized>", verdict, alloc)) };
    }
}

// ============================================================================
// Part C3: Language Safety Metatheorems (`--verify-language`) & PCC Audit (`--verify-pcc`)
// ============================================================================

/// Runs Blaze's 6 machine-checked language safety metatheorems and 3 causal planted-soundness-hole
/// controls (`--verify-language`), appending all 9 structured reports into `reports`.
pub fn run_language_safety_suite<'a>(
    alloc: Alloc<'a>,
    reports: &mut Scratch<'a, ObligationReport<'a>>,
) {
    for rep in verify_language_safety_suite(alloc) {
        let kind = if rep.kind == LangPropertyKind::PlantedSoundnessControl {
            ObligationKind::LanguageControl
        } else {
            ObligationKind::LanguageSafety
        };
        push_suite_report(
            copy_text(rep.name.as_str(), alloc),
            kind,
            rep.passed,
            copy_text(rep.summary.as_str(), alloc),
            rep.verified,
            rep.pcc_wire.as_ref().map(|wire| copy_text(wire.as_str(), alloc)),
            rep.counterexample.as_ref().map(|text| copy_text(text.as_str(), alloc)),
            alloc,
            reports,
        );
    }
}

fn push_suite_report<'a>(
    item: Guarded<'a, CapString>,
    kind: ObligationKind,
    passed: bool,
    summary: Guarded<'a, CapString>,
    verified: Option<VerifiedArtifact<'a>>,
    pcc_wire: Option<Guarded<'a, CapString>>,
    counterexample: Option<Guarded<'a, CapString>>,
    alloc: Alloc<'a>,
    reports: &mut Scratch<'a, ObligationReport<'a>>,
) {
    if passed {
        let (cert_blake3, proof_steps) = match verified.as_ref() {
            Some(v) => (Some(copy_text(v.envelope_hex(alloc).as_str(), alloc)), v.checked_steps().max(1)),
            None => (Some(blake3_hex(summary.0.as_bytes(), alloc)), 1),
        };
        let export_text = pcc_wire
            .as_ref()
            .map(|w| copy_text(w.0.as_str(), alloc));
        with alloc = alloc { reports.push(ObligationReport {
            item,
            kind,
            status: ProveStatus::Proved,
            axioms: with alloc = alloc { Scratch::new() },
            round_trip_verified: true,
            fuel_used: 0,
            proof_steps,
            cert_blake3,
            export_text,
            pcc_wire,
            synthesized_expr: None,
            counterexample,
            reason: Some(summary),
        }) };
    } else {
        let status = if counterexample.is_some() {
            ProveStatus::Refuted
        } else {
            ProveStatus::Refused
        };
        with alloc = alloc { reports.push(ObligationReport {
            item,
            kind,
            status,
            axioms: with alloc = alloc { Scratch::new() },
            round_trip_verified: false,
            fuel_used: 0,
            proof_steps: 0,
            cert_blake3: None,
            export_text: None,
            pcc_wire: None,
            synthesized_expr: None,
            counterexample,
            reason: Some(summary),
        }) };
    }
}

/// Runs Blaze's complete end-to-end formal verification stack (`--verify-all`):
/// language safety (9), `blaze-flow` soundness (7), ARM64/store/scheduler (8),
/// QF_ABV memory & array theory (5), self-certifying LIR optimizer rewrites (109: 93 rules
/// across `i8`/`i16`/`i32`/`i64` + 16 planted controls), symbolic LIR pass translation
/// validation (9), coinductive/liveness worlds (5), and Proof-Carrying CEGIS synthesis (3) —
/// 155 obligations in total.
pub fn run_all_verification_suites<'a>(
    prove_opts: ProveOpts,
    cert_opts: CertValidateOpts,
    alloc: Alloc<'a>,
    reports: &mut Scratch<'a, ObligationReport<'a>>,
) {
    run_language_safety_suite(alloc, reports);

    for rep in verify_flow_soundness_suite(alloc) {
        let kind = if rep.kind == FlowSoundnessKind::PlantedSoundnessRegressionControl {
            ObligationKind::FlowControl
        } else {
            ObligationKind::FlowSoundness
        };
        push_suite_report(
            copy_text(rep.name.as_str(), alloc),
            kind,
            rep.passed,
            copy_text(rep.summary.as_str(), alloc),
            rep.verified,
            rep.pcc_wire.as_ref().map(|wire| copy_text(wire.as_str(), alloc)),
            rep.counterexample.as_ref().map(|text| copy_text(text.as_str(), alloc)),
            alloc,
            reports,
        );
    }

    for rep in verify_backend_and_runtime_suite(alloc) {
        let kind = if rep.kind == BackendRuntimeKind::PlantedBugControl {
            ObligationKind::BackendControl
        } else {
            ObligationKind::BackendRuntime
        };
        push_suite_report(
            copy_text(rep.name.as_str(), alloc),
            kind,
            rep.passed,
            copy_text(rep.summary.as_str(), alloc),
            rep.verified,
            rep.pcc_wire.as_ref().map(|wire| copy_text(wire.as_str(), alloc)),
            rep.counterexample.as_ref().map(|text| copy_text(text.as_str(), alloc)),
            alloc,
            reports,
        );
    }

    for rep in verify_memory_and_array_suite(alloc) {
        let kind = if rep.kind == MemoryArrayKind::PlantedOobControl {
            ObligationKind::MemoryControl
        } else {
            ObligationKind::MemoryArray
        };
        push_suite_report(
            copy_text(rep.name.as_str(), alloc),
            kind,
            rep.passed,
            copy_text(rep.summary.as_str(), alloc),
            rep.verified,
            rep.pcc_wire.as_ref().map(|wire| copy_text(wire.as_str(), alloc)),
            rep.counterexample.as_ref().map(|text| copy_text(text.as_str(), alloc)),
            alloc,
            reports,
        );
    }

    for rep in verify_optimizer_rewrite_suite(alloc) {
        let kind = if rep.is_planted_control {
            ObligationKind::CertifiedOptControl
        } else {
            ObligationKind::CertifiedOpt
        };
        push_suite_report(
            copy_text(rep.name.as_str(), alloc),
            kind,
            rep.passed,
            copy_text(rep.summary.as_str(), alloc),
            rep.verified,
            rep.pcc_wire.as_ref().map(|wire| copy_text(wire.as_str(), alloc)),
            None,
            alloc,
            reports,
        );
    }

    run_lir_validation_suite(cert_opts, alloc, reports);
    run_world_validation_suite(prove_opts, alloc, reports);
    run_synthesis_suite(alloc, reports);
}

/// Audits a canonical `BLAZE-PCC-V1` proof-carrying code wire text through Blaze's zero-trust
/// load-time verifier (`verify_pcc_wire`) against [`EffectManifest::pure_total`].
pub fn verify_pcc_file_text<'a>(
    label: &str,
    wire: &str,
    alloc: Alloc<'a>,
    reports: &mut Scratch<'a, ObligationReport<'a>>,
) {
    let policy = EffectManifest::pure_total();
    match verify_pcc_wire(wire, &policy, alloc) {
        Ok(verified) => {
            let digest = copy_text(verified.envelope_hex(alloc).as_str(), alloc);
            let mut note = guard(CapString::new(), alloc);
            with alloc = note.1 { format_into(&mut note.0, format_args!("verified BLAZE-PCC-V1 item `{}` ({:?}, {} checked steps)",
                verified.item(),
                verified.kind(),
                verified.checked_steps())); }
            with alloc = alloc { reports.push(ObligationReport {
                item: copy_text(label, alloc),
                kind: ObligationKind::PccAudit,
                status: ProveStatus::Proved,
                axioms: with alloc = alloc { Scratch::new() },
                round_trip_verified: true,
                fuel_used: 0,
                proof_steps: verified.checked_steps().max(1),
                cert_blake3: Some(digest),
                export_text: None,
                pcc_wire: Some(copy_text(wire, alloc)),
                synthesized_expr: None,
                counterexample: None,
                reason: Some(note),
            }) };
        }
        Err(err) => {
            with alloc = alloc { reports.push(report_refused(label, ObligationKind::PccAudit, copy_text(err.as_str(), alloc), alloc)) };
        }
    }
}

// ============================================================================
// Part D: Pure `bstd::fs` Source Discovery & `.export` Certificate Export
// ============================================================================

/// Returns `true` if a directory entry name should be skipped during recursive `.rs` discovery.
fn should_skip_dir(name: &str) -> bool {
    matches!(name, "target" | ".blaze" | "vendor" | ".git" | "node_modules")
}

/// Policy when a single `.rs` source file exceeds [`MAX_SOURCE_FILE_BYTES`].
#[derive(Clone, Copy, PartialEq, Eq)]
enum SizeLimitPolicy {
    /// Explicit `blaze prove` / `blaze check --verify`: report the offending path and fail loudly.
    FailLoudly,
    /// Default auto-verify during `blaze check`: skip giant generated `.rs` files without crashing
    /// unrelated checks, recording the skip count.
    SkipAndCount,
}

/// Telemetry counters from one verification pass (Rule 23: directly asserts fast-path hits).
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct VerifyScanStats {
    pub(crate) warm_cache_hit: bool,
    pub(crate) incremental_cache_hit: bool,
    pub(crate) dirs_listed: usize,
    pub(crate) files_walked: usize,
    pub(crate) files_read: usize,
    pub(crate) files_parsed: usize,
    pub(crate) skipped_oversized: usize,
    pub(crate) obligations: usize,
}

/// Full outcome returned by [`run_verify_after_check_with_stats`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct VerifyCheckOutcome {
    pub(crate) status: Status,
    pub(crate) stats: VerifyScanStats,
}

/// Role of one stamped path persisted in a `.blaze/answer` (`verify-clean-v2`) receipt.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ReceiptEntryKind {
    /// Workspace or package `Cargo.toml`: any move/removal forces full scope re-resolution.
    Manifest,
    /// Parent directory of a `[workspace].members` glob (e.g. `crates` for `crates/*`):
    /// any move/removal forces full scope re-resolution so added/removed members are seen.
    GlobParent,
    /// Non-empty target root directory (e.g. `crates/blaze-own`): removal/type-flip forces
    /// full scope re-resolution; stamp move triggers incremental single-directory listing.
    TargetDir,
    /// Non-root subdirectory discovered during walk: removal drops from receipt; stamp move
    /// triggers incremental single-directory listing.
    SubDir,
    /// Verified-clean `.rs` source file: removal drops from receipt; stamp move re-verifies
    /// ONLY this file.
    SourceFile,
}

impl ReceiptEntryKind {
    const fn tag(self) -> char {
        match self {
            ReceiptEntryKind::Manifest => 'M',
            ReceiptEntryKind::GlobParent => 'G',
            ReceiptEntryKind::TargetDir => 'R',
            ReceiptEntryKind::SubDir => 'D',
            ReceiptEntryKind::SourceFile => 'F',
        }
    }

    fn from_tag(tag: &str) -> Option<Self> {
        match tag {
            "M" => Some(ReceiptEntryKind::Manifest),
            "G" => Some(ReceiptEntryKind::GlobParent),
            "R" => Some(ReceiptEntryKind::TargetDir),
            "D" => Some(ReceiptEntryKind::SubDir),
            "F" => Some(ReceiptEntryKind::SourceFile),
            _ => None,
        }
    }

    const fn expects_dir(self) -> bool {
        matches!(
            self,
            ReceiptEntryKind::GlobParent
                | ReceiptEntryKind::TargetDir
                | ReceiptEntryKind::SubDir
        )
    }
}

/// Converts a batched [`Look`] (from `Dir::looks` or `Entries::look`) into a persisted [`Stamp`].
const fn stamp_from_look(look: Look) -> Stamp {
    Stamp {
        len: look.len,
        modified_ns: look.modified_ns,
        changed_ns: look.changed_ns,
        ino: look.ino,
        dev: look.dev,
    }
}

/// Keep the first of each equal run in an already sorted vector using a custom predicate.
fn dedup_sorted_by<T>(values: &mut blaze_own::cap::Vec<T>, mut same: impl FnMut(&T, &T) -> bool) {
    if values.len() < 2 {
        return;
    }
    let mut kept = 1;
    for read in 1..values.len() {
        if !same(&values[kept - 1], &values[read]) {
            if kept != read {
                values.swap(kept, read);
            }
            kept += 1;
        }
    }
    values.truncate(kept);
}

/// Deterministic 64-hex BLAKE3 digest of all non-skipped, non-excluded direct subdirectories and
/// `.rs` files in the checkout root directory (`""`), so adding a file like `build.rs` or a new
/// folder like `tests/` directly under root always invalidates or incrementally updates the receipt.
fn compute_root_entries_hex<'f>(
    entries: &Entries,
    excluded_dirs: &[&str],
    frame: &'f Frame,
) -> Guarded<'f, CapString> {
    let mut items: Scratch<'_, (bool, &str)> = with alloc = Alloc::of(frame) { Scratch::with_capacity(entries.len()) };
    for (name, kind) in entries.iter() {
        match kind {
            EntryKind::Dir => {
                if !should_skip_dir(name) && !is_excluded_dir(name, excluded_dirs) {
                    with alloc = Alloc::of(frame) { items.push((true, name)) };
                }
            }
            EntryKind::File if name.ends_with(".rs") => {
                with alloc = Alloc::of(frame) { items.push((false, name)) };
            }
            _ => {}
        }
    }
    items.sort_unstable();
    let mut buf = guard(CapString::new(), Alloc::of(frame));
    for &(is_dir, name) in items.as_slice() {
        with alloc = buf.1 { buf.0.push(if is_dir { 'D' } else { 'F' }) };
        with alloc = buf.1 { buf.0.push(':') };
        with alloc = buf.1 { buf.0.push_str(name) };
        with alloc = buf.1 { buf.0.push('\n') };
    }
    blake3_hex(buf.0.as_bytes(), Alloc::of(frame))
}

/// Recorded filesystem stamp entry for a clean zero-obligation `.blaze/answer` receipt.
struct StampEntry<'f> {
    kind: ReceiptEntryKind,
    rel_path: Guarded<'f, CapString>,
    stamp: Stamp,
}

/// Accumulates manifest, directory, and `.rs` file stamps during a clean verification walk.
struct ReceiptCollector<'f> {
    root_entries_hex: Option<Guarded<'f, CapString>>,
    excluded_dirs: Scratch<'f, Guarded<'f, CapString>>,
    entries: Scratch<'f, StampEntry<'f>>,
    complete: bool,
}

impl<'f> ReceiptCollector<'f> {
    fn new(frame: &'f Frame) -> Self {
        Self {
            root_entries_hex: None,
            excluded_dirs: with alloc = Alloc::of(frame) { Scratch::new() },
            entries: with alloc = Alloc::of(frame) { Scratch::new() },
            complete: true,
        }
    }

    fn record_excluded(&mut self, rel_path: &str, frame: &'f Frame) {
        if !rel_path.is_empty() {
            with alloc = Alloc::of(frame) { self.excluded_dirs.push(copy_text(rel_path, alloc)) };
        }
    }

    fn set_root_entries_hex(&mut self, hex: Guarded<'f, CapString>) {
        self.root_entries_hex = Some(hex);
    }

    fn record_path(
        &mut self,
        cx: &Cx,
        dir: &Dir<ReadWrite>,
        path: &Path,
        kind: ReceiptEntryKind,
        frame: &'f Frame,
    ) {
        if !self.complete {
            return;
        }
        if self.entries.len() >= MAX_RECEIPT_ENTRIES {
            self.complete = false;
            return;
        }
        match dir.stat(cx, path) {
            Ok(Some(meta)) if meta.dir == kind.expects_dir() && meta.stamp.ino != 0 => {
                with alloc = Alloc::of(frame) { self.entries.push(StampEntry {
                    kind,
                    rel_path: copy_text(path.as_str(), Alloc::of(frame)),
                    stamp: meta.stamp,
                }) };
            }
            _ => {
                self.complete = false;
            }
        }
    }

    fn record_meta(&mut self, rel_path: &str, kind: ReceiptEntryKind, stamp: Stamp, frame: &'f Frame) {
        if !self.complete {
            return;
        }
        if self.entries.len() >= MAX_RECEIPT_ENTRIES || stamp.ino == 0 {
            self.complete = false;
            return;
        }
        with alloc = Alloc::of(frame) { self.entries.push(StampEntry {
            kind,
            rel_path: copy_text(rel_path, Alloc::of(frame)),
            stamp,
        }) };
    }
}

/// Normalizes a relative path by stripping empty / `.` components.
fn clean_rel<'f>(raw: &str, frame: &'f Frame) -> Guarded<'f, CapString> {
    let mut out = with alloc = Alloc::of(frame) { guard(CapString::with_capacity(raw.len()), alloc) };
    for seg in raw.split('/').filter(|s| !s.is_empty() && *s != ".") {
        if !out.0.is_empty() {
            with alloc = out.1 { out.0.push('/') };
        }
        with alloc = out.1 { out.0.push_str(seg) };
    }
    out
}

/// Joins `base` and `rel` with `/` and normalizes empty / `.` segments.
fn join_rel<'f>(base: &str, rel: &str, frame: &'f Frame) -> Guarded<'f, CapString> {
    if base.is_empty() {
        return clean_rel(rel, frame);
    }
    let clean_r = clean_rel(rel, frame);
    if clean_r.0.is_empty() {
        return clean_rel(base, frame);
    }
    let mut combined = with alloc = Alloc::of(frame) { guard(CapString::with_capacity(base.len() + 1 + clean_r.0.len()), alloc) };
    with alloc = combined.1 { combined.0.push_str(base) };
    with alloc = combined.1 { combined.0.push('/') };
    with alloc = combined.1 { combined.0.push_str(clean_r.0.as_str()) };
    clean_rel(combined.0.as_str(), frame)
}

/// Returns the parent directory of a normalized relative path (`""` if no `/`).
fn parent_rel(rel: &str) -> &str {
    match rel.rsplit_once('/') {
        Some((parent, _)) => parent,
        None => "",
    }
}

/// Classification of one Trusted Computing Base (TCB) boundary item discovered by
/// `blaze prove --tcb-audit` (strictly covering and surpassing `anneal-audit`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum TcbEntryKind {
    TrustedUnsafeBlock,
    TrustedUnsafeFn,
    TrustedUnsafeImpl,
    UnprovenUnsafeBlock,
    UnprovenUnsafeFn,
    UnprovenUnsafeImpl,
    ExternFfiBlock,
    ExternFfiFn,
}

impl TcbEntryKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            TcbEntryKind::TrustedUnsafeBlock => "trusted_unsafe_block",
            TcbEntryKind::TrustedUnsafeFn => "trusted_unsafe_fn",
            TcbEntryKind::TrustedUnsafeImpl => "trusted_unsafe_impl",
            TcbEntryKind::UnprovenUnsafeBlock => "unproven_unsafe_block",
            TcbEntryKind::UnprovenUnsafeFn => "unproven_unsafe_fn",
            TcbEntryKind::UnprovenUnsafeImpl => "unproven_unsafe_impl",
            TcbEntryKind::ExternFfiBlock => "extern_ffi_block",
            TcbEntryKind::ExternFfiFn => "extern_ffi_fn",
        }
    }

    pub const fn is_trusted(self) -> bool {
        matches!(
            self,
            TcbEntryKind::TrustedUnsafeBlock
                | TcbEntryKind::TrustedUnsafeFn
                | TcbEntryKind::TrustedUnsafeImpl
        )
    }

    pub const fn is_unproven(self) -> bool {
        matches!(
            self,
            TcbEntryKind::UnprovenUnsafeBlock
                | TcbEntryKind::UnprovenUnsafeFn
                | TcbEntryKind::UnprovenUnsafeImpl
        )
    }

    pub const fn is_extern_ffi(self) -> bool {
        matches!(self, TcbEntryKind::ExternFfiBlock | TcbEntryKind::ExternFfiFn)
    }
}

/// One deterministic row in the `blaze prove --tcb-audit` report.
pub struct TcbAuditEntry<'a> {
    pub file: Guarded<'a, CapString>,
    pub item: Guarded<'a, CapString>,
    pub kind: TcbEntryKind,
    pub reason: Guarded<'a, CapString>,
    pub blake3_hex: Guarded<'a, CapString>,
    pub byte_offset: u32,
}

/// Proof coverage and TCB summary emitted by `blaze prove --tcb-audit`.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct TcbAuditSummary {
    pub proved_sites: usize,
    pub trusted_sites: usize,
    pub unproven_sites: usize,
    pub extern_ffi_sites: usize,
    pub total_unsafe_sites: usize,
    pub zero_axiom_verified_certs: usize,
}

/// Advances past a Rust line comment, nested block comment, raw string (`r#"..."#` / `br#"..."#`
/// / `cr#"..."#`), regular string (`"..."`), or char literal (`'x'` / `'\x'`, preserving lifetimes)
/// starting at byte `i`. Returns `Some(next_i)` if skipped, or `None` if `bytes[i]` is code.
fn skip_rust_comment_or_literal(bytes: &[u8], i: usize) -> Option<usize> {
    let &b = bytes.get(i)?;
    // 1. Line comment: `// ... \n`
    if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
        let mut j = i + 2;
        while let Some(&c) = bytes.get(j) {
            j += 1;
            if c == b'\n' {
                break;
            }
        }
        return Some(j);
    }
    // 2. Nested block comment: `/* ... */`
    if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
        let mut j = i + 2;
        let mut depth = 1usize;
        while depth > 0 {
            let Some(&c) = bytes.get(j) else { break };
            if c == b'/' && bytes.get(j + 1) == Some(&b'*') {
                depth += 1;
                j += 2;
            } else if c == b'*' && bytes.get(j + 1) == Some(&b'/') {
                depth -= 1;
                j += 2;
            } else {
                j += 1;
            }
        }
        return Some(j);
    }
    // 3. Raw string literal: `r#"..."#`, `r"..."`, `br#"..."#`, `cr#"..."#`
    let raw_prefix = if b == b'r' {
        Some(i + 1)
    } else if (b == b'b' || b == b'c') && bytes.get(i + 1) == Some(&b'r') {
        Some(i + 2)
    } else {
        None
    };
    if let Some(mut j) = raw_prefix {
        let mut hashes = 0usize;
        while bytes.get(j) == Some(&b'#') {
            hashes += 1;
            j += 1;
        }
        if bytes.get(j) == Some(&b'"') {
            j += 1;
            while let Some(&c) = bytes.get(j) {
                if c == b'"' {
                    let mut k = j + 1;
                    let mut matched = 0usize;
                    while matched < hashes && bytes.get(k) == Some(&b'#') {
                        matched += 1;
                        k += 1;
                    }
                    if matched == hashes {
                        j = k;
                        break;
                    }
                }
                j += 1;
            }
            return Some(j);
        }
    }
    // 4. Normal string literal: `"..."`
    if b == b'"' {
        let mut j = i + 1;
        while let Some(&c) = bytes.get(j) {
            if c == b'\\' {
                j = j.saturating_add(2);
                continue;
            }
            if c == b'"' {
                j += 1;
                break;
            }
            j += 1;
        }
        return Some(j);
    }
    // 5. Char literal (`'x'` or `'\x'`), avoiding Rust lifetimes (`'a`, `'static`)
    if b == b'\'' {
        if bytes.get(i + 1) == Some(&b'\\') {
            let mut j = i + 2;
            while let Some(&c) = bytes.get(j) {
                if c == b'\'' || c == b'\n' {
                    break;
                }
                if c == b'\\' {
                    j = j.saturating_add(2);
                } else {
                    j += 1;
                }
            }
            if bytes.get(j) == Some(&b'\'') {
                j += 1;
            }
            return Some(j);
        }
        if bytes.get(i + 2) == Some(&b'\'') && bytes.get(i + 1) != Some(&b'\n') {
            return Some(i + 3);
        }
    }
    None
}

/// Fast zero-allocation lexical pre-filter returning `true` iff `source` contains any
/// `unsafe` or `extern` token outside comments, raw/normal strings, and char literals.
pub(crate) fn source_may_have_tcb_entries(source: &str) -> bool {
    let bytes = source.as_bytes();
    let mut i = 0usize;
    let is_ident_start = |b: u8| b.is_ascii_alphabetic() || b == b'_';
    let is_ident_cont = |b: u8| b.is_ascii_alphanumeric() || b == b'_';

    while let Some(&b) = bytes.get(i) {
        if let Some(next_i) = skip_rust_comment_or_literal(bytes, i) {
            i = next_i;
            continue;
        }
        if is_ident_start(b) {
            let start = i;
            i += 1;
            while bytes.get(i).is_some_and(|&c| is_ident_cont(c)) {
                i += 1;
            }
            let word = bytes.get(start..i).unwrap_or_default();
            if matches!(word, b"unsafe" | b"extern") {
                return true;
            }
            continue;
        }
        i += 1;
    }
    false
}

/// Computes a deterministic 64-hex BLAKE3 audit digest for one TCB entry.
fn tcb_entry_digest<'a>(
    file: &str,
    item: &str,
    kind: TcbEntryKind,
    reason: &str,
    span_text: &str,
    alloc: Alloc<'a>,
) -> Guarded<'a, CapString> {
    let mut h = blaze_blake3::Hasher::new();
    h.update(b"blaze-tcb-audit-v1\0");
    h.update(file.as_bytes());
    h.update(b"\0");
    h.update(item.as_bytes());
    h.update(b"\0");
    h.update(kind.as_str().as_bytes());
    h.update(b"\0");
    h.update(reason.as_bytes());
    h.update(b"\0");
    h.update(span_text.as_bytes());
    let digest = h.finalize();
    bytes_to_hex(&digest, alloc)
}

/// Walks a function body collecting `#[blaze::trust]` and unproven `unsafe { ... }` TCB entries.
fn collect_tcb_unsafe_blocks_rec<'a>(
    tree: &CstTree<'_, 'a>,
    node: u32,
    parent: Option<u32>,
    display_path: &str,
    fn_name: &str,
    fn_has_contract: bool,
    fn_has_trust: bool,
    block_counter: &mut usize,
    depth: u32,
    alloc: Alloc<'a>,
    out: &mut Scratch<'a, TcbAuditEntry<'a>>,
) {
    if depth >= MAX_EXPR_DEPTH {
        return;
    }
    let Some(n) = tree.get(node) else {
        return;
    };
    if n.kind == SyntaxKind::FN {
        return;
    }
    if n.kind == SyntaxKind::BLOCK_EXPR
        && tree.first_child_of_kind(node, SyntaxKind::UNSAFE_KW).is_some()
    {
        let mut proof_pred = None;
        let mut trust_reason: Option<Guarded<'a, CapString>> = None;
        for c in tree.children(node) {
            if tree.get(c).is_some_and(|ch| ch.kind == SyntaxKind::ATTR) {
                if proof_pred.is_none() {
                    proof_pred = extract_blaze_proof_pred(tree, c, alloc);
                }
                if trust_reason.is_none() {
                    trust_reason = extract_blaze_trust_reason(tree, c, alloc);
                }
            }
        }
        if let Some(p) = parent
            && tree
                .get(p)
                .is_some_and(|pn| matches!(pn.kind, SyntaxKind::EXPR_STMT | SyntaxKind::LET_STMT))
        {
            for c in tree.children(p) {
                if tree.get(c).is_some_and(|ch| ch.kind == SyntaxKind::ATTR) {
                    if proof_pred.is_none() {
                        proof_pred = extract_blaze_proof_pred(tree, c, alloc);
                    }
                    if trust_reason.is_none() {
                        trust_reason = extract_blaze_trust_reason(tree, c, alloc);
                    }
                }
            }
        }
        let idx = *block_counter;
        *block_counter += 1;
        let mut item = copy_text(fn_name, alloc);
        with alloc = item.1 { format_into(&mut item.0, format_args!("::unsafe#{idx}")); }
        let span_text = node_source(tree, node);
        if let Some(reason) = trust_reason {
            let digest = tcb_entry_digest(
                display_path,
                item.0.as_str(),
                TcbEntryKind::TrustedUnsafeBlock,
                reason.0.as_str(),
                span_text,
                alloc,
            );
            with alloc = alloc {
                out.push(TcbAuditEntry {
                    file: copy_text(display_path, alloc),
                    item,
                    kind: TcbEntryKind::TrustedUnsafeBlock,
                    reason,
                    blake3_hex: digest,
                    byte_offset: n.start,
                })
            };
        } else if !fn_has_trust
            && !fn_has_contract
            && proof_pred.is_none_or(is_vacuous_proof_pred)
        {
            let reason = copy_text("missing #[blaze::proof(..)] or #[blaze::trust(unsafe, reason = \"..\")]", alloc);
            let digest = tcb_entry_digest(
                display_path,
                item.0.as_str(),
                TcbEntryKind::UnprovenUnsafeBlock,
                reason.0.as_str(),
                span_text,
                alloc,
            );
            with alloc = alloc {
                out.push(TcbAuditEntry {
                    file: copy_text(display_path, alloc),
                    item,
                    kind: TcbEntryKind::UnprovenUnsafeBlock,
                    reason,
                    blake3_hex: digest,
                    byte_offset: n.start,
                })
            };
        }
        return;
    }
    for c in tree.children(node) {
        collect_tcb_unsafe_blocks_rec(
            tree,
            c,
            Some(node),
            display_path,
            fn_name,
            fn_has_contract,
            fn_has_trust,
            block_counter,
            depth + 1,
            alloc,
            out,
        );
    }
}

/// Enumerates every `#[blaze::trust(unsafe, reason = "..")]`, unproven `unsafe` (`unsafe { .. }`,
/// `unsafe fn`, `unsafe impl`), and `extern` FFI boundary in `source`.
pub(crate) fn collect_tcb_audit_entries<'a>(
    display_path: &str,
    source: &str,
    alloc: Alloc<'a>,
    out: &mut Scratch<'a, TcbAuditEntry<'a>>,
) {
    if !source_may_have_tcb_entries(source) {
        return;
    }
    let tree = CstTree::parse(source, alloc);
    let _ = tree.parse_errors;

    // Record byte ranges of all `EXTERN_BLOCK`s so foreign `unsafe fn` declarations inside
    // `unsafe extern "C" { unsafe fn foo(); }` are never double-counted as separate Rust `unsafe fn`s.
    let mut extern_ranges: Scratch<'a, (u32, u32)> = with alloc = alloc { Scratch::new() };
    for node in tree.nodes.as_slice() {
        if node.kind == SyntaxKind::EXTERN_BLOCK {
            with alloc = alloc { extern_ranges.push((node.start, node.end)) };
        }
    }

    for (idx, node) in tree.nodes.as_slice().iter().enumerate() {
        let Ok(node_id) = u32::try_from(idx) else { continue };
        match node.kind {
            SyntaxKind::EXTERN_BLOCK => {
                let abi_text = tree
                    .first_child_of_kind(node_id, SyntaxKind::ABI)
                    .map(|a| node_source(&tree, a))
                    .unwrap_or("extern");
                let mut fns_buf = copy_text(abi_text, alloc);
                if let Some(items) = tree.first_child_of_kind(node_id, SyntaxKind::EXTERN_ITEM_LIST) {
                    let mut first = true;
                    for item_id in tree.children(items) {
                        if tree.get(item_id).is_some_and(|ch| ch.kind == SyntaxKind::FN)
                            && let Some(fname) = tree
                                .first_child_of_kind(item_id, SyntaxKind::NAME)
                                .and_then(|n| tree.find_token(n, SyntaxKind::IDENT, 0))
                        {
                            with alloc = fns_buf.1 {
                                fns_buf.0.push_str(if first { ": " } else { ", " });
                                fns_buf.0.push_str(fname);
                            }
                            first = false;
                        }
                    }
                }
                let span_text = node_source(&tree, node_id);
                let reason = copy_text("extern FFI boundary", alloc);
                let digest = tcb_entry_digest(
                    display_path,
                    fns_buf.0.as_str(),
                    TcbEntryKind::ExternFfiBlock,
                    reason.0.as_str(),
                    span_text,
                    alloc,
                );
                with alloc = alloc {
                    out.push(TcbAuditEntry {
                        file: copy_text(display_path, alloc),
                        item: fns_buf,
                        kind: TcbEntryKind::ExternFfiBlock,
                        reason,
                        blake3_hex: digest,
                        byte_offset: node.start,
                    })
                };
            }
            SyntaxKind::IMPL => {
                if tree.first_child_of_kind(node_id, SyntaxKind::UNSAFE_KW).is_none() {
                    continue;
                }
                let mut proof_pred = None;
                let mut trust_reason: Option<Guarded<'a, CapString>> = None;
                for c in tree.children(node_id) {
                    if tree.get(c).is_some_and(|ch| ch.kind == SyntaxKind::ATTR) {
                        if proof_pred.is_none() {
                            proof_pred = extract_blaze_proof_pred(&tree, c, alloc);
                        }
                        if trust_reason.is_none() {
                            trust_reason = extract_blaze_trust_reason(&tree, c, alloc);
                        }
                    }
                }
                let span_text = node_source(&tree, node_id);
                let header = match span_text.find('{') {
                    Some(pos) => span_text.get(..pos).unwrap_or(span_text).trim(),
                    None => span_text,
                };
                if let Some(reason) = trust_reason {
                    let digest = tcb_entry_digest(
                        display_path,
                        header,
                        TcbEntryKind::TrustedUnsafeImpl,
                        reason.0.as_str(),
                        span_text,
                        alloc,
                    );
                    with alloc = alloc {
                        out.push(TcbAuditEntry {
                            file: copy_text(display_path, alloc),
                            item: copy_text(header, alloc),
                            kind: TcbEntryKind::TrustedUnsafeImpl,
                            reason,
                            blake3_hex: digest,
                            byte_offset: node.start,
                        })
                    };
                } else if proof_pred.is_none_or(is_vacuous_proof_pred) {
                    let reason = copy_text(
                        "missing #[blaze::proof(..)] or #[blaze::trust(unsafe, reason = \"..\")]",
                        alloc,
                    );
                    let digest = tcb_entry_digest(
                        display_path,
                        header,
                        TcbEntryKind::UnprovenUnsafeImpl,
                        reason.0.as_str(),
                        span_text,
                        alloc,
                    );
                    with alloc = alloc {
                        out.push(TcbAuditEntry {
                            file: copy_text(display_path, alloc),
                            item: copy_text(header, alloc),
                            kind: TcbEntryKind::UnprovenUnsafeImpl,
                            reason,
                            blake3_hex: digest,
                            byte_offset: node.start,
                        })
                    };
                }
            }
            SyntaxKind::FN => {
                // Skip foreign declarations already audited under their enclosing `EXTERN_BLOCK`
                // (including Rust 2024 `unsafe extern "C" { unsafe fn foo(); }`).
                if extern_ranges
                    .as_slice()
                    .iter()
                    .any(|&(s, e)| node.start >= s && node.end <= e)
                {
                    continue;
                }
                if tree.first_child_of_kind(node_id, SyntaxKind::BLOCK_EXPR).is_none()
                    && tree.first_child_of_kind(node_id, SyntaxKind::UNSAFE_KW).is_none()
                    && tree.first_child_of_kind(node_id, SyntaxKind::ABI).is_none()
                {
                    continue;
                }
                let fn_name = tree
                    .first_child_of_kind(node_id, SyntaxKind::NAME)
                    .and_then(|n| tree.find_token(n, SyntaxKind::IDENT, 0))
                    .unwrap_or("<anonymous>");
                let is_unsafe_fn = tree.first_child_of_kind(node_id, SyntaxKind::UNSAFE_KW).is_some();
                let abi_node = tree.first_child_of_kind(node_id, SyntaxKind::ABI);

                let mut trust_reason: Option<Guarded<'a, CapString>> = None;
                let mut has_requires = false;
                let mut has_any_contract = false;
                for c in tree.children(node_id) {
                    let Some(ch) = tree.get(c) else { continue };
                    if ch.kind == SyntaxKind::ATTR && trust_reason.is_none() {
                        trust_reason = extract_blaze_trust_reason(&tree, c, alloc);
                    } else if ch.kind == SyntaxKind::SPEC_CLAUSE {
                        has_any_contract = true;
                        if let Some(kw_id) = tree.children(c).next()
                            && tree.get(kw_id).is_some_and(|k| k.kind == SyntaxKind::REQUIRES_KW)
                        {
                            has_requires = true;
                        }
                    }
                }
                if let Some(param_list) = tree.first_child_of_kind(node_id, SyntaxKind::PARAM_LIST) {
                    for c in tree.children(param_list) {
                        if !tree.get(c).is_some_and(|nd| nd.kind == SyntaxKind::PARAM) {
                            continue;
                        }
                        for pc in tree.children(c) {
                            if tree.get(pc).is_some_and(|pn| {
                                matches!(pn.kind, SyntaxKind::SPEC_CLAUSE | SyntaxKind::PATTERN_TYPE)
                            }) {
                                has_requires = true;
                                has_any_contract = true;
                            }
                        }
                    }
                }

                let span_text = node_source(&tree, node_id);
                if let Some(abi_id) = abi_node {
                    let abi_str = node_source(&tree, abi_id);
                    let mut reason = copy_text("extern FFI function (", alloc);
                    with alloc = reason.1 { reason.0.push_str(abi_str) };
                    with alloc = reason.1 { reason.0.push(')') };
                    let digest = tcb_entry_digest(
                        display_path,
                        fn_name,
                        TcbEntryKind::ExternFfiFn,
                        reason.0.as_str(),
                        span_text,
                        alloc,
                    );
                    with alloc = alloc {
                        out.push(TcbAuditEntry {
                            file: copy_text(display_path, alloc),
                            item: copy_text(fn_name, alloc),
                            kind: TcbEntryKind::ExternFfiFn,
                            reason,
                            blake3_hex: digest,
                            byte_offset: node.start,
                        })
                    };
                }

                let fn_has_trust = trust_reason.is_some();
                if let Some(reason) = trust_reason {
                    let digest = tcb_entry_digest(
                        display_path,
                        fn_name,
                        TcbEntryKind::TrustedUnsafeFn,
                        reason.0.as_str(),
                        span_text,
                        alloc,
                    );
                    with alloc = alloc {
                        out.push(TcbAuditEntry {
                            file: copy_text(display_path, alloc),
                            item: copy_text(fn_name, alloc),
                            kind: TcbEntryKind::TrustedUnsafeFn,
                            reason,
                            blake3_hex: digest,
                            byte_offset: node.start,
                        })
                    };
                } else if is_unsafe_fn && !has_requires {
                    let reason = copy_text(
                        "missing requires(..) contract or #[blaze::trust(unsafe, reason = \"..\")]",
                        alloc,
                    );
                    let digest = tcb_entry_digest(
                        display_path,
                        fn_name,
                        TcbEntryKind::UnprovenUnsafeFn,
                        reason.0.as_str(),
                        span_text,
                        alloc,
                    );
                    with alloc = alloc {
                        out.push(TcbAuditEntry {
                            file: copy_text(display_path, alloc),
                            item: copy_text(fn_name, alloc),
                            kind: TcbEntryKind::UnprovenUnsafeFn,
                            reason,
                            blake3_hex: digest,
                            byte_offset: node.start,
                        })
                    };
                }

                if let Some(body_node) = tree.first_child_of_kind(node_id, SyntaxKind::BLOCK_EXPR) {
                    let mut block_counter = 0usize;
                    collect_tcb_unsafe_blocks_rec(
                        &tree,
                        body_node,
                        None,
                        display_path,
                        fn_name,
                        has_any_contract,
                        fn_has_trust,
                        &mut block_counter,
                        0,
                        alloc,
                        out,
                    );
                }
            }
            _ => {}
        }
    }
}

/// Sorts TCB audit entries into canonical deterministic order `(file, byte_offset, item, kind)`.
pub(crate) fn sort_tcb_audit_entries(entries: &mut [TcbAuditEntry<'_>]) {
    entries.sort_unstable_by(|a, b| {
        a.file
            .0
            .as_str()
            .cmp(b.file.0.as_str())
            .then_with(|| a.byte_offset.cmp(&b.byte_offset))
            .then_with(|| a.item.0.as_str().cmp(b.item.0.as_str()))
            .then_with(|| a.kind.cmp(&b.kind))
    });
}

/// Computes aggregate TCB and proof-coverage summary counts.
pub(crate) fn summarize_tcb_audit(
    entries: &[TcbAuditEntry<'_>],
    reports: &[ObligationReport<'_>],
) -> TcbAuditSummary {
    let mut summary = TcbAuditSummary::default();
    for entry in entries {
        if entry.kind.is_trusted() {
            summary.trusted_sites += 1;
        } else if entry.kind.is_unproven() {
            summary.unproven_sites += 1;
        } else if entry.kind.is_extern_ffi() {
            summary.extern_ffi_sites += 1;
        }
    }
    for rep in reports {
        if rep.kind == ObligationKind::UnsafeProof && rep.status == ProveStatus::Proved {
            summary.proved_sites += 1;
            if rep.axioms.is_empty() && rep.round_trip_verified && rep.cert_blake3.is_some() {
                summary.zero_axiom_verified_certs += 1;
            }
        }
    }
    summary.total_unsafe_sites =
        summary.proved_sites + summary.trusted_sites + summary.unproven_sites;
    summary
}

/// Sanitizes a single `blaze-tab` cell (replacing raw `\t`/`\n`/`\r` with spaces).
fn push_tab_cell(out: &mut Guarded<'_, CapString>, text: &str) {
    for ch in text.chars() {
        let safe = match ch {
            '\t' | '\n' | '\r' => ' ',
            other => other,
        };
        with alloc = out.1 { out.0.push(safe) };
    }
}

/// Renders the `blaze prove --tcb-audit` report in canonical deterministic `blaze-tab` format.
pub(crate) fn render_tcb_audit_tab<'f>(
    entries: &[TcbAuditEntry<'_>],
    reports: &[ObligationReport<'_>],
    summary: &TcbAuditSummary,
    frame: &'f Frame,
) -> Guarded<'f, CapString> {
    let mut out = with alloc = Alloc::of(frame) {
        guard(CapString::with_capacity(entries.len().saturating_mul(160) + 256), alloc)
    };
    with alloc = out.1 { out.0.push_str("file\titem\tkind\treason\tblake3\n") };
    for entry in entries {
        push_tab_cell(&mut out, entry.file.0.as_str());
        with alloc = out.1 { out.0.push('\t') };
        push_tab_cell(&mut out, entry.item.0.as_str());
        with alloc = out.1 { out.0.push('\t') };
        push_tab_cell(&mut out, entry.kind.as_str());
        with alloc = out.1 { out.0.push('\t') };
        push_tab_cell(&mut out, entry.reason.0.as_str());
        with alloc = out.1 { out.0.push('\t') };
        push_tab_cell(&mut out, entry.blake3_hex.0.as_str());
        with alloc = out.1 { out.0.push('\n') };
    }
    for rep in reports {
        if rep.kind == ObligationKind::UnsafeProof && rep.status == ProveStatus::Proved {
            let digest = rep
                .cert_blake3
                .as_ref()
                .map(|d| d.0.as_str())
                .unwrap_or("none");
            with alloc = out.1 {
                format_into(
                    &mut out.0,
                    format_args!(
                        "# PROVED_CERT\t{}\taxioms={}\tround_trip={}\tblake3={digest}\n",
                        rep.item.0.as_str(),
                        rep.axioms.len(),
                        if rep.round_trip_verified { "ok" } else { "no" },
                    ),
                );
            }
        }
    }
    with alloc = out.1 {
        format_into(
            &mut out.0,
            format_args!(
                "# COVERAGE\tproved={}\ttotal={}\ttrusted={}\tunproven={}\textern_ffi={}\tzero_axiom_certs={}\n",
                summary.proved_sites,
                summary.total_unsafe_sites,
                summary.trusted_sites,
                summary.unproven_sites,
                summary.extern_ffi_sites,
                summary.zero_axiom_verified_certs,
            ),
        );
    }
    out
}

/// Renders the `blaze prove --tcb-audit` report in canonical deterministic JSON format.
pub(crate) fn render_tcb_audit_json<'f>(
    entries: &[TcbAuditEntry<'_>],
    reports: &[ObligationReport<'_>],
    summary: &TcbAuditSummary,
    frame: &'f Frame,
) -> Guarded<'f, CapString> {
    let mut out = with alloc = Alloc::of(frame) {
        guard(CapString::with_capacity(entries.len().saturating_mul(220) + 256), alloc)
    };
    with alloc = out.1 { out.0.push_str("{\"tcb_entries\":[") };
    for (idx, entry) in entries.iter().enumerate() {
        if idx > 0 {
            with alloc = out.1 { out.0.push(',') };
        }
        with alloc = out.1 { out.0.push_str("{\"file\":") };
        write_json_escaped(&mut out, entry.file.0.as_str());
        with alloc = out.1 { out.0.push_str(",\"item\":") };
        write_json_escaped(&mut out, entry.item.0.as_str());
        with alloc = out.1 { out.0.push_str(",\"kind\":") };
        write_json_escaped(&mut out, entry.kind.as_str());
        with alloc = out.1 { out.0.push_str(",\"reason\":") };
        write_json_escaped(&mut out, entry.reason.0.as_str());
        with alloc = out.1 { out.0.push_str(",\"blake3\":") };
        write_json_escaped(&mut out, entry.blake3_hex.0.as_str());
        with alloc = out.1 { out.0.push('}') };
    }
    with alloc = out.1 { out.0.push_str("],\"proved_certs\":[") };
    let mut cert_idx = 0usize;
    for rep in reports {
        if rep.kind == ObligationKind::UnsafeProof && rep.status == ProveStatus::Proved {
            if cert_idx > 0 {
                with alloc = out.1 { out.0.push(',') };
            }
            cert_idx += 1;
            with alloc = out.1 { out.0.push_str("{\"item\":") };
            write_json_escaped(&mut out, rep.item.0.as_str());
            with alloc = out.1 {
                format_into(
                    &mut out.0,
                    format_args!(
                        ",\"axioms\":{},\"round_trip_verified\":{},\"cert_blake3\":",
                        rep.axioms.len(),
                        rep.round_trip_verified,
                    ),
                );
            }
            match rep.cert_blake3.as_ref() {
                Some(hex) => write_json_escaped(&mut out, hex.0.as_str()),
                None => with alloc = out.1 { out.0.push_str("null") },
            }
            with alloc = out.1 { out.0.push('}') };
        }
    }
    with alloc = out.1 {
        format_into(
            &mut out.0,
            format_args!(
                "],\"coverage\":{{\"proved\":{},\"total\":{},\"trusted\":{},\"unproven\":{},\"extern_ffi\":{},\"zero_axiom_verified_certs\":{}}}}}\n",
                summary.proved_sites,
                summary.total_unsafe_sites,
                summary.trusted_sites,
                summary.unproven_sites,
                summary.extern_ffi_sites,
                summary.zero_axiom_verified_certs,
            ),
        );
    }
    out
}

/// Streams a single `.rs` file from `dir` at `path`, checking size before reading (reusing
/// `known_look` from a walk or batched `Dir::looks` when available to avoid redundant `stat`s),
/// reusing `scratch` (peak O(1) file buffer, zero 64 MiB accumulation), running the fast
/// byte pre-filter before CST parsing, and appending any obligations to `reports`.
#[expect(
    clippy::too_many_arguments,
    reason = "streaming file verifier takes capability handles, policy, reused scratch buffer, and telemetry"
)]
fn stream_verify_source_file<'f>(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    path: &Path,
    display: &str,
    known_look: Option<Look>,
    size_policy: SizeLimitPolicy,
    prove_opts: ProveOpts,
    scratch: &mut Bytes<'_>,
    err: &Out,
    frame: &'f Frame,
    alloc: Alloc<'static>,
    stats: &mut VerifyScanStats,
    receipt: Option<&mut ReceiptCollector<'f>>,
    reports: &mut Scratch<'static, ObligationReport<'static>>,
) -> Result<(), CliError> {
    stream_verify_source_file_with_audit(
        cx,
        dir,
        path,
        display,
        known_look,
        size_policy,
        prove_opts,
        scratch,
        err,
        frame,
        alloc,
        stats,
        receipt,
        reports,
        None,
    )
}

fn stream_verify_source_file_with_audit<'f>(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    path: &Path,
    display: &str,
    known_look: Option<Look>,
    size_policy: SizeLimitPolicy,
    prove_opts: ProveOpts,
    scratch: &mut Bytes<'_>,
    err: &Out,
    frame: &'f Frame,
    alloc: Alloc<'static>,
    stats: &mut VerifyScanStats,
    mut receipt: Option<&mut ReceiptCollector<'f>>,
    reports: &mut Scratch<'static, ObligationReport<'static>>,
    tcb_audit: Option<&mut Scratch<'static, TcbAuditEntry<'static>>>,
) -> Result<(), CliError> {
    stats.files_walked += 1;
    let pre_stamp = if let Some(look) = known_look {
        Some((look.len, stamp_from_look(look)))
    } else {
        dir.stat(cx, path)?.map(|meta| (meta.len, meta.stamp))
    };
    if let Some((meta_len, stamp)) = pre_stamp {
        if meta_len > MAX_SOURCE_FILE_BYTES_U64 {
            match size_policy {
                SizeLimitPolicy::FailLoudly => {
                    let mut msg = guard(CapString::new(), Alloc::of(frame));
                    with alloc = msg.1 { format_into(&mut msg.0, format_args!("error: `{display}` ({meta_len} bytes) exceeds `blaze prove` single-file limit ({MAX_SOURCE_FILE_BYTES} bytes)\n")); }
                    err.write_all(cx, msg.0.as_bytes())?;
                    return Err(CliError::Text {
                        what: "source file exceeds `blaze prove` single-file size limit",
                    });
                }
                SizeLimitPolicy::SkipAndCount => {
                    stats.skipped_oversized += 1;
                    if let Some(rec) = receipt.as_deref_mut() {
                        rec.complete = false;
                    }
                    return Ok(());
                }
            }
        }
        if let Some(rec) = receipt.as_deref_mut() {
            rec.record_meta(path.as_str(), ReceiptEntryKind::SourceFile, stamp, frame);
        }
    } else if let Some(rec) = receipt.as_deref_mut() {
        rec.complete = false;
    }

    scratch.truncate(0);
    dir.read_all(cx, path, scratch)?;
    stats.files_read += 1;

    let len = scratch.as_slice().len();
    if len > MAX_SOURCE_FILE_BYTES {
        match size_policy {
            SizeLimitPolicy::FailLoudly => {
                let mut msg = guard(CapString::new(), Alloc::of(frame));
                with alloc = msg.1 { format_into(&mut msg.0, format_args!("error: `{display}` ({len} bytes) exceeds `blaze prove` single-file limit ({MAX_SOURCE_FILE_BYTES} bytes)\n")); }
                err.write_all(cx, msg.0.as_bytes())?;
                return Err(CliError::Text {
                    what: "source file exceeds `blaze prove` single-file size limit",
                });
            }
            SizeLimitPolicy::SkipAndCount => {
                stats.skipped_oversized += 1;
                if let Some(rec) = receipt.as_deref_mut() {
                    rec.complete = false;
                }
                return Ok(());
            }
        }
    }

    let text = core::str::from_utf8(scratch.as_slice()).map_err(|_| CliError::Text {
        what: "source file is not valid UTF-8",
    })?;
    if let Some(audit_out) = tcb_audit {
        collect_tcb_audit_entries(display, text, alloc, audit_out);
    }
    if !source_may_have_verification_obligations(text) {
        return Ok(());
    }
    stats.files_parsed += 1;
    prove_source_text(display, text, prove_opts, alloc, reports);
    Ok(())
}

/// Returns `true` when `rel_path` matches one of `excluded_dirs` (exact match).
fn is_excluded_dir(rel_path: &str, excluded_dirs: &[&str]) -> bool {
    excluded_dirs.iter().any(|&ex| !ex.is_empty() && ex == rel_path)
}

/// Recursively walks `dir` (starting at `start_rel`, or `dir` root when `None`) and streams
/// every `.rs` file through [`stream_verify_source_file`] while skipping `target/`, `.blaze/`,
/// `vendor/`, `.git/`, `node_modules/`, and any directory listed in `excluded_dirs`.
#[expect(
    clippy::too_many_arguments,
    reason = "streaming directory walk carries FS handle, exclusions, policy, scratch buffer, receipt, and telemetry"
)]
fn stream_verify_walk<'f>(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    start_rel: Option<&Path>,
    start_kind: ReceiptEntryKind,
    prefix: &str,
    excluded_dirs: &[&str],
    size_policy: SizeLimitPolicy,
    prove_opts: ProveOpts,
    scratch: &mut Bytes<'_>,
    err: &Out,
    frame: &'f Frame,
    alloc: Alloc<'static>,
    stats: &mut VerifyScanStats,
    receipt: Option<&mut ReceiptCollector<'f>>,
    reports: &mut Scratch<'static, ObligationReport<'static>>,
) -> Result<(), CliError> {
    stream_verify_walk_with_audit(
        cx,
        dir,
        start_rel,
        start_kind,
        prefix,
        excluded_dirs,
        size_policy,
        prove_opts,
        scratch,
        err,
        frame,
        alloc,
        stats,
        receipt,
        reports,
        None,
    )
}

fn stream_verify_walk_with_audit<'f>(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    start_rel: Option<&Path>,
    start_kind: ReceiptEntryKind,
    prefix: &str,
    excluded_dirs: &[&str],
    size_policy: SizeLimitPolicy,
    prove_opts: ProveOpts,
    scratch: &mut Bytes<'_>,
    err: &Out,
    frame: &'f Frame,
    alloc: Alloc<'static>,
    stats: &mut VerifyScanStats,
    mut receipt: Option<&mut ReceiptCollector<'f>>,
    reports: &mut Scratch<'static, ObligationReport<'static>>,
    mut tcb_audit: Option<&mut Scratch<'static, TcbAuditEntry<'static>>>,
) -> Result<(), CliError> {
    if let Some(start) = start_rel {
        if let Some(rec) = receipt.as_deref_mut() {
            rec.record_path(cx, dir, start, start_kind, frame);
        }
    } else if let Some(rec) = receipt.as_deref_mut() {
        match dir.own_entries(cx) {
            Ok(own) => {
                let hex = compute_root_entries_hex(&own, excluded_dirs, frame);
                rec.set_root_entries_hex(hex);
            }
            Err(e) => {
                bstd::error::ignored(e, VerifyIgnore::ReceiptCacheBestEffort);
                rec.complete = false;
            }
        }
    }

    let mut rs_files: Scratch<'f, (Path, Look)> = with alloc = Alloc::of(frame) { Scratch::new() };
    let mut visited_dirs: Scratch<'f, (Path, Look)> = with alloc = Alloc::of(frame) { Scratch::new() };
    dir.walk(cx, start_rel, WALK_LIMITS, frame, |entries, enter| {
        for (i, (name, kind)) in entries.iter().enumerate() {
            match kind {
                EntryKind::Dir => {
                    if !should_skip_dir(name) {
                        let path = entries.path(i)?;
                        if !is_excluded_dir(path.as_str(), excluded_dirs) {
                            with alloc = Alloc::of(frame) { visited_dirs.push((path, entries.look(i))) };
                            enter.enter(i);
                        }
                    }
                }
                EntryKind::File if name.ends_with(".rs") => {
                    let path = entries.path(i)?;
                    with alloc = Alloc::of(frame) { rs_files.push((path, entries.look(i))) };
                }
                _ => {}
            }
        }
        Ok::<(), bstd::path::PathError>(())
    })
    .map_err(|e| match e {
        bstd::fs::WalkError::Fs(fs_err) => CliError::Fs(fs_err),
        bstd::fs::WalkError::Name(p_err) | bstd::fs::WalkError::Visit(p_err) => {
            CliError::Path(p_err)
        }
        _ => CliError::Text {
            what: "directory walk exceeded `blaze prove` bounds",
        },
    })?;

    if let Some(rec) = receipt.as_deref_mut() {
        for (dpath, look) in visited_dirs.iter() {
            rec.record_meta(
                dpath.as_str(),
                ReceiptEntryKind::SubDir,
                stamp_from_look(*look),
                frame,
            );
        }
    }

    for (path, look) in rs_files.iter() {
        let display = if prefix.is_empty() {
            copy_text(path.as_str(), Alloc::of(frame))
        } else {
            let mut s =
                with alloc = Alloc::of(frame) { guard(CapString::with_capacity(prefix.len() + 1 + path.as_str().len()), alloc) };
            with alloc = s.1 { s.0.push_str(prefix) };
            with alloc = s.1 { s.0.push('/') };
            with alloc = s.1 { s.0.push_str(path.as_str()) };
            s
        };
        stream_verify_source_file_with_audit(
            cx,
            dir,
            path,
            display.0.as_str(),
            Some(*look),
            size_policy,
            prove_opts,
            scratch,
            err,
            frame,
            alloc,
            stats,
            receipt.as_deref_mut(),
            reports,
            tcb_audit.as_deref_mut(),
        )?;
    }
    Ok(())
}

/// Discovers and streams `.rs` source files from a relative or absolute file/directory path.
#[expect(
    clippy::too_many_arguments,
    reason = "target path verifier takes FS, path, policy, scratch buffer, telemetry, and report sink"
)]
fn stream_verify_target_path(
    cx: &Cx,
    fs: &Fs,
    raw: &str,
    size_policy: SizeLimitPolicy,
    prove_opts: ProveOpts,
    scratch: &mut Bytes<'_>,
    err: &Out,
    frame: &Frame,
    alloc: Alloc<'static>,
    stats: &mut VerifyScanStats,
    reports: &mut Scratch<'static, ObligationReport<'static>>,
) -> Result<(), CliError> {
    stream_verify_target_path_with_audit(
        cx,
        fs,
        raw,
        size_policy,
        prove_opts,
        scratch,
        err,
        frame,
        alloc,
        stats,
        reports,
        None,
    )
}

fn stream_verify_target_path_with_audit(
    cx: &Cx,
    fs: &Fs,
    raw: &str,
    size_policy: SizeLimitPolicy,
    prove_opts: ProveOpts,
    scratch: &mut Bytes<'_>,
    err: &Out,
    frame: &Frame,
    alloc: Alloc<'static>,
    stats: &mut VerifyScanStats,
    reports: &mut Scratch<'static, ObligationReport<'static>>,
    tcb_audit: Option<&mut Scratch<'static, TcbAuditEntry<'static>>>,
) -> Result<(), CliError> {
    if raw.starts_with('/') {
        let trimmed = raw.trim_end_matches('/');
        let Some((folder, leaf)) = trimmed.rsplit_once('/') else {
            return Err(CliError::Text {
                what: "prove target path has no parent directory",
            });
        };
        if leaf.ends_with(".rs") {
            let Some((parent, name)) = folder.rsplit_once('/') else {
                return Err(CliError::Text {
                    what: "prove target file is not beneath a directory",
                });
            };
            let parent = if parent.is_empty() { "/" } else { parent };
            let dir = fs
                .home(cx, parent, &Path::new(name)?)
                .map_err(|_| CliError::Text {
                    what: "prove target directory could not be opened",
                })?;
            return stream_verify_source_file_with_audit(
                cx,
                &dir,
                &Path::new(leaf)?,
                trimmed,
                None,
                size_policy,
                prove_opts,
                scratch,
                err,
                frame,
                alloc,
                stats,
                None,
                reports,
                tcb_audit,
            );
        }
        let parent = if folder.is_empty() { "/" } else { folder };
        let dir = fs
            .home(cx, parent, &Path::new(leaf)?)
            .map_err(|_| CliError::Text {
                what: "prove target directory could not be opened",
            })?;
        return stream_verify_walk_with_audit(
            cx,
            &dir,
            None,
            ReceiptEntryKind::TargetDir,
            trimmed,
            &[],
            size_policy,
            prove_opts,
            scratch,
            err,
            frame,
            alloc,
            stats,
            None,
            reports,
            tcb_audit,
        );
    }

    let cleaned = clean_rel(raw, frame);
    let root = fs.root();
    if cleaned.0.is_empty() {
        // Default directory `.`: prefer `src/` if present, otherwise walk `.`.
        let src_path = Path::new("src")?;
        if let Ok(Some(meta)) = root.stat(cx, &src_path)
            && meta.dir
        {
            return stream_verify_walk_with_audit(
                cx,
                &root,
                Some(&src_path),
                ReceiptEntryKind::TargetDir,
                "",
                &[],
                size_policy,
                prove_opts,
                scratch,
                err,
                frame,
                alloc,
                stats,
                None,
                reports,
                tcb_audit,
            );
        }
        return stream_verify_walk_with_audit(
            cx,
            &root,
            None,
            ReceiptEntryKind::TargetDir,
            "",
            &[],
            size_policy,
            prove_opts,
            scratch,
            err,
            frame,
            alloc,
            stats,
            None,
            reports,
            tcb_audit,
        );
    }

    let rel_path = Path::new(cleaned.0.as_str())?;
    match root.stat(cx, &rel_path)? {
        Some(meta) if meta.dir => stream_verify_walk_with_audit(
            cx,
            &root,
            Some(&rel_path),
            ReceiptEntryKind::TargetDir,
            "",
            &[],
            size_policy,
            prove_opts,
            scratch,
            err,
            frame,
            alloc,
            stats,
            None,
            reports,
            tcb_audit,
        ),
        Some(_) => stream_verify_source_file_with_audit(
            cx,
            &root,
            &rel_path,
            cleaned.0.as_str(),
            None,
            size_policy,
            prove_opts,
            scratch,
            err,
            frame,
            alloc,
            stats,
            None,
            reports,
            tcb_audit,
        ),
        None => Err(CliError::Text {
            what: "prove target path not found",
        }),
    }
}

/// Checks whether a workspace member path entry uses Cargo glob characters.
fn is_glob_member(member: &str) -> bool {
    member.contains('*') || member.contains('?') || member.contains('[')
}

/// Extracts the non-glob parent directory prefix of a `[workspace].members` glob pattern
/// (e.g. `"crates/*"` -> `"crates"`, `"crates/blaze-*"` -> `"crates"`, `"*"` -> `""`),
/// joined beneath `ws_start`.
fn glob_member_parent_dir<'f>(
    ws_start: &str,
    raw_member: &str,
    frame: &'f Frame,
) -> Guarded<'f, CapString> {
    let first_glob = raw_member
        .find(['*', '?', '['])
        .unwrap_or(raw_member.len());
    let prefix = raw_member.get(..first_glob).unwrap_or("");
    let dir_prefix = match prefix.rsplit_once('/') {
        Some((parent, _)) => parent,
        None => "",
    };
    join_rel(ws_start, dir_prefix, frame)
}

/// Checks whether two package/directory names match directly or modulo Cargo's `-`/`_` equivalence.
fn loose_pkg_dir_match(dir_name: &str, pkg_name: &str) -> bool {
    if dir_name.len() != pkg_name.len() {
        return false;
    }
    dir_name.bytes().zip(pkg_name.bytes()).all(|(a, b)| {
        a == b || (a == b'-' && b == b'_') || (a == b'_' && b == b'-')
    })
}

/// Reads `[package].name` from a single `Cargo.toml` under `root`.
fn read_manifest_pkg_name<'f>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    manifest_rel: &str,
    frame: &'f Frame,
) -> Result<Option<&'f str>, CliError> {
    let mut bytes = Bytes::new_in(frame, "verify manifest probe");
    let path = Path::new(manifest_rel)?;
    match root.read_all(cx, &path, &mut bytes) {
        Ok(_) => {}
        Err(e) if matches!(e.kind, FsKind::NotFound | FsKind::IsADirectory) => return Ok(None),
        Err(e) => return Err(CliError::Fs(e)),
    }
    let Ok(text) = core::str::from_utf8(bytes.as_slice()) else {
        return Ok(None);
    };
    let parsed = blaze_toml::Document::with_parsed(text, blaze_toml::Limits::CARGO, frame, |doc| {
        let name: Option<&'f str> = doc
            .root()
            .get("package")
            .and_then(|pkg| pkg.get("name"))
            .and_then(|item| item.as_str())
            .filter(|s| !s.is_empty())
            .map(|s| &*frame.alloc_str(s));
        Ok::<Option<&'f str>, CliError>(name)
    });
    match parsed {
        Ok(res) => res,
        Err(e) => {
            bstd::error::ignored(e, VerifyIgnore::FastManifestProbeFallback);
            Ok(None)
        }
    }
}

/// Resolves a manifest table index from `units.manifests` without unchecked casts or silent drops.
fn manifest_str<'a>(units: &'a LayoutUnits<'a>, id: u32) -> &'a str {
    match usize::try_from(id) {
        Ok(idx) => units.manifests.get(idx).map(|s| s.as_str()).unwrap_or(""),
        Err(e) => {
            bstd::error::ignored(e, VerifyIgnore::ManifestIndexOverflow);
            ""
        }
    }
}

/// Runs `blaze_manifest::layout::Layout` starting at `start` beneath `root`, invoking `select`
/// on the resolved workspace `Units`.
fn with_verify_layout<'f, T>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    start: &str,
    frame: &'f Frame,
    select: impl FnOnce(&LayoutUnits<'_>) -> Result<T, CliError>,
) -> Result<T, CliError> {
    let erased = Erased::new(frame);
    let mut layout =
        Layout::new(start, erased.handle()).map_err(|e| CliError::Program(crate::ManifestRefused::of(&e, frame)))?;
    for _ in 0..MAX_MANIFEST_PASSES {
        let needs = match layout
            .pass()
            .map_err(|e| CliError::Program(crate::ManifestRefused::of(&e, frame)))?
        {
            LayoutPass::Need(needs) => needs,
            LayoutPass::Done(units) => return select(&units),
        };
        for need in needs.iter() {
            match need {
                LayoutNeed::Manifest(path) => {
                    let mut bytes = Bytes::new_in(frame, "verify layout manifest");
                    let text: Option<&'f str> = match root.read_all(cx, &Path::new(path.as_str())?, &mut bytes) {
                        Ok(_) => {
                            let s = core::str::from_utf8(bytes.as_slice()).map_err(|_| CliError::Text {
                                what: "a manifest is not UTF-8",
                            })?;
                            Some(&*frame.alloc_str(s))
                        }
                        Err(e) if e.kind == FsKind::NotFound => None,
                        Err(e) => return Err(CliError::Fs(e)),
                    };
                    layout
                        .manifest(path.as_str(), text)
                        .map_err(|e| CliError::Program(crate::ManifestRefused::of(&e, frame)))?;
                }
                LayoutNeed::Listing(dir) => {
                    let listing = crate::sweep::list_dir(cx, root, dir.as_str(), frame)?;
                    let entries: Option<Scratch<'f, LayoutEntry<'_>>> = listing.as_ref().map(|listing| {
                        let mut out = with alloc = Alloc::of(frame) { Scratch::with_capacity(listing.dirs.len()) };
                        with alloc = Alloc::of(frame) { out.extend_from_iter(listing.entries().map(|(name, is_dir)| LayoutEntry { name, is_dir })) };
                        out
                    });
                    layout.listing(dir.as_str(), entries.as_ref().map(|entries| entries.as_slice()));
                }
            }
        }
    }
    Err(CliError::Text {
        what: "workspace layout exceeded pass bound during verify scoping",
    })
}

/// Scoped target plan resolved for `blaze check`'s post-check verification pass.
enum ResolvedVerifyScope<'f> {
    /// Remote checkout or nothing local to walk.
    Skip,
    /// Single standalone `.rs` script (`blaze check script.rs`).
    SingleFile(&'f str),
    /// Local checkout rooted at `root` with exact checkout-relative directories to verify,
    /// any child workspace member directories to exclude when verifying a workspace root package,
    /// and any parent directories of `[workspace].members` globs whose stamps must remain unchanged
    /// for incremental receipt soundness.
    Workspace {
        root: Dir<ReadWrite>,
        manifest_rel: &'f str,
        target_dirs: Scratch<'f, &'f str>,
        excluded_dirs: Scratch<'f, &'f str>,
        glob_parent_dirs: Scratch<'f, &'f str>,
        has_root_glob: bool,
    },
}

/// Resolves the exact directories (or single file) checked by `blaze check`, honoring
/// `[dir]`, `--manifest-path`, `-p`/`--package` (including glob/query selectors), and
/// member subdirectory invocations without walking unrelated workspace members.
fn resolve_check_verify_scope<'a, 'f>(
    cx: &Cx,
    fs: &Fs,
    dir: Option<&'a str>,
    manifest_path: Option<&'a str>,
    packages: &[&'a str],
    frame: &'f Frame,
    alloc: Alloc<'static>,
) -> Result<ResolvedVerifyScope<'f>, CliError> {
    if let Some(raw) = dir {
        if blaze_fetch::remote_spec::is_any_remote_spec(raw) {
            return Ok(ResolvedVerifyScope::Skip);
        }
        if crate::single_file::is_script_arg(raw) {
            return Ok(ResolvedVerifyScope::SingleFile(frame.alloc_str(raw)));
        }
    }

    let checkout = crate::checkout::checkout(dir, frame)?;
    let located = crate::run_package::locate_with_manifest(cx, fs, &checkout, manifest_path, frame)?;
    let root = located.root;
    let effective_manifest = located.manifest.or(manifest_path);
    let manifest_rel: &'f str = match effective_manifest {
        Some(mp) => frame.alloc_str(clean_rel(mp, frame).0.as_str()),
        None => "Cargo.toml",
    };
    let ws_start = match effective_manifest {
        Some(mp) => crate::units::manifest_start_dir(mp, frame)?,
        None => "",
    };

    // Case 1: Explicit `-p <pkg>` package(s).
    if !packages.is_empty() {
        let expanded = crate::pkg_selector::expand_package_specs(cx, &root, packages, frame, alloc)?;
        let requested: &[&str] = match expanded {
            crate::pkg_selector::ExpandedPackages::Plain => packages,
            crate::pkg_selector::ExpandedPackages::Query { packages, .. } => packages,
        };
        if requested.is_empty() {
            return Ok(ResolvedVerifyScope::Skip);
        }

        let mut target_dirs: Scratch<'f, &'f str> = with alloc = Alloc::of(frame) { Scratch::with_capacity(requested.len()) };
        let mut excluded_dirs: Scratch<'f, &'f str> = with alloc = Alloc::of(frame) { Scratch::new() };
        let mut unresolved: Scratch<'_, &str> = with alloc = Alloc::of(frame) { Scratch::new() };

        // Fast O(1) probe: read ONLY the root manifest and match literal `[workspace].members`
        // by trailing directory name before ever touching all 181+ member manifests.
        let mut root_bytes = Bytes::new_in(frame, "verify root manifest");
        let mut literal_members: Scratch<'f, &'f str> = with alloc = Alloc::of(frame) { Scratch::new() };
        let mut root_pkg_name: Option<&'f str> = None;
        let mut root_has_workspace = false;
        let mut root_has_glob_members = false;
        match root.read_all(cx, &Path::new(manifest_rel)?, &mut root_bytes) {
            Ok(_) => match core::str::from_utf8(root_bytes.as_slice()) {
                Ok(root_text) => {
                    if let Err(e) = blaze_toml::Document::with_parsed(root_text, blaze_toml::Limits::CARGO, frame, |doc| {
                        let tbl = doc.root();
                        if let Some(name) = tbl
                            .get("package")
                            .and_then(|p| p.get("name"))
                            .and_then(|v| v.as_str())
                            .filter(|s| !s.is_empty())
                        {
                            root_pkg_name = Some(frame.alloc_str(name));
                        }
                        if let Some(ws) = tbl.get("workspace") {
                            root_has_workspace = true;
                            if let Some(members) = ws.get("members").filter(|m| m.is_array()) {
                                for item in members.children() {
                                    if let Some(raw_m) = item.as_str() {
                                        if is_glob_member(raw_m) {
                                            root_has_glob_members = true;
                                        } else {
                                            let joined = join_rel(ws_start, raw_m, frame);
                                            with alloc = Alloc::of(frame) { literal_members.push(&*frame.alloc_str(joined.0.as_str())) };
                                        }
                                    }
                                }
                            }
                        }
                    }) {
                        bstd::error::ignored(e, VerifyIgnore::FastManifestProbeFallback);
                    }
                }
                Err(e) => bstd::error::ignored(e, VerifyIgnore::FastManifestProbeFallback),
            },
            Err(e) => bstd::error::ignored(e, VerifyIgnore::FastManifestProbeFallback),
        }

        let mut selected_root_pkg = false;
        for &pkg in requested {
            if root_pkg_name == Some(pkg) {
                selected_root_pkg = true;
                with alloc = Alloc::of(frame) { target_dirs.push(frame.alloc_str(ws_start)) };
                continue;
            }
            let mut matched = false;
            for &member_dir in literal_members.as_slice() {
                let leaf = member_dir.rsplit('/').next().unwrap_or(member_dir);
                if loose_pkg_dir_match(leaf, pkg) {
                    let member_manifest = join_rel(member_dir, "Cargo.toml", frame);
                    if read_manifest_pkg_name(cx, &root, member_manifest.0.as_str(), frame)? == Some(pkg) {
                        with alloc = Alloc::of(frame) { target_dirs.push(member_dir) };
                        matched = true;
                        break;
                    }
                }
            }
            if !matched {
                with alloc = Alloc::of(frame) { unresolved.push(pkg) };
            }
        }

        // Complete fallback via `Layout` when a package's directory name differs from its
        // `[package].name`, or `[workspace].members` uses globs, or we selected the root package
        // of a workspace with glob members and need exact excluded child dirs.
        if !unresolved.is_empty() || (selected_root_pkg && root_has_workspace && root_has_glob_members) {
            with_verify_layout(cx, &root, ws_start, frame, |units| {
                for &pkg in unresolved.as_slice() {
                    if let Some(member) = units.members.iter().find(|m| m.name.as_str() == pkg) {
                        let m_manifest = manifest_str(units, member.manifest.0);
                        let m_dir = parent_rel(m_manifest);
                        if m_dir == ws_start {
                            selected_root_pkg = true;
                        }
                        with alloc = Alloc::of(frame) { target_dirs.push(frame.alloc_str(m_dir)) };
                    }
                }
                if selected_root_pkg && root_has_workspace {
                    for member in units.members.iter() {
                        let m_manifest = manifest_str(units, member.manifest.0);
                        let m_dir = parent_rel(m_manifest);
                        if !m_dir.is_empty() && m_dir != ws_start {
                            with alloc = Alloc::of(frame) { excluded_dirs.push(frame.alloc_str(m_dir)) };
                        }
                    }
                }
                Ok(())
            })?;
        } else if selected_root_pkg && root_has_workspace {
            for &member_dir in literal_members.as_slice() {
                if !member_dir.is_empty() && member_dir != ws_start {
                    with alloc = Alloc::of(frame) { excluded_dirs.push(member_dir) };
                }
            }
        }

        target_dirs.sort_unstable();
        dedup_sorted(&mut target_dirs);
        excluded_dirs.sort_unstable();
        dedup_sorted(&mut excluded_dirs);
        // Never exclude a directory that was also explicitly selected.
        let mut index = 0;
        while index < excluded_dirs.len() {
            if target_dirs.as_slice().contains(&excluded_dirs[index]) {
                excluded_dirs.remove_shift(index);
            } else {
                index += 1;
            }
        }

        if target_dirs.is_empty() {
            return Ok(ResolvedVerifyScope::Skip);
        }
        return Ok(ResolvedVerifyScope::Workspace {
            root,
            manifest_rel,
            target_dirs,
            excluded_dirs,
            glob_parent_dirs: with alloc = Alloc::of(frame) { Scratch::new() },
            has_root_glob: false,
        });
    }

    // Case 2: No `-p`, invoked on or inside a workspace member directory.
    if !located.member.is_empty() {
        let mut member_dirs: Scratch<'f, &'f str> = with alloc = Alloc::of(frame) { Scratch::with_capacity(1) };
        with alloc = Alloc::of(frame) { member_dirs.push(located.member) };
        return Ok(ResolvedVerifyScope::Workspace {
            root,
            manifest_rel,
            target_dirs: member_dirs,
            excluded_dirs: with alloc = Alloc::of(frame) { Scratch::new() },
            glob_parent_dirs: with alloc = Alloc::of(frame) { Scratch::new() },
            has_root_glob: false,
        });
    }

    // Case 3: No `-p`, invoked at the workspace/package root.
    let mut root_target_dirs: Scratch<'f, &'f str> = with alloc = Alloc::of(frame) { Scratch::new() };
    let mut glob_parent_dirs: Scratch<'f, &'f str> = with alloc = Alloc::of(frame) { Scratch::new() };
    let mut has_root_glob = false;
    let mut root_bytes = Bytes::new_in(frame, "verify root manifest");
    let mut is_workspace = false;
    let mut all_literal_no_exclude = false;
    let mut root_literal_members: Scratch<'f, &'f str> = with alloc = Alloc::of(frame) { Scratch::new() };
    let mut has_root_pkg = false;
    match root.read_all(cx, &Path::new(manifest_rel)?, &mut root_bytes) {
        Ok(_) => match core::str::from_utf8(root_bytes.as_slice()) {
            Ok(root_text) => {
                if let Err(e) = blaze_toml::Document::with_parsed(root_text, blaze_toml::Limits::CARGO, frame, |doc| {
                    let tbl = doc.root();
                    has_root_pkg = tbl.get("package").is_some();
                    if let Some(ws) = tbl.get("workspace") {
                        is_workspace = true;
                        let has_exclude = ws.get("exclude").is_some();
                        let mut any_glob = false;
                        if let Some(members) = ws.get("members").filter(|m| m.is_array()) {
                            for item in members.children() {
                                if let Some(raw_m) = item.as_str() {
                                    if is_glob_member(raw_m) {
                                        any_glob = true;
                                        let gdir = glob_member_parent_dir(ws_start, raw_m, frame);
                                        if gdir.0.is_empty() {
                                            has_root_glob = true;
                                        } else {
                                            with alloc = Alloc::of(frame) { glob_parent_dirs.push(&*frame.alloc_str(gdir.0.as_str())) };
                                        }
                                    } else {
                                        let joined = join_rel(ws_start, raw_m, frame);
                                        with alloc = Alloc::of(frame) { root_literal_members.push(&*frame.alloc_str(joined.0.as_str())) };
                                    }
                                }
                            }
                        }
                        all_literal_no_exclude = !any_glob && !has_exclude && !root_literal_members.is_empty();
                    }
                }) {
                    bstd::error::ignored(e, VerifyIgnore::FastManifestProbeFallback);
                }
            }
            Err(e) => bstd::error::ignored(e, VerifyIgnore::FastManifestProbeFallback),
        },
        Err(e) => bstd::error::ignored(e, VerifyIgnore::FastManifestProbeFallback),
    }

    if is_workspace {
        if all_literal_no_exclude && !has_root_pkg {
            for &m_dir in root_literal_members.as_slice() {
                with alloc = Alloc::of(frame) { root_target_dirs.push(m_dir) };
            }
        } else {
            with_verify_layout(cx, &root, ws_start, frame, |units| {
                for member in units.members.iter() {
                    let m_manifest = manifest_str(units, member.manifest.0);
                    with alloc = Alloc::of(frame) { root_target_dirs.push(frame.alloc_str(parent_rel(m_manifest))) };
                }
                Ok(())
            })?;
        }
        root_target_dirs.sort_unstable();
        dedup_sorted(&mut root_target_dirs);
        glob_parent_dirs.sort_unstable();
        dedup_sorted(&mut glob_parent_dirs);
    } else {
        with alloc = Alloc::of(frame) { root_target_dirs.push(frame.alloc_str(ws_start)) };
    }

    if root_target_dirs.is_empty() {
        return Ok(ResolvedVerifyScope::Skip);
    }
    Ok(ResolvedVerifyScope::Workspace {
        root,
        manifest_rel,
        target_dirs: root_target_dirs,
        excluded_dirs: with alloc = Alloc::of(frame) { Scratch::new() },
        glob_parent_dirs,
        has_root_glob,
    })
}

/// Computes a deterministic 64-hex BLAKE3 key from the raw CLI check invocation arguments
/// (`dir`, `manifest_path`, and sorted `packages`), enabling zero-TOML-parse warm no-op receipt
/// validation before touching any `Cargo.toml`.
fn compute_raw_verify_scope_hex<'a>(
    dir: Option<&str>,
    manifest_path: Option<&str>,
    packages: &[&str],
    frame: &Frame,
    alloc: Alloc<'a>,
) -> Guarded<'a, CapString> {
    let mut sorted: Scratch<'_, &str> = with alloc = Alloc::of(frame) { Scratch::with_capacity(packages.len()) };
    for &p in packages {
        with alloc = Alloc::of(frame) { sorted.push(p) };
    }
    sorted.sort_unstable();
    dedup_sorted(&mut sorted);

    let mut buf = guard(CapString::new(), Alloc::of(frame));
    with alloc = buf.1 { buf.0.push_str(VERIFY_RECEIPT_HEADER) };
    with alloc = buf.1 { buf.0.push('\n') };
    with alloc = buf.1 { buf.0.push_str("D:") };
    if let Some(d) = dir {
        with alloc = buf.1 { buf.0.push_str(d) };
    }
    with alloc = buf.1 { buf.0.push('\n') };
    with alloc = buf.1 { buf.0.push_str("M:") };
    if let Some(m) = manifest_path {
        with alloc = buf.1 { buf.0.push_str(m) };
    }
    with alloc = buf.1 { buf.0.push('\n') };
    for &p in sorted.as_slice() {
        with alloc = buf.1 { buf.0.push_str("P:") };
        with alloc = buf.1 { buf.0.push_str(p) };
        with alloc = buf.1 { buf.0.push('\n') };
    }
    blake3_hex(buf.0.as_bytes(), alloc)
}

/// Parsed row from a `.blaze/answer` (`verify-clean-v2`) receipt.
struct ParsedReceiptEntry {
    kind: ReceiptEntryKind,
    path: Path,
    stamp: Stamp,
}

/// Outcome of attempting warm no-op or incremental verification against `.blaze/answer`.
enum IncrementalVerifyOutcome {
    /// Receipt absent, wrong scope/header, or a manifest / glob-parent / target-root / file<->dir
    /// structural change requires full scope resolution and walk.
    FallbackFullWalk {
        /// `true` if a `.blaze/answer` file existed under the checked root.
        saw_receipt: bool,
    },
    /// Warm no-op (0 reads) or incremental edit verification (only changed/new files read)
    /// completed cleanly, with `reports` populated and `.blaze/answer` updated or removed.
    Completed,
}

/// Scans one moved directory's direct entries (`listed`), verifying any newly added `.rs` file
/// not in `known_files` and walking any newly added subdirectory not in `known_dirs` (respecting
/// `should_skip_dir` and `excluded_dirs`). Unchanged files already in `known_files` are never read,
/// and dirty files already in `known_files` were already verified once in the dirty-file pass.
#[expect(
    clippy::too_many_arguments,
    reason = "incremental directory delta processor carries FS handle, known sets, exclusions, policy, scratch, and collectors"
)]
fn process_moved_dir_listing<'f>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    listed: &Entries,
    known_dirs: &[&str],
    known_files: &[&str],
    excluded_dirs: &[&str],
    size_policy: SizeLimitPolicy,
    prove_opts: ProveOpts,
    scratch: &mut Bytes<'_>,
    err: &Out,
    frame: &'f Frame,
    alloc: Alloc<'static>,
    stats: &mut VerifyScanStats,
    new_collector: &mut ReceiptCollector<'f>,
    reports: &mut Scratch<'static, ObligationReport<'static>>,
) -> Result<(), CliError> {
    for (i, (name, kind)) in listed.iter().enumerate() {
        match kind {
            EntryKind::Dir => {
                if should_skip_dir(name) {
                    continue;
                }
                let child_path = listed.path(i)?;
                if is_excluded_dir(child_path.as_str(), excluded_dirs) {
                    continue;
                }
                if known_dirs.binary_search(&child_path.as_str()).is_err() {
                    stream_verify_walk(
                        cx,
                        root,
                        Some(&child_path),
                        ReceiptEntryKind::SubDir,
                        "",
                        excluded_dirs,
                        size_policy,
                        prove_opts,
                        scratch,
                        err,
                        frame,
                        alloc,
                        stats,
                        Some(new_collector),
                        reports,
                    )?;
                }
            }
            EntryKind::File if name.ends_with(".rs") => {
                let child_path = listed.path(i)?;
                if known_files.binary_search(&child_path.as_str()).is_err() {
                    stream_verify_source_file(
                        cx,
                        root,
                        &child_path,
                        child_path.as_str(),
                        Some(listed.look(i)),
                        size_policy,
                        prove_opts,
                        scratch,
                        err,
                        frame,
                        alloc,
                        stats,
                        Some(new_collector),
                        reports,
                    )?;
                }
            }
            _ => {}
        }
    }
    Ok(())
}

/// Validates `.blaze/answer` (`verify-clean-v2`) against `expected_scope_hex` using ONE batched
/// [`Dir::looks`] call:
/// - **Warm no-op** (0 manifest/glob-parent/dir/file stamps moved): sets `stats.warm_cache_hit`,
///   reads 0 `.rs` files, lists 0 directories, and returns [`IncrementalVerifyOutcome::Completed`].
/// - **Incremental edit/add/delete** (all manifests & glob-parents unchanged, >= 1 `.rs` file or
///   directory stamp moved): re-verifies ONLY the changed `.rs` files and lists ONLY the moved
///   directories to verify newly added `.rs` files or new subdirectories, then updates (if clean)
///   or deletes (if obligations/oversized found) `.blaze/answer`.
/// - **Structural change / miss**: returns [`IncrementalVerifyOutcome::FallbackFullWalk`] so the
///   caller performs full scope resolution and walk.
#[expect(
    clippy::too_many_arguments,
    reason = "incremental receipt verifier takes FS, scope key, policy, prover opts, output, and telemetry"
)]
fn try_incremental_verify_from_receipt<'f>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    expected_scope_hex: &str,
    size_policy: SizeLimitPolicy,
    prove_opts: ProveOpts,
    err: &Out,
    frame: &'f Frame,
    alloc: Alloc<'static>,
    stats: &mut VerifyScanStats,
    reports: &mut Scratch<'static, ObligationReport<'static>>,
) -> Result<IncrementalVerifyOutcome, CliError> {
    let Ok(answer_path) = Path::new(crate::clean::CheckoutEntry::Answer.path()) else {
        return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: false });
    };
    match root.stat(cx, &answer_path) {
        Ok(Some(meta)) if !meta.dir && meta.len > 0 && meta.len <= MAX_RECEIPT_BYTES_U64 => {}
        Ok(Some(_)) => {
            return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
        }
        _ => {
            return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: false });
        }
    }
    let mut raw = Bytes::new_in(frame, "verify clean receipt");
    if root.read_all(cx, &answer_path, &mut raw).is_err() {
        return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
    }
    let Ok(text) = core::str::from_utf8(raw.as_slice()) else {
        return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
    };
    let mut lines = text.lines();
    if lines.next() != Some(VERIFY_RECEIPT_HEADER) {
        return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
    }
    let Some(scope_line) = lines.next() else {
        return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
    };
    if scope_line.strip_prefix("scope ") != Some(expected_scope_hex) {
        return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
    }

    let mut expected_root_entries: Option<&str> = None;
    let mut excluded_dirs: Scratch<'_, &str> = with alloc = Alloc::of(frame) { Scratch::new() };
    let mut entries: Scratch<'_, ParsedReceiptEntry> = with alloc = Alloc::of(frame) { Scratch::new() };

    for line in lines {
        if line.is_empty() {
            continue;
        }
        if let Some(hex) = line.strip_prefix("root_entries ") {
            if expected_root_entries.is_some() || hex.len() != 64 {
                return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
            }
            expected_root_entries = Some(hex);
            continue;
        }
        if let Some(excl) = line.strip_prefix("X\t") {
            if excl.is_empty() {
                return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
            }
            with alloc = Alloc::of(frame) { excluded_dirs.push(excl) };
            continue;
        }
        let mut parts = line.splitn(7, '\t');
        let (
            Some(kind_tag),
            Some(len_s),
            Some(mod_s),
            Some(chg_s),
            Some(ino_s),
            Some(dev_s),
            Some(rel_path),
        ) = (
            parts.next(),
            parts.next(),
            parts.next(),
            parts.next(),
            parts.next(),
            parts.next(),
            parts.next(),
        )
        else {
            return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
        };
        let Some(kind) = ReceiptEntryKind::from_tag(kind_tag) else {
            return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
        };
        let (Ok(len), Ok(modified_ns), Ok(changed_ns), Ok(ino), Ok(dev)) = (
            len_s.parse::<u64>(),
            mod_s.parse::<u64>(),
            chg_s.parse::<u64>(),
            ino_s.parse::<u64>(),
            dev_s.parse::<u64>(),
        ) else {
            return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
        };
        if ino == 0 || rel_path.is_empty() || entries.len() >= MAX_RECEIPT_ENTRIES {
            return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
        }
        let Ok(path) = Path::new(rel_path) else {
            return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
        };
        with alloc = Alloc::of(frame) { entries.push(ParsedReceiptEntry {
            kind,
            path,
            stamp: Stamp {
                len,
                modified_ns,
                changed_ns,
                ino,
                dev,
            },
        }) };
    }

    if entries.is_empty() {
        return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
    }

    // ONE batched `Effect::Stamp` for every recorded manifest, glob parent, dir, and `.rs` file.
    let Ok(looks) = root.looks(cx, entries.iter().map(|e| &e.path)) else {
        return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
    };
    if looks.len() != entries.len() {
        return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
    }

    let mut kept = ReceiptCollector::new(frame);
    for &ex in excluded_dirs.as_slice() {
        kept.record_excluded(ex, frame);
    }

    let mut dirty_files: Scratch<'_, (usize, Look)> = with alloc = Alloc::of(frame) { Scratch::new() };
    let mut moved_dirs: Scratch<'_, usize> = with alloc = Alloc::of(frame) { Scratch::new() };
    let mut live_dir_indices: Scratch<'_, usize> = with alloc = Alloc::of(frame) { Scratch::new() };
    let mut live_file_indices: Scratch<'_, usize> = with alloc = Alloc::of(frame) { Scratch::new() };
    let mut any_change = false;

    for (idx, (entry, look)) in entries.iter().zip(looks.iter()).enumerate() {
        let live_stamp = stamp_from_look(look);
        match entry.kind {
            ReceiptEntryKind::Manifest => {
                if look.kind != EntryKind::File || look.ino == 0 || live_stamp != entry.stamp {
                    return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
                }
                kept.record_meta(entry.path.as_str(), ReceiptEntryKind::Manifest, live_stamp, frame);
            }
            ReceiptEntryKind::GlobParent => {
                if look.kind != EntryKind::Dir || look.ino == 0 || live_stamp != entry.stamp {
                    return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
                }
                kept.record_meta(
                    entry.path.as_str(),
                    ReceiptEntryKind::GlobParent,
                    live_stamp,
                    frame,
                );
            }
            ReceiptEntryKind::TargetDir => {
                if look.kind != EntryKind::Dir || look.ino == 0 {
                    return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
                }
                if live_stamp != entry.stamp {
                    any_change = true;
                    with alloc = Alloc::of(frame) { moved_dirs.push(idx) };
                }
                with alloc = Alloc::of(frame) { live_dir_indices.push(idx) };
                kept.record_meta(entry.path.as_str(), ReceiptEntryKind::TargetDir, live_stamp, frame);
            }
            ReceiptEntryKind::SubDir => match look.kind {
                EntryKind::Gone => {
                    any_change = true;
                }
                EntryKind::Dir if look.ino != 0 => {
                    if live_stamp != entry.stamp {
                        any_change = true;
                        with alloc = Alloc::of(frame) { moved_dirs.push(idx) };
                    }
                    with alloc = Alloc::of(frame) { live_dir_indices.push(idx) };
                    kept.record_meta(
                        entry.path.as_str(),
                        ReceiptEntryKind::SubDir,
                        live_stamp,
                        frame,
                    );
                }
                _ => {
                    return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
                }
            },
            ReceiptEntryKind::SourceFile => match look.kind {
                EntryKind::Gone => {
                    any_change = true;
                }
                EntryKind::File if look.ino != 0 => {
                    if live_stamp != entry.stamp {
                        any_change = true;
                        with alloc = Alloc::of(frame) { dirty_files.push((idx, look)) };
                    }
                    with alloc = Alloc::of(frame) { live_file_indices.push(idx) };
                    kept.record_meta(
                        entry.path.as_str(),
                        ReceiptEntryKind::SourceFile,
                        live_stamp,
                        frame,
                    );
                }
                _ => {
                    return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
                }
            },
        }
    }

    let mut root_changed_entries: Option<Entries> = None;
    if let Some(expected_hex) = expected_root_entries {
        let Ok(own) = root.own_entries(cx) else {
            return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
        };
        let live_hex = compute_root_entries_hex(&own, excluded_dirs.as_slice(), frame);
        let root_moved = live_hex.0.as_str() != expected_hex;
        kept.set_root_entries_hex(live_hex);
        if root_moved {
            any_change = true;
            root_changed_entries = Some(own);
        }
    }

    if !any_change {
        stats.warm_cache_hit = true;
        return Ok(IncrementalVerifyOutcome::Completed);
    }

    // Pre-fetch directory listings for any moved directories before verifying files so a
    // concurrent vanishing directory can cleanly abort to full walk without partial reports.
    let mut moved_listings: Scratch<'_, Entries> =
        with alloc = Alloc::of(frame) { Scratch::with_capacity(moved_dirs.len()) };
    for &dir_idx in moved_dirs.as_slice() {
        let Some(dir_entry) = entries.get(dir_idx) else {
            return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
        };
        match root.entries(cx, &dir_entry.path)? {
            Some(listed) => with alloc = Alloc::of(frame) { moved_listings.push(listed) },
            None => {
                return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
            }
        }
    }

    let mut scratch = Bytes::new_in(frame, "blaze prove incremental source");

    // 1. Re-verify ONLY the `.rs` files whose live stamp moved.
    for &(file_idx, look) in dirty_files.as_slice() {
        let Some(file_entry) = entries.get(file_idx) else {
            continue;
        };
        stream_verify_source_file(
            cx,
            root,
            &file_entry.path,
            file_entry.path.as_str(),
            Some(look),
            size_policy,
            prove_opts,
            &mut scratch,
            err,
            frame,
            alloc,
            stats,
            None,
            reports,
        )?;
    }

    // 2. Scan ONLY directories whose directory stamp moved (or root entries when `""` is targeted)
    //    to discover newly added `.rs` files or newly added subdirectories.
    let mut new_collector = ReceiptCollector::new(frame);
    if !moved_listings.is_empty() || root_changed_entries.is_some() {
        let mut known_dirs: Scratch<'_, &str> =
            with alloc = Alloc::of(frame) { Scratch::with_capacity(live_dir_indices.len()) };
        for &idx in live_dir_indices.as_slice() {
            if let Some(entry) = entries.get(idx) {
                with alloc = Alloc::of(frame) { known_dirs.push(entry.path.as_str()) };
            }
        }
        known_dirs.sort_unstable();

        let mut known_files: Scratch<'_, &str> =
            with alloc = Alloc::of(frame) { Scratch::with_capacity(live_file_indices.len()) };
        for &idx in live_file_indices.as_slice() {
            if let Some(entry) = entries.get(idx) {
                with alloc = Alloc::of(frame) { known_files.push(entry.path.as_str()) };
            }
        }
        known_files.sort_unstable();

        for listed in moved_listings.as_slice() {
            stats.dirs_listed += 1;
            process_moved_dir_listing(
                cx,
                root,
                listed,
                known_dirs.as_slice(),
                known_files.as_slice(),
                excluded_dirs.as_slice(),
                size_policy,
                prove_opts,
                &mut scratch,
                err,
                frame,
                alloc,
                stats,
                &mut new_collector,
                reports,
            )?;
        }

        if let Some(own) = root_changed_entries.as_ref() {
            stats.dirs_listed += 1;
            process_moved_dir_listing(
                cx,
                root,
                own,
                known_dirs.as_slice(),
                known_files.as_slice(),
                excluded_dirs.as_slice(),
                size_policy,
                prove_opts,
                &mut scratch,
                err,
                frame,
                alloc,
                stats,
                &mut new_collector,
                reports,
            )?;
        }
    }

    stats.incremental_cache_hit = true;
    if reports.is_empty() && stats.skipped_oversized == 0 {
        if !new_collector.complete {
            kept.complete = false;
        }
        while let Some(item) = new_collector.entries.pop() {
            if kept.entries.len() >= MAX_RECEIPT_ENTRIES {
                kept.complete = false;
                break;
            }
            with alloc = Alloc::of(frame) { kept.entries.push(item) };
        }
        write_clean_verify_receipt(cx, root, expected_scope_hex, &mut kept, frame);
    } else {
        remove_clean_verify_receipt(cx, root);
    }

    Ok(IncrementalVerifyOutcome::Completed)
}

/// Why best-effort clean-receipt cache helpers in `prove_command.rs` ignore an error explicitly
/// (`bstd::error::ignored`, Rule 3 / `discarded-error` ratchet).
#[derive(Clone, Copy)]
enum VerifyIgnore {
    /// Fast manifest probe failed to parse; falls through to canonical `blaze_manifest::Layout`.
    FastManifestProbeFallback,
    /// Manifest index did not fit `usize` (only possible on 16-bit targets).
    ManifestIndexOverflow,
    /// Clean-verify cache receipt write or invalidation is purely an optimization; failure leaves
    /// verification sound (next run simply re-verifies).
    ReceiptCacheBestEffort,
}

impl bstd::error::Why for VerifyIgnore {
    fn id(self) -> &'static str {
        match self {
            VerifyIgnore::FastManifestProbeFallback => {
                "fast-manifest-probe-fallback: falls through to canonical blaze_manifest::Layout"
            }
            VerifyIgnore::ManifestIndexOverflow => {
                "manifest-index-overflow: u32 manifest index could not fit usize"
            }
            VerifyIgnore::ReceiptCacheBestEffort => {
                "receipt-cache-best-effort: verify clean receipt is a warm-skip cache; IO refusal simply re-verifies next run"
            }
        }
    }
}

/// Persists a clean zero-obligation verification receipt under `root`.
fn write_clean_verify_receipt(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    scope_hex: &str,
    collector: &mut ReceiptCollector<'_>,
    frame: &Frame,
) {
    if !collector.complete || collector.entries.is_empty() {
        remove_clean_verify_receipt(cx, root);
        return;
    }
    let Ok(answer_path) = Path::new(crate::clean::CheckoutEntry::Answer.path()) else {
        return;
    };
    collector
        .excluded_dirs
        .sort_unstable_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
    dedup_sorted_by(&mut collector.excluded_dirs, |a, b| a.0.as_str() == b.0.as_str());
    collector
        .entries
        .sort_unstable_by(|a, b| (a.kind.tag(), a.rel_path.0.as_str()).cmp(&(b.kind.tag(), b.rel_path.0.as_str())));
    dedup_sorted_by(&mut collector.entries, |a, b| a.kind == b.kind && a.rel_path.0.as_str() == b.rel_path.0.as_str());

    let mut body = with alloc = Alloc::of(frame) { guard(CapString::with_capacity(collector.entries.len().saturating_mul(96) + 256), alloc) };
    with alloc = body.1 { body.0.push_str(VERIFY_RECEIPT_HEADER) };
    with alloc = body.1 { body.0.push('\n') };
    with alloc = body.1 { body.0.push_str("scope ") };
    with alloc = body.1 { body.0.push_str(scope_hex) };
    with alloc = body.1 { body.0.push('\n') };
    if let Some(root_hex) = collector.root_entries_hex.as_ref() {
        with alloc = body.1 { body.0.push_str("root_entries ") };
        with alloc = body.1 { body.0.push_str(root_hex.0.as_str()) };
        with alloc = body.1 { body.0.push('\n') };
    }
    for excl in collector.excluded_dirs.as_slice() {
        with alloc = body.1 { body.0.push_str("X\t") };
        with alloc = body.1 { body.0.push_str(excl.0.as_str()) };
        with alloc = body.1 { body.0.push('\n') };
    }
    for entry in collector.entries.as_slice() {
        let tag = entry.kind.tag();
        let s = entry.stamp;
        with alloc = body.1 {
            format_into(&mut body.0, format_args!(
                "{tag}\t{}\t{}\t{}\t{}\t{}\t{}\n",
                s.len, s.modified_ns, s.changed_ns, s.ino, s.dev, entry.rel_path.0.as_str(),
            ));
        }
    }
    if body.0.len() > MAX_RECEIPT_BYTES {
        remove_clean_verify_receipt(cx, root);
        return;
    }
    if let Err(e) = crate::print::ensure_checkout_ignore(cx, root) {
        bstd::error::ignored(e, VerifyIgnore::ReceiptCacheBestEffort);
        return;
    }
    if let Err(e) = root.publish(cx, &answer_path, Content::bytes(body.0.as_bytes()), Durable::No) {
        bstd::error::ignored(e, VerifyIgnore::ReceiptCacheBestEffort);
    }
}

/// Removes any cached clean-verify receipt under `root`.
fn remove_clean_verify_receipt(cx: &Cx, root: &Dir<ReadWrite>) {
    match Path::new(crate::clean::CheckoutEntry::Answer.path()) {
        Ok(answer_path) => {
            if let Err(e) = root.remove(cx, &answer_path, Durable::No) {
                bstd::error::ignored(e, VerifyIgnore::ReceiptCacheBestEffort);
            }
        }
        Err(e) => bstd::error::ignored(e, VerifyIgnore::ReceiptCacheBestEffort),
    }
}

/// Invalidates the clean-verify receipt for the checkout targeted by `dir` and
/// `manifest_path` (called when `blaze check --no-verify` runs so a subsequent default
/// `blaze check` will never trust a pre-edit clean receipt).
#[cfg(test)]
pub(crate) fn invalidate_check_verify_cache(
    cx: &Cx,
    fs: &Fs,
    dir: Option<&str>,
    manifest_path: Option<&str>,
) {
    if let Some(raw) = dir
        && (blaze_fetch::remote_spec::is_any_remote_spec(raw)
            || crate::single_file::is_script_arg(raw))
    {
        return;
    }
    if dir.is_none() {
        remove_clean_verify_receipt(cx, &fs.root());
        return;
    }
    let frame = cx.frame();
    match crate::checkout::checkout(dir, frame) {
        Ok(checkout) => match crate::run_package::locate_with_manifest(cx, fs, &checkout, manifest_path, frame) {
            Ok(located) => remove_clean_verify_receipt(cx, &located.root),
            Err(e) => bstd::error::ignored(e, VerifyIgnore::ReceiptCacheBestEffort),
        },
        Err(e) => bstd::error::ignored(e, VerifyIgnore::ReceiptCacheBestEffort),
    }
}

/// Ensures directory `raw_dir` exists via pure `bstd::fs` and returns its `Dir<ReadWrite>`.
fn open_or_create_export_dir(
    cx: &Cx,
    fs: &Fs,
    raw_dir: &str,
    frame: &Frame,
) -> Result<Dir<ReadWrite>, CliError> {
    if raw_dir.starts_with('/') {
        let trimmed = raw_dir.trim_end_matches('/');
        let Some((parent, leaf)) = trimmed.rsplit_once('/') else {
            return Err(CliError::Text {
                what: "--export-certs absolute path has no parent directory",
            });
        };
        let parent = if parent.is_empty() { "/" } else { parent };
        let leaf_path = Path::new(leaf)?;
        let dir = fs
            .home(cx, parent, &leaf_path)
            .map_err(|_| CliError::Text {
                what: "--export-certs directory could not be opened",
            })?;
        return Ok(dir);
    }

    let cleaned = clean_rel(raw_dir, frame);
    let root = fs.root();
    if cleaned.0.is_empty() {
        return Ok(root);
    }
    // Create each prefix segment via `make_dir_unsynced`, ignoring `Exists`.
    let mut prefix = with alloc = Alloc::of(frame) { guard(CapString::with_capacity(cleaned.0.len()), alloc) };
    for seg in cleaned.0.as_str().split('/') {
        if !prefix.0.is_empty() {
            with alloc = prefix.1 { prefix.0.push('/') };
        }
        with alloc = prefix.1 { prefix.0.push_str(seg) };
        let seg_path = Path::new(prefix.0.as_str())?;
        match root.make_dir_unsynced(cx, &seg_path, Unsynced::No) {
            Ok(_) => {}
            Err(e) if e.kind == FsKind::Exists => {}
            Err(e) => return Err(CliError::Fs(e)),
        }
    }
    Ok(root.subdir(&Path::new(cleaned.0.as_str())?))
}

/// Produces a deterministic sanitized filename `<sanitized><ext>` for a proved obligation.
fn sanitized_filename_with_ext<'f>(
    item: &str,
    ext: &str,
    frame: &'f Frame,
) -> Guarded<'f, CapString> {
    let mut name = with alloc = Alloc::of(frame) { guard(CapString::with_capacity(item.len() + ext.len()), alloc) };
    let mut prev_underscore = true;
    for ch in item.chars() {
        if ch.is_ascii_alphanumeric() || ch == '-' {
            with alloc = name.1 { name.0.push(ch) };
            prev_underscore = false;
        } else if !prev_underscore {
            with alloc = name.1 { name.0.push('_') };
            prev_underscore = true;
        }
    }
    let trimmed_len = name.0.as_str().trim_end_matches('_').len();
    name.0.truncate(trimmed_len);
    if name.0.is_empty() {
        with alloc = name.1 { name.0.push_str("cert") };
    }
    with alloc = name.1 { name.0.push_str(ext) };
    name
}

/// Produces a deterministic filename `<sanitized>.export` for a proved obligation.
fn sanitized_export_filename<'f>(item: &str, frame: &'f Frame) -> Guarded<'f, CapString> {
    sanitized_filename_with_ext(item, ".export", frame)
}

/// Produces a deterministic filename `<sanitized>.pcc` for a proved obligation.
fn sanitized_pcc_filename<'f>(item: &str, frame: &'f Frame) -> Guarded<'f, CapString> {
    sanitized_filename_with_ext(item, ".pcc", frame)
}

/// Writes `.export` proof certificates for every proved obligation into `raw_dir`.
fn write_exported_certs(
    cx: &Cx,
    fs: &Fs,
    raw_dir: &str,
    reports: &[ObligationReport<'_>],
    frame: &Frame,
) -> Result<usize, CliError> {
    let dir = open_or_create_export_dir(cx, fs, raw_dir, frame)?;
    let mut written = 0usize;
    for rep in reports {
        if rep.status != ProveStatus::Proved {
            continue;
        }
        let Some(export_text) = rep.export_text.as_ref() else {
            continue;
        };
        if export_text.0.is_empty() {
            continue;
        }
        let fname = sanitized_export_filename(rep.item.0.as_str(), frame);
        let path = Path::new(fname.0.as_str())?;
        dir.publish_unsynced(cx, &path, Content::bytes(export_text.0.as_bytes()), Unsynced::No)?;
        written += 1;
    }
    Ok(written)
}

/// Writes canonical `BLAZE-PCC-V1` proof-carrying code envelopes (`<sanitized>.pcc`) into
/// `raw_dir` via `bstd::fs`, immediately auditing every serialized wire envelope through
/// [`verify_pcc_wire`] (Rule 74) before writing.
fn write_pcc_envelopes(
    cx: &Cx,
    fs: &Fs,
    raw_dir: &str,
    reports: &[ObligationReport<'_>],
    frame: &Frame,
    alloc: Alloc<'_>,
) -> Result<usize, CliError> {
    let dir = open_or_create_export_dir(cx, fs, raw_dir, frame)?;
    let policy = EffectManifest::pure_total();
    let mut written = 0usize;
    for rep in reports {
        if rep.status != ProveStatus::Proved {
            continue;
        }
        let Some(pcc_wire) = rep.pcc_wire.as_ref() else {
            continue;
        };
        if pcc_wire.0.is_empty() {
            continue;
        }
        if verify_pcc_wire(pcc_wire.0.as_str(), &policy, alloc).is_err() {
            return Err(CliError::Text {
                what: "emitted BLAZE-PCC-V1 envelope failed load-time verification audit",
            });
        }
        let fname = sanitized_pcc_filename(rep.item.0.as_str(), frame);
        let path = Path::new(fname.0.as_str())?;
        dir.publish_unsynced(cx, &path, Content::bytes(pcc_wire.0.as_bytes()), Unsynced::No)?;
        written += 1;
    }
    Ok(written)
}

// ============================================================================
// Part E: Deterministic Rendering (`person`, `agent`, `json`)
// ============================================================================

fn write_json_escaped(out: &mut Guarded<'_, CapString>, s: &str) {
    with alloc = out.1 { out.0.push('"') };
    for ch in s.chars() {
        match ch {
            '"' => with alloc = out.1 { out.0.push_str("\\\"") },
            '\\' => with alloc = out.1 { out.0.push_str("\\\\") },
            '\n' => with alloc = out.1 { out.0.push_str("\\n") },
            '\r' => with alloc = out.1 { out.0.push_str("\\r") },
            '\t' => with alloc = out.1 { out.0.push_str("\\t") },
            c if (c as u32) < 0x20 => {
                with alloc = out.1 { format_into(&mut out.0, format_args!("\\u{:04x}", c as u32)); }
            }
            c => with alloc = out.1 { out.0.push(c) },
        }
    }
    with alloc = out.1 { out.0.push('"') };
}

/// Renders obligations in deterministic JSON format.
pub(crate) fn render_json<'f>(
    reports: &[ObligationReport<'_>],
    counts: &SummaryCounts,
    frame: &'f Frame,
) -> Guarded<'f, CapString> {
    let mut out = with alloc = Alloc::of(frame) { guard(CapString::with_capacity(reports.len().saturating_mul(256) + 128), alloc) };
    with alloc = out.1 { out.0.push_str("{\"obligations\":[") };
    for (idx, rep) in reports.iter().enumerate() {
        if idx > 0 {
            with alloc = out.1 { out.0.push(',') };
        }
        with alloc = out.1 { out.0.push_str("{\"item\":") };
        write_json_escaped(&mut out, rep.item.0.as_str());
        with alloc = out.1 { out.0.push_str(",\"kind\":") };
        write_json_escaped(&mut out, rep.kind.as_str());
        with alloc = out.1 { out.0.push_str(",\"status\":") };
        write_json_escaped(&mut out, rep.status.label_lower());
        with alloc = out.1 { out.0.push_str(",\"axioms\":[") };
        for (ai, ax) in rep.axioms.as_slice().iter().enumerate() {
            if ai > 0 {
                with alloc = out.1 { out.0.push(',') };
            }
            write_json_escaped(&mut out, ax.0.as_str());
        }
        with alloc = out.1 { format_into(&mut out.0, format_args!("],\"round_trip_verified\":{},\"fuel_used\":{},\"proof_steps\":{},\"cert_blake3\":",
            rep.round_trip_verified, rep.fuel_used, rep.proof_steps)); }
        match rep.cert_blake3.as_ref() {
            Some(hex) => write_json_escaped(&mut out, hex.0.as_str()),
            None => with alloc = out.1 { out.0.push_str("null") },
        }
        with alloc = out.1 { out.0.push_str(",\"counterexample\":") };
        match rep.counterexample.as_ref() {
            Some(ce) => write_json_escaped(&mut out, ce.0.as_str()),
            None => with alloc = out.1 { out.0.push_str("null") },
        }
        with alloc = out.1 { out.0.push_str(",\"reason\":") };
        match rep.reason.as_ref() {
            Some(reason) => write_json_escaped(&mut out, reason.0.as_str()),
            None => with alloc = out.1 { out.0.push_str("null") },
        }
        with alloc = out.1 { out.0.push_str(",\"synthesized_expr\":") };
        match rep.synthesized_expr.as_ref() {
            Some(expr) => write_json_escaped(&mut out, expr.0.as_str()),
            None => with alloc = out.1 { out.0.push_str("null") },
        }
        with alloc = out.1 { out.0.push('}') };
    }
    with alloc = out.1 { format_into(&mut out.0, format_args!("],\"summary\":{{\"total\":{},\"proved\":{},\"refuted\":{},\"vacuous\":{},\"open\":{},\"refused\":{}}}}}\n",
        counts.total, counts.proved, counts.refuted, counts.vacuous, counts.open, counts.refused)); }
    out
}

/// Renders obligations in compact tab-separated agent format.
pub(crate) fn render_agent<'f>(
    reports: &[ObligationReport<'_>],
    counts: &SummaryCounts,
    frame: &'f Frame,
) -> Guarded<'f, CapString> {
    let mut out = with alloc = Alloc::of(frame) { guard(CapString::with_capacity(reports.len().saturating_mul(160) + 96), alloc) };
    for rep in reports {
        with alloc = out.1 { format_into(&mut out.0, format_args!("{}\t{}\t{}\taxioms={}\tround_trip={}\tsteps={}\tfuel={}",
            rep.status.label_upper(),
            rep.item.0.as_str(),
            rep.kind.as_str(),
            rep.axioms.len(),
            if rep.round_trip_verified { "ok" } else { "no" },
            rep.proof_steps,
            rep.fuel_used)); }
        if let Some(hex) = rep.cert_blake3.as_ref() {
            let short = hex.0.as_str().get(..16).unwrap_or(hex.0.as_str());
            with alloc = out.1 { format_into(&mut out.0, format_args!("\tblake3={short}")); }
        }
        if let Some(expr) = rep.synthesized_expr.as_ref() {
            with alloc = out.1 { format_into(&mut out.0, format_args!("\tsynth={}", expr.0.as_str())); }
        }
        if let Some(ce) = rep.counterexample.as_ref() {
            with alloc = out.1 { format_into(&mut out.0, format_args!("\tcounterexample={}", ce.0.as_str())); }
        }
        if let Some(reason) = rep.reason.as_ref() {
            with alloc = out.1 { format_into(&mut out.0, format_args!("\treason={}", reason.0.as_str())); }
        }
        with alloc = out.1 { out.0.push('\n') };
    }
    with alloc = out.1 { format_into(&mut out.0, format_args!("{}\n", format_args!("SUMMARY\ttotal={}\tproved={}\trefuted={}\tvacuous={}\topen={}\trefused={}",
        counts.total, counts.proved, counts.refuted, counts.vacuous, counts.open, counts.refused))); }
    out
}

/// Renders obligations in aligned human-readable `person` format (optional ANSI color).
pub(crate) fn render_person<'f>(
    reports: &[ObligationReport<'_>],
    counts: &SummaryCounts,
    use_color: bool,
    frame: &'f Frame,
) -> Guarded<'f, CapString> {
    let mut out = with alloc = Alloc::of(frame) { guard(CapString::with_capacity(reports.len().saturating_mul(160) + 128), alloc) };
    let max_item = reports
        .iter()
        .map(|r| r.item.0.len())
        .max()
        .unwrap_or(0)
        .min(60);

    for rep in reports {
        let (ansi_start, ansi_end) = if use_color {
            match rep.status {
                ProveStatus::Proved => ("\x1b[32;1m", "\x1b[0m"),
                ProveStatus::Refuted => ("\x1b[31;1m", "\x1b[0m"),
                ProveStatus::Vacuous | ProveStatus::Open | ProveStatus::Refused => {
                    ("\x1b[33;1m", "\x1b[0m")
                }
            }
        } else {
            ("", "")
        };
        let label = rep.status.label_upper();
        with alloc = out.1 { format_into(&mut out.0, format_args!("{ansi_start}{label:<7}{ansi_end}  ")); }
        with alloc = out.1 { out.0.push_str(rep.item.0.as_str()) };
        let pad = max_item.saturating_sub(rep.item.0.len()) + 2;
        for _ in 0..pad {
            with alloc = out.1 { out.0.push(' ') };
        }
        with alloc = out.1 { format_into(&mut out.0, format_args!("[{}]", rep.kind.as_str())); }

        match rep.status {
            ProveStatus::Proved => {
                let ax_count = rep.axioms.len();
                let ax_word = if ax_count == 1 { "axiom" } else { "axioms" };
                let rt = if rep.round_trip_verified { "ok" } else { "skipped" };
                with alloc = out.1 { format_into(&mut out.0, format_args!("  {ax_count} {ax_word}  round-trip: {rt}  steps: {}  fuel: {}",
                    rep.proof_steps, rep.fuel_used)); }
                if let Some(hex) = rep.cert_blake3.as_ref() {
                    let short = hex.0.as_str().get(..16).unwrap_or(hex.0.as_str());
                    with alloc = out.1 { format_into(&mut out.0, format_args!("  blake3:{short}")); }
                }
                if let Some(expr) = rep.synthesized_expr.as_ref() {
                    with alloc = out.1 { format_into(&mut out.0, format_args!("  synth: {}", expr.0.as_str())); }
                }
                if let Some(reason) = rep.reason.as_ref() {
                    with alloc = out.1 { format_into(&mut out.0, format_args!("  ({})", reason.0.as_str())); }
                }
                with alloc = out.1 { out.0.push('\n') };
            }
            ProveStatus::Refuted => {
                if let Some(ce) = rep.counterexample.as_ref() {
                    with alloc = out.1 { format_into(&mut out.0, format_args!("  counterexample: {}", ce.0.as_str())); }
                }
                if let Some(reason) = rep.reason.as_ref() {
                    with alloc = out.1 { format_into(&mut out.0, format_args!("  ({})", reason.0.as_str())); }
                }
                with alloc = out.1 { out.0.push('\n') };
            }
            ProveStatus::Vacuous | ProveStatus::Open | ProveStatus::Refused => {
                if rep.fuel_used > 0 {
                    with alloc = out.1 { format_into(&mut out.0, format_args!("  fuel: {}", rep.fuel_used)); }
                }
                if let Some(reason) = rep.reason.as_ref() {
                    with alloc = out.1 { format_into(&mut out.0, format_args!("  {}", reason.0.as_str())); }
                }
                with alloc = out.1 { out.0.push('\n') };
            }
        }
    }

    with alloc = out.1 { format_into(&mut out.0, format_args!("{}\n", format_args!("prove: {} proved, {} refuted, {} vacuous, {} open, {} refused ({} {})",
        counts.proved,
        counts.refuted,
        counts.vacuous,
        counts.open,
        counts.refused,
        counts.total,
        if counts.total == 1 {
            "obligation"
        } else {
            "obligations"
        }))); }
    out
}

fn should_color(choice: Choice, out: &Out) -> bool {
    match choice {
        Choice::Always => true,
        Choice::Never => false,
        Choice::Auto => out.is_terminal(),
    }
}

fn emit_reports(
    cx: &Cx,
    reports: &[ObligationReport<'_>],
    counts: &SummaryCounts,
    view: View,
    color: Choice,
    stats: bool,
    exported_count: Option<usize>,
    pcc_count: Option<usize>,
    out: &Out,
    err: &Out,
    frame: &Frame,
) -> Result<(), CliError> {
    let rendered = match view {
        View::Json => render_json(reports, counts, frame),
        View::Agent => render_agent(reports, counts, frame),
        View::Person => render_person(reports, counts, should_color(color, out), frame),
    };
    out.write_all(cx, rendered.0.as_bytes())?;
    if stats && view != View::Json {
        match (exported_count, pcc_count) {
            (Some(exp), Some(pcc)) => err.line(
                cx,
                format_args!(
                    "prove stats: {} obligations, {} total proof steps, {} total fuel, {} .export certs written, {} .pcc envelopes audited & written",
                    counts.total, counts.total_steps, counts.total_fuel, exp, pcc
                ),
            )?,
            (Some(exp), None) => err.line(
                cx,
                format_args!(
                    "prove stats: {} obligations, {} total proof steps, {} total fuel, {} .export certs written",
                    counts.total, counts.total_steps, counts.total_fuel, exp
                ),
            )?,
            (None, Some(pcc)) => err.line(
                cx,
                format_args!(
                    "prove stats: {} obligations, {} total proof steps, {} total fuel, {} .pcc envelopes audited & written",
                    counts.total, counts.total_steps, counts.total_fuel, pcc
                ),
            )?,
            (None, None) => err.line(
                cx,
                format_args!(
                    "prove stats: {} obligations, {} total proof steps, {} total fuel",
                    counts.total, counts.total_steps, counts.total_fuel
                ),
            )?,
        }
    }
    Ok(())
}

/// Reads a single `.pcc` file via pure `bstd::fs` (relative or absolute path).
fn read_pcc_file<'a>(
    cx: &Cx,
    fs: &Fs,
    raw: &str,
    frame: &Frame,
    alloc: Alloc<'a>,
) -> Result<Guarded<'a, CapString>, CliError> {
    let mut raw_bytes = Bytes::new_in(frame, "blaze prove verify-pcc");
    if raw.starts_with('/') {
        let trimmed = raw.trim_end_matches('/');
        let Some((folder, leaf)) = trimmed.rsplit_once('/') else {
            return Err(CliError::Text {
                what: "--verify-pcc path has no parent directory",
            });
        };
        let Some((parent, name)) = folder.rsplit_once('/') else {
            return Err(CliError::Text {
                what: "--verify-pcc file is not beneath a directory",
            });
        };
        let parent = if parent.is_empty() { "/" } else { parent };
        let dir = fs
            .home(cx, parent, &Path::new(name)?)
            .map_err(|_| CliError::Text {
                what: "--verify-pcc parent directory could not be opened",
            })?;
        dir.read_all(cx, &Path::new(leaf)?, &mut raw_bytes)?;
    } else {
        let cleaned = clean_rel(raw, frame);
        let root = fs.root();
        root.read_all(cx, &Path::new(cleaned.0.as_str())?, &mut raw_bytes)?;
    }
    if raw_bytes.as_slice().len() > MAX_SOURCE_FILE_BYTES {
        return Err(CliError::Text {
            what: "--verify-pcc file exceeds size limit",
        });
    }
    let text = core::str::from_utf8(raw_bytes.as_slice()).map_err(|_| CliError::Text {
        what: "--verify-pcc file is not valid UTF-8",
    })?;
    Ok(copy_text(text, alloc))
}

// ============================================================================
// Part F: Top-Level Entry Points (`blaze prove` & `blaze check --verify`)
// ============================================================================

/// Runs `blaze prove`.
pub(crate) fn run(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    out: &Out,
    err: &Out,
    heap: &'static blaze_own::Heap,
) -> Result<Status, CliError> {
    let frame = cx.frame();
    let cli = parse_prove_args(args, frame)?;
    let alloc = heap.alloc();

    let prove_opts = ProveOpts {
        fuel: cli.fuel,
        seed: cli.seed,
        check_vacuity: true,
        round_trip_export: cli.round_trip,
        falsify_samples: ProveOpts::default_fast().falsify_samples,
    };

    let cert_opts = CertValidateOpts {
        fuel: cli.fuel,
        seed: cli.seed,
        round_trip_export: cli.round_trip,
        falsify_samples: CertValidateOpts::default_fast().falsify_samples,
    };

    let mut reports: Scratch<'static, ObligationReport<'static>> = with alloc = alloc { Scratch::new() };
    let mut tcb_entries: Scratch<'static, TcbAuditEntry<'static>> = with alloc = alloc { Scratch::new() };

    // 1. Source files: run if paths were explicitly passed, `--tcb-audit` is enabled, OR no built-in suite flag was set.
    let scan_sources = cli.tcb_audit
        || !cli.paths.is_empty()
        || (!cli.validate_lir
            && !cli.validate_worlds
            && !cli.synthesize
            && !cli.verify_language
            && !cli.verify_all
            && cli.verify_pcc.is_none());
    if scan_sources {
        let mut scratch = Bytes::new_in(frame, "blaze prove source");
        let mut scan_stats = VerifyScanStats::default();
        if cli.paths.is_empty() {
            stream_verify_target_path_with_audit(
                cx,
                fs,
                ".",
                SizeLimitPolicy::FailLoudly,
                prove_opts,
                &mut scratch,
                err,
                frame,
                alloc,
                &mut scan_stats,
                &mut reports,
                if cli.tcb_audit { Some(&mut tcb_entries) } else { None },
            )?;
        } else {
            for &raw in cli.paths.as_slice() {
                stream_verify_target_path_with_audit(
                    cx,
                    fs,
                    raw,
                    SizeLimitPolicy::FailLoudly,
                    prove_opts,
                    &mut scratch,
                    err,
                    frame,
                    alloc,
                    &mut scan_stats,
                    &mut reports,
                    if cli.tcb_audit { Some(&mut tcb_entries) } else { None },
                )?;
            }
        }
    }

    if cli.verify_all {
        run_all_verification_suites(prove_opts, cert_opts, alloc, &mut reports);
    } else {
        // 2. Live LIR optimizer certification (`--validate-lir`).
        if cli.validate_lir {
            run_lir_validation_suite(cert_opts, alloc, &mut reports);
        }

        // 3. Live sans-IO world/state-machine induction, k-induction & liveness (`--validate-worlds`).
        if cli.validate_worlds {
            run_world_validation_suite(prove_opts, alloc, &mut reports);
        }

        // 4. Proof-Carrying CEGIS synthesis (`--synthesize`).
        if cli.synthesize {
            run_synthesis_suite(alloc, &mut reports);
        }

        // 5. Language safety metatheorems & planted-soundness-hole controls (`--verify-language`).
        if cli.verify_language {
            run_language_safety_suite(alloc, &mut reports);
        }
    }

    // 6. Zero-trust load-time PCC audit (`--verify-pcc <file>`).
    if let Some(pcc_path) = cli.verify_pcc {
        let wire = read_pcc_file(cx, fs, pcc_path, frame, alloc)?;
        verify_pcc_file_text(pcc_path, wire.0.as_str(), alloc, &mut reports);
    }

    // 7. Optional `.export` certificate writing (`--export-certs <dir>`).
    let exported_count = match cli.export_certs {
        Some(dir) => Some(write_exported_certs(
            cx,
            fs,
            dir,
            reports.as_slice(),
            frame,
        )?),
        None => None,
    };

    // 8. Optional `BLAZE-PCC-V1` envelope writing & Rule-74 load-time audit (`--emit-pcc <dir>`).
    let pcc_count = match cli.emit_pcc {
        Some(dir) => Some(write_pcc_envelopes(
            cx,
            fs,
            dir,
            reports.as_slice(),
            frame,
            alloc,
        )?),
        None => None,
    };

    let mut counts = SummaryCounts::default();
    for rep in reports.as_slice() {
        counts.record(rep);
    }

    if cli.tcb_audit {
        sort_tcb_audit_entries(tcb_entries.as_mut_slice());
        let summary = summarize_tcb_audit(tcb_entries.as_slice(), reports.as_slice());
        let rendered = match cli.view {
            View::Json => render_tcb_audit_json(
                tcb_entries.as_slice(),
                reports.as_slice(),
                &summary,
                frame,
            ),
            View::Person | View::Agent => render_tcb_audit_tab(
                tcb_entries.as_slice(),
                reports.as_slice(),
                &summary,
                frame,
            ),
        };
        out.write_all(cx, rendered.0.as_bytes())?;
    } else {
        emit_reports(
            cx,
            reports.as_slice(),
            &counts,
            cli.view,
            cli.color,
            cli.stats,
            exported_count,
            pcc_count,
            out,
            err,
            frame,
        )?;
    }

    if counts.all_proved() {
        Ok(Status::OK)
    } else {
        Ok(Status(1))
    }
}

/// Finalizes `run_verify_after_check_with_stats`, emitting any obligation reports or oversized
/// stats notice and returning the exact exit status and telemetry counters.
#[expect(
    clippy::too_many_arguments,
    reason = "post-check verify reporter renders obligations, stats, and status"
)]
fn finish_verify_after_check(
    cx: &Cx,
    reports: &[ObligationReport<'_>],
    mut scan_stats: VerifyScanStats,
    view: Option<View>,
    color: Choice,
    stats: bool,
    out: &Out,
    err: &Out,
    frame: &Frame,
) -> Result<VerifyCheckOutcome, CliError> {
    scan_stats.obligations = reports.len();
    if reports.is_empty() {
        if stats && scan_stats.skipped_oversized > 0 {
            let mut msg = guard(CapString::new(), Alloc::of(frame));
            with alloc = msg.1 {
                format_into(&mut msg.0, format_args!(
                    "prove stats: 0 obligations ({} oversized source file(s) > {MAX_SOURCE_FILE_BYTES} bytes skipped; pass `--verify` to enforce limit)\n",
                    scan_stats.skipped_oversized,
                ));
            }
            err.write_all(cx, msg.0.as_bytes())?;
        }
        return Ok(VerifyCheckOutcome {
            status: Status::OK,
            stats: scan_stats,
        });
    }

    let mut counts = SummaryCounts::default();
    for rep in reports {
        counts.record(rep);
    }

    emit_reports(
        cx,
        reports,
        &counts,
        view.unwrap_or(View::Person),
        color,
        stats,
        None,
        None,
        out,
        err,
        frame,
    )?;

    let status = if counts.all_proved() {
        Status::OK
    } else {
        Status(1)
    };
    Ok(VerifyCheckOutcome {
        status,
        stats: scan_stats,
    })
}

/// Invoked by `blaze check` after `engine_check::run` succeeds (`Status::OK`).
///
/// Scopes strictly to the selected package(s) / target checked by `blaze check`, uses the
/// `.blaze/answer` (`verify-clean-v2`) receipt via one batched `Dir::looks` call for both
/// zero-read warm no-ops AND incremental changed-file-only re-verification on edits, and
/// returns `Ok(Status::OK)` silently when zero verification obligations exist.
#[expect(
    clippy::too_many_arguments,
    reason = "CLI verify hook takes the exact checked scope and rendering capabilities"
)]
pub(crate) fn run_verify_after_check(
    cx: &Cx,
    fs: &Fs,
    dir: Option<&str>,
    manifest_path: Option<&str>,
    packages: &[&str],
    explicit_verify: bool,
    view: Option<View>,
    color: Choice,
    stats: bool,
    out: &Out,
    err: &Out,
    heap: &'static blaze_own::Heap,
) -> Result<Status, CliError> {
    let outcome = run_verify_after_check_with_stats(
        cx,
        fs,
        dir,
        manifest_path,
        packages,
        explicit_verify,
        view,
        color,
        stats,
        out,
        err,
        heap,
    )?;
    Ok(outcome.status)
}

/// Like [`run_verify_after_check`], returning structured [`VerifyScanStats`] so regression tests
/// can directly assert fast-path hits (`warm_cache_hit`, `incremental_cache_hit`, `files_read`,
/// `files_parsed`).
#[expect(
    clippy::too_many_arguments,
    reason = "CLI verify hook takes the exact checked scope and rendering capabilities"
)]
pub(crate) fn run_verify_after_check_with_stats(
    cx: &Cx,
    fs: &Fs,
    dir: Option<&str>,
    manifest_path: Option<&str>,
    packages: &[&str],
    explicit_verify: bool,
    view: Option<View>,
    color: Choice,
    stats: bool,
    out: &Out,
    err: &Out,
    heap: &'static blaze_own::Heap,
) -> Result<VerifyCheckOutcome, CliError> {
    let cx = cx.span("blaze check: verify");
    let frame = cx.frame();
    let alloc = heap.alloc();
    let prove_opts = ProveOpts {
        fuel: DEFAULT_FUEL,
        seed: DEFAULT_SEED,
        check_vacuity: true,
        round_trip_export: true,
        falsify_samples: ProveOpts::default_fast().falsify_samples,
    };
    let size_policy = if explicit_verify {
        SizeLimitPolicy::FailLoudly
    } else {
        SizeLimitPolicy::SkipAndCount
    };

    let mut scan_stats = VerifyScanStats::default();
    let mut reports: Scratch<'static, ObligationReport<'static>> = with alloc = alloc { Scratch::new() };
    let scope_hex = compute_raw_verify_scope_hex(dir, manifest_path, packages, frame, alloc);

    // Zero-TOML-parse warm no-op & incremental edit fast path: when invoked at checkout root
    // without `--verify`, validate `.blaze/answer` via ONE batched `Dir::looks` BEFORE reading
    // or parsing `Cargo.toml` (the receipt itself pins all manifests, glob parents, dirs, and
    // `.rs` files). Any 1-file edit re-verifies ONLY that 1 edited file!
    let mut saw_fast_root_receipt = false;
    if !explicit_verify && dir.is_none() {
        let fast_root = fs.root();
        match try_incremental_verify_from_receipt(
            &cx,
            &fast_root,
            scope_hex.0.as_str(),
            size_policy,
            prove_opts,
            err,
            frame,
            alloc,
            &mut scan_stats,
            &mut reports,
        )? {
            IncrementalVerifyOutcome::Completed => {
                return finish_verify_after_check(
                    &cx,
                    reports.as_slice(),
                    scan_stats,
                    view,
                    color,
                    stats,
                    out,
                    err,
                    frame,
                );
            }
            IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt } => {
                saw_fast_root_receipt = saw_receipt;
            }
        }
    }

    let scope = resolve_check_verify_scope(&cx, fs, dir, manifest_path, packages, frame, alloc)?;

    match scope {
        ResolvedVerifyScope::Skip => {
            return Ok(VerifyCheckOutcome {
                status: Status::OK,
                stats: scan_stats,
            });
        }
        ResolvedVerifyScope::SingleFile(script_path) => {
            let mut scratch = Bytes::new_in(frame, "blaze prove script");
            stream_verify_target_path(
                &cx,
                fs,
                script_path,
                size_policy,
                prove_opts,
                &mut scratch,
                err,
                frame,
                alloc,
                &mut scan_stats,
                &mut reports,
            )?;
        }
        ResolvedVerifyScope::Workspace {
            root,
            manifest_rel,
            target_dirs,
            excluded_dirs,
            glob_parent_dirs,
            has_root_glob,
        } => {
            // Also try warm no-op / incremental receipt after workspace root resolution (covers
            // subdirectory invocations like `blaze check crates/pkg_a` or running from inside a
            // workspace member directory where `.blaze/` lives at workspace root).
            if !explicit_verify && (dir.is_some() || !saw_fast_root_receipt) {
                if let IncrementalVerifyOutcome::Completed = try_incremental_verify_from_receipt(
                    &cx,
                    &root,
                    scope_hex.0.as_str(),
                    size_policy,
                    prove_opts,
                    err,
                    frame,
                    alloc,
                    &mut scan_stats,
                    &mut reports,
                )? {
                    return finish_verify_after_check(
                        &cx,
                        reports.as_slice(),
                        scan_stats,
                        view,
                        color,
                        stats,
                        out,
                        err,
                        frame,
                    );
                }
            }

            let mut scratch = Bytes::new_in(frame, "blaze prove source");
            let mut collector = ReceiptCollector::new(frame);
            if has_root_glob {
                // Root-level `[workspace].members` glob (e.g. `"*"`): skip receipt persistence
                // so newly added root member crates are always discovered.
                collector.complete = false;
            }
            for &excl in excluded_dirs.as_slice() {
                collector.record_excluded(excl, frame);
            }
            // Pin the workspace manifest so edits to `[workspace].members` always bust the receipt.
            match Path::new(manifest_rel) {
                Ok(mp) => collector.record_path(&cx, &root, &mp, ReceiptEntryKind::Manifest, frame),
                Err(e) => bstd::error::ignored(e, VerifyIgnore::ReceiptCacheBestEffort),
            }
            // Pin parent directories of any `[workspace].members` globs (e.g. `crates` for
            // `crates/*`) so adding a brand-new member crate busts the receipt cleanly.
            for &gdir in glob_parent_dirs.as_slice() {
                match Path::new(gdir) {
                    Ok(gp) => collector.record_path(&cx, &root, &gp, ReceiptEntryKind::GlobParent, frame),
                    Err(e) => bstd::error::ignored(e, VerifyIgnore::ReceiptCacheBestEffort),
                }
            }
            for &target_dir in target_dirs.as_slice() {
                if !target_dir.is_empty() {
                    let pkg_manifest = join_rel(target_dir, "Cargo.toml", frame);
                    if pkg_manifest.0.as_str() != manifest_rel {
                        match Path::new(pkg_manifest.0.as_str()) {
                            Ok(mp) => collector.record_path(
                                &cx,
                                &root,
                                &mp,
                                ReceiptEntryKind::Manifest,
                                frame,
                            ),
                            Err(e) => bstd::error::ignored(e, VerifyIgnore::ReceiptCacheBestEffort),
                        }
                    }
                }
                if target_dir.is_empty() {
                    stream_verify_walk(
                        &cx,
                        &root,
                        None,
                        ReceiptEntryKind::TargetDir,
                        "",
                        excluded_dirs.as_slice(),
                        size_policy,
                        prove_opts,
                        &mut scratch,
                        err,
                        frame,
                        alloc,
                        &mut scan_stats,
                        Some(&mut collector),
                        &mut reports,
                    )?;
                } else {
                    let rel = Path::new(target_dir)?;
                    stream_verify_walk(
                        &cx,
                        &root,
                        Some(&rel),
                        ReceiptEntryKind::TargetDir,
                        "",
                        excluded_dirs.as_slice(),
                        size_policy,
                        prove_opts,
                        &mut scratch,
                        err,
                        frame,
                        alloc,
                        &mut scan_stats,
                        Some(&mut collector),
                        &mut reports,
                    )?;
                }
            }

            if reports.is_empty() && scan_stats.skipped_oversized == 0 {
                write_clean_verify_receipt(&cx, &root, scope_hex.0.as_str(), &mut collector, frame);
            } else {
                remove_clean_verify_receipt(&cx, &root);
            }
        }
    }

    finish_verify_after_check(
        &cx,
        reports.as_slice(),
        scan_stats,
        view,
        color,
        stats,
        out,
        err,
        frame,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::mem::TASK_FRAME;
    use bstd::test::BUDGET;

    fn test_opts() -> ProveOpts {
        ProveOpts {
            fuel: DEFAULT_FUEL,
            seed: DEFAULT_SEED,
            check_vacuity: true,
            round_trip_export: true,
            falsify_samples: ProveOpts::default_fast().falsify_samples,
        }
    }

    #[test]
    fn e2e_c_theorem_refuted() {
        // Matches `crates/blaze-real/extensions/c_theorem.rs`
        let src = r#"
#[blaze::theorem]
fn grows(x: i32) -> bool {
    x > x
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    42
}
"#;
        let alloc = blaze_own::testing::heap().alloc();
        let mut reports = with alloc = alloc { Scratch::new() };
        prove_source_text("c_theorem.rs", src, test_opts(), alloc, &mut reports);

        assert_eq!(reports.len(), 1, "expected only `grows` theorem obligation");
        let rep = &reports[0];
        assert_eq!(rep.item.0.as_str(), "c_theorem.rs::grows");
        assert_eq!(rep.kind, ObligationKind::Theorem);
        assert_eq!(rep.status, ProveStatus::Refuted);
        assert!(
            rep.counterexample.is_some(),
            "refuted theorem must carry a counterexample"
        );
    }

    #[test]
    fn e2e_c_verify_clauses_proved_round_trip() {
        // Matches `crates/blaze-real/extensions/c_verify_clauses.rs`
        let src = r#"
#![feature(blaze_verify)]

fn next(x: u32) -> (r: u32)
    requires x < 10
    ensures r > x
{
    x + 1
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    next(41) as i32
}
"#;
        let alloc = blaze_own::testing::heap().alloc();
        let mut reports = with alloc = alloc { Scratch::new() };
        prove_source_text("c_verify_clauses.rs", src, test_opts(), alloc, &mut reports);

        assert_eq!(reports.len(), 1, "expected only `next` contract obligation");
        let rep = &reports[0];
        assert_eq!(rep.item.0.as_str(), "c_verify_clauses.rs::next");
        assert_eq!(rep.kind, ObligationKind::Contract);
        assert_eq!(rep.status, ProveStatus::Proved);
        assert!(rep.axioms.is_empty(), "expected 0 axioms");
        assert!(rep.round_trip_verified, "expected fresh-kernel round-trip ok");
        assert!(
            rep.cert_blake3.as_ref().is_some_and(|h| h.0.len() == 64),
            "expected canonical 64-hex BLAKE3 digest"
        );
        assert!(
            rep.export_text.as_ref().is_some_and(|t| !t.0.is_empty()),
            "expected non-empty .export certificate"
        );
    }

    #[test]
    fn e2e_c_contract_test_proved_round_trip() {
        // Matches `crates/blaze-real/extensions/c_contract_test.rs`
        let src = r#"
#![feature(blaze_verify)]

#[blaze::contract_test]
fn half(x: u32) -> (r: u32)
    requires x % 2 == 0
    ensures r * 2 == x
{
    x / 2
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    half(84) as i32
}
"#;
        let alloc = blaze_own::testing::heap().alloc();
        let mut reports = with alloc = alloc { Scratch::new() };
        prove_source_text("c_contract_test.rs", src, test_opts(), alloc, &mut reports);

        assert_eq!(reports.len(), 1, "expected only `half` contract obligation");
        let rep = &reports[0];
        assert_eq!(rep.item.0.as_str(), "c_contract_test.rs::half");
        assert_eq!(rep.kind, ObligationKind::Contract);
        assert_eq!(rep.status, ProveStatus::Proved);
        assert!(rep.axioms.is_empty(), "expected 0 axioms");
        assert!(rep.round_trip_verified, "expected fresh-kernel round-trip ok");
        assert!(rep.cert_blake3.as_ref().is_some_and(|h| h.0.len() == 64));
    }

    #[test]
    fn ast_lowering_let_if_and_refused_unsupported() {
        let src = r#"
#[blaze::theorem]
fn let_and_select(x: u32, b: bool) -> bool {
    let y = if b { x } else { x };
    y == x
}

#[blaze::theorem]
fn bad_call(x: u32) -> bool {
    unknown_helper(x)
}
"#;
        let alloc = blaze_own::testing::heap().alloc();
        let mut reports = with alloc = alloc { Scratch::new() };
        prove_source_text("inline.rs", src, test_opts(), alloc, &mut reports);

        assert_eq!(reports.len(), 2);
        assert_eq!(reports[0].item.0.as_str(), "inline.rs::let_and_select");
        assert_eq!(reports[0].status, ProveStatus::Proved);

        assert_eq!(reports[1].item.0.as_str(), "inline.rs::bad_call");
        assert_eq!(reports[1].status, ProveStatus::Refused);
        assert!(
            reports[1]
                .reason
                .as_ref()
                .is_some_and(|r| r.0.as_str().contains("CALL_EXPR")),
            "refusal should name the unsupported construct"
        );
    }

    #[test]
    fn lir_validation_suite_certifies_passes_and_catches_planted_bug() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut reports = with alloc = alloc { Scratch::new() };
        let opts = CertValidateOpts {
            fuel: DEFAULT_FUEL,
            seed: DEFAULT_SEED,
            round_trip_export: true,
            falsify_samples: CertValidateOpts::default_fast().falsify_samples,
        };
        run_lir_validation_suite(opts, alloc, &mut reports);

        assert_eq!(reports.len(), 9);
        for rep in reports.as_slice() {
            assert_eq!(
                rep.status,
                ProveStatus::Proved,
                "expected LIR obligation `{}` to pass, got {:?} ({:?})",
                rep.item.0.as_str(),
                rep.status,
                rep.reason.as_ref().map(|reason| reason.0.as_str())
            );
            assert!(rep.round_trip_verified);
            assert!(rep.cert_blake3.as_ref().is_some_and(|h| h.0.len() == 64));
        }
        let bv_pass = reports
            .as_slice()
            .iter()
            .find(|r| r.item.0.as_str() == "lir::bv_add_sub_cancel_i64")
            .expect("expected BV+LRAT certified pass `lir::bv_add_sub_cancel_i64`");
        let wire = bv_pass
            .pcc_wire
            .as_ref()
            .expect("BV+LRAT pass must carry BLAZE-PCC-V1 wire");
        verify_pcc_wire(wire.0.as_str(), &EffectManifest::pure_total(), alloc)
            .expect("BV+LRAT LIR pass PCC wire must pass load-time verifier");

        let bv_ctrl = reports
            .as_slice()
            .iter()
            .find(|r| r.item.0.as_str() == "lir::bv_planted_u32_overflow_control")
            .expect("expected BV+LRAT planted overflow control");
        assert_eq!(bv_ctrl.kind, ObligationKind::LirControl);
        assert!(
            bv_ctrl
                .counterexample
                .as_ref()
                .is_some_and(|ce| ce.0.as_str().contains("4294967295")),
            "expected u32::MAX counterexample in BV overflow control, got {:?}",
            bv_ctrl.counterexample.as_ref().map(|text| text.0.as_str())
        );
    }

    #[test]
    fn world_machine_validation_suite_proves_bounded_retry() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut reports = with alloc = alloc { Scratch::new() };
        run_world_validation_suite(test_opts(), alloc, &mut reports);

        assert!(
            reports.len() >= 5,
            "expected world::bounded_retry + coind::ring_buffer + coind::bounded_retry + coind::pipeline_k2 + liveness::countdown, got {}",
            reports.len()
        );
        let expected_items = [
            "world::bounded_retry",
            "coind::ring_buffer",
            "coind::bounded_retry",
            "coind::pipeline_k2",
            "liveness::countdown",
        ];
        for expected in expected_items {
            let rep = reports
                .as_slice()
                .iter()
                .find(|r| r.item.0.as_str() == expected)
                .unwrap_or_else(|| panic!("missing world validation item `{expected}`"));
            assert_eq!(rep.kind, ObligationKind::WorldMachine);
            assert_eq!(
                rep.status,
                ProveStatus::Proved,
                "expected `{expected}` proved, got {:?} ({:?})",
                rep.status,
                rep.reason.as_ref().map(|reason| reason.0.as_str())
            );
            assert!(rep.round_trip_verified);
            assert!(
                rep.cert_blake3.as_ref().is_some_and(|h| h.0.len() == 64),
                "expected 64-hex cert_blake3 for `{expected}`"
            );
            let wire = rep
                .pcc_wire
                .as_ref()
                .unwrap_or_else(|| panic!("expected BLAZE-PCC-V1 wire for `{expected}`"));
            verify_pcc_wire(wire.0.as_str(), &EffectManifest::pure_total(), alloc)
                .unwrap_or_else(|e| panic!("PCC wire audit failed for `{expected}`: {}", e.as_str()));
        }
    }

    #[test]
    fn json_and_person_rendering_are_deterministic() {
        let src = r#"
#[blaze::theorem]
fn refl(x: u32) -> bool {
    x == x
}
"#;
        let alloc = blaze_own::testing::heap().alloc();
        let mut reports = with alloc = alloc { Scratch::new() };
        prove_source_text("refl.rs", src, test_opts(), alloc, &mut reports);

        let mut counts = SummaryCounts::default();
        for r in reports.as_slice() {
            counts.record(r);
        }

        let frame = Frame::with_reserve(1 << 16, bstd::mem::Tag::Other).expect("frame");
        let j1 = render_json(reports.as_slice(), &counts, &frame);
        let j2 = render_json(reports.as_slice(), &counts, &frame);
        assert_eq!(j1.0.as_str(), j2.0.as_str());
        assert!(j1.0.as_str().contains("\"item\":\"refl.rs::refl\""));
        assert!(j1.0.as_str().contains("\"round_trip_verified\":true"));
        assert!(j1.0.as_str().contains("\"cert_blake3\":\""));
        assert!(j1.0.as_str().contains("\"counterexample\":null"));
        assert!(j1.0.as_str().contains("\"reason\":null"));

        let person = render_person(reports.as_slice(), &counts, false, &frame);
        assert!(person.0.as_str().contains("PROVED"));
        assert!(person.0.as_str().contains("0 axioms"));
        assert!(person.0.as_str().contains("round-trip: ok"));
        assert!(person.0.as_str().contains("blake3:"));
    }

    #[test]
    fn e2e_2040_bv_lrat_catches_u32_overflow_and_proves_guarded() {
        let src = r#"
#![feature(blaze_verify)]

fn bad_next(x: u32) -> (r: u32)
    ensures r > x
{
    x + 1
}

fn good_next(x: u32) -> (r: u32)
    requires x < 10
    ensures r > x
{
    x + 1
}
"#;
        let alloc = blaze_own::testing::heap().alloc();
        let mut reports = with alloc = alloc { Scratch::new() };
        prove_source_text("overflow.rs", src, test_opts(), alloc, &mut reports);

        assert_eq!(reports.len(), 2, "expected bad_next and good_next");

        let bad = &reports[0];
        assert_eq!(bad.item.0.as_str(), "overflow.rs::bad_next");
        assert_eq!(bad.kind, ObligationKind::Contract);
        assert_eq!(bad.status, ProveStatus::Refuted);
        let ce = bad
            .counterexample
            .as_ref()
            .expect("bad_next must report exact u32::MAX counterexample");
        assert!(
            ce.0.as_str().contains("4294967295"),
            "expected u32::MAX (4294967295) in counterexample, got `{}`",
            ce.0.as_str()
        );

        let good = &reports[1];
        assert_eq!(good.item.0.as_str(), "overflow.rs::good_next");
        assert_eq!(good.kind, ObligationKind::Contract);
        assert_eq!(good.status, ProveStatus::Proved);
        assert!(good.axioms.is_empty(), "expected 0 axioms for LRAT proof");
        assert!(good.round_trip_verified);
        assert!(good.cert_blake3.as_ref().is_some_and(|h| h.0.len() == 64));
        let wire = good
            .pcc_wire
            .as_ref()
            .expect("good_next must carry canonical BLAZE-PCC-V1 wire");
        assert!(wire.0.as_str().starts_with("BLAZE-PCC-V1\n"));
        let verified = verify_pcc_wire(wire.0.as_str(), &EffectManifest::pure_total(), alloc)
            .expect("good_next BLAZE-PCC-V1 wire must pass load-time verifier");
        assert_eq!(verified.item(), "overflow.rs::good_next");
    }

    #[test]
    fn e2e_2040_cegis_synthesis_produces_pcc_verified_rust() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut reports = with alloc = alloc { Scratch::new() };
        run_synthesis_suite(alloc, &mut reports);

        assert!(
            reports.len() >= 3,
            "expected at least 3 built-in CEGIS demos, got {}",
            reports.len()
        );
        let mut counts = SummaryCounts::default();
        for rep in reports.as_slice() {
            counts.record(rep);
            assert_eq!(rep.kind, ObligationKind::Synthesized);
            assert_eq!(
                rep.status,
                ProveStatus::Proved,
                "expected `{}` synthesized & proved, got {:?} ({:?})",
                rep.item.0.as_str(),
                rep.status,
                rep.reason.as_ref().map(|reason| reason.0.as_str())
            );
            assert!(rep.axioms.is_empty());
            assert!(rep.round_trip_verified);
            assert!(rep.cert_blake3.as_ref().is_some_and(|h| h.0.len() == 64));
            let expr = rep
                .synthesized_expr
                .as_ref()
                .expect("synthesized report must carry Rust expression");
            assert!(
                !expr.0.is_empty(),
                "synthesized Rust expression for `{}` must be non-empty",
                rep.item.0.as_str()
            );
            let wire = rep
                .pcc_wire
                .as_ref()
                .expect("synthesized report must carry BLAZE-PCC-V1 wire");
            verify_pcc_wire(wire.0.as_str(), &EffectManifest::pure_total(), alloc).unwrap_or_else(
                |e| {
                    panic!(
                        "CEGIS PCC wire failed load-time check for `{}`: {}",
                        rep.item.0.as_str(),
                        e.as_str()
                    )
                },
            );
        }

        let frame = Frame::with_reserve(1 << 16, bstd::mem::Tag::Other).expect("frame");
        let person = render_person(reports.as_slice(), &counts, false, &frame);
        let json = render_json(reports.as_slice(), &counts, &frame);
        assert!(person.0.as_str().contains("synth:"));
        assert!(json.0.as_str().contains("\"synthesized_expr\":\""));
    }

    #[test]
    fn e2e_2040_pcc_wire_tamper_rejected() {
        let src = r#"
#![feature(blaze_verify)]

fn guarded_inc(x: u32) -> (r: u32)
    requires x < 10
    ensures r > x
{
    x + 1
}
"#;
        let alloc = blaze_own::testing::heap().alloc();
        let mut reports = with alloc = alloc { Scratch::new() };
        prove_source_text("tamper.rs", src, test_opts(), alloc, &mut reports);

        assert_eq!(reports.len(), 1);
        assert_eq!(reports[0].status, ProveStatus::Proved);
        let wire = reports[0]
            .pcc_wire
            .as_ref()
            .expect("proved report must emit BLAZE-PCC-V1 wire");
        verify_pcc_wire(wire.0.as_str(), &EffectManifest::pure_total(), alloc)
            .expect("untampered PCC wire must verify");

        // Flip 1 hex character in `envelope_blake3: ` header while preserving byte length.
        let needle = "envelope_blake3: ";
        let pos = wire.0
            .as_str()
            .find(needle)
            .expect("BLAZE-PCC-V1 wire must contain envelope_blake3 header")
            + needle.len();
        let orig_byte = wire.0.as_bytes()[pos];
        let flipped = if orig_byte == b'0' { '1' } else { '0' };
        let mut tampered = with alloc = alloc { guard(CapString::with_capacity(wire.0.len()), alloc) };
        with alloc = tampered.1 { tampered.0.push_str(&wire.0.as_str()[..pos]) };
        with alloc = tampered.1 { tampered.0.push(flipped) };
        with alloc = tampered.1 { tampered.0.push_str(&wire.0.as_str()[pos + 1..]) };

        assert!(
            verify_pcc_wire(tampered.0.as_str(), &EffectManifest::pure_total(), alloc).is_err(),
            "tampered BLAZE-PCC-V1 wire must be rejected by load-time verifier"
        );
    }

    #[test]
    fn e2e_2040_inline_refinement_types_and_synthesize_from_rs() {
        let src = r#"
#![feature(blaze_verify)]

fn half(x: u32 where x % 2 == 0) -> (r: u32 where r * 2 == x) {
    x / 2
}

fn non_zero_where(x: u32 is where self != 0) -> (r: u32 where r >= 1) {
    x
}

fn positive_range(x: u32 is 1..) -> (r: u32 where r != 0) {
    x
}

#[blaze::synthesize]
fn max_u8(x: u8, y: u8) -> (r: u8 where r >= x && r >= y && (r == x || r == y)) {
    todo!()
}
"#;
        let alloc = blaze_own::testing::heap().alloc();
        let mut reports = with alloc = alloc { Scratch::new() };
        prove_source_text("refine_synth.rs", src, test_opts(), alloc, &mut reports);

        assert_eq!(reports.len(), 4, "expected 3 refined fns + 1 synthesized fn");

        let half = &reports[0];
        assert_eq!(half.item.0.as_str(), "refine_synth.rs::half");
        assert_eq!(half.kind, ObligationKind::Contract);
        assert_eq!(half.status, ProveStatus::Proved, "half failed: {:?}", half.reason.as_ref().map(|reason| reason.0.as_str()));
        assert!(half.axioms.is_empty());
        assert!(half.cert_blake3.as_ref().is_some_and(|h| h.0.len() == 64));
        let half_wire = half.pcc_wire.as_ref().expect("half must carry BLAZE-PCC-V1 wire");
        verify_pcc_wire(half_wire.0.as_str(), &EffectManifest::pure_total(), alloc)
            .expect("half PCC wire must verify");

        let nz = &reports[1];
        assert_eq!(nz.item.0.as_str(), "refine_synth.rs::non_zero_where");
        assert_eq!(nz.kind, ObligationKind::Contract);
        assert_eq!(nz.status, ProveStatus::Proved, "non_zero_where failed: {:?}", nz.reason.as_ref().map(|reason| reason.0.as_str()));
        let nz_wire = nz.pcc_wire.as_ref().expect("non_zero_where must carry PCC wire");
        verify_pcc_wire(nz_wire.0.as_str(), &EffectManifest::pure_total(), alloc)
            .expect("non_zero_where PCC wire must verify");

        let pos = &reports[2];
        assert_eq!(pos.item.0.as_str(), "refine_synth.rs::positive_range");
        assert_eq!(pos.kind, ObligationKind::Contract);
        assert_eq!(pos.status, ProveStatus::Proved, "positive_range failed: {:?}", pos.reason.as_ref().map(|reason| reason.0.as_str()));
        let pos_wire = pos.pcc_wire.as_ref().expect("positive_range must carry PCC wire");
        verify_pcc_wire(pos_wire.0.as_str(), &EffectManifest::pure_total(), alloc)
            .expect("positive_range PCC wire must verify");

        let synth = &reports[3];
        assert_eq!(synth.item.0.as_str(), "refine_synth.rs::max_u8");
        assert_eq!(synth.kind, ObligationKind::Synthesized);
        assert_eq!(synth.status, ProveStatus::Proved, "max_u8 synthesis failed: {:?}", synth.reason.as_ref().map(|reason| reason.0.as_str()));
        assert!(synth.axioms.is_empty());
        assert!(synth.cert_blake3.as_ref().is_some_and(|h| h.0.len() == 64));
        let expr = synth
            .synthesized_expr
            .as_ref()
            .expect("synthesized max_u8 must report Rust expression");
        assert!(!expr.0.is_empty());
        let synth_wire = synth.pcc_wire.as_ref().expect("synthesized max_u8 must carry BLAZE-PCC-V1 wire");
        let verified = verify_pcc_wire(synth_wire.0.as_str(), &EffectManifest::pure_total(), alloc)
            .expect("synthesized max_u8 PCC wire must verify");
        assert_eq!(verified.item(), "refine_synth.rs::max_u8");
    }

    #[test]
    fn e2e_2040_proof_carrying_unsafe_proved_refuted_and_unproven() {
        let src = r#"
#![feature(blaze_verify)]

fn checked_ok(i: u32 where i < 16) -> u32 {
    #[blaze::proof(i < 16)]
    unsafe { i }
}

fn checked_bad(i: u32 where i < 16) -> u32 {
    #[blaze::proof(i < 10)]
    unsafe { i }
}

fn bare_unsafe() -> u32 {
    unsafe { 42 }
}

fn trusted_ffi() -> u32 {
    #[blaze::trust(unsafe, reason = "mmio register read")]
    unsafe { 42 }
}
"#;
        let alloc = blaze_own::testing::heap().alloc();
        let mut reports = with alloc = alloc { Scratch::new() };
        prove_source_text("unsafe_pcc.rs", src, test_opts(), alloc, &mut reports);

        assert_eq!(
            reports.len(),
            3,
            "expected proved, refuted, and unproven unsafe reports (trusted_ffi suppressed)"
        );

        let ok_rep = &reports[0];
        assert_eq!(ok_rep.kind, ObligationKind::UnsafeProof);
        assert_eq!(ok_rep.kind.as_str(), "unsafe_proof");
        assert_eq!(ok_rep.status, ProveStatus::Proved, "checked_ok failed: {:?}", ok_rep.reason.as_ref().map(|reason| reason.0.as_str()));
        assert!(ok_rep.cert_blake3.as_ref().is_some_and(|h| h.0.len() == 64));
        let ok_wire = ok_rep.pcc_wire.as_ref().expect("proved unsafe must carry BLAZE-PCC-V1 wire");
        verify_pcc_wire(ok_wire.0.as_str(), &EffectManifest::pure_total(), alloc)
            .expect("proved unsafe PCC wire must verify");

        let bad_rep = &reports[1];
        assert_eq!(bad_rep.kind, ObligationKind::UnsafeProof);
        assert_eq!(bad_rep.status, ProveStatus::Refuted);
        let ce = bad_rep
            .counterexample
            .as_ref()
            .expect("refuted unsafe proof must report exact counterexample");
        let i_val_str = ce.0
            .as_str()
            .split("i=")
            .nth(1)
            .and_then(|s| s.split(|c: char| !c.is_ascii_digit()).next())
            .expect("counterexample must contain `i=<num>`");
        let i_val: u32 = i_val_str.parse().expect("numeric i value");
        assert!(
            (10..16).contains(&i_val),
            "expected counterexample 10 <= i < 16 breaking `i < 10`, got i={i_val} ({})",
            ce.0.as_str()
        );

        let bare_rep = &reports[2];
        assert_eq!(bare_rep.kind, ObligationKind::UnsafeProof);
        assert_eq!(bare_rep.status, ProveStatus::Refused);
        let reason = bare_rep
            .reason
            .as_ref()
            .expect("unproven unsafe must explain required annotation");
        assert!(
            reason.0.as_str().contains("unproven unsafe"),
            "expected `unproven unsafe` diagnostic, got `{}`",
            reason.0.as_str()
        );
    }

    #[test]
    fn e2e_2040_implicit_overflow_catches_i32_and_proves_refined_add() {
        let src = r#"
#![deny(blaze::implicit_overflow)]

fn add(a: i32, b: i32) -> i32 {
    a + b
}

fn safe_add(a: u32 where a < 100, b: u32 where b < 100) -> u32 {
    a + b
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    add(40, 2)
}
"#;
        let alloc = blaze_own::testing::heap().alloc();
        let mut reports = with alloc = alloc { Scratch::new() };
        prove_source_text("a_implicit_overflow.rs", src, test_opts(), alloc, &mut reports);

        assert_eq!(reports.len(), 2, "expected add and safe_add overflow obligations");

        let bad = &reports[0];
        assert_eq!(bad.kind, ObligationKind::OverflowSafety);
        assert_eq!(bad.status, ProveStatus::Refuted);
        let ce = bad
            .counterexample
            .as_ref()
            .expect("signed overflow must produce exact counterexample");
        let parse_signed = |key: &str| -> i32 {
            let after = ce.0.as_str().split(key).nth(1).expect("missing var in counterexample");
            let end = after
                .find(|c: char| !(c.is_ascii_digit() || c == '-'))
                .unwrap_or(after.len());
            after[..end].parse::<i32>().expect("valid i32 in counterexample")
        };
        let a_val = parse_signed("a=");
        let b_val = parse_signed("b=");
        assert!(
            a_val.checked_add(b_val).is_none(),
            "counterexample (a={a_val}, b={b_val}) must genuinely overflow i32"
        );

        let good = &reports[1];
        assert_eq!(good.kind, ObligationKind::OverflowSafety);
        assert_eq!(good.status, ProveStatus::Proved, "safe_add failed: {:?}", good.reason.as_ref().map(|reason| reason.0.as_str()));
        assert!(good.axioms.is_empty());
        assert!(good.cert_blake3.as_ref().is_some_and(|h| h.0.len() == 64));
        let wire = good.pcc_wire.as_ref().expect("safe_add must carry BLAZE-PCC-V1 wire");
        verify_pcc_wire(wire.0.as_str(), &EffectManifest::pure_total(), alloc)
            .expect("safe_add PCC wire must verify");
    }

    #[test]
    fn e2e_2040_secret_constant_time_proves_clean_and_catches_timing_leak() {
        let src = r#"
fn leaky(#[blaze::secret] s: u32) -> u32 {
    if s < 10 { 1 } else { 0 }
}

fn clean(pub_x: u32, #[blaze::secret] s: u32) -> u32 {
    if (pub_x & 1) == 0 { s } else { s ^ 1 }
}
"#;
        let alloc = blaze_own::testing::heap().alloc();
        let mut reports = with alloc = alloc { Scratch::new() };
        prove_source_text("ct_2040.rs", src, test_opts(), alloc, &mut reports);

        assert_eq!(reports.len(), 2, "expected leaky and clean constant-time obligations");

        let leaky = &reports[0];
        assert_eq!(leaky.kind, ObligationKind::ConstantTime);
        assert_eq!(leaky.status, ProveStatus::Refuted);
        let ce = leaky
            .counterexample
            .as_ref()
            .expect("secret branch leak must report exact (s_1, s_2) counterexample");
        assert!(
            ce.0.as_str().contains("s_1=") && ce.0.as_str().contains("s_2="),
            "expected diverging (s_1, s_2) pair, got `{}`",
            ce.0.as_str()
        );

        let clean = &reports[1];
        assert_eq!(clean.kind, ObligationKind::ConstantTime);
        assert_eq!(clean.status, ProveStatus::Proved, "clean ct failed: {:?}", clean.reason.as_ref().map(|reason| reason.0.as_str()));
        assert!(clean.axioms.is_empty());
        assert!(clean.cert_blake3.as_ref().is_some_and(|h| h.0.len() == 64));
        let wire = clean.pcc_wire.as_ref().expect("clean ct must carry BLAZE-PCC-V1 wire");
        verify_pcc_wire(wire.0.as_str(), &EffectManifest::pure_total(), alloc)
            .expect("clean ct PCC wire must verify");
    }

    #[test]
    fn e2e_2040_verify_language_and_verify_pcc_gate() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut lang_reports = with alloc = alloc { Scratch::new() };
        run_language_safety_suite(alloc, &mut lang_reports);

        assert_eq!(
            lang_reports.len(),
            9,
            "expected 6 language safety metatheorems + 3 planted soundness controls"
        );
        let mut positive_wires = 0usize;
        let mut control_count = 0usize;
        let mut saw_core_type_soundness = false;
        let mut sample_wire: Option<Guarded<'_, CapString>> = None;

        for rep in lang_reports.as_slice() {
            assert_eq!(
                rep.status,
                ProveStatus::Proved,
                "language safety item `{}` failed: {:?}",
                rep.item.0.as_str(),
                rep.reason.as_ref().map(|reason| reason.0.as_str())
            );
            assert!(rep.axioms.is_empty(), "expected 0 axioms for `{}`", rep.item.0.as_str());
            if rep.item.0.as_str().contains("core_blaze_type_soundness")
                || rep.item.0.as_str().contains("type_soundness")
            {
                saw_core_type_soundness = true;
            }
            if rep.kind == ObligationKind::LanguageControl {
                control_count += 1;
                assert!(rep.counterexample.is_some());
            } else {
                positive_wires += 1;
                let wire = rep
                    .pcc_wire
                    .as_ref()
                    .expect("positive language metatheorem must carry BLAZE-PCC-V1 wire");
                if sample_wire.is_none() {
                    sample_wire = Some(copy_text(wire.0.as_str(), alloc));
                }
            }
        }
        assert_eq!(positive_wires, 6);
        assert_eq!(control_count, 3);
        assert!(
            saw_core_type_soundness,
            "expected Core-Blaze zero-axiom CIC type soundness metatheorem in suite"
        );

        let valid_wire = sample_wire.expect("at least one valid BLAZE-PCC-V1 wire");
        let mut pcc_reports = with alloc = alloc { Scratch::new() };
        verify_pcc_file_text("valid.pcc", valid_wire.0.as_str(), alloc, &mut pcc_reports);
        assert_eq!(pcc_reports.len(), 1);
        assert_eq!(pcc_reports[0].kind, ObligationKind::PccAudit);
        assert_eq!(pcc_reports[0].status, ProveStatus::Proved);
        assert!(pcc_reports[0].cert_blake3.as_ref().is_some_and(|h| h.0.len() == 64));

        // Tamper 1 hex byte in `envelope_blake3: ` and confirm rejection.
        let needle = "envelope_blake3: ";
        let pos = valid_wire.0
            .as_str()
            .find(needle)
            .expect("wire must contain envelope_blake3 header")
            + needle.len();
        let orig = valid_wire.0.as_bytes()[pos];
        let flipped = if orig == b'0' { '1' } else { '0' };
        let mut tampered = with alloc = alloc { guard(CapString::with_capacity(valid_wire.0.len()), alloc) };
        with alloc = tampered.1 { tampered.0.push_str(&valid_wire.0.as_str()[..pos]) };
        with alloc = tampered.1 { tampered.0.push(flipped) };
        with alloc = tampered.1 { tampered.0.push_str(&valid_wire.0.as_str()[pos + 1..]) };

        verify_pcc_file_text("tampered.pcc", tampered.0.as_str(), alloc, &mut pcc_reports);
        assert_eq!(pcc_reports.len(), 2);
        assert_eq!(pcc_reports[1].kind, ObligationKind::PccAudit);
        assert_eq!(pcc_reports[1].status, ProveStatus::Refused);
    }

    #[test]
    fn e2e_2040_verify_all_end_to_end_stack() {
        let alloc = blaze_own::testing::heap().alloc();
        let prove_opts = ProveOpts {
            fuel: DEFAULT_FUEL,
            seed: DEFAULT_SEED,
            check_vacuity: true,
            round_trip_export: true,
            falsify_samples: ProveOpts::default_fast().falsify_samples,
        };
        let cert_opts = CertValidateOpts {
            fuel: DEFAULT_FUEL,
            seed: DEFAULT_SEED,
            round_trip_export: true,
            falsify_samples: CertValidateOpts::default_fast().falsify_samples,
        };
        let mut reports = with alloc = alloc { Scratch::new() };
        run_all_verification_suites(prove_opts, cert_opts, alloc, &mut reports);

        // 9 (lang) + 7 (flow) + 8 (backend/runtime) + 5 (memory/array)
        // + 109 (certified opt: 93 rules across i8/i16/i32/i64 + 16 planted controls)
        // + 9 (LIR passes) + 5 (worlds) + 3 (CEGIS) = 155.
        bstd::test::assert_eq!(
            reports.len(),
            155,
            "expected all 155 full-stack verification obligations"
        );
        let mut flow_ok = 0usize;
        let mut backend_ok = 0usize;
        let mut memory_ok = 0usize;
        let mut opt_certified = 0usize;
        let mut opt_controls = 0usize;
        for rep in reports.as_slice() {
            assert_eq!(
                rep.status,
                ProveStatus::Proved,
                "full-stack obligation `{}` ({:?}) failed: {:?}",
                rep.item.0.as_str(),
                rep.kind,
                rep.reason.as_ref().map(|reason| reason.0.as_str())
            );
            match rep.kind {
                ObligationKind::FlowSoundness | ObligationKind::FlowControl => flow_ok += 1,
                ObligationKind::BackendRuntime | ObligationKind::BackendControl => backend_ok += 1,
                ObligationKind::MemoryArray | ObligationKind::MemoryControl => memory_ok += 1,
                ObligationKind::CertifiedOpt => opt_certified += 1,
                ObligationKind::CertifiedOptControl => opt_controls += 1,
                _ => {}
            }
        }
        bstd::test::assert_eq!(flow_ok, 7);
        bstd::test::assert_eq!(backend_ok, 8);
        bstd::test::assert_eq!(memory_ok, 5);
        bstd::test::assert_eq!(opt_certified, 93);
        bstd::test::assert_eq!(opt_controls, 16);
        bstd::test::assert_eq!(opt_certified + opt_controls, 109);
    }

    #[test]
    fn source_prefilter_has_zero_false_negatives_and_skips_comments() {
        let plain_with_comments = r##"
// requires x < 10
/* ensures r > x
   #[blaze::theorem]
   u32 is 1..
*/
pub fn ordinary(x: u32) -> (u32, u32) {
    let msg = "ensures r > x #[blaze::proof(x > 0)]";
    let raw = r#"#![feature(blaze_verify)]"#;
    let _ = (msg, raw);
    unsafe { (x, x + 1) }
}
"##;
        assert!(
            !source_may_have_verification_obligations(plain_with_comments),
            "ordinary Rust with verification keywords only in comments/strings must skip CST parse"
        );

        let must_match = [
            "#[blaze::theorem]\nfn t(x: u32) -> bool { x == x }",
            "#[blaze::synthesize]\nfn s(x: u8) -> u8 { todo!() }",
            "fn p(x: u32) { #[blaze::proof(x == x)] unsafe {} }",
            "fn s(#[blaze::secret] k: u32) -> u32 { k }",
            "#[blaze::constant_time]\nfn c(k: u32) -> u32 { k }",
            "#![deny(blaze::implicit_overflow)]\nfn f(a: i32, b: i32) -> i32 { a + b }",
            "#![feature(blaze_verify)]\nfn f() -> u32 { unsafe { 1 } }",
            "fn f(x: u32) -> (r: u32) requires x < 10 ensures r > x { x + 1 }",
            "fn f(x: u32) -> (r: u32 where r >= x) { x }",
            "fn f(x: u32 is 1..) -> u32 is 1.. { x }",
        ];
        for sample in must_match {
            assert!(
                source_may_have_verification_obligations(sample),
                "pre-filter must return true for verification construct:\n{sample}"
            );
        }
    }

    #[test]
    fn check_verify_scoped_package_ignores_oversized_sibling_and_catches_selected_contract() {


        let io = Io::simulated(SimWorld::new(7, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let out = io.need_out().expect("out");
        let err = io.need_err().expect("err");
        let root = fs.root();
        let heap = blaze_own::testing::heap();

        let ws_toml = "[workspace]\nmembers = [\"crates/pkg_a\", \"crates/pkg_b\", \"crates/pkg_bad\"]\n";
        let pkg_a_toml = "[package]\nname = \"pkg_a\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
        let pkg_b_toml = "[package]\nname = \"pkg_b\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
        let pkg_bad_toml = "[package]\nname = \"pkg_bad\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
        // Plain Rust with an ordinary `unsafe` block and NO `#![feature(blaze_verify)]`.
        let pkg_a_lib = "pub fn ok(x: u32) -> u32 { unsafe { x } }\n";
        // Failing contract inside `pkg_bad` (overflows at u32::MAX).
        let pkg_bad_lib = "#![feature(blaze_verify)]\nfn bad_next(x: u32) -> (r: u32)\n    ensures r > x\n{\n    x + 1\n}\n";

        // Oversized `.rs` file (> MAX_SOURCE_FILE_BYTES) inside sibling `pkg_b`.
        let oversized_len = MAX_SOURCE_FILE_BYTES + 128;
        let mut oversized = with alloc = heap.alloc() { guard(CapVec::<u8>::with_capacity(oversized_len), alloc) };
        with alloc = oversized.1 { oversized.0.extend_from_slice(b"// ") };
        while oversized.0.len() < oversized_len {
            with alloc = oversized.1 { oversized.0.push(b'a') };
        }

        for (rel, bytes) in [
            ("Cargo.toml", ws_toml.as_bytes()),
            ("crates/pkg_a/Cargo.toml", pkg_a_toml.as_bytes()),
            ("crates/pkg_a/src/lib.rs", pkg_a_lib.as_bytes()),
            ("crates/pkg_b/Cargo.toml", pkg_b_toml.as_bytes()),
            ("crates/pkg_b/src/lib.rs", oversized.0.as_slice()),
            ("crates/pkg_bad/Cargo.toml", pkg_bad_toml.as_bytes()),
            ("crates/pkg_bad/src/lib.rs", pkg_bad_lib.as_bytes()),
        ] {
            root.publish(&cx, &Path::new(rel).expect("path"), Content::bytes(bytes), Durable::No)
                .expect("write fixture file");
        }

        // 1. Selecting `-p pkg_a` MUST succeed, touch ONLY `pkg_a`'s 1 `.rs` file, and NEVER
        //    walk or fail on `pkg_b`'s oversized file or `pkg_bad`'s failing contract.
        let ok_a = run_verify_after_check_with_stats(
            &cx,
            &fs,
            None,
            None,
            &["pkg_a"],
            false,
            Some(View::Agent),
            Choice::Never,
            false,
            &out,
            &err,
            heap,
        )
        .expect("pkg_a verify must succeed");
        bstd::test::assert_eq!(ok_a.status, Status::OK);
        assert!(!ok_a.stats.warm_cache_hit, "first cold run must not hit warm cache");
        bstd::test::assert_eq!(ok_a.stats.files_walked, 1, "must walk ONLY pkg_a's single .rs file");
        bstd::test::assert_eq!(ok_a.stats.files_read, 1, "must read ONLY pkg_a's single .rs file");
        bstd::test::assert_eq!(ok_a.stats.files_parsed, 0, "pre-filter must skip CST parse for plain Rust");
        bstd::test::assert_eq!(ok_a.stats.obligations, 0);

        // 2. Selecting `-p pkg_b` with explicit `--verify` MUST fail loudly on the oversized file.
        let err_b = run_verify_after_check_with_stats(
            &cx,
            &fs,
            None,
            None,
            &["pkg_b"],
            true,
            Some(View::Agent),
            Choice::Never,
            false,
            &out,
            &err,
            heap,
        );
        match err_b {
            Err(CliError::Text { what: "source file exceeds `blaze prove` single-file size limit" }) => {}
            Err(error) => Err::<(), _>(error).expect("unexpected error verifying oversized pkg_b"),
            Ok(_) => panic!("explicit --verify on oversized pkg_b must fail loudly"),
        }

        // 3. Default auto-verify on `-p pkg_b` (without `--verify`) skips the oversized file cleanly.
        let skip_b = run_verify_after_check_with_stats(
            &cx,
            &fs,
            None,
            None,
            &["pkg_b"],
            false,
            Some(View::Agent),
            Choice::Never,
            false,
            &out,
            &err,
            heap,
        )
        .expect("default auto-verify must not crash on oversized generated file");
        bstd::test::assert_eq!(skip_b.status, Status::OK);
        bstd::test::assert_eq!(skip_b.stats.skipped_oversized, 1);
        bstd::test::assert_eq!(skip_b.stats.files_read, 0, "oversized file must be caught via stat before read");

        // 4. Negative soundness control: selecting `-p pkg_bad` MUST catch the failing contract.
        let bad = run_verify_after_check_with_stats(
            &cx,
            &fs,
            None,
            None,
            &["pkg_bad"],
            false,
            Some(View::Agent),
            Choice::Never,
            false,
            &out,
            &err,
            heap,
        )
        .expect("pkg_bad verify must return Status(1) rather than IO error");
        bstd::test::assert_eq!(bad.status, Status(1), "refuted contract in selected package must exit 1");
        bstd::test::assert_eq!(bad.stats.obligations, 1);
        bstd::test::assert_eq!(bad.stats.files_parsed, 1);
    }

    #[test]
    fn check_verify_warm_noop_hits_clean_receipt_and_catches_edits_and_no_verify() {


        let io = Io::simulated(SimWorld::new(11, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let out = io.need_out().expect("out");
        let err = io.need_err().expect("err");
        let root = fs.root();
        let heap = blaze_own::testing::heap();

        let ws_toml = "[workspace]\nmembers = [\"crates/pkg_a\"]\n";
        let pkg_a_toml = "[package]\nname = \"pkg_a\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
        let clean_lib = "pub fn id(x: u32) -> u32 { x }\n";

        for (rel, text) in [
            ("Cargo.toml", ws_toml),
            ("crates/pkg_a/Cargo.toml", pkg_a_toml),
            ("crates/pkg_a/src/lib.rs", clean_lib),
        ] {
            root.publish(&cx, &Path::new(rel).expect("path"), Content::bytes(text.as_bytes()), Durable::No)
                .expect("write fixture");
        }

        // 1. Cold run: scans `pkg_a`, writes `.blaze/answer` clean receipt.
        let cold = run_verify_after_check_with_stats(
            &cx,
            &fs,
            None,
            None,
            &["pkg_a"],
            false,
            Some(View::Agent),
            Choice::Never,
            false,
            &out,
            &err,
            heap,
        )
        .expect("cold run");
        bstd::test::assert_eq!(cold.status, Status::OK);
        assert!(!cold.stats.warm_cache_hit);
        bstd::test::assert_eq!(cold.stats.files_read, 1);
        bstd::test::assert_eq!(cold.stats.files_parsed, 0);

        // Simulate `engine_check` certifying on the subsequent warm no-op run.
        root.publish(
            &cx,
            &Path::new(crate::print::PROFILE).expect("profile path"),
            Content::bytes(b"certificate stood: nothing the stored answer read moved\n"),
            Durable::No,
        )
        .expect("write certified profile");

        // 2. Warm no-op run: MUST hit the clean receipt with ZERO `.rs` reads or parses (Rule 23).
        let warm = run_verify_after_check_with_stats(
            &cx,
            &fs,
            None,
            None,
            &["pkg_a"],
            false,
            Some(View::Agent),
            Choice::Never,
            false,
            &out,
            &err,
            heap,
        )
        .expect("warm no-op run");
        bstd::test::assert_eq!(warm.status, Status::OK);
        assert!(warm.stats.warm_cache_hit, "warm no-op MUST hit clean receipt fast path");
        bstd::test::assert_eq!(warm.stats.files_walked, 0, "warm no-op must walk 0 files");
        bstd::test::assert_eq!(warm.stats.files_read, 0, "warm no-op must read 0 files");
        bstd::test::assert_eq!(warm.stats.files_parsed, 0, "warm no-op must parse 0 files");

        // 3. Explicit `--verify` MUST bypass the warm skip and re-scan the package.
        let forced = run_verify_after_check_with_stats(
            &cx,
            &fs,
            None,
            None,
            &["pkg_a"],
            true,
            Some(View::Agent),
            Choice::Never,
            false,
            &out,
            &err,
            heap,
        )
        .expect("explicit --verify run");
        bstd::test::assert_eq!(forced.status, Status::OK);
        assert!(!forced.stats.warm_cache_hit, "explicit --verify must never skip");
        bstd::test::assert_eq!(forced.stats.files_read, 1);

        // 4. `--no-verify` invalidation clears the clean receipt so the next run re-verifies.
        invalidate_check_verify_cache(&cx, &fs, None, None);
        let after_inval = run_verify_after_check_with_stats(
            &cx,
            &fs,
            None,
            None,
            &["pkg_a"],
            false,
            Some(View::Agent),
            Choice::Never,
            false,
            &out,
            &err,
            heap,
        )
        .expect("post-invalidation run");
        bstd::test::assert_eq!(after_inval.status, Status::OK);
        assert!(!after_inval.stats.warm_cache_hit, "invalidated receipt must miss");
        bstd::test::assert_eq!(after_inval.stats.files_read, 1);

        // 5. Soundness control: edit `pkg_a/src/lib.rs` to add a failing contract EVEN WHILE
        //    `.blaze/profile.txt` still claims `certificate stood:` (simulating an out-of-band
        //    edit + `blaze build`). Stamp mismatch MUST bust the receipt and catch the bug!
        let bad_lib = "#![feature(blaze_verify)]\nfn bad(x: u32) -> (r: u32)\n    ensures r > x\n{\n    x + 1\n}\n";
        root.publish(
            &cx,
            &Path::new("crates/pkg_a/src/lib.rs").expect("lib path"),
            Content::bytes(bad_lib.as_bytes()),
            Durable::No,
        )
        .expect("overwrite lib.rs with failing contract");

        let caught = run_verify_after_check_with_stats(
            &cx,
            &fs,
            None,
            None,
            &["pkg_a"],
            false,
            Some(View::Agent),
            Choice::Never,
            false,
            &out,
            &err,
            heap,
        )
        .expect("edited failing contract run");
        assert!(!caught.stats.warm_cache_hit, "edited file stamp must invalidate receipt");
        bstd::test::assert_eq!(caught.status, Status(1), "refuted contract after edit must exit 1");
        bstd::test::assert_eq!(caught.stats.obligations, 1);

        // 6. Repeat run with failing contract STILL present and certified profile STILL present:
        //    receipt was cleared on failure, so it MUST STILL exit 1 (zero soundness hole!).
        let repeat_bad = run_verify_after_check_with_stats(
            &cx,
            &fs,
            None,
            None,
            &["pkg_a"],
            false,
            Some(View::Agent),
            Choice::Never,
            false,
            &out,
            &err,
            heap,
        )
        .expect("repeat failing contract run");
        assert!(!repeat_bad.stats.warm_cache_hit);
        bstd::test::assert_eq!(repeat_bad.status, Status(1), "repeat run with failing contract must still exit 1");
    }

    #[test]
    fn check_verify_incremental_single_file_edit_reads_only_edited_file_and_updates_receipt() {
        use bstd::io::{Io, Limits, SimWorld};
        use bstd::mem::TASK_FRAME;
        use bstd::test::BUDGET;

        let io = Io::simulated(SimWorld::new(23, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let out = io.need_out().expect("out");
        let err = io.need_err().expect("err");
        let root = fs.root();
        let heap = blaze_own::testing::heap();

        let ws_toml = "[workspace]\nmembers = [\"crates/pkg_multi\"]\n";
        let pkg_toml = "[package]\nname = \"pkg_multi\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
        for (rel, text) in [
            ("Cargo.toml", ws_toml),
            ("crates/pkg_multi/Cargo.toml", pkg_toml),
            ("crates/pkg_multi/src/lib.rs", "pub mod a; pub mod b; pub mod c; pub mod d; pub mod sub;\n"),
            ("crates/pkg_multi/src/a.rs", "pub fn a(x: u32) -> u32 { x }\n"),
            ("crates/pkg_multi/src/b.rs", "pub fn b(x: u32) -> u32 { x }\n"),
            ("crates/pkg_multi/src/c.rs", "pub fn c(x: u32) -> u32 { x }\n"),
            ("crates/pkg_multi/src/d.rs", "pub fn d(x: u32) -> u32 { x }\n"),
            ("crates/pkg_multi/src/sub/mod.rs", "pub fn e(x: u32) -> u32 { x }\n"),
        ] {
            root.publish(&cx, &Path::new(rel).expect("path"), Content::bytes(text.as_bytes()), Durable::No)
                .expect("write fixture");
        }

        // 1. Cold run: walks and reads all 6 `.rs` files, writes `.blaze/answer` (`verify-clean-v2`).
        let cold = run_verify_after_check_with_stats(
            &cx,
            &fs,
            None,
            None,
            &["pkg_multi"],
            false,
            Some(View::Agent),
            Choice::Never,
            false,
            &out,
            &err,
            heap,
        )
        .expect("cold run");
        bstd::test::assert_eq!(cold.status, Status::OK);
        assert!(!cold.stats.warm_cache_hit);
        assert!(!cold.stats.incremental_cache_hit);
        bstd::test::assert_eq!(cold.stats.files_read, 6);
        bstd::test::assert_eq!(cold.stats.files_parsed, 0);

        // 2. Edit 1 clean `.rs` file (`src/b.rs`) WITHOUT `"certificate stood:"` in profile:
        //    MUST hit incremental path, read ONLY that 1 edited file (`files_read == 1`, NOT 6!),
        //    update `.blaze/answer`, and exit 0.
        root.publish(
            &cx,
            &Path::new("crates/pkg_multi/src/b.rs").expect("b path"),
            Content::bytes(b"pub fn b(x: u32) -> u32 { x.wrapping_add(1) }\n"),
            Durable::No,
        )
        .expect("edit b.rs");

        let inc = run_verify_after_check_with_stats(
            &cx,
            &fs,
            None,
            None,
            &["pkg_multi"],
            false,
            Some(View::Agent),
            Choice::Never,
            false,
            &out,
            &err,
            heap,
        )
        .expect("incremental 1-file edit");
        bstd::test::assert_eq!(inc.status, Status::OK);
        assert!(!inc.stats.warm_cache_hit);
        assert!(inc.stats.incremental_cache_hit, "1-file edit MUST hit incremental receipt fast path");
        bstd::test::assert_eq!(inc.stats.files_walked, 1, "must verify ONLY the 1 edited file");
        bstd::test::assert_eq!(inc.stats.files_read, 1, "must read ONLY the 1 edited file, not all 6");
        bstd::test::assert_eq!(inc.stats.files_parsed, 0);

        // 3. Subsequent no-op run immediately after incremental edit: `.blaze/answer` was updated,
        //    so it hits warm no-op with 0 reads and 0 dir listings!
        let warm = run_verify_after_check_with_stats(
            &cx,
            &fs,
            None,
            None,
            &["pkg_multi"],
            false,
            Some(View::Agent),
            Choice::Never,
            false,
            &out,
            &err,
            heap,
        )
        .expect("warm no-op after incremental edit");
        bstd::test::assert_eq!(warm.status, Status::OK);
        assert!(warm.stats.warm_cache_hit, "updated receipt must serve subsequent warm no-op");
        bstd::test::assert_eq!(warm.stats.dirs_listed, 0);
        bstd::test::assert_eq!(warm.stats.files_read, 0);

        // 4. Negative soundness control: edit 1 file (`src/sub/mod.rs`) to add a failing `ensures`
        //    contract — MUST catch it immediately reading ONLY that 1 file, exit 1, and clear receipt!
        let bad_sub = "#![feature(blaze_verify)]\npub fn bad_e(x: u32) -> (r: u32)\n    ensures r > x\n{\n    x + 1\n}\n";
        root.publish(
            &cx,
            &Path::new("crates/pkg_multi/src/sub/mod.rs").expect("sub path"),
            Content::bytes(bad_sub.as_bytes()),
            Durable::No,
        )
        .expect("edit sub/mod.rs with failing contract");

        let caught = run_verify_after_check_with_stats(
            &cx,
            &fs,
            None,
            None,
            &["pkg_multi"],
            false,
            Some(View::Agent),
            Choice::Never,
            false,
            &out,
            &err,
            heap,
        )
        .expect("failing contract incremental edit");
        bstd::test::assert_eq!(caught.status, Status(1), "refuted contract in edited file must exit 1");
        assert!(caught.stats.incremental_cache_hit, "must catch edited failing contract incrementally");
        bstd::test::assert_eq!(caught.stats.files_read, 1, "must read ONLY the edited file");
        bstd::test::assert_eq!(caught.stats.files_parsed, 1);
        bstd::test::assert_eq!(caught.stats.obligations, 1);
    }

    #[test]
    fn check_verify_incremental_catches_new_file_new_subdir_and_glob_member() {
        use bstd::io::{Io, Limits, SimWorld};
        use bstd::mem::TASK_FRAME;
        use bstd::test::BUDGET;

        let io = Io::simulated(SimWorld::new(29, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let out = io.need_out().expect("out");
        let err = io.need_err().expect("err");
        let root = fs.root();
        let heap = blaze_own::testing::heap();

        let ws_toml = "[workspace]\nmembers = [\"crates/*\"]\n";
        let pkg_a_toml = "[package]\nname = \"pkg_a\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
        for (rel, text) in [
            ("Cargo.toml", ws_toml),
            ("crates/pkg_a/Cargo.toml", pkg_a_toml),
            ("crates/pkg_a/src/lib.rs", "pub mod a; pub mod b;\n"),
            ("crates/pkg_a/src/a.rs", "pub fn a(x: u32) -> u32 { x }\n"),
            ("crates/pkg_a/src/b.rs", "pub fn b(x: u32) -> u32 { x }\n"),
        ] {
            root.publish(&cx, &Path::new(rel).expect("path"), Content::bytes(text.as_bytes()), Durable::No)
                .expect("write fixture");
        }

        // 1. Cold run on `-p pkg_a`: seeds `.blaze/answer`.
        let cold = run_verify_after_check_with_stats(
            &cx,
            &fs,
            None,
            None,
            &["pkg_a"],
            false,
            Some(View::Agent),
            Choice::Never,
            false,
            &out,
            &err,
            heap,
        )
        .expect("cold pkg_a");
        bstd::test::assert_eq!(cold.status, Status::OK);
        bstd::test::assert_eq!(cold.stats.files_read, 3);

        // 2. Add a brand-new clean `.rs` file in existing `src/` directory: directory stamp moves,
        //    incremental verify lists ONLY `src/` and reads ONLY the 1 new file!
        root.publish(
            &cx,
            &Path::new("crates/pkg_a/src/c.rs").expect("c.rs"),
            Content::bytes(b"pub fn c(x: u32) -> u32 { x }\n"),
            Durable::No,
        )
        .expect("add clean c.rs");

        let add_clean = run_verify_after_check_with_stats(
            &cx,
            &fs,
            None,
            None,
            &["pkg_a"],
            false,
            Some(View::Agent),
            Choice::Never,
            false,
            &out,
            &err,
            heap,
        )
        .expect("incremental add clean file");
        bstd::test::assert_eq!(add_clean.status, Status::OK);
        assert!(add_clean.stats.incremental_cache_hit);
        bstd::test::assert_eq!(add_clean.stats.dirs_listed, 1, "must list ONLY the 1 moved dir");
        bstd::test::assert_eq!(add_clean.stats.files_read, 1, "must read ONLY the 1 newly added file");

        // 3. Negative soundness control: add a brand-new `.rs` file with a failing `ensures`
        //    contract in existing `src/` directory — directory stamp change MUST catch it!
        let bad_contract = "#![feature(blaze_verify)]\npub fn bad_add(x: u32) -> (r: u32)\n    ensures r > x\n{\n    x + 1\n}\n";
        root.publish(
            &cx,
            &Path::new("crates/pkg_a/src/new_bad.rs").expect("new_bad.rs"),
            Content::bytes(bad_contract.as_bytes()),
            Durable::No,
        )
        .expect("add new_bad.rs");

        let caught_new_file = run_verify_after_check_with_stats(
            &cx,
            &fs,
            None,
            None,
            &["pkg_a"],
            false,
            Some(View::Agent),
            Choice::Never,
            false,
            &out,
            &err,
            heap,
        )
        .expect("incremental new failing file");
        bstd::test::assert_eq!(
            caught_new_file.status,
            Status(1),
            "newly added .rs file with failing contract MUST exit 1"
        );
        assert!(caught_new_file.stats.incremental_cache_hit);
        bstd::test::assert_eq!(caught_new_file.stats.dirs_listed, 1);
        bstd::test::assert_eq!(caught_new_file.stats.files_read, 1);
        bstd::test::assert_eq!(caught_new_file.stats.obligations, 1);

        // Clean up `new_bad.rs` and re-seed receipt for subdir control.
        root.remove(&cx, &Path::new("crates/pkg_a/src/new_bad.rs").expect("rm new_bad"), Durable::No)
            .expect("remove new_bad.rs");
        let reseed = run_verify_after_check_with_stats(
            &cx,
            &fs,
            None,
            None,
            &["pkg_a"],
            false,
            Some(View::Agent),
            Choice::Never,
            false,
            &out,
            &err,
            heap,
        )
        .expect("reseed receipt");
        bstd::test::assert_eq!(reseed.status, Status::OK);

        // 4. Negative soundness control: add a brand-new nested subdirectory containing a failing
        //    contract — MUST discover and walk the new subdir and exit 1!
        root.publish(
            &cx,
            &Path::new("crates/pkg_a/src/fresh_sub/deep_bad.rs").expect("deep_bad.rs"),
            Content::bytes(bad_contract.as_bytes()),
            Durable::No,
        )
        .expect("add fresh_sub/deep_bad.rs");

        let caught_new_dir = run_verify_after_check_with_stats(
            &cx,
            &fs,
            None,
            None,
            &["pkg_a"],
            false,
            Some(View::Agent),
            Choice::Never,
            false,
            &out,
            &err,
            heap,
        )
        .expect("incremental new failing subdir");
        bstd::test::assert_eq!(
            caught_new_dir.status,
            Status(1),
            "newly added subdir with failing contract MUST exit 1"
        );
        assert!(caught_new_dir.stats.incremental_cache_hit);
        bstd::test::assert_eq!(caught_new_dir.stats.files_read, 1);
        bstd::test::assert_eq!(caught_new_dir.stats.obligations, 1);

        // Clean up `fresh_sub/deep_bad.rs` and verify whole-workspace glob parent soundness.
        root.remove(&cx, &Path::new("crates/pkg_a/src/fresh_sub/deep_bad.rs").expect("rm deep_bad"), Durable::No)
            .expect("remove deep_bad.rs");

        // 5. Whole-workspace run with `members = ["crates/*"]`: seeds receipt pinning `crates` as
        //    `GlobParent`. Adding a brand-new member `crates/pkg_new` moves `crates`'s stamp,
        //    busting the receipt and catching the new member's failing contract!
        let ws_cold = run_verify_after_check_with_stats(
            &cx,
            &fs,
            None,
            None,
            &[],
            false,
            Some(View::Agent),
            Choice::Never,
            false,
            &out,
            &err,
            heap,
        )
        .expect("whole workspace cold");
        bstd::test::assert_eq!(ws_cold.status, Status::OK);

        let pkg_new_toml = "[package]\nname = \"pkg_new\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
        root.publish(
            &cx,
            &Path::new("crates/pkg_new/Cargo.toml").expect("pkg_new Cargo.toml"),
            Content::bytes(pkg_new_toml.as_bytes()),
            Durable::No,
        )
        .expect("add pkg_new Cargo.toml");
        root.publish(
            &cx,
            &Path::new("crates/pkg_new/src/lib.rs").expect("pkg_new lib.rs"),
            Content::bytes(bad_contract.as_bytes()),
            Durable::No,
        )
        .expect("add pkg_new lib.rs");

        let ws_caught = run_verify_after_check_with_stats(
            &cx,
            &fs,
            None,
            None,
            &[],
            false,
            Some(View::Agent),
            Choice::Never,
            false,
            &out,
            &err,
            heap,
        )
        .expect("whole workspace catches new glob member");
        bstd::test::assert_eq!(
            ws_caught.status,
            Status(1),
            "new glob workspace member with failing contract MUST bust receipt and exit 1"
        );
        assert!(!ws_caught.stats.warm_cache_hit);
        bstd::test::assert_eq!(ws_caught.stats.obligations, 1);
    }

    #[test]
    fn e2e_anneal_unsafe_fn_callsite_requires_proved_and_refuses_vacuous_proof() {
        let src = r#"
unsafe fn read_at(len: usize, idx: usize) -> usize
    requires(len > 0 && idx < len)
{
    idx
}

fn caller_proved_by_requires(len: usize, idx: usize) -> usize
    requires(len > 0 && idx < len)
{
    unsafe { read_at(len, idx) }
}

fn caller_proved_by_branch(len: usize, idx: usize) -> usize {
    if len > 0 && idx < len {
        unsafe { read_at(len, idx) }
    } else {
        0
    }
}

fn caller_unchecked_with_vacuous_proof(len: usize, idx: usize) -> usize {
    #[blaze::proof(true)]
    unsafe { read_at(len, idx) }
}
"#;
        let alloc = blaze_own::testing::heap().alloc();
        let mut reports = with alloc = alloc { Scratch::new() };
        prove_source_text("callsite_requires.rs", src, test_opts(), alloc, &mut reports);

        bstd::test::assert_eq!(
            reports.len(),
            3,
            "expected 3 call-site unsafe proof reports (requires, branch, vacuous bad)",
        );

        let r0 = &reports[0];
        assert_eq!(r0.item.0.as_str(), "callsite_requires.rs::caller_proved_by_requires::unsafe_proof");
        assert_eq!(r0.kind, ObligationKind::UnsafeProof);
        assert_eq!(r0.status, ProveStatus::Proved, "requires-guarded call must discharge");
        assert!(r0.axioms.is_empty());
        assert!(r0.round_trip_verified);
        assert!(r0.cert_blake3.as_ref().is_some_and(|h| h.0.len() == 64));

        let r1 = &reports[1];
        assert_eq!(r1.item.0.as_str(), "callsite_requires.rs::caller_proved_by_branch::unsafe_proof");
        assert_eq!(r1.status, ProveStatus::Proved, "branch-guarded call must discharge");
        assert!(r1.cert_blake3.as_ref().is_some_and(|h| h.0.len() == 64));

        let r2 = &reports[2];
        assert_eq!(
            r2.item.0.as_str(),
            "callsite_requires.rs::caller_unchecked_with_vacuous_proof::unsafe_proof"
        );
        assert_eq!(
            r2.status,
            ProveStatus::Refuted,
            "vacuous #[blaze::proof(true)] MUST NOT bypass unsafe fn requires(len > 0 && idx < len)",
        );
        assert!(
            r2.counterexample.is_some(),
            "refuted call-site precondition must report a concrete counterexample",
        );
        assert!(
            r2.reason
                .as_ref()
                .is_some_and(|m| m.0.as_str().contains("read_at")),
            "refuted reason must name callee `read_at`",
        );
    }

    #[test]
    fn e2e_anneal_valid_entry_args_safe_slice_and_ref_vs_raw_ptr_and_unsafe_cell() {
        let src = r#"
#![feature(blaze_verify)]

fn safe_slice_get(s: &[u8], i: usize) -> u8 {
    if i < s.len() {
        unsafe { *s.get_unchecked(i) }
    } else {
        0
    }
}

fn safe_ref_read(r: &u32) -> u32 {
    unsafe { core::ptr::read(r) }
}

fn raw_ptr_deref_unproven(p: *const u32) -> u32 {
    unsafe { *p }
}

fn unsafe_cell_unproven_write(c: &UnsafeCell<u32>, v: u32) {
    unsafe { core::ptr::write(c.get(), v) }
}
"#;
        let alloc = blaze_own::testing::heap().alloc();
        let mut reports = with alloc = alloc { Scratch::new() };
        prove_source_text("valid_entry.rs", src, test_opts(), alloc, &mut reports);

        bstd::test::assert_eq!(reports.len(), 4, "expected 4 unsafe proof reports");
        assert_eq!(reports[0].status, ProveStatus::Proved, "safe_slice_get must discharge via ValidEntryArgs + branch guard");
        assert_eq!(reports[1].status, ProveStatus::Proved, "safe_ref_read must discharge via ValidEntryArgs for &u32");
        assert_eq!(reports[2].status, ProveStatus::Refuted, "raw *const u32 must fail without proof");
        assert_eq!(reports[3].status, ProveStatus::Refuted, "&UnsafeCell write must fail without NoMutableAlias proof");
    }

    #[test]
    fn e2e_anneal_modular_proof_db_cache_hit_on_callee_body_change() {
        let v1 = r#"
unsafe fn read_idx(len: usize, idx: usize) -> usize
    requires(len > 0 && idx < len)
{
    idx
}

fn caller(len: usize, idx: usize) -> usize
    requires(len > 0 && idx < len)
{
    unsafe { read_idx(len, idx) }
}
"#;
        // Edit ONLY the callee body (same signature & same `requires`): caller ProofKey MUST stay identical!
        let v2_same_spec = r#"
unsafe fn read_idx(len: usize, idx: usize) -> usize
    requires(len > 0 && idx < len)
{
    idx + 0
}

fn caller(len: usize, idx: usize) -> usize
    requires(len > 0 && idx < len)
{
    unsafe { read_idx(len, idx) }
}
"#;
        // Edit the callee `requires` spec: caller ProofKey MUST change and re-verify!
        let v3_changed_spec = r#"
unsafe fn read_idx(len: usize, idx: usize) -> usize
    requires(len > 1 && idx < len)
{
    idx + 0
}

fn caller(len: usize, idx: usize) -> usize
    requires(len > 0 && idx < len)
{
    unsafe { read_idx(len, idx) }
}
"#;
        let alloc = blaze_own::testing::heap().alloc();
        with_brand(|brand| {
            let branded = BrandedAlloc::new(alloc, brand);
            let mut db = LinearGuard::new(ProofDb::new(ProofDbLimits::SHIPPED), |d: ProofDb<'_>| {
                d.free(&branded);
            });

            let mut t1 = UnsafeProveTelemetry::default();
            let mut r1 = with alloc = alloc { Scratch::new() };
            prove_source_text_with_db("mod_cache.rs", v1, test_opts(), alloc, &branded, &mut db, &mut t1, &mut r1);
            bstd::test::assert_eq!(r1.len(), 1);
            assert_eq!(r1[0].status, ProveStatus::Proved);
            bstd::test::assert_eq!(t1.fresh_proofs, 1);
            bstd::test::assert_eq!(t1.cache_hits, 0);

            let mut t2 = UnsafeProveTelemetry::default();
            let mut r2 = with alloc = alloc { Scratch::new() };
            prove_source_text_with_db("mod_cache.rs", v2_same_spec, test_opts(), alloc, &branded, &mut db, &mut t2, &mut r2);
            bstd::test::assert_eq!(r2.len(), 1);
            assert_eq!(r2[0].status, ProveStatus::Proved);
            bstd::test::assert_eq!(t2.cache_hits, 1, "callee body edit with same spec MUST hit modular ProofDb cache");
            bstd::test::assert_eq!(t2.fresh_proofs, 0);
            assert_eq!(r1[0].cert_blake3.as_ref().map(|s| s.0.as_str()), r2[0].cert_blake3.as_ref().map(|s| s.0.as_str()));

            let mut t3 = UnsafeProveTelemetry::default();
            let mut r3 = with alloc = alloc { Scratch::new() };
            prove_source_text_with_db("mod_cache.rs", v3_changed_spec, test_opts(), alloc, &branded, &mut db, &mut t3, &mut r3);
            bstd::test::assert_eq!(r3.len(), 1);
            assert_eq!(r3[0].status, ProveStatus::Refuted, "strengthened callee requires must bust cache and refute caller");
            bstd::test::assert_eq!(t3.cache_hits, 0);
        });
    }

    #[test]
    fn e2e_anneal_tcb_audit_enumerates_trust_unproven_and_extern_ffi_in_blaze_tab_and_json() {
        let src = r#"
extern "C" {
    fn write(fd: i32, buf: *const u8, len: usize) -> isize;
}

pub extern "C" fn callback(x: u32) -> u32 {
    x
}

unsafe fn checked_op(n: usize) -> usize requires(n > 0) {
    n
}

fn proved_caller(n: usize) -> usize requires(n > 0) {
    unsafe { checked_op(n) }
}

fn trusted_boundary() -> u32 {
    #[blaze::trust(unsafe, reason = "kernel syscall ABI")]
    unsafe { 7 }
}

unsafe fn bare_unsafe_fn() {}

unsafe impl Send for Handle {}
"#;
        let alloc = blaze_own::testing::heap().alloc();
        let frame = Frame::with_reserve(1 << 16, bstd::mem::Tag::Other).expect("tcb audit frame");
        let mut reports = with alloc = alloc { Scratch::new() };
        prove_source_text("src/ffi.rs", src, test_opts(), alloc, &mut reports);

        let mut entries = with alloc = alloc { Scratch::new() };
        collect_tcb_audit_entries("src/ffi.rs", src, alloc, &mut entries);
        sort_tcb_audit_entries(entries.as_mut_slice());
        let summary = summarize_tcb_audit(entries.as_slice(), reports.as_slice());

        bstd::test::assert_eq!(summary.proved_sites, 1);
        bstd::test::assert_eq!(summary.zero_axiom_verified_certs, 1);
        bstd::test::assert_eq!(summary.trusted_sites, 1);
        bstd::test::assert_eq!(summary.unproven_sites, 2);
        bstd::test::assert_eq!(summary.extern_ffi_sites, 2);
        bstd::test::assert_eq!(summary.total_unsafe_sites, 4);

        let tab = render_tcb_audit_tab(entries.as_slice(), reports.as_slice(), &summary, &frame);
        let tab_s = tab.0.as_str();
        assert!(tab_s.starts_with("file\titem\tkind\treason\tblake3\n"), "missing blaze-tab header:\n{tab_s}");
        assert!(tab_s.contains("extern_ffi_block\textern FFI boundary\t"), "missing extern block row:\n{tab_s}");
        assert!(tab_s.contains("extern_ffi_fn\textern FFI function (extern \"C\")\t"), "missing extern fn row:\n{tab_s}");
        assert!(tab_s.contains("trusted_unsafe_block\tkernel syscall ABI\t"), "missing #[blaze::trust] row:\n{tab_s}");
        assert!(tab_s.contains("unproven_unsafe_fn\t"), "missing unproven unsafe fn row:\n{tab_s}");
        assert!(tab_s.contains("unproven_unsafe_impl\t"), "missing unproven unsafe impl row:\n{tab_s}");
        assert!(tab_s.contains("# PROVED_CERT\tsrc/ffi.rs::proved_caller::unsafe_proof\taxioms=0\tround_trip=ok\tblake3="), "missing proved cert line:\n{tab_s}");
        assert!(tab_s.contains("# COVERAGE\tproved=1\ttotal=4\ttrusted=1\tunproven=2\textern_ffi=2\tzero_axiom_certs=1\n"), "missing coverage summary:\n{tab_s}");

        // Determinism: identical inputs produce byte-identical blaze-tab and JSON output.
        let tab2 = render_tcb_audit_tab(entries.as_slice(), reports.as_slice(), &summary, &frame);
        assert_eq!(tab.0.as_str(), tab2.0.as_str());

        let json = render_tcb_audit_json(entries.as_slice(), reports.as_slice(), &summary, &frame);
        let json_s = json.0.as_str();
        assert!(json_s.contains("\"tcb_entries\":["));
        assert!(json_s.contains("\"kind\":\"trusted_unsafe_block\""));
        assert!(json_s.contains("\"kind\":\"extern_ffi_block\""));
        assert!(json_s.contains("\"proved_certs\":["));
        assert!(json_s.contains("\"coverage\":{\"proved\":1,\"total\":4,\"trusted\":1,\"unproven\":2,\"extern_ffi\":2,\"zero_axiom_verified_certs\":1}"));
    }
}
