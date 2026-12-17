//! `blaze prove [path...] [--fuel N] [--seed S] [--validate-lir] [--validate-worlds]
//! [--synthesize] [--verify-language] [--verify-pcc <file>] [--export-certs <dir>]
//! [--emit-pcc <dir>] [--no-round-trip] [--view person|agent|json]
//! [--color auto|always|never] [--stats]`:
//!
//! End-to-end 2040 in-process formal verification driver over Blaze's `#![no_std]`
//! `#![forbid(unsafe_code)]` Native Bitvector CDCL+LRAT kernel (`blaze_cert::bv_lrat`),
//! Coinductive Transition-System Verifier (1-step, k-induction, liveness rank) & Proof-Carrying
//! CEGIS Synthesizer (`blaze_cert::coind_cegis`), Language Safety Metatheorems
//! (`blaze_cert::lang_safety`), `BLAZE-PCC-V1` and `BLAZE-KIND-V1` load-time gate (`blaze_cert::pcc`),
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
use blaze_cert::cic_ir::{CicBinOp, CicExpr, CicExprId, CicFn, CicTy, CicUnOp};
use blaze_cert::cic_solver::{ProveOpts, ProveVerdict};
use blaze_cert::cic_world::{WorldMachineSpec, prove_world_machine};
use blaze_cert::coind_cegis::{
    BoundedRetryMachine, CegisOpts, CoindVerdict, CountdownProgressMachine, KIndVerdict,
    DoubleU16Spec, LivenessVerdict, MaxU8Spec, PipelineStageMachine, RingBufferMachine, SynthSpec,
    SynthVerdict, XorSwapCancelU16Spec,
    prove_coinductive_invariant, prove_coinductive_k_induction, prove_liveness_rank,
    synthesize_cic_spec, synthesize_verified_impl,
};
use blaze_cert::flow_soundness_proofs::{FlowSoundnessKind, verify_flow_soundness_suite};
use blaze_cert::lang_safety::{LangPropertyKind, verify_language_safety_suite};
use blaze_cert::memory_and_array_proofs::{MemoryArrayKind, verify_memory_and_array_suite};
use blaze_cert::pcc::{
    EffectManifest, VerifiedArtifact, VerifiedKInduction, VerifiedWire, seal_bitvec_lrat,
    seal_cic_export, serialize_envelope, verify_any_pcc_wire, verify_pcc_envelope,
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
use blaze_own::cap::{BTreeMap, String as CapString};
#[cfg(test)]
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, BrandedAlloc, Erased, LinearGuard, TextHead};
use blaze_verify::{
    BodyDigest, CmpOp, DerefAccess, EntryParamFacts, EntryParamKind, ExprId as VerifyExprId, IntSort, ItemId,
    Model, ModelKey, PredId as VerifyPredId, ProofDb, ProofDbLimits, ProofHint, ProofKey, ProveBudget, SpecDigest,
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
pub use crate::verification_body::{prove_verification_body, prove_verification_module};
use crate::guarded::{Guarded, Scratch, dedup_sorted, format_into, format_scratch, guard};

/// Default LCF proof search step budget for `blaze prove`.
const DEFAULT_FUEL: u32 = 8_000;

/// Default deterministic SplitMix64 seed for falsify-first sampling.
const DEFAULT_SEED: u64 = 0;

const DEFAULT_BUDGET: ProveBudget = ProveBudget {
    step_fuel: DEFAULT_FUEL as u64,
    conflict_fuel: ProveBudget::DEFAULT.conflict_fuel,
    seed: DEFAULT_SEED,
};

/// Keep the two independent solver limits intact until selecting a backend.
#[derive(Clone, Copy)]
pub(crate) struct ProveSettings {
    budget: ProveBudget,
    round_trip: bool,
}

impl ProveSettings {
    fn cic(self) -> ProveOpts {
        ProveOpts {
            fuel: u32::try_from(self.budget.step_fuel).unwrap_or(u32::MAX),
            seed: self.budget.seed,
            round_trip_export: self.round_trip,
            ..ProveOpts::default_fast()
        }
    }

    fn cert(self) -> CertValidateOpts {
        let cic = self.cic();
        CertValidateOpts {
            fuel: cic.fuel,
            seed: cic.seed,
            round_trip_export: self.round_trip,
            ..CertValidateOpts::default_fast()
        }
    }

    fn cegis(self) -> CegisOpts {
        let defaults = CegisOpts::default_fast();
        let steps = self.cic().fuel;
        CegisOpts {
            max_candidates: steps.min(defaults.max_candidates),
            max_cegis_rounds: steps.min(defaults.max_cegis_rounds),
            bv_opts: bv_options(self.budget, self.round_trip),
            ..defaults
        }
    }
}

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

/// Bound speculative allocations without truncating proof inputs.
const MAX_INITIAL_ITEMS: usize = 1024;

/// Copies certificate axiom names into the report allocator.
fn copy_axioms<'a>(
    axioms: &[blaze_cert::Guarded<'_, CapString>],
    alloc: Alloc<'a>,
) -> Scratch<'a, Guarded<'a, CapString>> {
    with alloc = alloc {
        let mut copied = Scratch::with_capacity(axioms.len().min(MAX_INITIAL_ITEMS));
        for axiom in axioms {
            copied.push(copy_text(axiom.as_str(), alloc));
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
    budget: ProveBudget,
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
    pub hint: Option<ProofHint>,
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

impl<'a> ObligationReport<'a> {
    /// Start without evidence. Only successful checks can set round_trip_verified.
    pub(crate) fn new(item: &str, kind: ObligationKind, status: ProveStatus, alloc: Alloc<'a>) -> Self {
        Self {
            item: copy_text(item, alloc),
            kind,
            status,
            hint: None,
            axioms: with alloc = alloc { Scratch::new() },
            round_trip_verified: false,
            fuel_used: 0,
            proof_steps: 0,
            cert_blake3: None,
            export_text: None,
            pcc_wire: None,
            synthesized_expr: None,
            counterexample: None,
            reason: None,
        }
    }

    fn short_digest(&self) -> Option<&str> {
        let hex = self.cert_blake3.as_ref()?.0.as_str();
        Some(hex.get(..16).unwrap_or(hex))
    }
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
        self.total > 0 && self.proved == self.total
    }
}

/// Parses `blaze prove` arguments through the one canonical CLI parser (`BLAZE_APP`, Rule 30).
fn parse_prove_args<'a, 'f>(
    args: &'a Args,
    frame: &'f Frame,
) -> Result<ProveCliArgs<'a, 'f>, CliError> {
    let mut argv: Scratch<'f, &'a str> = with alloc = Alloc::of(frame) {
        Scratch::with_capacity(args.len().min(MAX_INITIAL_ITEMS))
    };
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

    let seed = parsed.opt("seed").map_or(Ok(DEFAULT_SEED), |raw| {
        raw.parse().map_err(|_| CliError::Usage("`blaze prove --seed` takes an unsigned 64-bit integer"))
    })?;
    let budget = match parsed.opt("fuel") {
        Some(raw) => {
            let fuel: u32 = raw.parse().map_err(|_| {
                CliError::Usage("`blaze prove --fuel` takes a non-negative integer")
            })?;
            ProveBudget::from_fuel(u64::from(fuel), seed)
        }
        None => ProveBudget { seed, ..DEFAULT_BUDGET },
    };
    let view = parsed.opt("view").map_or(Ok(View::Person), |word| {
        View::parse(word).ok_or(CliError::Usage("--view is person, agent or json"))
    })?;
    let color = parsed.opt("color").map_or(Ok(Choice::Auto), crate::choice)?;

    // This tool has no child command. Paths after the option terminator are targets too.
    let positionals = parsed.positionals();
    let mut paths: Scratch<'f, &'a str> =
        with alloc = Alloc::of(frame) { Scratch::with_capacity(positionals.len().min(MAX_INITIAL_ITEMS)) };
    with alloc = Alloc::of(frame) { paths.extend_from_iter(positionals.iter().copied()) };

    Ok(ProveCliArgs {
        paths,
        budget,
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
        for digit in [b >> 4, b & 0x0f] {
            let ascii = if digit < 10 { b'0' + digit } else { b'a' + (digit - 10) };
            with alloc = out.1 { out.0.push(char::from(ascii)) };
        }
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
    budget: ProveBudget,
    hotspot: &str,
    alloc: Alloc<'a>,
) -> ObligationReport<'a> {
    match verdict {
        ProveVerdict::Proved(cert) => {
            let axioms = copy_axioms(cert.axioms.as_slice(), alloc);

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
            let pcc_wire = with alloc = alloc { copy_text(serialize_envelope(&env).as_str(), alloc) };
            let digest = bytes_to_hex(&verified.envelope_blake3(), alloc);
            let export_text = copy_text(cert.export_text.as_str(), alloc);

            ObligationReport {
                axioms,
                round_trip_verified: true,
                fuel_used: cert.fuel_used,
                proof_steps: cert.proof_steps,
                cert_blake3: Some(digest),
                export_text: Some(export_text),
                pcc_wire: Some(pcc_wire),
                ..ObligationReport::new(item, kind, ProveStatus::Proved, alloc)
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
                counterexample: Some(ce_text),
                reason: Some(copy_text(ce.reason.as_str(), alloc)),
                ..ObligationReport::new(item, kind, ProveStatus::Refuted, alloc)
            }
        }
        ProveVerdict::Vacuous { reason } => ObligationReport {
            reason: Some(copy_text(reason.as_str(), alloc)),
            ..ObligationReport::new(item, kind, ProveStatus::Vacuous, alloc)
        },
        ProveVerdict::Open { remaining_goals, fuel_used } => ObligationReport {
            fuel_used,
            hint: Some(open_goal_hint(remaining_goals.as_str(), fuel_used, budget, hotspot)),
            reason: Some(copy_text(remaining_goals.as_str(), alloc)),
            ..ObligationReport::new(item, kind, ProveStatus::Open, alloc)
        },
        ProveVerdict::Refused { reason } => {
            report_refused(item, kind, copy_text(reason.as_str(), alloc), alloc)
        }
    }
}

/// Converts a refused lowering error into an `ObligationReport`.
pub(crate) fn report_refused<'a>(
    item: &str,
    kind: ObligationKind,
    reason: Guarded<'a, CapString>,
    alloc: Alloc<'a>,
) -> ObligationReport<'a> {
    ObligationReport {
        reason: Some(reason),
        ..ObligationReport::new(item, kind, ProveStatus::Refused, alloc)
    }
}

// ============================================================================
// Part A0: 2040 Exact Fixed-Width Bitvector CDCL+LRAT Lowering & PCC Sealing
// ============================================================================

#[inline]
pub(crate) const fn bv_mask_u64(width: u8) -> u64 {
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
pub(crate) const fn low_u64_of_i128(val: i128) -> u64 {
    let [a, b, c, d, e, f, g, h, ..] = val.to_le_bytes();
    u64::from_le_bytes([a, b, c, d, e, f, g, h])
}

#[inline]
const fn sign_extend_u64(val: u64, width: u8) -> i64 {
    if width == 0 {
        return 0;
    }
    let mask = bv_mask_u64(width);
    let masked = val & mask;
    let extended = if width < 64 && masked & (1u64 << (width - 1)) != 0 {
        masked | !mask
    } else {
        masked
    };
    i64::from_le_bytes(extended.to_le_bytes())
}

/// Formats an exact bit-level `BvCounterexample` into a concise human/JSON counterexample string.
pub(crate) fn format_bv_counterexample<'a>(
    ce: &BvCounterexample<'_>,
    signed: Option<&[bool]>,
    alloc: Alloc<'a>,
) -> Guarded<'a, CapString> {
    let mut out = copy_text("inputs=[", alloc);
    let mut first = true;
    for (i, (name, width, raw_val)) in ce.bv_values.as_slice().iter().enumerate() {
        if !first {
            with alloc = out.1 { out.0.push_str(", ") };
        }
        first = false;
        if signed.and_then(|flags| flags.get(i)) == Some(&true) {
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
    remaining_visits: u32,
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
            (CicBinOp::Add | CicBinOp::Sub, true) => {
                let zero = self.b.bv_const(0, width);
                let l_neg = self.b.cmp(BvCmp::Slt, lhs, zero);
                let r_neg = self.b.cmp(BvCmp::Slt, rhs, zero);
                let result_neg = self.b.cmp(BvCmp::Slt, res, zero);
                let can_overflow = if op == CicBinOp::Add {
                    self.b.pred_iff(l_neg, r_neg)
                } else {
                    self.b.pred_xor(l_neg, r_neg)
                };
                let sign_flip = self.b.pred_xor(result_neg, l_neg);
                let ovf = self.b.pred_and(can_overflow, sign_flip);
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
            (CicBinOp::Div | CicBinOp::Rem | CicBinOp::BitAnd | CicBinOp::BitOr
            | CicBinOp::BitXor | CicBinOp::Shl | CicBinOp::Shr | CicBinOp::Eq
            | CicBinOp::Ne | CicBinOp::Lt | CicBinOp::Le | CicBinOp::Gt
            | CicBinOp::Ge | CicBinOp::And | CicBinOp::Or | CicBinOp::Implies, _) => return,
        };
        self.record_safety_goal(path_cond, no_ovf);
    }

    fn lower_integer(&mut self, value: i128, ty: CicTy) -> Option<LoweredBv> {
        let width = ty.bit_width()?;
        if !(1..=64).contains(&width) {
            return None;
        }
        let signed = ty.is_signed();
        let bits = if signed {
            if value < min_signed_i128(width) || value > max_signed_i128(width) {
                return None;
            }
            low_u64_of_i128(value) & bv_mask_u64(width)
        } else {
            let unsigned = u64::try_from(value).ok()?;
            if unsigned > bv_mask_u64(width) {
                return None;
            }
            unsigned
        };
        Some(LoweredBv::Bv { id: self.b.bv_const(bits, width), width, signed })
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
        self.remaining_visits = self.remaining_visits.checked_sub(1)?;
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
            CicExpr::UintLit(n) => {
                self.lower_integer(i128::from(n), expected_ty.unwrap_or(CicTy::Uint(64)))
            }
            CicExpr::IntLit(n) => self.lower_integer(n, expected_ty.unwrap_or(CicTy::Int(64))),
            CicExpr::UnOp { op, arg } => match op {
                CicUnOp::Not => {
                    let inner = self.lower_pred(arg, in_requires, path_cond, depth + 1)?;
                    let p = self.b.pred_not(inner);
                    Some(LoweredBv::Bool(p))
                }
                CicUnOp::BitNot => {
                    if expected_ty.is_none() && self.is_int_literal(arg) {
                        return None;
                    }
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
                    if expected_ty.is_none() && self.is_int_literal(arg) {
                        return None;
                    }
                    let inner =
                        self.lower_expr(arg, expected_ty, in_requires, path_cond, depth + 1)?;
                    match inner {
                        LoweredBv::Bv { id: bv, width, signed } => {
                            if !signed {
                                return None;
                            }
                            if self.check_overflow && !in_requires && (1..=64).contains(&width) {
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
                if expected_ty.is_none() && then_is_lit && else_is_lit {
                    return None;
                }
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
                    (LoweredBv::Bool(_), LoweredBv::Bv { .. })
                    | (LoweredBv::Bv { .. }, LoweredBv::Bool(_)) => None,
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
        if op.is_logical() {
            let lp = self.lower_pred(lhs, in_requires, path_cond, depth + 1)?;
            // Only OR evaluates the right side when the left side is false.
            let condition = if op == CicBinOp::Or { self.b.pred_not(lp) } else { lp };
            if !in_requires && matches!(op, CicBinOp::And | CicBinOp::Or) {
                with alloc = self.alloc { self.branch_conds.push((path_cond, condition)) };
            }
            let rhs_pc = match path_cond {
                Some(pc) => self.b.pred_and(pc, condition),
                None => condition,
            };
            let rp = self.lower_pred(rhs, in_requires, Some(rhs_pc), depth + 1)?;
            let out = if op == CicBinOp::Or {
                self.b.pred_or(lp, rp)
            } else if op == CicBinOp::And {
                self.b.pred_and(lp, rp)
            } else {
                self.b.pred_implies(lp, rp)
            };
            return Some(LoweredBv::Bool(out));
        }

        let operand_hint = if op.is_comparison() { None } else { expected_ty };
        // Reflexivity is strict. Lower the shared node once so any path-local
        // safety obligations survive even when its result is unused.
        if op == CicBinOp::Eq && lhs == rhs {
            self.lower_expr(lhs, operand_hint, in_requires, path_cond, depth + 1)?;
            return Some(LoweredBv::Bool(self.b.pred_const(true)));
        }
        let lhs_is_lit = self.is_int_literal(lhs);
        let rhs_is_lit = self.is_int_literal(rhs);

        // CIC literals have no width. Never infer the width of arithmetic
        // from a shift count or from a second widthless literal.
        if operand_hint.is_none() && !op.is_comparison() && lhs_is_lit
            && (rhs_is_lit || matches!(op, CicBinOp::Shl | CicBinOp::Shr))
        {
            return None;
        }
        let shift = matches!(op, CicBinOp::Shl | CicBinOp::Shr);
        let (lv, rv) = if shift {
            // A shift count has its own integer type. In particular, never
            // widen literal-only count arithmetic to the type of the LHS.
            let lv = self.lower_expr(lhs, operand_hint, in_requires, path_cond, depth + 1)?;
            let rv = self.lower_expr(rhs, None, in_requires, path_cond, depth + 1)?;
            (lv, rv)
        } else if lhs_is_lit && !rhs_is_lit {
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
                    CicBinOp::Add | CicBinOp::Sub | CicBinOp::Mul | CicBinOp::Div
                    | CicBinOp::Rem | CicBinOp::Shl | CicBinOp::Shr | CicBinOp::And
                    | CicBinOp::Or | CicBinOp::Implies => return None,
                };
                Some(LoweredBv::Bool(pred))
            }
            (
                LoweredBv::Bv { id: li, width: lw, signed: ls },
                LoweredBv::Bv { id: ri, width: rw, signed: rs },
            ) => {
                if !shift && (lw != rw || ls != rs) {
                    return None;
                }

                let mut compare = |cmp| Some(LoweredBv::Bool(self.b.cmp(cmp, li, ri)));
                let bv_op = match op {
                    CicBinOp::Add => BvBinOp::Add,
                    CicBinOp::Sub => BvBinOp::Sub,
                    CicBinOp::Mul => BvBinOp::Mul,
                    CicBinOp::BitAnd => BvBinOp::BitAnd,
                    CicBinOp::BitOr => BvBinOp::BitOr,
                    CicBinOp::BitXor => BvBinOp::BitXor,
                    CicBinOp::Shl | CicBinOp::Shr => {
                        // Compare the original count as unsigned so negatives also fail.
                        // A precondition must not assume its own definedness.
                        if in_requires {
                            match self.func.expr(rhs)? {
                                CicExpr::UintLit(n) if n < u64::from(lw) => {}
                                CicExpr::IntLit(n) if n >= 0 && n < i128::from(lw) => {}
                                CicExpr::UintLit(_) | CicExpr::IntLit(_) | CicExpr::Param(_)
                                | CicExpr::Result | CicExpr::BoolLit(_) | CicExpr::UnOp { .. }
                                | CicExpr::BinOp { .. } | CicExpr::Select { .. }
                                | CicExpr::Trap | CicExpr::Ub => return None,
                            }
                        } else {
                            // Retain every count bit until the range check. Extend
                            // narrow signed counts so even -1i1 fails the unsigned test.
                            let count = if rw >= 8 {
                                ri
                            } else if rs {
                                self.b.bv_sext(ri, 8)
                            } else {
                                self.b.bv_zext(ri, 8)
                            };
                            let width = self.b.bv_const(u64::from(lw), rw.max(8));
                            let valid = self.b.cmp(BvCmp::Ult, count, width);
                            self.record_safety_goal(path_cond, valid);
                            with alloc = self.alloc { self.branch_conds.push((path_cond, valid)) };
                        }
                        let amount = if rw < lw {
                            self.b.bv_zext(ri, lw)
                        } else if rw > lw {
                            self.b.bv_trunc(ri, lw)
                        } else {
                            ri
                        };
                        let shift_op = if op == CicBinOp::Shl {
                            BvBinOp::Shl
                        } else if ls {
                            BvBinOp::AShr
                        } else {
                            BvBinOp::LShr
                        };
                        let id = self.b.bv_bin(shift_op, li, amount);
                        return Some(LoweredBv::Bv { id, width: lw, signed: ls });
                    }
                    CicBinOp::Div | CicBinOp::Rem => {
                        let zero = self.b.bv_const(0, rw);
                        if in_requires {
                            // Only literal divisors known to be total can enter assumptions.
                            if !self.is_int_literal(rhs) || matches!(
                                self.func.expr(rhs)?,
                                CicExpr::UintLit(0) | CicExpr::IntLit(0) | CicExpr::IntLit(-1)
                            ) {
                                return None;
                            }
                        } else {
                            let nonzero = self.b.cmp(BvCmp::Ne, ri, zero);
                            self.record_safety_goal(path_cond, nonzero);
                            with alloc = self.alloc { self.branch_conds.push((path_cond, nonzero)) };
                            if ls {
                                let min = self.b.bv_const(1u64 << (lw - 1), lw);
                                let minus_one = self.b.bv_const(bv_mask_u64(lw), lw);
                                let not_min = self.b.cmp(BvCmp::Ne, li, min);
                                let not_minus_one = self.b.cmp(BvCmp::Ne, ri, minus_one);
                                let fits = self.b.pred_or(not_min, not_minus_one);
                                self.record_safety_goal(path_cond, fits);
                                with alloc = self.alloc { self.branch_conds.push((path_cond, fits)) };
                            }
                        }
                        let unsigned_op = if op == CicBinOp::Div {
                            BvBinOp::UDiv
                        } else {
                            BvBinOp::URem
                        };
                        if ls {
                            // Unsigned magnitudes represent even abs(MIN). Division truncates
                            // toward zero and the remainder takes the dividend's sign.
                            let l_neg = self.b.cmp(BvCmp::Slt, li, zero);
                            let r_neg = self.b.cmp(BvCmp::Slt, ri, zero);
                            let neg_l = self.b.bv_un(BvUnOp::Neg, li);
                            let neg_r = self.b.bv_un(BvUnOp::Neg, ri);
                            let abs_l = self.b.bv_ite(l_neg, neg_l, li);
                            let abs_r = self.b.bv_ite(r_neg, neg_r, ri);
                            let magnitude = self.b.bv_bin(unsigned_op, abs_l, abs_r);
                            let negative = if op == CicBinOp::Div {
                                self.b.pred_xor(l_neg, r_neg)
                            } else {
                                l_neg
                            };
                            let negated = self.b.bv_un(BvUnOp::Neg, magnitude);
                            let id = self.b.bv_ite(negative, negated, magnitude);
                            return Some(LoweredBv::Bv { id, width: lw, signed: true });
                        }
                        unsigned_op
                    }
                    CicBinOp::Eq => return compare(BvCmp::Eq),
                    CicBinOp::Ne => return compare(BvCmp::Ne),
                    CicBinOp::Lt => return compare(if ls { BvCmp::Slt } else { BvCmp::Ult }),
                    CicBinOp::Le => return compare(if ls { BvCmp::Sle } else { BvCmp::Ule }),
                    CicBinOp::Gt => return compare(if ls { BvCmp::Sgt } else { BvCmp::Ugt }),
                    CicBinOp::Ge => return compare(if ls { BvCmp::Sge } else { BvCmp::Uge }),
                    CicBinOp::And | CicBinOp::Or | CicBinOp::Implies => return None,
                };
                let res = self.b.bv_bin(bv_op, li, ri);
                if self.check_overflow && !in_requires {
                    self.record_bin_no_overflow(op, li, ri, res, lw, ls, path_cond);
                }
                Some(LoweredBv::Bv { id: res, width: lw, signed: ls })
            }
            (LoweredBv::Bool(_), LoweredBv::Bv { .. })
            | (LoweredBv::Bv { .. }, LoweredBv::Bool(_)) => None,
        }
    }
}

/// Seals a proved `LratCert` into a canonical `BLAZE-PCC-V1` envelope, audits it through the
/// zero-trust load-time verifier (`verify_pcc_envelope`), and returns an `ObligationReport`.
pub(crate) fn seal_bv_lrat_report<'a>(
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
        Ok(verified) => report_verified_lrat(qual, kind, &lrat, &[], &env, &verified, alloc),
        Err(err) => report_refused(qual, kind, copy_text(err.as_str(), alloc), alloc),
    }
}

fn add_bv_param(b: &mut BvBuilder<'_>, name: &str, ty: CicTy) -> Result<LoweredBv, CicTy> {
    match ty {
        CicTy::Bool => Ok(LoweredBv::Bool(b.add_bool_var(name))),
        CicTy::Uint(width) | CicTy::Int(width) if (1..=64).contains(&width) => {
            Ok(LoweredBv::Bv { id: b.add_bv_var(name, width), width, signed: ty.is_signed() })
        }
        CicTy::Nat | CicTy::Unit | CicTy::Uint(_) | CicTy::Int(_) => Err(ty),
    }
}

impl<'r, 's, 'a> CicToBvLowerer<'r, 's, 'a> {
    fn new(func: &'r CicFn<'s>, alloc: Alloc<'a>) -> Self {
        Self {
            func,
            b: BvBuilder::new_in(alloc),
            param_vals: with alloc = alloc { Scratch::with_capacity(func.params.len().min(MAX_INITIAL_ITEMS)) },
            result_val: None,
            safety_goals: with alloc = alloc { Scratch::new() },
            check_overflow: false,
            // Shared let expressions can expand exponentially even at shallow depth.
            remaining_visits: 65_536,
            branch_conds: with alloc = alloc { Scratch::new() },
            alloc,
        }
    }

    /// For self-composition allocate secret pairs in source order and reuse public IDs.
    fn bind_params(
        &mut self,
        secrets: Option<&[bool]>,
    ) -> Result<Scratch<'a, LoweredBv>, CicTy> {
        let alloc = self.alloc;
        let count = if secrets.is_some() { self.func.params.len() } else { 0 };
        let mut second = with alloc = alloc { Scratch::with_capacity(count.min(MAX_INITIAL_ITEMS)) };
        for (i, param) in self.func.params.as_slice().iter().enumerate() {
            let secret = secrets.is_some_and(|mask| mask.get(i) == Some(&true));
            let (first, other) = if secret {
                let n1 = format_scratch(alloc, format_args!("{}_1", param.name));
                let n2 = format_scratch(alloc, format_args!("{}_2", param.name));
                (
                    add_bv_param(&mut self.b, n1.0.as_str(), param.ty)?,
                    add_bv_param(&mut self.b, n2.0.as_str(), param.ty)?,
                )
            } else {
                let shared = add_bv_param(&mut self.b, param.name, param.ty)?;
                (shared, shared)
            };
            with alloc = alloc { self.param_vals.push(first) };
            if secrets.is_some() {
                with alloc = alloc { second.push(other) };
            }
        }
        Ok(second)
    }

    fn lower_requires(&mut self) -> Option<()> {
        let func = self.func;
        for &req in func.requires.as_slice() {
            let pred = self.lower_pred(req, true, None, 0)?;
            self.b.add_assume(pred);
        }
        Some(())
    }

    fn lower_safety_body(&mut self) -> Option<LoweredBv> {
        let hint = match self.func.ret_ty {
            CicTy::Bool | CicTy::Uint(_) | CicTy::Int(_) => Some(self.func.ret_ty),
            CicTy::Nat | CicTy::Unit => None,
        };
        let body = self.lower_expr(self.func.body, hint, false, None, 0)?;
        (body.cic_ty() == self.func.ret_ty).then_some(body)
    }

    fn lower_ct_run(&mut self, run: u8) -> Result<(), Guarded<'a, CapString>> {
        if self.lower_requires().is_none() {
            return Err(format_scratch(self.alloc, format_args!(
                "constant-time check could not lower precondition (run {run})",
            )));
        }
        if self.lower_safety_body().is_none() {
            return Err(format_scratch(self.alloc, format_args!(
                "constant-time check could not lower body (run {run})",
            )));
        }
        Ok(())
    }

    fn constant_time_goal(
        mut self,
        second: Scratch<'a, LoweredBv>,
    ) -> Result<BvBuilder<'a>, Guarded<'a, CapString>> {
        self.lower_ct_run(1)?;
        // Keep the first run's assumptions in the same builder, reset per-run state.
        let alloc = self.alloc;
        let first = self.branch_conds;
        self.branch_conds = with alloc = alloc { Scratch::new() };
        self.safety_goals = with alloc = alloc { Scratch::new() };
        self.result_val = None;
        self.param_vals = second;
        self.lower_ct_run(2)?;

        if first.len() != self.branch_conds.len() {
            return Err(copy_text("internal error: self-composition branch count mismatch", alloc));
        }
        let mut goal = None;
        for (&(pc1, c1), &(pc2, c2)) in first.as_slice().iter().zip(self.branch_conds.as_slice()) {
            let same_branch = self.b.pred_iff(c1, c2);
            let obligation = match (pc1, pc2) {
                (Some(p1), Some(p2)) => {
                    let both = self.b.pred_and(p1, p2);
                    self.b.pred_implies(both, same_branch)
                }
                (None, None) | (None, Some(_)) | (Some(_), None) => same_branch,
            };
            goal = Some(match goal {
                Some(prev) => self.b.pred_and(prev, obligation),
                None => obligation,
            });
        }
        // The CT property compares both runs' trap branches, including
        // division by zero. A shared public trap is not a timing leak.
        let combined = goal.unwrap_or_else(|| self.b.pred_const(true));
        self.b.set_goal(combined);
        Ok(self.b)
    }

    fn with_safety_goals(mut self, mut goal: Option<PredId>) -> BvBuilder<'a> {
        for &next in self.safety_goals.as_slice() {
            goal = Some(match goal {
                Some(prev) => self.b.pred_and(prev, next),
                None => next,
            });
        }
        let combined = goal.unwrap_or_else(|| self.b.pred_const(true));
        self.b.set_goal(combined);
        self.b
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
    if !vacuity_check && !func.is_theorem && func.ensures.is_empty() {
        return None;
    }

    let mut lowerer = CicToBvLowerer::new(func, alloc);
    if lowerer.bind_params(None).is_err() {
        return None;
    }
    lowerer.lower_requires()?;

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
    } else {
        let body_val = lowerer.lower_expr(func.body, Some(func.ret_ty), false, None, 0)?;
        if body_val.cic_ty() != func.ret_ty {
            return None;
        }
        lowerer.result_val = Some(body_val);
    }
    for &ens in func.ensures.as_slice() {
        let ens_pred = lowerer.lower_pred(ens, false, None, 0)?;
        goal_opt = Some(match goal_opt {
            Some(prev) => lowerer.b.pred_and(prev, ens_pred),
            None => ens_pred,
        });
    }
    let goal = goal_opt?;
    Some(lowerer.with_safety_goals(Some(goal)))
}

/// Lowers a fixed-width `CicFn` (`Uint(w)` / `Int(w)` / `Bool`) into a `BvBuilder` for
/// exact 2's-complement bitvector CDCL+LRAT proving, returning `None` when the function uses
/// unbounded `Nat` or an operator outside `bv_lrat`.
pub(crate) fn lower_cic_fn_to_bv<'a>(func: &CicFn<'_>, alloc: Alloc<'a>) -> Option<BvBuilder<'a>> {
    lower_cic_fn_to_bv_mode(func, false, alloc)
}

pub(crate) fn bv_options(budget: ProveBudget, round_trip: bool) -> BvOpts {
    BvOpts {
        max_conflicts: u32::try_from(budget.conflict_fuel).unwrap_or(u32::MAX),
        verify_fresh: round_trip,
        ..BvOpts::default_fast()
    }
}

fn first_param<'s>(func: &CicFn<'s>) -> &'s str {
    func.params.as_slice().first().map_or("goal", |param| param.name)
}

/// CIC exposes remaining goals as text, including the kernel's failure tag.
fn open_goal_hint(goals: &str, used: u32, budget: ProveBudget, hotspot: &str) -> ProofHint {
    if u64::from(used) >= budget.step_fuel || goals.contains("OutOfFuel") {
        ProofHint::fuel_exhausted(u64::from(used), budget.step_fuel, 0, budget.conflict_fuel, hotspot)
    } else if goals.starts_with("world machine ") {
        ProofHint::missing_loop_invariant(
            hotspot,
            "Strengthen invariant(well_formed(state)) and prove it at initialization and on each transition.",
        )
    } else if goals.contains("invariant") || goals.contains("loop") {
        let clause = TextHead::<224>::shown(&format_args!(
            "Add invariant({hotspot} >= 0) if applicable and prove it after each iteration."
        ));
        ProofHint::missing_loop_invariant(hotspot, clause.kept())
    } else if let Some((_, tail)) = goals.split_once("callee ") {
        let callee = tail.split_whitespace().next().unwrap_or(hotspot).trim_matches('`');
        ProofHint::missing_callee_contract(
            callee,
            "Add ensures(r == spec(x)) to the callee and prove the result relation there.",
        )
    } else {
        ProofHint::opaque_operation(
            goals,
            "Split the goal with assert(r == spec(x)) or prove the intermediate equality in a helper lemma.",
        )
    }
}

pub(crate) fn bv_budget_report<'a>(
    item: &str,
    kind: ObligationKind,
    budget: ProveBudget,
    conflicts: u32,
    hotspot: &str,
    reason: core::fmt::Arguments<'_>,
    alloc: Alloc<'a>,
) -> ObligationReport<'a> {
    ObligationReport {
        fuel_used: conflicts,
        hint: Some(ProofHint::fuel_exhausted(
            0, budget.step_fuel, u64::from(conflicts), budget.conflict_fuel, hotspot,
        )),
        reason: Some(format_scratch(alloc, reason)),
        ..ObligationReport::new(item, kind, ProveStatus::Open, alloc)
    }
}

fn bv_refutation<'a>(
    qual: &str,
    kind: ObligationKind,
    func: &CicFn<'_>,
    secrets: Option<&[bool]>,
    ce: &BvCounterexample<'_>,
    reason: &str,
    alloc: Alloc<'a>,
) -> ObligationReport<'a> {
    // The solver emits integer variables in bind_params order, separately from booleans.
    // Source identifiers can themselves end in _1 or _2, so names cannot identify a pair.
    let mut signed = with alloc = alloc { Scratch::with_capacity(ce.bv_values.len().min(MAX_INITIAL_ITEMS)) };
    for (i, param) in func.params.as_slice().iter().enumerate() {
        if param.ty.bit_width().is_some() {
            with alloc = alloc { signed.push(param.ty.is_signed()) };
            if secrets.is_some_and(|mask| mask.get(i) == Some(&true)) {
                with alloc = alloc { signed.push(param.ty.is_signed()) };
            }
        }
    }
    if signed.len() != ce.bv_values.len() {
        return report_refused(
            qual, kind,
            format_scratch(alloc, format_args!(
                "BV counterexample parameter count mismatch: expected {}, got {}",
                signed.len(), ce.bv_values.len(),
            )),
            alloc,
        );
    }
    ObligationReport {
        counterexample: Some(format_bv_counterexample(ce, Some(signed.as_slice()), alloc)),
        reason: Some(copy_text(reason, alloc)),
        ..ObligationReport::new(qual, kind, ProveStatus::Refuted, alloc)
    }
}

/// Refuting `requires => false` witnesses a feasible input for every BV proof mode.
fn check_bv_preconditions<'a>(
    qual: &str,
    kind: ObligationKind,
    func: &CicFn<'_>,
    opts: ProveSettings,
    alloc: Alloc<'a>,
) -> Result<(), ObligationReport<'a>> {
    if func.requires.is_empty() {
        return Ok(());
    }
    let Some(vacuity) = lower_cic_fn_to_bv_mode(func, true, alloc) else {
        return Err(report_refused(qual, kind, copy_text("cannot check BV preconditions", alloc), alloc));
    };
    match prove_bv(&vacuity, bv_options(opts.budget, opts.round_trip), alloc) {
        BvVerdict::Refuted(_) => Ok(()),
        BvVerdict::Proved(_) => Err(ObligationReport {
            reason: Some(copy_text("unsatisfiable BV preconditions", alloc)),
            ..ObligationReport::new(qual, kind, ProveStatus::Vacuous, alloc)
        }),
        BvVerdict::BudgetExceeded { conflicts } => Err(bv_budget_report(
            qual, kind, opts.budget, conflicts, first_param(func),
            format_args!("precondition check exceeded conflict budget"), alloc,
        )),
        BvVerdict::Refused { reason } => Err(report_refused(
            qual, kind, copy_text(reason.as_str(), alloc), alloc,
        )),
    }
}

fn try_bv_proof<'a>(
    qual: &str,
    kind: ObligationKind,
    func: &CicFn<'_>,
    opts: ProveSettings,
    alloc: Alloc<'a>,
) -> Option<ObligationReport<'a>> {
    let builder = lower_cic_fn_to_bv(func, alloc)?;
    let bv_opts = bv_options(opts.budget, opts.round_trip);
    let exhausted = |conflicts| bv_budget_report(
        qual, kind, opts.budget, conflicts, first_param(func),
        format_args!("exact bitvector check exceeded CDCL conflict budget ({conflicts})"), alloc,
    );
    if let Err(report) = check_bv_preconditions(qual, kind, func, opts, alloc) {
        return Some(report);
    }

    match prove_bv(&builder, bv_opts, alloc) {
        BvVerdict::Proved(lrat) => Some(seal_bv_lrat_report(
            qual, kind, "bv-spec:", func.name.as_str(), lrat, alloc,
        )),
        BvVerdict::Refuted(ce) => Some(bv_refutation(
            qual, kind, func, None, &ce, "exact bitvector CDCL counterexample", alloc,
        )),
        BvVerdict::BudgetExceeded { conflicts } => Some(exhausted(conflicts)),
        BvVerdict::Refused { reason } => Some(report_refused(
            qual, kind, copy_text(reason.as_str(), alloc), alloc,
        )),
    }
}

/// Keep fixed-width source obligations in the exact BV kernel. CIC's total
/// operations cannot replace a missing division or shift safety obligation.
fn prove_cic_fn_bv_or_cic<'a, 's>(
    qual: &str,
    kind: ObligationKind,
    cic_fn: &CicFn<'s>,
    opts: ProveSettings,
    alloc: Alloc<'a>,
    _cic_alloc: Alloc<'s>,
) -> ObligationReport<'a> {
    try_bv_proof(qual, kind, cic_fn, opts, alloc).unwrap_or_else(|| report_refused(
        qual, kind, copy_text("exact BV proof refused or lowering limit exceeded", alloc), alloc,
    ))
}

/// Safety checks cannot fall back to CIC. Keep budget exhaustion distinct from refusal.
enum BvSafety<'m> {
    Overflow,
    ConstantTime(&'m [bool]),
}

fn prove_bv_safety<'a>(
    qual: &str,
    func: &CicFn<'_>,
    check: BvSafety<'_>,
    opts: ProveSettings,
    alloc: Alloc<'a>,
) -> ObligationReport<'a> {
    let (kind, label, prefix, refutation, secrets) = match check {
        BvSafety::Overflow => (
            ObligationKind::OverflowSafety,
            "implicit_overflow",
            "bv-no-overflow:",
            "implicit integer overflow counterexample",
            None,
        ),
        BvSafety::ConstantTime(mask) => (
            ObligationKind::ConstantTime,
            "constant-time",
            "bv-2safety-ct:",
            "secret-dependent branch timing side-channel (2-safety violation)",
            Some(mask),
        ),
    };
    if secrets.is_some_and(|mask| mask.len() != func.params.len()) {
        return report_refused(qual, kind, copy_text("secret mask length mismatch", alloc), alloc);
    }
    if let Err(report) = check_bv_preconditions(qual, kind, func, opts, alloc) {
        return report;
    }
    let mut lowerer = CicToBvLowerer::new(func, alloc);
    let params_2 = match lowerer.bind_params(secrets) {
        Ok(values) => values,
        Err(ty) => {
            let msg = format_scratch(alloc, format_args!(
                "{label} check does not support parameter type `{ty:?}`",
            ));
            return report_refused(qual, kind, msg, alloc);
        }
    };
    let builder = match check {
        BvSafety::Overflow => {
            lowerer.check_overflow = true;
            if lowerer.lower_requires().is_none() {
                return report_refused(
                    qual, kind,
                    copy_text("implicit_overflow check could not lower precondition into BV", alloc),
                    alloc,
                );
            }
            if lowerer.lower_safety_body().is_none() {
                return report_refused(
                    qual, kind,
                    copy_text("implicit_overflow check could not lower function body into BV", alloc),
                    alloc,
                );
            }
            lowerer.with_safety_goals(None)
        }
        BvSafety::ConstantTime(_) => match lowerer.constant_time_goal(params_2) {
            Ok(builder) => builder,
            Err(msg) => return report_refused(qual, kind, msg, alloc),
        },
    };

    match prove_bv(&builder, bv_options(opts.budget, opts.round_trip), alloc) {
        BvVerdict::Proved(lrat) => {
            seal_bv_lrat_report(qual, kind, prefix, func.name.as_str(), lrat, alloc)
        }
        BvVerdict::Refuted(ce) => bv_refutation(qual, kind, func, secrets, &ce, refutation, alloc),
        BvVerdict::BudgetExceeded { conflicts } => bv_budget_report(
            qual, kind, opts.budget, conflicts, first_param(func),
            format_args!("{label} check exceeded CDCL conflict budget ({conflicts})"), alloc,
        ),
        BvVerdict::Refused { reason } => report_refused(qual, kind, copy_text(reason.as_str(), alloc), alloc),
    }
}

/// Verifies checked arithmetic, shift counts and division/remainder definedness in
/// `cic_fn.body` under `cic_fn.requires` (`#![deny(blaze::implicit_overflow)]`).
fn prove_cic_fn_overflow<'a>(
    qual: &str,
    cic_fn: &CicFn<'_>,
    opts: ProveSettings,
    alloc: Alloc<'a>,
) -> ObligationReport<'a> {
    prove_bv_safety(qual, cic_fn, BvSafety::Overflow, opts, alloc)
}

/// Verifies 2-safety constant-time branch non-interference for functions annotated with
/// `#[blaze::secret]` parameters or `#[blaze::constant_time]` via self-composition in `bv_lrat`.
fn prove_cic_fn_constant_time<'a>(
    qual: &str,
    cic_fn: &CicFn<'_>,
    secret_mask: &[bool],
    opts: ProveSettings,
    alloc: Alloc<'a>,
) -> ObligationReport<'a> {
    prove_bv_safety(qual, cic_fn, BvSafety::ConstantTime(secret_mask), opts, alloc)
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
        if u32::try_from(source.len()).is_err() {
            return Self { source, nodes: with alloc = alloc { Scratch::new() }, parse_errors: 1 };
        }
        let lexed = LexedStr::new(Edition::CURRENT, source);
        let input = lexed.to_input(Edition::CURRENT);
        let output = entry.parse(&input);

        let mut nodes: Scratch<'a, CstNode<'s>> = with alloc = alloc { Scratch::new() };
        let mut stack: Scratch<'a, u32> = with alloc = alloc { Scratch::new() };
        let mut parse_errors = lexed.errors().count();
        let mut offset = 0usize;

        let complete = lexed.intersperse_trivia(&output, &mut |step| match step {
            StrStep::Enter { kind } => {
                if kind == SyntaxKind::ERROR || (stack.is_empty() && !nodes.is_empty())
                    || u32::try_from(stack.len()).unwrap_or(u32::MAX) >= MAX_EXPR_DEPTH - 1
                {
                    parse_errors += 1;
                }
                let Some(id) = u32::try_from(nodes.len()).ok().filter(|&id| id != NO_NODE) else {
                    parse_errors += 1;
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
                if stack.is_empty() || kind == SyntaxKind::ERROR {
                    parse_errors += 1;
                }
                let Some(id) = u32::try_from(nodes.len()).ok().filter(|&id| id != NO_NODE) else {
                    parse_errors += 1;
                    return;
                };
                let Some(slice) = source.get(start..end).filter(|&slice| slice == text) else {
                    parse_errors += 1;
                    return;
                };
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
                let Some(n) = stack.pop().and_then(|id| usize::try_from(id).ok())
                    .and_then(|idx| nodes.get_mut(idx)) else {
                    parse_errors += 1;
                    return;
                };
                n.end = u32::try_from(offset).unwrap_or(u32::MAX);
            }
            StrStep::Error { .. } => {
                parse_errors += 1;
            }
        });

        if !complete || !stack.is_empty() || offset != source.len() || nodes.is_empty() {
            parse_errors += 1;
        }
        CstTree { source, nodes, parse_errors }
    }

    #[inline]
    fn get(&self, id: u32) -> Option<&CstNode<'s>> {
        self.nodes.get(usize::try_from(id).ok()?)
    }

    fn expression_root(&self) -> Option<u32> {
        // Never prove a recovered prefix of a malformed proof or argument.
        if self.parse_errors != 0 {
            return None;
        }
        // TopEntryPoint::Expr wraps trailing tokens in ERROR without necessarily
        // emitting a StrStep::Error. Only the root can represent the whole input.
        let kind = self.get(0)?.kind;
        (is_expr_kind(kind) && kind != SyntaxKind::MACRO_EXPR).then_some(0)
    }

    /// Iterates direct non-doc-comment child node IDs of `parent`.
    fn children(&self, parent: u32) -> ChildIter<'_, 's, 'a> {
        let next = self.get(parent).map_or(NO_NODE, |n| n.first_child);
        ChildIter { tree: self, next }
    }

    fn first_expr(&self, parent: u32) -> Option<u32> {
        self.children(parent).find(|&c| self.get(c).is_some_and(|n| is_expr_kind(n.kind)))
    }

    fn binary_operands(&self, node: u32, mut token: impl FnMut(SyntaxKind)) -> Option<[u32; 2]> {
        let mut operands = [NO_NODE; 2];
        let mut count = 0;
        for child in self.children(node) {
            let Some(part) = self.get(child) else { continue };
            if is_expr_kind(part.kind) {
                *operands.get_mut(count)? = child;
                count += 1;
            } else {
                token(part.kind);
            }
        }
        (count == 2).then_some(operands)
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
        let Ok(l_idx) = usize::try_from(last) else { return };
        let Some(prev) = nodes.get_mut(l_idx) else { return };
        prev.next_sibling = child;
        if let Some(p) = nodes.get_mut(p_idx) {
            p.last_child = child;
        }
    }
}

fn compact_text<'a>(tree: &CstTree<'_, '_>, node: u32, alloc: Alloc<'a>) -> Guarded<'a, CapString> {
    let mut text = guard(CapString::new(), alloc);
    tree.collect_text(node, &mut text, 0);
    text
}

fn attribute_tokens(tree: &CstTree<'_, '_>, attr: u32, expected: &str, alloc: Alloc<'_>) -> Option<u32> {
    let meta = tree.first_child_of_kind(attr, SyntaxKind::TOKEN_TREE_META)?;
    let path = tree.first_child_of_kind(meta, SyntaxKind::PATH)?;
    if compact_text(tree, path, alloc).0.as_str() != expected {
        return None;
    }
    tree.first_child_of_kind(meta, SyntaxKind::TOKEN_TREE)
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
    let tt = attribute_tokens(tree, attr, "blaze::trust", alloc)?;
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
    while let Some(&(k, text)) = slice.get(j) {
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
        if let Some(&(separator, _)) = slice.get(j) {
            if separator == SyntaxKind::COMMA {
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

/// A block's own attributes take precedence over its enclosing statement's.
fn unsafe_attributes<'s, 'a>(
    tree: &CstTree<'s, '_>,
    node: u32,
    parent: Option<u32>,
    alloc: Alloc<'a>,
) -> (Option<&'s str>, Option<Guarded<'a, CapString>>) {
    let statement = parent.filter(|&p| {
        tree.get(p).is_some_and(|pn| matches!(pn.kind, SyntaxKind::EXPR_STMT | SyntaxKind::LET_STMT))
    });
    let mut proof = None;
    let mut trust = None;
    for owner in core::iter::once(node).chain(statement) {
        for attr in tree.children(owner) {
            if !tree.get(attr).is_some_and(|ch| ch.kind == SyntaxKind::ATTR) {
                continue;
            }
            if proof.is_none() {
                proof = extract_blaze_proof_pred(tree, attr, alloc);
            }
            if trust.is_none() {
                trust = extract_blaze_trust_reason(tree, attr, alloc);
            }
        }
    }
    (proof, trust)
}

fn denies_implicit_overflow(s: &str) -> bool {
    let is_deny = s.starts_with("#![deny(")
        || s.starts_with("#![forbid(")
        || s.starts_with("#[deny(")
        || s.starts_with("#[forbid(");
    is_deny && s.contains("blaze::implicit_overflow")
}

/// If `attr` is `#[blaze::proof(<pred>)]`, returns the exact source slice `<pred>`.
fn extract_blaze_proof_pred<'s>(
    tree: &CstTree<'s, '_>,
    attr: u32,
    alloc: Alloc<'_>,
) -> Option<&'s str> {
    let tt = attribute_tokens(tree, attr, "blaze::proof", alloc)?;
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

// Share disjoint or-patterns across CST visitors. A new parser kind must be
// classified explicitly before any of these matches can compile.
macro_rules! proof_syntax {
    (types) => {
        (SyntaxKind::PATTERN_TYPE | SyntaxKind::TUPLE_TYPE | SyntaxKind::PATH_TYPE)
    };
    (operators) => {
        (SyntaxKind::PLUS | SyntaxKind::MINUS | SyntaxKind::STAR | SyntaxKind::SLASH | SyntaxKind::PERCENT
        | SyntaxKind::AMP | SyntaxKind::PIPE | SyntaxKind::CARET | SyntaxKind::SHL | SyntaxKind::SHR
        | SyntaxKind::EQ2 | SyntaxKind::NEQ | SyntaxKind::L_ANGLE | SyntaxKind::LTEQ | SyntaxKind::R_ANGLE
        | SyntaxKind::GTEQ | SyntaxKind::AMP2 | SyntaxKind::PIPE2 | SyntaxKind::BANG)
    };
    (expressions) => {
        (SyntaxKind::PAREN_EXPR | SyntaxKind::LITERAL | SyntaxKind::PATH_EXPR | SyntaxKind::PREFIX_EXPR
        | SyntaxKind::BIN_EXPR | SyntaxKind::IF_EXPR | SyntaxKind::BLOCK_EXPR | SyntaxKind::METHOD_CALL_EXPR
        | SyntaxKind::CALL_EXPR)
    };
    (literals) => {
        (SyntaxKind::TRUE_KW | SyntaxKind::FALSE_KW | SyntaxKind::INT_NUMBER)
    };
    (patterns) => {
        (SyntaxKind::PAREN_PAT | SyntaxKind::OR_PAT | SyntaxKind::LITERAL_PAT | SyntaxKind::RANGE_PAT
        | SyntaxKind::DOT2 | SyntaxKind::DOT2EQ | SyntaxKind::DOT3)
    };
    (statements) => {
        (SyntaxKind::RETURN_EXPR | SyntaxKind::BREAK_EXPR | SyntaxKind::CONTINUE_EXPR | SyntaxKind::EXPR_STMT
        | SyntaxKind::LET_STMT | SyntaxKind::L_CURLY | SyntaxKind::R_CURLY | SyntaxKind::SEMICOLON
        | SyntaxKind::EQ)
    };
    (declarations) => {
        (SyntaxKind::SELF_PARAM | SyntaxKind::PARAM | SyntaxKind::REQUIRES_KW | SyntaxKind::ENSURES_KW
        | SyntaxKind::RECOMMENDS_KW | SyntaxKind::DECREASES_KW | SyntaxKind::EXTERN_BLOCK | SyntaxKind::IMPL
        | SyntaxKind::FN)
    };
    (remaining) => {
        (SyntaxKind::TOMBSTONE | SyntaxKind::EOF | SyntaxKind::DOLLAR | SyntaxKind::COMMA | SyntaxKind::L_PAREN
        | SyntaxKind::R_PAREN | SyntaxKind::L_BRACK | SyntaxKind::R_BRACK | SyntaxKind::AT | SyntaxKind::POUND
        | SyntaxKind::TILDE | SyntaxKind::QUESTION | SyntaxKind::UNDERSCORE | SyntaxKind::DOT | SyntaxKind::COLON
        | SyntaxKind::COLON2 | SyntaxKind::FAT_ARROW | SyntaxKind::THIN_ARROW | SyntaxKind::PLUSEQ
        | SyntaxKind::MINUSEQ | SyntaxKind::PIPEEQ | SyntaxKind::AMPEQ | SyntaxKind::CARETEQ | SyntaxKind::SLASHEQ
        | SyntaxKind::STAREQ | SyntaxKind::PERCENTEQ | SyntaxKind::SHLEQ | SyntaxKind::SHREQ
        | SyntaxKind::SELF_TYPE_KW | SyntaxKind::ABSTRACT_KW | SyntaxKind::AS_KW | SyntaxKind::BECOME_KW
        | SyntaxKind::BOX_KW | SyntaxKind::BREAK_KW | SyntaxKind::CONST_KW | SyntaxKind::CONTINUE_KW
        | SyntaxKind::CRATE_KW | SyntaxKind::DO_KW | SyntaxKind::ELSE_KW | SyntaxKind::ENUM_KW
        | SyntaxKind::EXTERN_KW | SyntaxKind::FINAL_KW | SyntaxKind::FN_KW | SyntaxKind::FOR_KW
        | SyntaxKind::IF_KW | SyntaxKind::IMPL_KW | SyntaxKind::IN_KW | SyntaxKind::LET_KW | SyntaxKind::LOOP_KW
        | SyntaxKind::MACRO_KW | SyntaxKind::MATCH_KW | SyntaxKind::MOD_KW | SyntaxKind::MOVE_KW
        | SyntaxKind::MUT_KW | SyntaxKind::OVERRIDE_KW | SyntaxKind::PRIV_KW | SyntaxKind::PUB_KW
        | SyntaxKind::REF_KW | SyntaxKind::RETURN_KW | SyntaxKind::SELF_KW | SyntaxKind::STATIC_KW
        | SyntaxKind::STRUCT_KW | SyntaxKind::SUPER_KW | SyntaxKind::TRAIT_KW | SyntaxKind::TYPE_KW
        | SyntaxKind::TYPEOF_KW | SyntaxKind::UNSAFE_KW | SyntaxKind::UNSIZED_KW | SyntaxKind::USE_KW
        | SyntaxKind::VIRTUAL_KW | SyntaxKind::WHERE_KW | SyntaxKind::WHILE_KW | SyntaxKind::YIELD_KW
        | SyntaxKind::ASM_KW | SyntaxKind::ASYNC_KW | SyntaxKind::ATT_SYNTAX_KW | SyntaxKind::AUTO_KW
        | SyntaxKind::AWAIT_KW | SyntaxKind::BIKESHED_KW | SyntaxKind::BUILTIN_KW | SyntaxKind::CFG_ATTR_KW
        | SyntaxKind::CFG_KW | SyntaxKind::CLOBBER_ABI_KW | SyntaxKind::DEFAULT_KW | SyntaxKind::DEREF_KW
        | SyntaxKind::DYN_KW | SyntaxKind::FORMAT_ARGS_KW | SyntaxKind::GEN_KW | SyntaxKind::GLOBAL_ASM_KW
        | SyntaxKind::INCLUDE_BYTES_KW | SyntaxKind::INLATEOUT_KW | SyntaxKind::INOUT_KW | SyntaxKind::IS_KW
        | SyntaxKind::LABEL_KW | SyntaxKind::LATEOUT_KW | SyntaxKind::MACRO_RULES_KW | SyntaxKind::MAY_UNWIND_KW
        | SyntaxKind::NAKED_ASM_KW | SyntaxKind::NOMEM_KW | SyntaxKind::NORETURN_KW | SyntaxKind::NOSTACK_KW
        | SyntaxKind::NULL_KW | SyntaxKind::OFFSET_OF_KW | SyntaxKind::OPTIONS_KW | SyntaxKind::OUT_KW
        | SyntaxKind::PATTERN_TYPE_KW | SyntaxKind::PIN_KW | SyntaxKind::PRESERVES_FLAGS_KW | SyntaxKind::PURE_KW
        | SyntaxKind::RAW_KW | SyntaxKind::READONLY_KW | SyntaxKind::SAFE_KW | SyntaxKind::SYM_KW
        | SyntaxKind::TRY_KW | SyntaxKind::UNION_KW | SyntaxKind::YEET_KW | SyntaxKind::BYTE
        | SyntaxKind::BYTE_STRING | SyntaxKind::CHAR | SyntaxKind::C_STRING | SyntaxKind::FLOAT_NUMBER
        | SyntaxKind::STRING | SyntaxKind::COMMENT | SyntaxKind::ERROR | SyntaxKind::FRONTMATTER
        | SyntaxKind::IDENT | SyntaxKind::INNER_DOC_COMMENT | SyntaxKind::LIFETIME_IDENT | SyntaxKind::NEWLINE
        | SyntaxKind::OUTER_DOC_COMMENT | SyntaxKind::SHEBANG | SyntaxKind::WHITESPACE | SyntaxKind::ABI
        | SyntaxKind::ARG_LIST | SyntaxKind::ARRAY_EXPR | SyntaxKind::ARRAY_TYPE | SyntaxKind::ASM_CLOBBER_ABI
        | SyntaxKind::ASM_CONST | SyntaxKind::ASM_DIR_SPEC | SyntaxKind::ASM_EXPR | SyntaxKind::ASM_LABEL
        | SyntaxKind::ASM_OPERAND_EXPR | SyntaxKind::ASM_OPERAND_NAMED | SyntaxKind::ASM_OPTION
        | SyntaxKind::ASM_OPTIONS | SyntaxKind::ASM_REG_OPERAND | SyntaxKind::ASM_REG_SPEC | SyntaxKind::ASM_SYM
        | SyntaxKind::ASSOC_ITEM_LIST | SyntaxKind::ASSOC_TYPE_ARG | SyntaxKind::ATTR | SyntaxKind::AWAIT_EXPR
        | SyntaxKind::BECOME_EXPR | SyntaxKind::BOX_PAT | SyntaxKind::CAST_EXPR | SyntaxKind::CFG_ATOM
        | SyntaxKind::CFG_ATTR_META | SyntaxKind::CFG_COMPOSITE | SyntaxKind::CFG_META | SyntaxKind::CFG_PRED_EXPR
        | SyntaxKind::CFG_PRED_PAT | SyntaxKind::CLOSURE_EXPR | SyntaxKind::CONST | SyntaxKind::CONST_ARG
        | SyntaxKind::CONST_BLOCK_PAT | SyntaxKind::CONST_PARAM | SyntaxKind::DEREF_PAT | SyntaxKind::DOC_COMMENT
        | SyntaxKind::DYN_TRAIT_TYPE | SyntaxKind::ENUM | SyntaxKind::EXTERN_CRATE | SyntaxKind::EXTERN_ITEM_LIST
        | SyntaxKind::FIELD_EXPR | SyntaxKind::FN_PTR_TYPE | SyntaxKind::FORMAT_ARGS_ARG
        | SyntaxKind::FORMAT_ARGS_EXPR | SyntaxKind::FOR_BINDER | SyntaxKind::FOR_EXPR | SyntaxKind::FOR_TYPE
        | SyntaxKind::GENERIC_ARG_LIST | SyntaxKind::GENERIC_PARAM_LIST | SyntaxKind::GUARD_PAT
        | SyntaxKind::IDENT_PAT | SyntaxKind::IMPL_RESTRICTION | SyntaxKind::IMPL_TRAIT_TYPE
        | SyntaxKind::INCLUDE_BYTES_EXPR | SyntaxKind::INDEX_EXPR | SyntaxKind::INFER_TYPE | SyntaxKind::ITEM_LIST
        | SyntaxKind::KEY_VALUE_META | SyntaxKind::LABEL | SyntaxKind::LET_ELSE | SyntaxKind::LET_EXPR
        | SyntaxKind::LIFETIME | SyntaxKind::LIFETIME_ARG | SyntaxKind::LIFETIME_PARAM | SyntaxKind::LOOP_EXPR
        | SyntaxKind::MACRO_CALL | SyntaxKind::MACRO_DEF | SyntaxKind::MACRO_EXPR | SyntaxKind::MACRO_ITEMS
        | SyntaxKind::MACRO_PAT | SyntaxKind::MACRO_RULES | SyntaxKind::MACRO_STMTS | SyntaxKind::MACRO_TYPE
        | SyntaxKind::MATCH_ARM | SyntaxKind::MATCH_ARM_LIST | SyntaxKind::MATCH_EXPR | SyntaxKind::MATCH_GUARD
        | SyntaxKind::MODULE | SyntaxKind::MUT_RESTRICTION | SyntaxKind::NAME | SyntaxKind::NAME_REF
        | SyntaxKind::NEVER_TYPE | SyntaxKind::NOT_NULL | SyntaxKind::OFFSET_OF_EXPR | SyntaxKind::PARAM_LIST
        | SyntaxKind::PARENTHESIZED_ARG_LIST | SyntaxKind::PAREN_TYPE | SyntaxKind::PATH | SyntaxKind::PATH_META
        | SyntaxKind::PATH_PAT | SyntaxKind::PATH_SEGMENT | SyntaxKind::PTR_TYPE | SyntaxKind::RANGE_EXPR
        | SyntaxKind::RECORD_EXPR | SyntaxKind::RECORD_EXPR_FIELD | SyntaxKind::RECORD_EXPR_FIELD_LIST
        | SyntaxKind::RECORD_FIELD | SyntaxKind::RECORD_FIELD_LIST | SyntaxKind::RECORD_PAT
        | SyntaxKind::RECORD_PAT_FIELD | SyntaxKind::RECORD_PAT_FIELD_LIST | SyntaxKind::REF_EXPR
        | SyntaxKind::REF_PAT | SyntaxKind::REF_TYPE | SyntaxKind::RENAME | SyntaxKind::REST_PAT
        | SyntaxKind::RETURN_TYPE_SYNTAX | SyntaxKind::RET_TYPE | SyntaxKind::SLICE_PAT | SyntaxKind::SLICE_TYPE
        | SyntaxKind::SOURCE_FILE | SyntaxKind::STATIC | SyntaxKind::STMT_LIST | SyntaxKind::STRUCT
        | SyntaxKind::TOKEN_TREE | SyntaxKind::TOKEN_TREE_META | SyntaxKind::TRAIT
        | SyntaxKind::TRY_BLOCK_MODIFIER | SyntaxKind::TRY_EXPR | SyntaxKind::TUPLE_EXPR | SyntaxKind::TUPLE_FIELD
        | SyntaxKind::TUPLE_FIELD_LIST | SyntaxKind::TUPLE_PAT | SyntaxKind::TUPLE_STRUCT_PAT
        | SyntaxKind::TYPE_ALIAS | SyntaxKind::TYPE_ANCHOR | SyntaxKind::TYPE_ARG | SyntaxKind::TYPE_BOUND
        | SyntaxKind::TYPE_BOUND_LIST | SyntaxKind::TYPE_PARAM | SyntaxKind::UNDERSCORE_EXPR | SyntaxKind::UNION
        | SyntaxKind::UNSAFE_META | SyntaxKind::USE | SyntaxKind::USE_BOUND_GENERIC_ARGS | SyntaxKind::USE_TREE
        | SyntaxKind::USE_TREE_LIST | SyntaxKind::VARIANT | SyntaxKind::VARIANT_LIST | SyntaxKind::VISIBILITY
        | SyntaxKind::VISIBILITY_INNER | SyntaxKind::WHERE_CLAUSE | SyntaxKind::WHERE_PRED
        | SyntaxKind::WHILE_EXPR | SyntaxKind::WILDCARD_PAT | SyntaxKind::YEET_EXPR | SyntaxKind::YIELD_EXPR
        | SyntaxKind::UNWRAP_BINDER_KW | SyntaxKind::WRAP_BINDER_KW | SyntaxKind::UNSAFE_BINDER_CAST_EXPR
        | SyntaxKind::UNSAFE_BINDER_TYPE | SyntaxKind::INVARIANT_KW | SyntaxKind::SPEC_CLAUSE
        | SyntaxKind::UNIQ_KW | SyntaxKind::UNION_TYPE | SyntaxKind::RECORD_TYPE | SyntaxKind::LAZY_BODY
        | SyntaxKind::INLINE_KW | SyntaxKind::DO_EXPR | SyntaxKind::DEFER_EXPR | SyntaxKind::DEFER_KW
        | SyntaxKind::USING_CLAUSE | SyntaxKind::USING_PARAM | SyntaxKind::WITH_EXPR | SyntaxKind::WITH_BINDING
        | SyntaxKind::REGION_STMT | SyntaxKind::IN_REGION_TYPE | SyntaxKind::USING_KW | SyntaxKind::WITH_KW
        | SyntaxKind::REGION_KW | SyntaxKind::COMPTIME_KW | SyntaxKind::MACHINE_KW | SyntaxKind::STATE_KW
        | SyntaxKind::ON_KW | SyntaxKind::EFFECT_ROW | SyntaxKind::REFINED_TYPE | SyntaxKind::MACHINE_DEF
        | SyntaxKind::MACHINE_STATE | SyntaxKind::MACHINE_TRANSITION | SyntaxKind::REGEX_STRING
        | SyntaxKind::REGEX_PAT | SyntaxKind::QUESTION_COLON | SyntaxKind::PIPE_GT | SyntaxKind::BY_KW
        | SyntaxKind::ERRDEFER_KW | SyntaxKind::ERRDEFER_EXPR | SyntaxKind::IMPL_DELEGATE | SyntaxKind::F_STRING
        | SyntaxKind::SPEC_KW | SyntaxKind::PROOF_KW | SyntaxKind::GHOST_KW | SyntaxKind::__LAST)
    };
}

/// Parses a Rust primitive (or pattern/refinement-wrapped primitive) type node into `CicTy`.
fn lower_type<'a>(
    tree: &CstTree<'_, '_>,
    mut ty_node: u32,
    alloc: Alloc<'a>,
) -> Result<CicTy, Guarded<'a, CapString>> {
    // Each pattern wrapper descends to a direct child without growing the stack.
    let mut node = tree.get(ty_node).ok_or_else(|| copy_text("missing type node", alloc))?;
    while node.kind == SyntaxKind::PATTERN_TYPE {
        ty_node = tree.children(ty_node)
            .find(|&c| tree.get(c).is_some_and(|n| is_type_kind(n.kind)))
            .ok_or_else(|| copy_text("pattern type missing base type", alloc))?;
        node = tree.get(ty_node).ok_or_else(|| copy_text("missing type node", alloc))?;
    }
    match node.kind {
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
        other @ (
            SyntaxKind::PATTERN_TYPE | proof_syntax!(operators) | proof_syntax!(expressions)
            | proof_syntax!(literals) | proof_syntax!(patterns)
            | proof_syntax!(statements) | proof_syntax!(declarations) | proof_syntax!(remaining)
        ) => {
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
            | SyntaxKind::REFINED_TYPE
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
    locals: Guarded<'a, BTreeMap<&'s str, (CicExprId, CicTy)>>,
    shadowed: Scratch<'a, (&'s str, Option<(CicExprId, CicTy)>)>,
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
                let inner = self.tree.first_expr(node_id)
                    .ok_or_else(|| copy_text("empty parenthesized expression", self.alloc))?;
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
                self.lower_block_expr(node_id, allow_result, prefer_signed, depth + 1, false)
            }
            other @ (
                proof_syntax!(types) | proof_syntax!(operators) | SyntaxKind::METHOD_CALL_EXPR | SyntaxKind::CALL_EXPR
                | proof_syntax!(literals) | proof_syntax!(patterns) | proof_syntax!(statements)
                | proof_syntax!(declarations) | proof_syntax!(remaining)
            ) => Err(format_scratch(self.alloc, format_args!(
                "unsupported expression `{other:?}` in theorem/contract"
            ))),
        }
    }

    fn lower_clause(
        &mut self,
        node: u32,
        ensures: bool,
        signed: bool,
    ) -> Result<(), Guarded<'a, CapString>> {
        let mut children = self.tree.children(node);
        let keyword = children.next().and_then(|id| self.tree.get(id)).map(|n| n.kind);
        if keyword != Some(SyntaxKind::WHERE_KW) && keyword != Some(if ensures {
            SyntaxKind::ENSURES_KW
        } else {
            SyntaxKind::REQUIRES_KW
        }) {
            return Err(copy_text("unsupported predicate clause", self.alloc));
        }
        let mut found = false;
        for child in children {
            if self.tree.get(child).is_some_and(|n| n.kind == SyntaxKind::COMMA) {
                continue;
            }
            let (id, ty) = self.lower_expr(child, ensures, signed, 0)?;
            if ty != CicTy::Bool {
                return Err(copy_text("expected boolean contract predicate", self.alloc));
            }
            if ensures {
                self.cic_fn.add_ensures(id);
            } else {
                self.cic_fn.add_requires(id);
            }
            found = true;
        }
        if !found {
            return Err(copy_text("missing contract predicate", self.alloc));
        }
        Ok(())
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
        let (expr, ty) = match tok.kind {
            SyntaxKind::TRUE_KW | SyntaxKind::FALSE_KW => {
                (CicExpr::BoolLit(tok.kind == SyntaxKind::TRUE_KW), CicTy::Bool)
            }
            SyntaxKind::INT_NUMBER => {
                let (val, suffix_ty) = parse_int_literal(tok.text, self.alloc)?;
                if let Some(suffix) = suffix_ty {
                    let width = suffix.bit_width().ok_or_else(|| copy_text("invalid integer suffix", self.alloc))?;
                    if val > bv_mask_u64(if suffix.is_signed() { width - 1 } else { width }) {
                        return Err(copy_text("integer literal exceeds suffix width", self.alloc));
                    }
                }
                let ty = suffix_ty.filter(|ty| ty.is_word()).unwrap_or(
                    if prefer_signed { CicTy::Int(64) } else { CicTy::Uint(64) }
                );
                let expr = if ty.is_signed() {
                    CicExpr::IntLit(i128::from(val))
                } else {
                    CicExpr::UintLit(val)
                };
                (expr, ty)
            }
            other @ (
                proof_syntax!(types) | proof_syntax!(operators) | proof_syntax!(expressions) | proof_syntax!(patterns)
                | proof_syntax!(statements) | proof_syntax!(declarations) | proof_syntax!(remaining)
            ) => return Err(format_scratch(self.alloc, format_args!(
                "unsupported literal `{other:?}` (`{}`)", tok.text
            ))),
        };
        Ok((self.cic_fn.push_expr(expr), ty))
    }

    fn lower_path_expr(
        &mut self,
        node_id: u32,
        allow_result: bool,
    ) -> Result<(CicExprId, CicTy), Guarded<'a, CapString>> {
        let mut full = guard(CapString::new(), self.alloc);
        self.tree.collect_text(node_id, &mut full, 0);
        let name = full.0.as_str();
        if name.contains("::") {
            return Err(format_scratch(self.alloc, format_args!("unsupported path expression `{name}`")));
        }
        if let ("self", Some(binding)) = (name, self.self_binding) {
            return Ok(self.push_binding(binding));
        }
        // Check innermost local binding first (returns existing DAG CicExprId directly).
        if let Some(&binding) = self.locals.0.get(name) {
            return Ok(binding);
        }
        if allow_result && self.ret_name == Some(name) {
            let id = self.cic_fn.push_expr(CicExpr::Result);
            return Ok((id, self.ret_ty));
        }
        let pos = self.params.partition_point(|entry| entry.0 < name);
        if let Some(&(_, idx, ty)) = self.params.get(pos).filter(|entry| entry.0 == name) {
            return Ok(self.push_binding(SelfBinding::Param(idx, ty)));
        }
        Err(format_scratch(self.alloc, format_args!("unresolved identifier `{name}` in theorem/contract")))
    }

    fn push_binding(&mut self, binding: SelfBinding) -> (CicExprId, CicTy) {
        match binding {
            SelfBinding::Param(idx, ty) => (self.cic_fn.push_expr(CicExpr::Param(idx)), ty),
            SelfBinding::Result(ty) => (self.cic_fn.push_expr(CicExpr::Result), ty),
        }
    }

    fn lower_prefix_expr(
        &mut self,
        node_id: u32,
        allow_result: bool,
        prefer_signed: bool,
        depth: u32,
    ) -> Result<(CicExprId, CicTy), Guarded<'a, CapString>> {
        let mut operator = None;
        let mut operand = None;
        for c in self.tree.children(node_id) {
            let Some(n) = self.tree.get(c) else { continue };
            if operator.is_none()
                && matches!(
                    n.kind,
                    SyntaxKind::BANG | SyntaxKind::MINUS | SyntaxKind::STAR | SyntaxKind::AMP
                )
            {
                operator = Some(n.kind);
            } else if is_expr_kind(n.kind) {
                operand = Some(c);
            }
        }
        let op_kind = operator.ok_or_else(|| {
            copy_text("unsupported prefix operator in theorem/contract", self.alloc)
        })?;
        let arg_node = operand.ok_or_else(|| {
            copy_text("missing operand in prefix expression", self.alloc)
        })?;

        // Special-case negative integer literal `-42` directly into `CicExpr::IntLit(-42)`.
        if let Some(tok) = self.tree.get(arg_node)
            .filter(|_| op_kind == SyntaxKind::MINUS)
            .filter(|n| n.kind == SyntaxKind::LITERAL)
            .and_then(|_| self.tree.children(arg_node).next())
            .and_then(|id| self.tree.get(id))
            .filter(|tok| tok.kind == SyntaxKind::INT_NUMBER)
        {
            let (val, suffix_ty) = parse_int_literal(tok.text, self.alloc)?;
            let ty = suffix_ty.unwrap_or(CicTy::Int(64));
            if !ty.is_signed() || val > 1u64 << (ty.bit_width().unwrap_or(64) - 1) {
                return Err(copy_text("invalid or overflowing negative literal", self.alloc));
            }
            let id = self.cic_fn.push_expr(CicExpr::IntLit(-i128::from(val)));
            return Ok((id, ty));
        }

        let (arg, arg_ty) = self.lower_expr(
            arg_node, allow_result, op_kind == SyntaxKind::MINUS || prefer_signed, depth + 1,
        )?;
        let op = match op_kind {
            SyntaxKind::BANG if arg_ty == CicTy::Bool => CicUnOp::Not,
            SyntaxKind::BANG => CicUnOp::BitNot,
            SyntaxKind::MINUS => CicUnOp::Neg,
            other @ (
                proof_syntax!(types) | SyntaxKind::PLUS | SyntaxKind::STAR | SyntaxKind::SLASH | SyntaxKind::PERCENT
                | SyntaxKind::AMP | SyntaxKind::PIPE | SyntaxKind::CARET | SyntaxKind::SHL | SyntaxKind::SHR
                | SyntaxKind::EQ2 | SyntaxKind::NEQ | SyntaxKind::L_ANGLE | SyntaxKind::LTEQ | SyntaxKind::R_ANGLE
                | SyntaxKind::GTEQ | SyntaxKind::AMP2 | SyntaxKind::PIPE2 | proof_syntax!(expressions)
                | proof_syntax!(literals) | proof_syntax!(patterns) | proof_syntax!(statements)
                | proof_syntax!(declarations) | proof_syntax!(remaining)
            ) => return Err(format_scratch(self.alloc, format_args!("unsupported unary operator `{other:?}`"))),
        };
        Ok((self.cic_fn.push_expr(CicExpr::UnOp { op, arg }), arg_ty))
    }

    fn lower_bin_expr(
        &mut self,
        node_id: u32,
        allow_result: bool,
        prefer_signed: bool,
        depth: u32,
    ) -> Result<(CicExprId, CicTy), Guarded<'a, CapString>> {
        let mut left = None;
        let mut right = None;
        let mut op_tok = None;
        for c in self.tree.children(node_id) {
            let Some(n) = self.tree.get(c) else { continue };
            if is_expr_kind(n.kind) {
                if left.is_none() {
                    left = Some(c);
                } else {
                    right = Some(c);
                }
            } else if op_tok.is_none() && !n.text.is_empty() {
                op_tok = Some((n.kind, n.text));
            }
        }
        let (Some(lhs_node), Some((op_kind, op_text)), Some(rhs_node)) = (left, op_tok, right) else {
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
            proof_syntax!(types) | SyntaxKind::BANG | proof_syntax!(expressions) | proof_syntax!(literals)
            | proof_syntax!(patterns) | proof_syntax!(statements) | proof_syntax!(declarations)
            | proof_syntax!(remaining) => {
                return Err(format_scratch(self.alloc, format_args!("unsupported binary operator `{op_text}`")));
            }
        };

        // Propagate signedness from non-literal operand to unsuffixed literal sibling.
        let rhs_first = self.tree.get(lhs_node).is_some_and(|n| n.kind == SyntaxKind::LITERAL)
            && !self.tree.get(rhs_node).is_some_and(|n| n.kind == SyntaxKind::LITERAL);
        let (first, second) = if rhs_first { (rhs_node, lhs_node) } else { (lhs_node, rhs_node) };
        let first_value = self.lower_expr(first, allow_result, prefer_signed, depth + 1)?;
        // Only a left non-word operand passes through the caller's default.
        let signed_hint = if rhs_first || first_value.1.is_word() {
            first_value.1.is_signed()
        } else {
            prefer_signed
        };
        let second_value = self.lower_expr(second, allow_result, signed_hint, depth + 1)?;
        let ((lhs, lhs_ty), (rhs, rhs_ty)) = if rhs_first {
            (second_value, first_value)
        } else {
            (first_value, second_value)
        };
        let result_ty = if op.returns_bool() {
            CicTy::Bool
        } else if lhs_ty.is_word() {
            lhs_ty
        } else {
            rhs_ty
        };
        Ok((self.push_binary(op, lhs, rhs), result_ty))
    }

    fn push_binary(&mut self, op: CicBinOp, lhs: CicExprId, rhs: CicExprId) -> CicExprId {
        self.cic_fn.push_expr(CicExpr::BinOp { op, lhs, rhs })
    }

    fn lower_if_expr(
        &mut self,
        node_id: u32,
        allow_result: bool,
        prefer_signed: bool,
        depth: u32,
    ) -> Result<(CicExprId, CicTy), Guarded<'a, CapString>> {
        let mut children = self.tree.children(node_id)
            .filter(|&c| self.tree.get(c).is_some_and(|n| is_expr_kind(n.kind)));
        let (Some(test), Some(yes), Some(no), None) =
            (children.next(), children.next(), children.next(), children.next())
        else {
            return Err(copy_text("`if` expression without `else` branch is unsupported in theorem/contract", self.alloc));
        };
        let (cond, cond_ty) = self.lower_expr(test, allow_result, self.default_signed, depth + 1)?;
        if cond_ty != CicTy::Bool {
            return Err(copy_text("expected boolean condition", self.alloc));
        }
        let (then_val, then_ty) = self.lower_expr(yes, allow_result, prefer_signed, depth + 1)?;
        let (else_val, _) = self.lower_expr(no, allow_result, prefer_signed, depth + 1)?;
        let id = self.cic_fn.push_expr(CicExpr::Select { cond, then_val, else_val });
        Ok((id, then_ty))
    }

    fn lower_block_expr(
        &mut self,
        node_id: u32,
        allow_result: bool,
        prefer_signed: bool,
        depth: u32,
        function_body: bool,
    ) -> Result<(CicExprId, CicTy), Guarded<'a, CapString>> {
        for c in self.tree.children(node_id) {
            let Some(n) = self.tree.get(c) else { continue };
            if matches!(
                n.kind,
                SyntaxKind::UNSAFE_KW | SyntaxKind::ASYNC_KW | SyntaxKind::CONST_KW | SyntaxKind::GEN_KW
            ) {
                return Err(format_scratch(self.alloc, format_args!(
                    "unsupported `{}` block in theorem/contract", n.text
                )));
            }
        }
        let stmt_list = self
            .tree
            .first_child_of_kind(node_id, SyntaxKind::STMT_LIST)
            .ok_or_else(|| copy_text("block missing statement list", self.alloc))?;

        let saved = self.shadowed.len();
        let result = self.lower_statements(stmt_list, allow_result, prefer_signed, depth + 1, function_body);
        // Unwind every binding, including repeated lets and partially lowered blocks.
        for &(name, previous) in self.shadowed.as_slice().iter().skip(saved).rev() {
            with alloc = self.alloc {
                if let Some(binding) = previous {
                    let _ = self.locals.0.insert(name, binding);
                } else {
                    let _ = self.locals.0.remove(name);
                }
            };
        }
        self.shadowed.truncate(saved);
        result
    }

    fn lower_statements(
        &mut self,
        stmt_list: u32,
        allow_result: bool,
        prefer_signed: bool,
        depth: u32,
        function_body: bool,
    ) -> Result<(CicExprId, CicTy), Guarded<'a, CapString>> {
        let mut tail = None;
        let mut evaluated = None;
        for c in self.tree.children(stmt_list) {
            let Some(n) = self.tree.get(c) else { continue };
            let expr = match n.kind {
                SyntaxKind::L_CURLY | SyntaxKind::R_CURLY | SyntaxKind::SEMICOLON => continue,
                SyntaxKind::LET_STMT => {
                    let init = self.lower_let_stmt(c, allow_result, depth)?;
                    // CIC has no sequencing node. For bool and integer values,
                    // reflexive equality evaluates the initializer and then
                    // yields true. Keep it at this block's entry path even for
                    // discarded, shadowed or only conditionally used bindings.
                    let strict = self.push_binary(CicBinOp::Eq, init, init);
                    evaluated = Some(match evaluated {
                        Some(prev) => self.push_binary(CicBinOp::BitAnd, prev, strict),
                        None => strict,
                    });
                    continue;
                }
                // Only a return statement may stand in for a tail expression.
                SyntaxKind::EXPR_STMT => self.tree.first_child_of_kind(c, SyntaxKind::RETURN_EXPR)
                    .ok_or_else(|| copy_text("unsupported statement expression in theorem/contract block", self.alloc))?,
                kind if is_expr_kind(kind) => c,
                other @ (
                    proof_syntax!(types) | proof_syntax!(operators) | proof_syntax!(expressions)
                    | proof_syntax!(literals) | proof_syntax!(patterns) | SyntaxKind::RETURN_EXPR
                    | SyntaxKind::BREAK_EXPR | SyntaxKind::CONTINUE_EXPR | SyntaxKind::EQ | proof_syntax!(declarations)
                    | proof_syntax!(remaining)
                ) => return Err(format_scratch(self.alloc, format_args!(
                    "unsupported item/statement `{other:?}` in block"
                ))),
            };
            // A direct return ends the function. Nested returns require control-flow
            // lowering and are refused by lower_expr instead of treated as values.
            if function_body && self.tree.get(expr).is_some_and(|n| n.kind == SyntaxKind::RETURN_EXPR) {
                let value = self.tree.first_expr(expr).ok_or_else(|| {
                    copy_text("bare `return` without value is unsupported in theorem/contract", self.alloc)
                })?;
                tail = Some(self.lower_expr(value, allow_result, prefer_signed, depth + 1)?);
                break;
            }
            tail = Some(self.lower_expr(expr, allow_result, prefer_signed, depth)?);
        }
        let (value, ty) = tail.ok_or_else(|| {
            copy_text("function/block body has no return expression", self.alloc)
        })?;
        let Some(cond) = evaluated else { return Ok((value, ty)) };
        let otherwise = match ty {
            CicTy::Bool => CicExpr::BoolLit(false),
            CicTy::Uint(_) => CicExpr::UintLit(0),
            CicTy::Int(_) => CicExpr::IntLit(0),
            CicTy::Nat | CicTy::Unit => return Err(copy_text(
                "unsupported block result type after let binding", self.alloc,
            )),
        };
        let else_val = self.cic_fn.push_expr(otherwise);
        let id = self.cic_fn.push_expr(CicExpr::Select { cond, then_val: value, else_val });
        Ok((id, ty))
    }

    fn lower_let_stmt(
        &mut self,
        let_node: u32,
        allow_result: bool,
        depth: u32,
    ) -> Result<CicExprId, Guarded<'a, CapString>> {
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
                    if kind == SyntaxKind::PATTERN_TYPE {
                        return Err(copy_text("unsupported refined let binding", self.alloc));
                    }
                    annotated_ty = Some(lower_type(self.tree, c, self.alloc)?);
                }
                kind if saw_eq && is_expr_kind(kind) => {
                    init_node = Some(c);
                }
                proof_syntax!(types) | proof_syntax!(operators) | proof_syntax!(expressions)
                | proof_syntax!(literals) | proof_syntax!(patterns) | SyntaxKind::RETURN_EXPR
                | SyntaxKind::BREAK_EXPR | SyntaxKind::CONTINUE_EXPR | SyntaxKind::EXPR_STMT | SyntaxKind::LET_STMT
                | SyntaxKind::L_CURLY | SyntaxKind::R_CURLY | SyntaxKind::SEMICOLON | proof_syntax!(declarations)
                | proof_syntax!(remaining) => {}
            }
        }

        let name = binding_name.ok_or_else(|| {
            copy_text("unsupported `let` pattern in theorem/contract (expected identifier)", self.alloc)
        })?;
        let init = init_node.ok_or_else(|| {
            copy_text("uninitialized `let` binding is unsupported in theorem/contract", self.alloc)
        })?;
        let prefer_signed = annotated_ty.filter(|ty| ty.is_word())
            .map_or(self.default_signed, CicTy::is_signed);
        let first_expr = self.cic_fn.exprs.len();
        let (init_id, inferred_ty) =
            self.lower_expr(init, allow_result, prefer_signed, depth + 1)?;
        // CIC literals carry signedness but no width. A let annotation or
        // literal suffix is lost before the strict initializer check. Reject
        // arithmetic without a typed operand instead of evaluating it at 64 bits.
        for &expr in self.cic_fn.exprs.as_slice().iter().skip(first_expr) {
            let operands = match expr {
                CicExpr::BinOp { op: CicBinOp::Shl | CicBinOp::Shr, lhs, .. }
                | CicExpr::UnOp { op: CicUnOp::Neg | CicUnOp::BitNot, arg: lhs } => (lhs, lhs),
                CicExpr::BinOp { op, lhs, rhs } if !op.returns_bool() => (lhs, rhs),
                CicExpr::BinOp { .. } | CicExpr::UnOp { op: CicUnOp::Not, .. }
                | CicExpr::Select { .. } | CicExpr::Param(_) | CicExpr::Result
                | CicExpr::BoolLit(_) | CicExpr::IntLit(_) | CicExpr::UintLit(_)
                | CicExpr::Trap | CicExpr::Ub => continue,
            };
            if self.untyped_integer(operands.0) && self.untyped_integer(operands.1) {
                return Err(copy_text(
                    "cannot preserve integer width in literal-only let initializer arithmetic",
                    self.alloc,
                ));
            }
        }
        let ty = annotated_ty.unwrap_or(inferred_ty);
        if self.untyped_integer(init_id) {
            let fits = if let (CicTy::Uint(w), Some(CicExpr::UintLit(n))) = (ty, self.cic_fn.expr(init_id)) {
                n <= bv_mask_u64(w)
            } else if let (CicTy::Int(w), Some(CicExpr::IntLit(n))) = (ty, self.cic_fn.expr(init_id)) {
                n >= min_signed_i128(w) && n <= max_signed_i128(w)
            } else {
                false
            };
            if !fits {
                return Err(copy_text("cannot preserve integer let type", self.alloc));
            }
        } else if ty != inferred_ty && (!ty.is_word() || !inferred_ty.is_word()) {
            return Err(copy_text("incompatible let binding type", self.alloc));
        }
        if name != "_" {
            with alloc = self.alloc {
                let previous = self.locals.0.insert(name, (init_id, ty));
                self.shadowed.push((name, previous));
            };
        }
        Ok(init_id)
    }

    fn untyped_integer(&self, mut id: CicExprId) -> bool {
        // Select infers width from the first nonliteral arm, like the BV lowerer.
        for _ in 0..MAX_EXPR_DEPTH {
            match self.cic_fn.expr(id) {
                Some(CicExpr::IntLit(_) | CicExpr::UintLit(_)) => return true,
                Some(CicExpr::Select { then_val, else_val, .. }) => {
                    id = if matches!(self.cic_fn.expr(then_val), Some(CicExpr::IntLit(_) | CicExpr::UintLit(_))) {
                        else_val
                    } else {
                        then_val
                    };
                }
                Some(CicExpr::Param(_) | CicExpr::Result | CicExpr::BoolLit(_)
                    | CicExpr::BinOp { .. } | CicExpr::UnOp { .. }) => return false,
                Some(CicExpr::Trap | CicExpr::Ub) | None => return true,
            }
        }
        true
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
            return Err(copy_text("missing pattern type node", self.alloc));
        };
        if node.kind != SyntaxKind::PATTERN_TYPE {
            return Ok(None);
        }
        let target_ty = match binding {
            SelfBinding::Param(_, ty) | SelfBinding::Result(ty) => ty,
        };
        let prefer_signed = target_ty.is_signed();

        let mut saw_is = false;
        let mut saw_where = false;

        for c in self.tree.children(pat_ty_node) {
            let Some(n) = self.tree.get(c) else { continue };
            if !saw_is {
                if n.kind == SyntaxKind::PATTERN_TYPE {
                    return Err(copy_text("unsupported nested pattern refinement", self.alloc));
                }
                saw_is = n.kind == SyntaxKind::IS_KW;
                continue;
            }
            if n.kind == SyntaxKind::WHERE_KW {
                saw_where = true;
                continue;
            }
            if saw_where && is_expr_kind(n.kind) {
                let prev_self = self.self_binding.replace(binding);
                let res = self.lower_expr(c, allow_result, prefer_signed, 0);
                self.self_binding = prev_self;
                let (id, ty) = res?;
                if ty != CicTy::Bool {
                    return Err(copy_text("expected boolean pattern refinement", self.alloc));
                }
                return Ok(Some(id));
            }
            if !saw_where && Self::is_refinement_pattern(n.kind) {
                let (target, _) = self.push_binding(binding);
                return self.lower_pat_pred(c, target, prefer_signed, 0).map(Some);
            }
        }
        Err(copy_text("unsupported or missing pattern type predicate", self.alloc))
    }

    fn is_refinement_pattern(kind: SyntaxKind) -> bool {
        matches!(kind, SyntaxKind::RANGE_PAT | SyntaxKind::LITERAL_PAT | SyntaxKind::OR_PAT | SyntaxKind::PAREN_PAT)
    }

    fn lower_lit_pat_expr(
        &mut self,
        pat_node: u32,
        prefer_signed: bool,
    ) -> Result<CicExprId, Guarded<'a, CapString>> {
        let mut negated = false;
        let mut literal = None;
        for c in self.tree.children(pat_node) {
            let Some(n) = self.tree.get(c) else { continue };
            if n.kind == SyntaxKind::MINUS {
                negated = true;
            } else if n.kind == SyntaxKind::LITERAL {
                literal = Some(c);
            }
        }
        let lit_node = literal.ok_or_else(|| {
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
            SyntaxKind::PAREN_PAT | SyntaxKind::OR_PAT => {
                let paren = node.kind == SyntaxKind::PAREN_PAT;
                let mut acc = None;
                for c in self.tree.children(pat_node) {
                    if self.tree.get(c).is_some_and(|n| matches!(
                        n.kind, SyntaxKind::L_PAREN | SyntaxKind::R_PAREN | SyntaxKind::PIPE
                    )) {
                        continue;
                    }
                    if paren && acc.is_some() {
                        return Err(copy_text("multiple predicates in parenthesized pattern", self.alloc));
                    }
                    let pred = self.lower_pat_pred(c, target, prefer_signed, depth + 1)?;
                    acc = Some(match acc {
                        Some(prev) => self.push_binary(CicBinOp::Or, prev, pred),
                        None => pred,
                    });
                }
                acc.ok_or_else(|| {
                    let message = if paren {
                        "empty parenthesized pattern type"
                    } else {
                        "empty or-pattern in pattern type"
                    };
                    copy_text(message, self.alloc)
                })
            }
            SyntaxKind::LITERAL_PAT => {
                let lit = self.lower_lit_pat_expr(pat_node, prefer_signed)?;
                Ok(self.push_binary(CicBinOp::Eq, target, lit))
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
                        SyntaxKind::LITERAL_PAT if op_kind.is_none() => lo_node = Some(c),
                        SyntaxKind::LITERAL_PAT => hi_node = Some(c),
                        proof_syntax!(types) | proof_syntax!(operators) | proof_syntax!(expressions)
                        | proof_syntax!(literals) | SyntaxKind::PAREN_PAT | SyntaxKind::OR_PAT
                        | SyntaxKind::RANGE_PAT | proof_syntax!(statements) | proof_syntax!(declarations)
                        | proof_syntax!(remaining) => return Err(copy_text(
                            "unsupported range endpoint in pattern type", self.alloc,
                        )),
                    }
                }
                let upper = if op_kind == Some(SyntaxKind::DOT2) { CicBinOp::Lt } else { CicBinOp::Le };
                let mut acc = None;
                for (bound, cmp) in [(lo_node, CicBinOp::Ge), (hi_node, upper)] {
                    let Some(bound_node) = bound else { continue };
                    let lit = self.lower_lit_pat_expr(bound_node, prefer_signed)?;
                    let pred = self.push_binary(cmp, target, lit);
                    acc = Some(match acc {
                        Some(prev) => self.push_binary(CicBinOp::And, prev, pred),
                        None => pred,
                    });
                }
                acc.ok_or_else(|| copy_text("empty range pattern in pattern type", self.alloc))
            }
            other @ (
                proof_syntax!(types) | proof_syntax!(operators) | proof_syntax!(expressions) | proof_syntax!(literals)
                | SyntaxKind::DOT2 | SyntaxKind::DOT2EQ | SyntaxKind::DOT3 | proof_syntax!(statements)
                | proof_syntax!(declarations) | proof_syntax!(remaining)
            ) => Err(format_scratch(self.alloc, format_args!(
                "unsupported pattern `{other:?}` in pattern type"
            ))),
        }
    }
}

/// Parses a Rust integer literal (`42`, `1_000u32`, `0xff`, `0b1010`, `0o77`) into `(u64, Option<CicTy>)`.
fn parse_int_literal<'a>(raw: &str, alloc: Alloc<'a>) -> Result<(u64, Option<CicTy>), Guarded<'a, CapString>> {
    let mut digits = raw;
    let mut suffix_ty = None;
    for &(suf, ty) in SUFFIXES {
        if let Some(prefix) = raw.strip_suffix(suf).filter(|prefix| !prefix.is_empty()) {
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

    if ret_node_opt.is_some() && ret_ty_node_opt.is_none() {
        return (kind, Err(copy_text("missing or unsupported return type", alloc)));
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
                proof_syntax!(types) | proof_syntax!(operators) | proof_syntax!(expressions)
                | proof_syntax!(literals) | proof_syntax!(patterns) | proof_syntax!(statements)
                | SyntaxKind::REQUIRES_KW | SyntaxKind::ENSURES_KW | SyntaxKind::RECOMMENDS_KW
                | SyntaxKind::DECREASES_KW | SyntaxKind::EXTERN_BLOCK | SyntaxKind::IMPL | SyntaxKind::FN
                | proof_syntax!(remaining) => {}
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

    params.sort_unstable_by_key(|&(name, idx, _)| (name, idx));
    if params.as_slice().windows(2).any(|pair| {
        matches!(pair, [left, right] if left.0 != "_" && left.0 == right.0)
    })
        || params.as_slice().iter().any(|entry| Some(entry.0) == ret_name)
    {
        return (kind, Err(copy_text("ambiguous parameter or result binding", alloc)));
    }
    let mut lowerer = ExprLowerer {
        tree,
        cic_fn,
        params,
        locals: guard(BTreeMap::new(), alloc),
        shadowed: with alloc = alloc { Scratch::new() },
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
            if let Err(reason) = lowerer.lower_clause(pc, false, p_signed) {
                return (kind, Err(reason));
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
            if let Err(reason) = lowerer.lower_clause(rc, true, r_signed) {
                return (kind, Err(reason));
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
        let keyword = tree.children(c).next().and_then(|id| tree.get(id)).map(|n| n.kind);
        let ensures = keyword == Some(SyntaxKind::ENSURES_KW);
        if !ensures && keyword != Some(SyntaxKind::REQUIRES_KW) {
            return (kind, Err(copy_text("unsupported or missing contract keyword", alloc)));
        }
        if let Err(reason) = lowerer.lower_clause(c, ensures, default_signed) {
            return (kind, Err(reason));
        }
    }

    // 4. Lower function body (`BLOCK_EXPR`) or synthesize dummy body.
    if skip_body {
        let dummy = match ret_ty {
            CicTy::Bool => lowerer.cic_fn.push_expr(CicExpr::BoolLit(false)),
            CicTy::Int(_) => lowerer.cic_fn.push_expr(CicExpr::IntLit(0)),
            CicTy::Uint(_) | CicTy::Nat | CicTy::Unit => lowerer.cic_fn.push_expr(CicExpr::UintLit(0)),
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
        CicTy::Bool | CicTy::Nat | CicTy::Unit => default_signed,
    };
    let (body_id, _) = match lowerer.lower_block_expr(body_node, false, body_signed, 1, true) {
        Ok(res) => res,
        Err(reason) => return (kind, Err(reason)),
    };
    lowerer.cic_fn.set_body(body_id);

    (kind, Ok(lowerer.cic_fn))
}

/// Returns `true` if `node` (inside a function body, excluding nested `FN` items) contains any
/// potentially overflowing arithmetic, including unary negation and shifts.
fn body_has_arith_ops(tree: &CstTree<'_, '_>, node: u32, depth: u32) -> bool {
    if depth >= MAX_EXPR_DEPTH {
        return true;
    }
    let Some(n) = tree.get(node) else {
        return false;
    };
    if n.kind == SyntaxKind::FN {
        return false;
    }
    if matches!(n.kind, SyntaxKind::BIN_EXPR | SyntaxKind::PREFIX_EXPR) {
        for c in tree.children(node) {
            let Some(ch) = tree.get(c) else { return true };
            if ch.kind == SyntaxKind::MINUS || (n.kind == SyntaxKind::BIN_EXPR && matches!(
                ch.kind,
                SyntaxKind::PLUS | SyntaxKind::STAR | SyntaxKind::SLASH | SyntaxKind::PERCENT
                | SyntaxKind::SHL | SyntaxKind::SHR
            )) {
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
    // callee_index returns the first match so discharge can detect ambiguous names.
    out.sort_unstable_by_key(|entry| entry.name);
    out
}

fn callee_index(callees: &[UnsafeCalleeEntry<'_, '_>], name: &str) -> Option<usize> {
    let index = callees.partition_point(|entry| entry.name < name);
    (callees.get(index)?.name == name).then_some(index)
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
    Unsupported(&'static str),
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

/// A direct `return`, `break` or `continue` allows an enclosing `if cond { ... }` to contribute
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
                // Local macros can shadow the standard diverging macros.
                // Without expansion the spelling alone never establishes divergence.
            }
            proof_syntax!(types) | proof_syntax!(operators) | proof_syntax!(expressions) | proof_syntax!(literals)
            | proof_syntax!(patterns) | SyntaxKind::LET_STMT | SyntaxKind::L_CURLY | SyntaxKind::R_CURLY
            | SyntaxKind::SEMICOLON | SyntaxKind::EQ | proof_syntax!(declarations) | proof_syntax!(remaining) => {}
        }
    }
    false
}

/// Collects direct expression arguments from an `ARG_LIST` node.
fn collect_arg_slices<'s, 'a>(
    tree: &CstTree<'s, 'a>,
    call_or_method: u32,
    alloc: Alloc<'a>,
) -> Result<Scratch<'a, &'s str>, &'static str> {
    let mut args: Scratch<'a, &'s str> = with alloc = alloc { Scratch::new() };
    let Some(arg_list) = tree.first_child_of_kind(call_or_method, SyntaxKind::ARG_LIST) else {
        return Err("missing unsafe call argument list");
    };
    for c in tree.children(arg_list) {
        let kind = tree.get(c).ok_or("missing unsafe argument node")?.kind;
        if matches!(kind, SyntaxKind::L_PAREN | SyntaxKind::R_PAREN | SyntaxKind::COMMA) {
            continue;
        }
        let s = node_source(tree, c);
        if !is_expr_kind(kind) || s.is_empty() {
            return Err("unsupported unsafe call argument");
        }
        with alloc = alloc { args.push(s) };
    }
    Ok(args)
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

/// The slice access already accounts for dereferencing the returned reference.
fn is_safe_ref_returning_expr(
    tree: &CstTree<'_, '_>,
    mut expr_node: u32,
) -> bool {
    while tree.get(expr_node).is_some_and(|nd| nd.kind == SyntaxKind::PAREN_EXPR) {
        let Some(inner) = tree.first_expr(expr_node) else { return false };
        expr_node = inner;
    }
    // A callee precondition says nothing about the validity of a returned raw pointer.
    if !tree.get(expr_node).is_some_and(|nd| nd.kind == SyntaxKind::METHOD_CALL_EXPR) {
        return false;
    }
    let method = tree.first_child_of_kind(expr_node, SyntaxKind::NAME_REF)
        .and_then(|nr| tree.find_token(nr, SyntaxKind::IDENT, 0));
    matches!(method, Some("get_unchecked" | "get_unchecked_mut"))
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
) -> Result<(), &'static str> {
    if depth >= MAX_EXPR_DEPTH {
        return Err("unsafe operation extraction exceeded the expression depth limit");
    }
    let nd = tree.get(node).ok_or("missing syntax node during unsafe operation extraction")?;
    if nd.kind == SyntaxKind::FN {
        return Ok(());
    }
    let span_offset = nd.start.saturating_sub(fn_start);

    if matches!(nd.kind, SyntaxKind::MACRO_CALL | SyntaxKind::ASM_EXPR | SyntaxKind::FIELD_EXPR)
        || (nd.kind == SyntaxKind::BIN_EXPR && tree.first_child_of_kind(node, SyntaxKind::EQ).is_some())
    {
        with alloc = alloc { out.push(ExtractedUnsafeOp::Unsupported("unsupported macro, assembly, field access or assignment in unsafe block")) };
    }
    match nd.kind {
        SyntaxKind::CALL_EXPR => {
            if let Some(callee_expr) = tree.first_expr(node)
            {
                let callee_raw = node_source(tree, callee_expr);
                let callee_seg = last_path_segment(callee_raw);
                let args = collect_arg_slices(tree, node, alloc)?;

                let local = callee_index(callees, callee_seg);
                if local.is_none() {
                    let arity = match callee_seg {
                        "unreachable_unchecked" => 0,
                        "transmute" | "assume" | "read" | "read_unaligned" | "read_volatile"
                        | "from_ref" | "from_mut" | "get" => 1,
                        "from_ptr" if callee_raw.contains("Atomic") => 1,
                        "from" if callee_raw.ends_with("NonNull::from") => 1,
                        "from_raw_parts" | "from_raw_parts_mut" | "write" | "write_unaligned"
                        | "write_volatile" => 2,
                        "copy" | "copy_nonoverlapping" => 3,
                        _ => usize::MAX,
                    };
                    if args.len() != arity {
                        with alloc = alloc { out.push(ExtractedUnsafeOp::Unsupported("unknown or malformed call inside unsafe block")) };
                    }
                }
                if let Some(callee_idx) = local {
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
                                needs_valid_bits: !is_write && !is_copy,
                                needs_no_mut_alias: is_write || is_copy,
                                span_offset,
                            })
                        };
                    }
                }
            } else {
                return Err("missing callee in unsafe block");
            }
        }
        SyntaxKind::METHOD_CALL_EXPR => {
            let recv_expr = tree.first_expr(node)
                .map(|c| node_source(tree, c))
                .unwrap_or("");
            let method = tree
                .first_child_of_kind(node, SyntaxKind::NAME_REF)
                .and_then(|nr| tree.find_token(nr, SyntaxKind::IDENT, 0))
                .unwrap_or("");
            let args = collect_arg_slices(tree, node, alloc)?;

            let arity = match method {
                "read" | "read_unaligned" | "read_volatile" | "as_ref" | "as_mut"
                | "get" | "as_ptr" | "as_mut_ptr" | "len" | "is_null" | "is_aligned" => 0,
                "get_unchecked" | "get_unchecked_mut" | "write" | "write_unaligned"
                | "write_volatile" | "add" | "offset" | "sub" => 1,
                "copy_to" | "copy_to_nonoverlapping" | "copy_from" | "copy_from_nonoverlapping" => 2,
                _ => usize::MAX,
            };
            if recv_expr.is_empty() || args.len() != arity {
                with alloc = alloc { out.push(ExtractedUnsafeOp::Unsupported("unknown or malformed method inside unsafe block")) };
            }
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
                                needs_valid_bits: true,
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
                                needs_no_mut_alias: true,
                                span_offset,
                            })
                        };
                    }
                    _ => {}
                }
            }
        }
        SyntaxKind::PREFIX_EXPR => {
            if let Some(inner) = tree.first_expr(node).filter(|&inner| {
                tree.first_child_of_kind(node, SyntaxKind::STAR).is_some()
                    && !is_safe_ref_returning_expr(tree, inner)
            })
            {
                let ptr_expr = node_source(tree, inner);
                if !ptr_expr.is_empty() {
                    with alloc = alloc {
                        out.push(ExtractedUnsafeOp::RawDeref { ptr_expr, span_offset })
                    };
                }
            }
        }
        proof_syntax!(types) | proof_syntax!(operators) | SyntaxKind::PAREN_EXPR | SyntaxKind::LITERAL
        | SyntaxKind::PATH_EXPR | SyntaxKind::BIN_EXPR | SyntaxKind::IF_EXPR | SyntaxKind::BLOCK_EXPR
        | proof_syntax!(literals) | proof_syntax!(patterns) | proof_syntax!(statements)
        | proof_syntax!(declarations) | proof_syntax!(remaining) => {}
    }

    for c in tree.children(node) {
        if tree.get(c).is_some_and(|child| child.kind == SyntaxKind::BLOCK_EXPR)
            && tree.first_child_of_kind(c, SyntaxKind::UNSAFE_KW).is_some()
        {
            with alloc = alloc { out.push(ExtractedUnsafeOp::Unsupported("nested unsafe block")) };
        }
        extract_unsafe_ops_rec(tree, c, fn_start, callees, depth + 1, alloc, out)?;
    }
    Ok(())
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
) -> Result<(), &'static str> {
    let n = tree.get(node).ok_or("missing syntax node during unsafe block discovery")?;
    if n.kind == SyntaxKind::FN {
        return Ok(());
    }
    if depth >= MAX_EXPR_DEPTH {
        // Nodes are stored in preorder. A complete scan of this subtree can
        // rule out an unsafe block without descending further on the stack.
        let start = usize::try_from(node).map_err(|_| "invalid unsafe subtree index")?;
        let tail = tree.nodes.as_slice().get(start..).ok_or("missing unsafe subtree")?;
        if tail.iter().take_while(|child| child.start < n.end).any(|child| child.kind == SyntaxKind::UNSAFE_KW) {
            return Err("unsafe block discovery exceeded the expression depth limit");
        }
        return Ok(());
    }

    // Track `if cond { ... } else { ... }` branch conditions cleanly.
    if n.kind == SyntaxKind::IF_EXPR {
        let mut exprs = tree.children(node)
            .filter(|&c| matches!(tree.get(c), Some(ch) if is_expr_kind(ch.kind)));
        if let (Some(cond), Some(then_branch)) = (exprs.next(), exprs.next()) {
            let else_branch = exprs.next();
            if exprs.next().is_some() {
                return Err("unexpected extra expression in unsafe branch discovery");
            }
            let cond_src = node_source(tree, cond);
            collect_unsafe_blocks_rec(
                tree, cond, Some(node), fn_start, callees, guards, locals, depth + 1, alloc, out,
            )?;
            let saved_g = guards.len();
            if !cond_src.is_empty() {
                with alloc = alloc { guards.push(PathGuard { cond_src, negated: false }) };
            }
            collect_unsafe_blocks_rec(
                tree, then_branch, Some(node), fn_start, callees, guards, locals, depth + 1, alloc, out,
            )?;
            guards.truncate(saved_g);
            if let Some(otherwise) = else_branch {
                let saved_else = guards.len();
                if !cond_src.is_empty() {
                    with alloc = alloc { guards.push(PathGuard { cond_src, negated: true }) };
                }
                collect_unsafe_blocks_rec(
                    tree, otherwise, Some(node), fn_start, callees, guards, locals, depth + 1, alloc, out,
                )?;
                guards.truncate(saved_else);
            }
            return Ok(());
        }
    }

    if n.kind == SyntaxKind::BLOCK_EXPR
        && tree.first_child_of_kind(node, SyntaxKind::UNSAFE_KW).is_some()
    {
        let (proof_pred, trust) = unsafe_attributes(tree, node, parent, alloc);
        let has_trust = trust.is_some();
        let statement = parent.filter(|&p| {
            tree.get(p).is_some_and(|pn| matches!(pn.kind, SyntaxKind::EXPR_STMT | SyntaxKind::LET_STMT))
        });
        let mut saw_proof = false;
        for owner in core::iter::once(node).chain(statement) {
            for attr in tree.children(owner) {
                if tree.get(attr).is_some_and(|nd| nd.kind == SyntaxKind::ATTR)
                    && compact_text(tree, attr, alloc).0.as_str().starts_with("#[blaze::proof")
                {
                    if saw_proof || has_trust || proof_pred.is_none() {
                        return Err("duplicate, conflicting or malformed unsafe proof attribute");
                    }
                    saw_proof = true;
                }
            }
        }
        let mut snapped_guards = with alloc = alloc { Scratch::new() };
        let mut snapped_locals = with alloc = alloc { Scratch::new() };
        with alloc = alloc {
            snapped_guards.extend_from_slice(guards.as_slice());
            snapped_locals.extend_from_slice(locals.as_slice());
        };
        let mut ops: Scratch<'a, ExtractedUnsafeOp<'s, 'a>> = with alloc = alloc { Scratch::new() };
        if !has_trust {
            extract_unsafe_ops_rec(tree, node, fn_start, callees, depth + 1, alloc, &mut ops)?;
        }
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
        return Ok(());
    }

    if n.kind == SyntaxKind::STMT_LIST {
        let saved_g = guards.len();
        let saved_l = locals.len();
        for c in tree.children(node) {
            let ch = tree.get(c).ok_or("missing statement during unsafe block discovery")?;
            collect_unsafe_blocks_rec(
                tree, c, Some(node), fn_start, callees, guards, locals, depth + 1, alloc, out,
            )?;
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
                        proof_syntax!(types) | proof_syntax!(operators) | proof_syntax!(expressions)
                        | proof_syntax!(literals) | proof_syntax!(patterns) | SyntaxKind::RETURN_EXPR
                        | SyntaxKind::BREAK_EXPR | SyntaxKind::CONTINUE_EXPR | SyntaxKind::EXPR_STMT
                        | SyntaxKind::LET_STMT | SyntaxKind::L_CURLY | SyntaxKind::R_CURLY | SyntaxKind::SEMICOLON
                        | proof_syntax!(declarations) | proof_syntax!(remaining) => {}
                    }
                }
                if let (Some(name), Some(init_src)) = (bname, init_src.filter(|s| !s.is_empty()))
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
                let mut exprs = tree.children(if_id)
                    .filter(|&ic| matches!(tree.get(ic), Some(ind) if is_expr_kind(ind.kind)));
                if let (Some(cond), Some(then_branch), None) = (exprs.next(), exprs.next(), exprs.next()) {
                    let cond_src = node_source(tree, cond);
                    if !cond_src.is_empty() && block_unconditionally_diverges(tree, then_branch) {
                        with alloc = alloc { guards.push(PathGuard { cond_src, negated: true }) };
                    }
                }
            }
        }
        guards.truncate(saved_g);
        locals.truncate(saved_l);
        return Ok(());
    }

    for c in tree.children(node) {
        collect_unsafe_blocks_rec(
            tree, c, Some(node), fn_start, callees, guards, locals, depth + 1, alloc, out,
        )?;
    }
    Ok(())
}

/// Symbolic parameter descriptor inside one `VerifyIr` session (for `ValidEntryArgs` + lowering).
struct FnParamModel<'s> {
    name: &'s str,
    node: u32,
    val_var: Option<VarId>,
    entry_facts: Option<EntryParamFacts>,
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
        let (is_mut, inner) = if let Some(after_mut) = rest.strip_prefix("mut").filter(|s| {
            s.chars().next().is_some_and(|c| c.is_ascii_whitespace() || c == '[' || c == '(')
        })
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
        "bool" => Some(IntSort::Bool),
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
    let bool_sort = IntSort::Bool;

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
                    let sort = opt_sort?;
                    let val_var = ir.add_var(pname, sort, branded).ok()?;
                    with alloc = alloc {
                        models.push(FnParamModel {
                            name: pname,
                            node: c,
                            val_var: Some(val_var),
                            entry_facts: None,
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
                    let entry_facts = EntryParamFacts {
                        kind,
                        non_null: Some(nn),
                        aligned: Some(al),
                        live: Some(lv),
                        valid_bits: Some(vb),
                        no_mut_alias: Some(nma),
                        slice_len: slen,
                    };
                    with alloc = alloc {
                        facts.push(entry_facts);
                        models.push(FnParamModel {
                            name: pname,
                            node: c,
                            val_var: None,
                            entry_facts: Some(entry_facts),
                        })
                    };
                }
            }
        }
    }

    models.sort_unstable_by_key(|model| (model.name, model.node));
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
    stable_names: &'r BTreeMap<&'s str, bool>,
    aliases: Guarded<'a, BTreeMap<&'s str, &'s str>>,
    vars: Guarded<'a, BTreeMap<&'r str, VarId>>,
    alloc: Alloc<'a>,
}

impl<'id, 'r, 's, 'a> VerifyLowerCtx<'id, 'r, 's, 'a> {
    fn find_param(&self, name: &str) -> Option<&'r FnParamModel<'s>> {
        let pos = self.params.partition_point(|param| param.name < name);
        self.params.get(pos).filter(|param| param.name == name)
    }

    fn argument(subst: &[(&str, usize, &'s str)], name: &str) -> Option<&'s str> {
        let pos = subst.partition_point(|entry| entry.0 < name);
        let &(param, _, arg) = subst.get(pos)?;
        (param == name).then_some(arg)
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
                let target_ty = s.get(pos + 4..).unwrap_or("").trim();
                if matches!(target_ty, "*const _" | "*mut _") {
                    s = s.get(..pos).unwrap_or(s).trim();
                    continue;
                }
            }
            break;
        }
        // `c.get()`, `s.as_ptr()`, `s.as_mut_ptr()`, `nn.as_ptr()`
        for suffix in [".get()", ".as_ptr()", ".as_mut_ptr()"] {
            if let Some(recv) = s.strip_suffix(suffix) {
                return self.resolve_ptr_param(recv, depth + 1);
            }
        }
        // Recognize source-level reference conversions and UnsafeCell access.
        if let Some(open) = s.find('(').filter(|_| s.ends_with(')')) {
            let raw_head = s.get(..open).unwrap_or("").trim();
            let head = last_path_segment(raw_head);
            if raw_head.ends_with("NonNull::from")
                || matches!(head, "get" | "from_ref" | "from_mut")
            {
                let inner = s.get(open + 1..s.len().saturating_sub(1)).unwrap_or("");
                return self.resolve_ptr_param(inner, depth + 1);
            }
        }
        if self.stable_names.get(s) != Some(&true) {
            return None;
        }
        if let Some(p) = self.find_param(s) {
            return Some(p);
        }
        let init = *self.aliases.0.get(s)?;
        self.resolve_ptr_param(init, depth + 1)
    }

    fn lookup_var(&mut self, name: &'r str) -> Option<VarId> {
        if self.stable_names.get(name) != Some(&true) {
            return None;
        }
        if let Some(v) = self.find_param(name).and_then(|p| p.val_var) {
            return Some(v);
        }
        if let Some(&var) = self.vars.0.get(name) {
            return Some(var);
        }
        let v = self.ir.add_var(name, IntSort::Int, self.branded).ok()?;
        with alloc = self.alloc { let _ = self.vars.0.insert(name, v); };
        Some(v)
    }

    fn lower_expr_src(
        &mut self,
        src: &'r str,
        subst: Option<&[(&str, usize, &'s str)]>,
        depth: u32,
    ) -> Option<VerifyExprId> {
        if depth >= 32 {
            return None;
        }
        let tree = CstTree::parse_with_entry(src, TopEntryPoint::Expr, self.alloc);
        let root = tree.expression_root()?;
        self.lower_expr_node(&tree, root, subst, depth + 1)
    }

    fn lower_pred_src(
        &mut self,
        src: &'r str,
        subst: Option<&[(&str, usize, &'s str)]>,
        depth: u32,
    ) -> Option<VerifyPredId> {
        if depth >= 32 {
            return None;
        }
        let tree = CstTree::parse_with_entry(src, TopEntryPoint::Expr, self.alloc);
        let root = tree.expression_root()?;
        self.lower_pred_node(&tree, root, subst, depth + 1)
    }

    fn lower_expr_node(
        &mut self,
        tree: &CstTree<'r, '_>,
        node: u32,
        subst: Option<&[(&str, usize, &'s str)]>,
        depth: u32,
    ) -> Option<VerifyExprId> {
        if depth >= 32 {
            return None;
        }
        let nd = tree.get(node)?;
        match nd.kind {
            SyntaxKind::PAREN_EXPR => {
                let inner = tree.first_expr(node)?;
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
                    proof_syntax!(types) | proof_syntax!(operators) | proof_syntax!(expressions)
                    | proof_syntax!(patterns) | proof_syntax!(statements) | proof_syntax!(declarations)
                    | proof_syntax!(remaining) => None,
                }
            }
            SyntaxKind::PATH_EXPR => {
                let name = node_source(tree, node);
                // A callee's free names are never bindings in the caller, even
                // when the callee has zero parameters. Only actuals switch scope.
                if let Some(bindings) = subst {
                    let arg_src = Self::argument(bindings, name)?;
                    return self.lower_expr_src(arg_src, None, depth + 1);
                }
                let var = self.lookup_var(name)?;
                self.ir.var(var, self.branded).ok()
            }
            SyntaxKind::METHOD_CALL_EXPR => {
                let recv = tree.first_expr(node)?;
                let method = tree
                    .first_child_of_kind(node, SyntaxKind::NAME_REF)
                    .and_then(|nr| tree.find_token(nr, SyntaxKind::IDENT, 0))?;
                if method == "len" {
                    let recv_raw = node_source(tree, recv);
                    let resolved_recv = match subst {
                        Some(bindings) => Self::argument(bindings, recv_raw)?,
                        None => recv_raw,
                    };
                    let len_var = self.resolve_ptr_param(resolved_recv, 0)?.entry_facts?.slice_len?;
                    return self.ir.var(len_var, self.branded).ok();
                }
                None
            }
            SyntaxKind::PREFIX_EXPR => {
                let is_minus = tree.first_child_of_kind(node, SyntaxKind::MINUS).is_some();
                if !is_minus {
                    return None;
                }
                let inner = tree.first_expr(node)?;
                if tree.get(inner)?.kind != SyntaxKind::LITERAL {
                    return None;
                }
                let inner_e = self.lower_expr_node(tree, inner, subst, depth + 1)?;
                self.ir.neg(inner_e, self.branded).ok()
            }
            // This path has no operand widths or overflow evidence. For example,
            // `i + 1 > i` holds over integers but fails at a wrapping maximum.
            proof_syntax!(types) | proof_syntax!(operators) | SyntaxKind::BIN_EXPR | SyntaxKind::IF_EXPR
            | SyntaxKind::BLOCK_EXPR | SyntaxKind::CALL_EXPR | proof_syntax!(literals) | proof_syntax!(patterns)
            | proof_syntax!(statements) | proof_syntax!(declarations) | proof_syntax!(remaining) => None,
        }
    }

    fn lower_pred_node(
        &mut self,
        tree: &CstTree<'r, '_>,
        node: u32,
        subst: Option<&[(&str, usize, &'s str)]>,
        depth: u32,
    ) -> Option<VerifyPredId> {
        if depth >= 32 {
            return None;
        }
        let nd = tree.get(node)?;
        match nd.kind {
            SyntaxKind::PAREN_EXPR => {
                let inner = tree.first_expr(node)?;
                self.lower_pred_node(tree, inner, subst, depth + 1)
            }
            SyntaxKind::LITERAL => {
                let tok_id = tree.children(node).next()?;
                let tok = tree.get(tok_id)?;
                match tok.kind {
                    SyntaxKind::TRUE_KW => self.ir.pred_true(self.branded).ok(),
                    SyntaxKind::FALSE_KW => self.ir.pred_false(self.branded).ok(),
                    proof_syntax!(types) | proof_syntax!(operators) | proof_syntax!(expressions)
                    | SyntaxKind::INT_NUMBER | proof_syntax!(patterns) | proof_syntax!(statements)
                    | proof_syntax!(declarations) | proof_syntax!(remaining) => None,
                }
            }
            SyntaxKind::PREFIX_EXPR => {
                if tree.first_child_of_kind(node, SyntaxKind::BANG).is_some() {
                    let inner = tree.first_expr(node)?;
                    let inner_p = self.lower_pred_node(tree, inner, subst, depth + 1)?;
                    return self.ir.not(inner_p, self.branded).ok();
                }
                None
            }
            SyntaxKind::METHOD_CALL_EXPR => {
                let recv = tree.first_expr(node)?;
                let method = tree
                    .first_child_of_kind(node, SyntaxKind::NAME_REF)
                    .and_then(|nr| tree.find_token(nr, SyntaxKind::IDENT, 0))?;
                let recv_raw = node_source(tree, recv);
                let resolved_recv = match subst {
                    Some(bindings) => Self::argument(bindings, recv_raw)?,
                    None => recv_raw,
                };
                let param = self.resolve_ptr_param(resolved_recv, 0)?.entry_facts?;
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
                let mut op_kind = None;
                let [left, right] = tree.binary_operands(node, |kind| {
                    if op_kind.is_none() && matches!(
                        kind,
                        SyntaxKind::AMP2 | SyntaxKind::PIPE2 | SyntaxKind::L_ANGLE
                        | SyntaxKind::LTEQ | SyntaxKind::EQ2 | SyntaxKind::NEQ
                        | SyntaxKind::R_ANGLE | SyntaxKind::GTEQ
                    ) {
                        op_kind = Some(kind);
                    }
                })?;
                let cmp = match op_kind? {
                    SyntaxKind::AMP2 | SyntaxKind::PIPE2 => {
                        let l = self.lower_pred_node(tree, left, subst, depth + 1)?;
                        let r = self.lower_pred_node(tree, right, subst, depth + 1)?;
                        return if op_kind == Some(SyntaxKind::AMP2) {
                            self.ir.and(l, r, self.branded).ok()
                        } else {
                            self.ir.or(l, r, self.branded).ok()
                        };
                    }
                    SyntaxKind::L_ANGLE => CmpOp::Lt,
                    SyntaxKind::LTEQ => CmpOp::Le,
                    SyntaxKind::EQ2 => CmpOp::Eq,
                    SyntaxKind::NEQ => CmpOp::Ne,
                    SyntaxKind::R_ANGLE => CmpOp::Gt,
                    SyntaxKind::GTEQ => CmpOp::Ge,
                    proof_syntax!(types) | SyntaxKind::PLUS | SyntaxKind::MINUS | SyntaxKind::STAR
                    | SyntaxKind::SLASH | SyntaxKind::PERCENT | SyntaxKind::AMP | SyntaxKind::PIPE
                    | SyntaxKind::CARET | SyntaxKind::SHL | SyntaxKind::SHR | SyntaxKind::BANG
                    | proof_syntax!(expressions) | proof_syntax!(literals) | proof_syntax!(patterns)
                    | proof_syntax!(statements) | proof_syntax!(declarations) | proof_syntax!(remaining) => return None,
                };
                let lhs = self.lower_expr_node(tree, left, subst, depth + 1)?;
                let rhs = self.lower_expr_node(tree, right, subst, depth + 1)?;
                self.ir.cmp(cmp, lhs, rhs, self.branded).ok()
            }
            proof_syntax!(types) | proof_syntax!(operators) | SyntaxKind::PATH_EXPR | SyntaxKind::IF_EXPR
            | SyntaxKind::BLOCK_EXPR | SyntaxKind::CALL_EXPR | proof_syntax!(literals) | proof_syntax!(patterns)
            | proof_syntax!(statements) | proof_syntax!(declarations) | proof_syntax!(remaining) => None,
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
            ModelKey::App { func, args_start, args_len } => {
                with alloc = out.1 {
                    out.0.push_str(ir.func_name(func));
                    out.0.push('(');
                    for (index, arg) in model.app_args(args_start, args_len).iter().enumerate() {
                        if index != 0 {
                            out.0.push(',');
                        }
                        format_into(&mut out.0, format_args!("{arg}"));
                    }
                    format_into(&mut out.0, format_args!(")={}", binding.value));
                }
            }
        }
    }
    with alloc = out.1 { out.0.push(']') };
    out
}

enum PointerFlagKind {
    NonNull,
    Aligned,
    ValidBitPattern,
    NoMutableAlias,
}

enum PointerAccess<'s> {
    Element,
    Indexed(&'s str),
    Extent(&'s str),
    OnePastEnd(&'s str),
    Sub(&'s str),
}

struct PendingObligation<'a> {
    kind: UnsafeObligationKind,
    span_offset: u32,
    goal: Option<VerifyPredId>,
    label: Guarded<'a, CapString>,
    callee_spec: Option<SpecDigest>,
}

impl<'id, 'r, 's, 'a> VerifyLowerCtx<'id, 'r, 's, 'a> {
    fn flag_is_set(&mut self, var: VarId) -> Option<VerifyPredId> {
        let lhs = self.ir.var(var, self.branded).ok()?;
        let one = self.ir.const_int(1, self.branded).ok()?;
        self.ir.eq(lhs, one, self.branded).ok()
    }

    fn pointer_flag(
        &mut self,
        ptr: &str,
        kind: PointerFlagKind,
        description: &str,
        span_offset: u32,
    ) -> PendingObligation<'a> {
        let facts = self.resolve_ptr_param(ptr, 0).and_then(|param| param.entry_facts);
        let (kind, flag) = match kind {
            PointerFlagKind::NonNull => (UnsafeObligationKind::PtrNonNull, facts.and_then(|p| p.non_null)),
            PointerFlagKind::Aligned => (UnsafeObligationKind::PtrAligned, facts.and_then(|p| p.aligned)),
            PointerFlagKind::ValidBitPattern => {
                (UnsafeObligationKind::ValidBitPattern, facts.and_then(|p| p.valid_bits))
            }
            PointerFlagKind::NoMutableAlias => {
                (UnsafeObligationKind::NoMutableAlias, facts.and_then(|p| p.no_mut_alias))
            }
        };
        PendingObligation {
            kind,
            span_offset,
            goal: flag.and_then(|var| self.flag_is_set(var)),
            label: format_scratch(self.alloc, format_args!("{description} on `{ptr}`")),
            callee_spec: None,
        }
    }

    fn pointer_bounds(
        &mut self,
        ptr: &str,
        access: PointerAccess<'r>,
        description: &str,
        span_offset: u32,
    ) -> PendingObligation<'a> {
        let facts = self.resolve_ptr_param(ptr, 0).and_then(|param| param.entry_facts);
        let built = facts.and_then(|base| {
            Some(match access {
                PointerAccess::Element => DerefAccess::zero_offset_element(self.ir, base, self.branded),
                PointerAccess::Indexed(index) => {
                    let offset = self.lower_expr_src(index, None, 0)?;
                    DerefAccess::single_element(self.ir, base, offset, self.branded)
                }
                PointerAccess::Extent(count) => {
                    let width = self.lower_expr_src(count, None, 0)?;
                    DerefAccess::extent(self.ir, base, width, self.branded)
                }
                PointerAccess::OnePastEnd(expr) => {
                    let offset = self.lower_expr_src(expr, None, 0)?;
                    DerefAccess::one_past_end(self.ir, base, offset, self.branded)
                }
                PointerAccess::Sub(expr) => {
                    // sub(n) displaces the pointer by -n from its allocation base.
                    let amount = self.lower_expr_src(expr, None, 0)?;
                    self.ir.neg(amount, self.branded).and_then(|offset| {
                        DerefAccess::one_past_end(self.ir, base, offset, self.branded)
                    })
                }
            })
        });
        let mut label = format_scratch(self.alloc, format_args!("{description} in-bounds on `{ptr}`"));
        let goal = match built {
            Some(Ok(Some(access))) => Some(access.predicate()),
            Some(Ok(None)) | None => None,
            Some(Err(err)) => {
                with alloc = label.1 { format_into(&mut label.0, format_args!(" ({err:?})")) };
                None
            }
        };
        PendingObligation {
            kind: UnsafeObligationKind::PtrInBounds,
            span_offset,
            goal,
            label,
            callee_spec: None,
        }
    }
}

/// Discharges every extracted unsafe operation obligation inside `blk` using `blaze-verify`'s
/// `ValidEntryArgs` synthesis, unbounded deductive solver, `ProofKernel`, and modular `ProofDb`
/// (keyed strictly by caller body + caller spec + callee specs, never callee bodies).
fn discharge_extracted_unsafe_ops<'id, 'a, 's>(
    tree: &CstTree<'s, 'a>,
    fn_node: u32,
    caller_body: BodyDigest,
    budget: ProveBudget,
    item_name: &str,
    blk: &DiscoveredUnsafe<'s, 'a>,
    stable_names: &BTreeMap<&'s str, bool>,
    callees: &[UnsafeCalleeEntry<'s, 'a>],
    alloc: Alloc<'a>,
    branded: &BrandedAlloc<'id, Alloc<'a>>,
    proof_db: &mut ProofDb<'id>,
    telemetry: &mut UnsafeProveTelemetry,
) -> ObligationReport<'a> {
    let mut ir = LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED.with_budget(budget)), move |v: VerifyIr<'_>| {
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
    // Guards and initializers are stored as source slices without binding IDs. A later
    // shadow must never inherit a proof about the earlier binding (or vice versa).
    let mut aliases = guard(BTreeMap::new(), alloc);
    for binding in blk.locals.as_slice() {
        let previous = with alloc = alloc { aliases.0.insert(binding.name, binding.init_src) };
        if previous.is_some() || params.binary_search_by(|p| p.name.cmp(binding.name)).is_ok() {
            return report_refused(
                item_name,
                ObligationKind::UnsafeProof,
                format_scratch(alloc, format_args!("shadowed binding `{}` in unsafe proof", binding.name)),
                alloc,
            );
        }
    }
    let mut lower = VerifyLowerCtx {
        ir: &mut ir,
        branded,
        params: params.as_slice(),
        stable_names,
        aliases,
        vars: guard(BTreeMap::new(), alloc),
        alloc,
    };

    let unsupported_context = || report_refused(
        item_name, ObligationKind::UnsafeProof,
        copy_text("unsupported or over-budget unsafe proof context", alloc), alloc,
    );
    let mut conjoin_clause = |clause| -> Option<()> {
        let mut found = false;
        for expr_node in tree.children(clause) {
            if tree.get(expr_node).is_some_and(|nd| is_expr_kind(nd.kind)) {
                let p = lower.lower_pred_src(node_source(tree, expr_node), None, 0)?;
                caller_ctx = lower.ir.and(caller_ctx, p, branded).ok()?;
                found = true;
            }
        }
        found.then_some(())
    };
    if let Some(param_list) = tree.first_child_of_kind(fn_node, SyntaxKind::PARAM_LIST) {
        with alloc = caller_spec_buf.1 { caller_spec_buf.0.push_str(node_source(tree, param_list)) };
        for c in tree.children(param_list) {
            if !tree.get(c).is_some_and(|nd| nd.kind == SyntaxKind::PARAM) {
                continue;
            }
            for pc in tree.children(c) {
                if tree.get(pc).is_some_and(|nd| nd.kind == SyntaxKind::SPEC_CLAUSE) {
                    if conjoin_clause(pc).is_none() {
                        return unsupported_context();
                    }
                }
            }
        }
    }
    for c in tree.children(fn_node) {
        if tree.get(c).is_some_and(|nd| nd.kind == SyntaxKind::SPEC_CLAUSE) {
            with alloc = caller_spec_buf.1 { caller_spec_buf.0.push('|') };
            with alloc = caller_spec_buf.1 { caller_spec_buf.0.push_str(node_source(tree, c)) };
            if tree.children(c).next().and_then(|id| tree.get(id))
                .is_some_and(|k| k.kind == SyntaxKind::REQUIRES_KW)
            {
                if conjoin_clause(c).is_none() {
                    return unsupported_context();
                }
            }
        }
    }
    // Conjoin scalar local `let x = expr;` equalities (e.g. `let n = s.len();`).
    for lb in blk.locals.as_slice() {
        if lower.resolve_ptr_param(lb.name, 0).is_some_and(|p| p.entry_facts.is_some()) {
            continue;
        }
        if let Some(rhs) = lower.lower_expr_src(lb.init_src, None, 0) {
            if let Ok(var) = lower.ir.add_var(lb.name, IntSort::Int, branded) {
                with alloc = alloc { let _ = lower.vars.0.insert(lb.name, var); };
                let next = lower.ir.var(var, branded)
                    .and_then(|lhs| lower.ir.eq(lhs, rhs, branded))
                    .and_then(|eq| lower.ir.and(caller_ctx, eq, branded));
                if let Ok(next) = next {
                    caller_ctx = next;
                    continue;
                }
            }
        }
        return unsupported_context();
    }
    // Conjoin dominating `if` / early-return path guards.
    for g in blk.path_guards.as_slice() {
        let Some(mut p) = lower.lower_pred_src(g.cond_src, None, 0) else {
            return unsupported_context();
        };
        if g.negated {
            let Ok(negated) = lower.ir.not(p, branded) else { return unsupported_context() };
            p = negated;
        }
        let Ok(next) = lower.ir.and(caller_ctx, p, branded) else { return unsupported_context() };
        caller_ctx = next;
    }

    // 2. Keep insertion order stable: the obligation index participates in the proof key.
    use PointerFlagKind::{Aligned, NoMutableAlias, NonNull, ValidBitPattern};
    use UnsafeObligationKind::CustomInvariant;
    let mut pending: Scratch<'a, PendingObligation<'a>> = with alloc = alloc { Scratch::new() };
    let mut push = |obligation| {
        with alloc = alloc { pending.push(obligation) };
    };

    // Vacuous `#[blaze::proof(true)]` never suppresses extracted obligations.
    if let Some(pred_src) = blk.proof_pred.filter(|src| !is_vacuous_proof_pred(src)) {
        push(PendingObligation {
            kind: CustomInvariant,
            span_offset: blk.span_offset,
            goal: lower.lower_pred_src(pred_src, None, 0),
            label: format_scratch(alloc, format_args!("#[blaze::proof({pred_src})]")),
            callee_spec: None,
        });
    }

    for op in blk.ops.as_slice() {
        match op {
            ExtractedUnsafeOp::Unsupported(reason) => {
                return report_refused(item_name, ObligationKind::UnsafeProof, copy_text(reason, alloc), alloc);
            }
            ExtractedUnsafeOp::CalleeRequires { callee_idx, args, span_offset } => {
                let Some(callee) = callees.get(*callee_idx) else {
                    return report_refused(
                        item_name,
                        ObligationKind::UnsafeProof,
                        copy_text("missing unsafe callee contract entry", alloc),
                        alloc,
                    );
                };
                if callees.get(*callee_idx + 1).is_some_and(|next| next.name == callee.name) {
                    return report_refused(
                        item_name,
                        ObligationKind::UnsafeProof,
                        format_scratch(alloc, format_args!("ambiguous unsafe callee `{}`", callee.name)),
                        alloc,
                    );
                }
                let contract = |goal, label| PendingObligation {
                    kind: CustomInvariant,
                    span_offset: *span_offset,
                    goal,
                    label,
                    callee_spec: Some(callee.spec_digest),
                };
                if callee.requires_srcs.is_empty() {
                    let label = format_scratch(alloc, format_args!(
                        "unsafe fn `{}` has no `requires(...)` safety contract", callee.name,
                    ));
                    push(contract(None, label));
                    continue;
                }
                if callee.param_names.len() != args.len() {
                    return report_refused(
                        item_name,
                        ObligationKind::UnsafeProof,
                        format_scratch(alloc, format_args!("argument count mismatch for unsafe fn `{}`", callee.name)),
                        alloc,
                    );
                }
                let mut subst = with alloc = alloc { Scratch::new() };
                let pairs = callee.param_names.as_slice().iter().zip(args.as_slice());
                for (index, (&param, &arg)) in pairs.enumerate() {
                    with alloc = alloc { subst.push((param, index, arg)) };
                }
                subst.sort_unstable_by_key(|&(param, index, _)| (param, index));
                for req in callee.requires_srcs.as_slice() {
                    let src = req.0.as_str();
                    let goal = lower.lower_pred_src(src, Some(subst.as_slice()), 0);
                    let label = format_scratch(alloc, format_args!(
                        "unsafe fn `{}` requires `{src}`", callee.name,
                    ));
                    push(contract(goal, label));
                }
            }
            ExtractedUnsafeOp::SliceUnchecked { recv_expr, idx_expr, is_mut, span_offset } => {
                push(lower.pointer_bounds(
                    recv_expr, PointerAccess::Indexed(idx_expr), "slice index", *span_offset,
                ));
                if *is_mut {
                    push(lower.pointer_flag(recv_expr, NoMutableAlias, "no mutable alias", *span_offset));
                }
            }
            ExtractedUnsafeOp::SliceFromRawParts { ptr_expr, len_expr, is_mut, span_offset } => {
                push(lower.pointer_flag(ptr_expr, NonNull, "from_raw_parts non-null", *span_offset));
                push(lower.pointer_flag(ptr_expr, Aligned, "from_raw_parts aligned", *span_offset));
                push(lower.pointer_bounds(
                    ptr_expr, PointerAccess::Extent(len_expr), "from_raw_parts", *span_offset,
                ));
                if *is_mut {
                    push(lower.pointer_flag(
                        ptr_expr, NoMutableAlias, "from_raw_parts_mut no mutable alias", *span_offset,
                    ));
                }
            }
            ExtractedUnsafeOp::RawDeref { ptr_expr, span_offset } => {
                push(lower.pointer_flag(ptr_expr, NonNull, "raw deref non-null", *span_offset));
                push(lower.pointer_flag(ptr_expr, Aligned, "raw deref aligned", *span_offset));
                push(lower.pointer_bounds(ptr_expr, PointerAccess::Element, "raw deref", *span_offset));
                push(lower.pointer_flag(ptr_expr, ValidBitPattern, "raw deref valid bit pattern", *span_offset));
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
                    push(lower.pointer_flag(ptr_expr, NonNull, op_name, *span_offset));
                }
                if *needs_aligned {
                    push(lower.pointer_flag(ptr_expr, Aligned, op_name, *span_offset));
                }
                if *needs_in_bounds {
                    let access = match offset_expr {
                        None => PointerAccess::Element,
                        Some(off) => match *op_name {
                            "add" | "offset" => PointerAccess::OnePastEnd(off),
                            "sub" => PointerAccess::Sub(off),
                            "copy" | "copy_nonoverlapping" | "copy_to" | "copy_to_nonoverlapping"
                            | "copy_from" | "copy_from_nonoverlapping" => PointerAccess::Extent(off),
                            _ => return report_refused(
                                item_name,
                                ObligationKind::UnsafeProof,
                                format_scratch(alloc, format_args!("unknown pointer offset for `{op_name}`")),
                                alloc,
                            ),
                        },
                    };
                    push(lower.pointer_bounds(ptr_expr, access, op_name, *span_offset));
                }
                if *needs_valid_bits {
                    push(lower.pointer_flag(ptr_expr, ValidBitPattern, op_name, *span_offset));
                }
                if *needs_no_mut_alias {
                    let target = if op_name.starts_with("copy_from") {
                        ptr_expr
                    } else {
                        dst_expr.unwrap_or(ptr_expr)
                    };
                    push(lower.pointer_flag(target, NoMutableAlias, op_name, *span_offset));
                }
                if let Some(dst) = dst_expr {
                    // Two aliases of one mutable argument inherit the same entry
                    // flag. That flag cannot establish disjoint copy ranges.
                    if op_name.contains("nonoverlapping") {
                        let src = lower.resolve_ptr_param(ptr_expr, 0);
                        let other = lower.resolve_ptr_param(dst, 0);
                        if !matches!((src, other), (Some(a), Some(b)) if a.node != b.node) {
                            return report_refused(
                                item_name,
                                ObligationKind::UnsafeProof,
                                copy_text("cannot prove disjoint source and destination ranges", alloc),
                                alloc,
                            );
                        }
                    }
                    for kind in [NonNull, Aligned] {
                        push(lower.pointer_flag(dst, kind, op_name, *span_offset));
                    }
                    let access = match offset_expr {
                        Some(count) => PointerAccess::Extent(count),
                        None => PointerAccess::Element,
                    };
                    push(lower.pointer_bounds(dst, access, op_name, *span_offset));
                }
            }
            ExtractedUnsafeOp::Transmute { span_offset } => {
                // `transmute` needs explicit proof or trust.
                push(PendingObligation {
                    kind: UnsafeObligationKind::ValidBitPattern,
                    span_offset: *span_offset,
                    goal: lower.ir.pred_false(branded).ok(),
                    label: copy_text("transmute requires proved bit-pattern validity or #[blaze::trust(unsafe, reason = \"..\")]", alloc),
                    callee_spec: None,
                });
            }
            ExtractedUnsafeOp::Assume { cond_expr, span_offset } => {
                let (goal, label) = match cond_expr {
                    Some(cond) => (
                        lower.lower_pred_src(cond, None, 0),
                        format_scratch(alloc, format_args!("assume(`{cond}`)")),
                    ),
                    None => (
                        lower.ir.pred_false(branded).ok(),
                        copy_text("unreachable_unchecked() path must be provably unreachable", alloc),
                    ),
                };
                push(PendingObligation {
                    kind: CustomInvariant,
                    span_offset: *span_offset,
                    goal,
                    label,
                    callee_spec: None,
                });
            }
        }
    }

    // Keep a concrete counterexample ahead of the diagnostic for an empty proof.
    if blk.proof_pred.is_some_and(is_vacuous_proof_pred) {
        push(PendingObligation {
            kind: CustomInvariant,
            span_offset: blk.span_offset,
            goal: None,
            label: copy_text("empty or vacuous unsafe proof", alloc),
            callee_spec: None,
        });
    }
    if pending.is_empty() {
        return report_refused(item_name, ObligationKind::UnsafeProof, copy_text("no unsafe obligations", alloc), alloc);
    }
    // 3. Discharge every pending obligation through `blaze-verify`'s solver + `ProofKernel` + `ProofDb`.
    let caller_spec_digest = SpecDigest::from_bytes(caller_spec_buf.0.as_bytes());
    let mut body_key_buf = bytes_to_hex(&caller_body.0, alloc);
    let prefix_len = body_key_buf.0.len();
    let mut cert_hasher = blaze_blake3::Hasher::new();
    let mut total_steps: u32 = 0;

    for (ob_idx, pend) in pending.as_slice().iter().enumerate() {
        let reason = |prefix: &str| {
            format_scratch(alloc, format_args!("{prefix} unsafe obligation: {}", pend.label.0.as_str()))
        };
        let Some(goal_pred) = pend.goal else {
            return report_refused(item_name, ObligationKind::UnsafeProof, reason("unproven"), alloc);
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
        body_key_buf.0.truncate(prefix_len);
        with alloc = body_key_buf.1 {
            format_into(
                &mut body_key_buf.0,
                format_args!("|ob:{}:{}:{}", pend.span_offset, pend.kind.wire_tag(), ob_idx),
            );
        }
        let ob_body_digest = BodyDigest::from_bytes(body_key_buf.0.as_bytes());
        let proof_key = ProofKey::derive(ob_body_digest, caller_spec_digest, pend.callee_spec.as_slice(), &[]);
        let mut ob = UnsafeObligation::new(
            // This VerifyIr contains one caller. Its identity is in the proof key.
            // A file-wide CST index would change after unrelated item edits.
            ItemId(0),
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
                return ObligationReport {
                    counterexample: Some(ce_text),
                    reason: Some(reason("violated")),
                    ..ObligationReport::new(item_name, ObligationKind::UnsafeProof, ProveStatus::Refuted, alloc)
                };
            }
            Ok(UnsafeCachedDischarge::Unknown { steps_used, hint, .. }) => {
                return ObligationReport {
                    hint: Some(hint),
                    fuel_used: steps_used,
                    reason: Some(reason("could not discharge")),
                    ..ObligationReport::new(item_name, ObligationKind::UnsafeProof, ProveStatus::Open, alloc)
                };
            }
            Err(_) => {
                return report_refused(
                    item_name, ObligationKind::UnsafeProof, reason("proof kernel rejected"), alloc,
                );
            }
        }
    }

    let note = format_scratch(alloc, format_args!(
        "discharged {} unsafe obligation(s) via blaze-verify ProofKernel + ProofDb (fresh={}, cached={})",
        pending.len(),
        telemetry.fresh_proofs,
        telemetry.cache_hits,
    ));
    ObligationReport {
        round_trip_verified: true,
        proof_steps: total_steps.max(1),
        cert_blake3: Some(bytes_to_hex(&cert_hasher.finalize(), alloc)),
        reason: Some(note),
        ..ObligationReport::new(item_name, ObligationKind::UnsafeProof, ProveStatus::Proved, alloc)
    }
}

/// Lowers `requires ∧ param_wheres → <pred>` for a `#[blaze::proof(<pred>)] unsafe { ... }`
/// obligation into a theorem `CicFn`.
fn lower_unsafe_proof_obligation<'s, 'a>(
    tree: &CstTree<'s, 'a>,
    fn_node: u32,
    fn_name: &str,
    pred_src: &'s str,
    stable_names: &BTreeMap<&'s str, bool>,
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
    let pred_root = pred_tree.expression_root().ok_or_else(|| {
        format_scratch(alloc, format_args!("could not parse #[blaze::proof(...)] predicate `{pred_src}`"))
    })?;
    // This theorem reuses entry parameters. A name bound again or assigned
    // before the block cannot denote that entry value without an SSA version.
    // Match the complete, trivia-free path used by lower_path_expr. Method,
    // field and type names do not refer to entry bindings.
    for (i, node) in pred_tree.nodes.as_slice().iter().enumerate() {
        if node.kind != SyntaxKind::PATH_EXPR {
            continue;
        }
        let id = u32::try_from(i).map_err(|_| copy_text("proof expression too large", alloc))?;
        let path = compact_text(&pred_tree, id, alloc);
        let name = path.0.as_str();
        if stable_names.get(name) == Some(&false) {
            return Err(format_scratch(alloc, format_args!(
                "mutable or shadowed binding `{name}` in unsafe proof"
            )));
        }
    }

    let default_signed = any_signed && !any_unsigned;
    params.sort_unstable_by_key(|&(name, idx, _)| (name, idx));
    let mut pred_lowerer = ExprLowerer {
        tree: &pred_tree,
        cic_fn: thm,
        params,
        locals: guard(BTreeMap::new(), alloc),
        shadowed: with alloc = alloc { Scratch::new() },
        ret_name: None,
        ret_ty: CicTy::Bool,
        self_binding: None,
        default_signed,
        alloc,
    };
    let (pred_id, ty) = pred_lowerer.lower_expr(pred_root, false, default_signed, 0)?;
    if !matches!(ty, CicTy::Bool) {
        return Err(copy_text("unsafe proof predicate must be boolean", alloc));
    }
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
    opts: ProveSettings,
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
    if let Err(reason) = collect_unsafe_blocks_rec(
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
    ) {
        with alloc = alloc { reports.push(report_refused(
            qual, ObligationKind::UnsafeProof, copy_text(reason, alloc), alloc,
        )) };
        return;
    }
    if blocks.is_empty() {
        return;
    }

    // The expression lowerer has names but no binding IDs or assignment versions.
    // Only reuse entry facts for immutable, unique bindings, including inside unsafe.
    let mut stable_names = guard(BTreeMap::new(), alloc);
    if let Some(function) = tree.get(fn_node) {
        let mut id = fn_node;
        while let Some(part) = tree.get(id) {
            if id == NO_NODE || part.start >= function.end {
                break;
            }
            if part.kind == SyntaxKind::IDENT_PAT {
                if let Some(name) = tree.find_token(id, SyntaxKind::IDENT, 0) {
                    let stable = tree.first_child_of_kind(id, SyntaxKind::MUT_KW).is_none()
                        && !stable_names.0.contains_key(name);
                    with alloc = alloc { let _ = stable_names.0.insert(name, stable); };
                }
            }
            id += 1;
        }
    }

    // Only the obligation suffix varies within this function.
    let caller_body = BodyDigest::from_bytes(node_source(tree, body_node).as_bytes());
    let multiple = blocks.len() > 1;
    for (idx, blk) in blocks.as_slice().iter().enumerate() {
        let mut item_name = copy_text(qual, alloc);
        with alloc = item_name.1 { item_name.0.push_str("::unsafe_proof") };
        if multiple {
            with alloc = item_name.1 { format_into(&mut item_name.0, format_args!("#{idx}")); }
        }

        // Trust covers the boundary, but never discards an explicit proof request.
        if blk.has_trust || (fn_has_trust && blk.proof_pred.is_none()) {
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
                caller_body,
                opts.budget,
                item_name.0.as_str(),
                blk,
                &stable_names.0,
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
            match lower_unsafe_proof_obligation(
                tree, fn_node, fn_name, pred_src, &stable_names.0, alloc, cic_alloc,
            ) {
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
        } else if crate_has_blaze_verify {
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
/// - `spec fn`, `proof fn`, proof blocks and ghost bindings, parameters or blocks
/// - `is` pattern-type refinement keyword (`-> T is ...`)
/// - `-> (ident:` named return type (`-> (r: T where ...)`)
///
/// Guarantees zero false negatives while allowing ordinary Rust files (including comments
/// mentioning `requires`/`ensures`/`is`) to skip full CST parsing in O(N) byte time.
pub(crate) fn source_may_have_verification_obligations(source: &str) -> bool {
    let bytes = source.as_bytes();
    let mut i = 0usize;
    let mut previous: &[u8] = &[];
    let mut before_previous: &[u8] = &[];

    let space = |pos: usize| source.get(pos..)?.chars().next().filter(|c| c.is_whitespace());
    let is_ident_start = |pos: usize, b: u8| {
        b.is_ascii_alphabetic() || b == b'_' || (!b.is_ascii() && space(pos).is_none())
    };
    let is_ident_cont = |pos: usize, b: u8| is_ident_start(pos, b) || b.is_ascii_digit();

    while let Some(&b) = bytes.get(i) {
        if let Some(c) = space(i) {
            i += c.len_utf8();
            continue;
        }
        if let Some(next_i) = skip_rust_comment_or_literal(bytes, i) {
            if b != b'/' {
                let Some(prefix) = bytes.get(i..i + 1) else { return true };
                previous = prefix;
            }
            i = next_i;
            continue;
        }
        // Keep comments transparent and recognize blocks in expression position too.
        if b == b'{' && matches!(previous, b"proof" | b"ghost")
            && matches!(before_previous, b"" | b"{" | b"}" | b";" | b"]" | b"=" | b"=>"
                | b"(" | b"," | b"[" | b"return" | b"break" | b":" | b"|" | b"!"
                | b"+" | b"-" | b"*" | b"/" | b"%" | b"&" | b"^")
        {
            return true;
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
                if bytes.get(j).is_some_and(|&c| is_ident_start(j, c)) {
                    while bytes.get(j).is_some_and(|&c| is_ident_cont(j, c)) {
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
            before_previous = previous;
            previous = b"->";
            i += 2;
            continue;
        }

        // 7. Identifier tokens & `blaze::<attr>` paths
        if is_ident_start(i, b) {
            let start = i;
            i += 1;
            while bytes.get(i).is_some_and(|&c| is_ident_cont(i, c)) {
                i += 1;
            }
            let Some(word) = bytes.get(start..i) else { return true };
            if (word == b"fn" && matches!(previous, b"spec" | b"proof"))
                || (matches!(previous, b"law" | b"proof")
                    && matches!(before_previous, b"{" | b";" | b"}" | b"]"))
                || (previous == b"ghost"
                    && matches!(before_previous, b"" | b"{" | b"}" | b";" | b"(" | b"," | b"]" | b"let" | b"pub")
                    && !matches!(word, b"as" | b"in" | b"if" | b"where"))
            {
                return true;
            }
            before_previous = previous;
            previous = word;
            if matches!(
                word,
                b"blaze_verify" | b"requires" | b"ensures" | b"recommends" | b"decreases" | b"is"
                    | b"invariant" | b"where"
            ) {
                return true;
            }
            if word == b"blaze" {
                let mut j = i;
                while bytes.get(j).is_some_and(u8::is_ascii_whitespace) {
                    j += 1;
                }
                // Comments and Unicode whitespace can separate attribute path segments.
                if bytes.get(j).is_some_and(|c| *c == b'/' || !c.is_ascii()) {
                    return true;
                }
                if bytes.get(j) == Some(&b':') && bytes.get(j + 1) == Some(&b':') {
                    j += 2;
                    while bytes.get(j).is_some_and(u8::is_ascii_whitespace) {
                        j += 1;
                    }
                    if bytes.get(j).is_some_and(|c| *c == b'/' || !c.is_ascii()) {
                        return true;
                    }
                    if bytes.get(j).is_some_and(|&c| is_ident_start(j, c)) {
                        let s2 = j;
                        j += 1;
                        while bytes.get(j).is_some_and(|&c| is_ident_cont(j, c)) {
                            j += 1;
                        }
                        let Some(attr) = bytes.get(s2..j) else { return true };
                        if matches!(
                            attr,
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

        before_previous = previous;
        let end = if b == b'=' && bytes.get(i + 1) == Some(&b'>') { i + 2 } else { i + 1 };
        let Some(token) = bytes.get(i..end) else { return true };
        previous = token;
        i = end;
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
    opts: ProveSettings,
    alloc: Alloc<'a>,
    reports: &mut Scratch<'a, ObligationReport<'a>>,
) where
    'a: 's,
{
    BrandedAlloc::scope(alloc, |branded| {
        let mut proof_db = LinearGuard::new(ProofDb::new(ProofDbLimits::SHIPPED), |db: ProofDb<'_>| {
            db.free(branded);
        });
        let mut telemetry = UnsafeProveTelemetry::default();
        prove_source_text_with_db(
            display_path,
            source,
            opts,
            alloc,
            branded,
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
    opts: ProveSettings,
    alloc: Alloc<'a>,
    branded: &BrandedAlloc<'id, Alloc<'a>>,
    proof_db: &mut ProofDb<'id>,
    telemetry: &mut UnsafeProveTelemetry,
    reports: &mut Scratch<'a, ObligationReport<'a>>,
) where
    'a: 's,
{
    let cic_alloc: Alloc<'s> = alloc;
    let tree = CstTree::parse(source, alloc);
    if tree.parse_errors != 0 || tree.nodes.is_empty() {
        with alloc = alloc { reports.push(report_refused(
            display_path, ObligationKind::Contract,
            copy_text("source is incomplete, malformed or exceeds the parser depth limit", alloc), alloc,
        )) };
        return;
    }
    if opts.budget.step_fuel == 0 {
        with alloc = alloc { reports.push(report_refused(
            display_path, ObligationKind::Contract, copy_text("source proof fuel exhausted", alloc), alloc,
        )) };
        return;
    }
    // Only function clauses and inline parameter/result refinements have a lowering
    // below. In particular, loop clauses and trait laws share SPEC_CLAUSE with them.
    let unsupported = tree.nodes.as_slice().iter().enumerate().any(|(idx, n)| {
        if matches!(n.kind, SyntaxKind::PROOF_KW | SyntaxKind::GHOST_KW | SyntaxKind::SPEC_KW) {
            return true;
        }
        let Ok(owner) = u32::try_from(idx) else { return true };
        tree.children(owner).any(|id| {
            let Some(child) = tree.get(id) else { return true };
            if child.kind == SyntaxKind::SPEC_CLAUSE {
                return !matches!(n.kind, SyntaxKind::FN | SyntaxKind::PARAM | SyntaxKind::RET_TYPE);
            }
            if child.kind != SyntaxKind::ATTR {
                return false;
            }
            let attr = compact_text(&tree, id, alloc);
            let text = attr.0.as_str();
            if text.starts_with("#[blaze::proof") {
                let site = if n.kind == SyntaxKind::BLOCK_EXPR {
                    Some(owner)
                } else if matches!(n.kind, SyntaxKind::EXPR_STMT | SyntaxKind::LET_STMT) {
                    tree.first_child_of_kind(owner, SyntaxKind::BLOCK_EXPR)
                } else {
                    None
                };
                return site.and_then(|block| tree.first_child_of_kind(block, SyntaxKind::UNSAFE_KW)).is_none()
                    || extract_blaze_proof_pred(&tree, id, alloc).map_or(true, str::is_empty);
            }
            if text.starts_with("#[blaze::secret") {
                return n.kind != SyntaxKind::PARAM || text != "#[blaze::secret]";
            }
            if text.starts_with("#[blaze::theorem") || text.starts_with("#[blaze::synthesize")
                || text.starts_with("#[blaze::constant_time")
            {
                return n.kind != SyntaxKind::FN || !matches!(
                    text, "#[blaze::theorem]" | "#[blaze::synthesize]" | "#[blaze::constant_time]"
                );
            }
            false
        })
    });
    if unsupported {
        with alloc = alloc { reports.push(report_refused(
            display_path, ObligationKind::Contract,
            copy_text("unsupported specification, proof construct or misplaced verification attribute", alloc), alloc,
        )) };
        return;
    }
    let callees = collect_unsafe_callees(&tree, alloc);

    // Detect crate-level `#![deny(blaze::implicit_overflow)]` and `#![feature(blaze_verify)]`.
    let mut crate_deny_overflow = false;
    let mut crate_has_blaze_verify = false;
    if !tree.nodes.is_empty() {
        for c in tree.children(0) {
            if tree.get(c).is_some_and(|nd| nd.kind == SyntaxKind::ATTR) {
                let attr = compact_text(&tree, c, alloc);
                let text = attr.0.as_str();
                crate_deny_overflow |= denies_implicit_overflow(text);
                crate_has_blaze_verify |= text.starts_with("#![feature(") && text.contains("blaze_verify");
            }
        }
    }

    for (idx, node) in tree.nodes.as_slice().iter().enumerate() {
        if node.kind != SyntaxKind::FN {
            continue;
        }
        let Ok(fn_id) = u32::try_from(idx) else {
            with alloc = alloc { reports.push(report_refused(
                display_path, ObligationKind::Contract, copy_text("function index overflow", alloc), alloc,
            )) };
            return;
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
                let attr = compact_text(&tree, c, alloc);
                let text = attr.0.as_str();
                is_theorem |= text == "#[blaze::theorem]";
                is_synthesize |= text == "#[blaze::synthesize]";
                has_ct_attr |= text == "#[blaze::constant_time]";
                fn_has_trust |= extract_blaze_trust_reason(&tree, c, alloc).is_some();
                fn_deny_overflow |= denies_implicit_overflow(text);
            } else if ch.kind == SyntaxKind::SPEC_CLAUSE {
                if let Some(kw) = tree.children(c).next().and_then(|id| tree.get(id)).map(|k| k.kind)
                {
                    has_fn_requires |= matches!(kw, SyntaxKind::REQUIRES_KW);
                    has_fn_ensures_or_refused |= matches!(
                        kw,
                        SyntaxKind::ENSURES_KW | SyntaxKind::RECOMMENDS_KW | SyntaxKind::DECREASES_KW
                    );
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
                    if pn.kind == SyntaxKind::ATTR
                        && compact_text(&tree, pc, alloc).0.as_str() == "#[blaze::secret]"
                    {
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

        let mut qual = guard(CapString::new(), alloc);
        with alloc = qual.1 { qual.0.push_str(display_path) };
        with alloc = qual.1 { qual.0.push_str("::") };
        with alloc = qual.1 { qual.0.push_str(fn_name) };

        // 1. Inline `#[blaze::synthesize]` CEGIS spec-to-code synthesis.
        if is_synthesize {
            if is_theorem || has_ct_attr || has_secret_param || fn_deny_overflow
                || tree.find_token(fn_id, SyntaxKind::UNSAFE_KW, 0).is_some()
            {
                with alloc = alloc { reports.push(report_refused(
                    qual.0.as_str(), ObligationKind::Synthesized,
                    copy_text("synthesis cannot discharge additional body obligations", alloc), alloc,
                )) };
                continue;
            }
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
                    let verdict = synthesize_cic_spec(&cic_fn, opts.cegis(), alloc);
                    with alloc = alloc { reports.push(report_from_synth_verdict(
                        qual.0.as_str(), verdict, opts.budget, alloc,
                    )) };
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
            if has_secret_param || has_ct_attr {
                with alloc = alloc { reports.push(report_refused(
                    qual.0.as_str(), ObligationKind::ConstantTime,
                    copy_text("constant-time verification requires a body", alloc), alloc,
                )) };
            }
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

type LirFixture<'a> = Result<Func<Alloc<'a>>, Guarded<'a, CapString>>;

fn build_lir<'a, const N: usize>(
    alloc: Alloc<'a>,
    inputs: [LirTy; N],
    output: LirTy,
    body: impl FnOnce(&mut Builder<Alloc<'a>, Full>, [blaze_lir::Value; N]) -> blaze_lir::Value,
) -> LirFixture<'a> {
    let mut b = Builder::<Alloc<'a>, Full>::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &inputs.map(Param::of), &[Param::of(output)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let params = inputs.map(|ty| b.param(ty));
    let out = body(&mut b, params);
    b.ret(&[out]);
    b.finish_checked().map_err(|e| {
        format_scratch(alloc, format_args!("failed to construct LIR fixture: {e}"))
    })
}

#[derive(Clone, Copy)]
enum LirSolver {
    Symbolic(CertValidateOpts),
    BitVector(BvOpts),
}

fn record_lir_pair<'a>(
    pass_name: &str,
    control: bool,
    solver: LirSolver,
    budget: ProveBudget,
    fixtures: (LirFixture<'a>, LirFixture<'a>),
    alloc: Alloc<'a>,
    reports: &mut Scratch<'a, ObligationReport<'a>>,
) {
    let kind = if control { ObligationKind::LirControl } else { ObligationKind::LirPass };
    let (source, target) = match fixtures {
        (Ok(b), Ok(a)) => (b, a),
        (Err(e), Ok(_)) | (Err(e), Err(_)) | (Ok(_), Err(e)) => {
            with alloc = alloc { reports.push(report_refused(pass_name, kind, e, alloc)) };
            return;
        }
    };

    let refused = |reason: &str| report_refused(pass_name, kind, copy_text(reason, alloc), alloc);
    let caught = |prefix: &str, evidence: &str| ObligationReport {
        round_trip_verified: true,
        proof_steps: 1,
        cert_blake3: Some(blake3_hex(evidence.as_bytes(), alloc)),
        reason: Some(format_scratch(alloc, format_args!("{prefix}{evidence}"))),
        ..ObligationReport::new(pass_name, kind, ProveStatus::Proved, alloc)
    };

    let report = match solver {
        LirSolver::Symbolic(opts) => match certify_lir_equivalence(
            pass_name, source.view(), target.view(), opts, alloc,
        ) {
            LirCertOutcome::Certified(_) if control => {
                refused("SOUNDNESS BUG: planted miscompilation was falsely certified!")
            }
            LirCertOutcome::Certified(cert) => ObligationReport {
                axioms: copy_axioms(cert.axioms(), alloc),
                round_trip_verified: cert.round_trip_verified,
                fuel_used: cert.fuel_used,
                proof_steps: cert.proof_steps,
                cert_blake3: Some(blake3_hex(cert.export_text.as_bytes(), alloc)),
                export_text: Some(copy_text(cert.export_text.as_str(), alloc)),
                ..ObligationReport::new(pass_name, kind, ProveStatus::Proved, alloc)
            },
            LirCertOutcome::Refuted { reason } if control => {
                caught("planted bug caught as Refuted: ", reason.as_str())
            }
            LirCertOutcome::Refuted { reason } => ObligationReport {
                reason: Some(copy_text(reason.as_str(), alloc)),
                ..ObligationReport::new(pass_name, kind, ProveStatus::Refuted, alloc)
            },
            LirCertOutcome::Open { remaining_goals, fuel_used } => ObligationReport {
                fuel_used,
                hint: Some(open_goal_hint(remaining_goals.as_str(), fuel_used, budget, pass_name)),
                reason: Some(copy_text(remaining_goals.as_str(), alloc)),
                ..ObligationReport::new(pass_name, kind, ProveStatus::Open, alloc)
            },
            LirCertOutcome::Unsupported { reason } => refused(reason.as_str()),
        },
        LirSolver::BitVector(opts) => match validate_pass_bv_lrat(
            pass_name, source.view(), target.view(), opts, alloc,
        ) {
            BvTranslationVerdict::Certified(_) if control => {
                refused("SOUNDNESS BUG: planted BV overflow miscompilation was falsely certified!")
            }
            BvTranslationVerdict::Certified(cert) => report_verified_lrat(
                cert.pass_name.as_str(), kind, &cert.lrat_cert, &[], &cert.envelope, &cert.verified, alloc,
            ),
            BvTranslationVerdict::Miscompiled(ce) => {
                let evidence = format_bv_counterexample(&ce, None, alloc);
                let mut result = if control {
                    caught(
                        "planted BV overflow miscompile caught by exact CDCL+LRAT: ",
                        evidence.0.as_str(),
                    )
                } else {
                    ObligationReport {
                        reason: Some(copy_text("BV translation validation caught miscompilation", alloc)),
                        ..ObligationReport::new(pass_name, kind, ProveStatus::Refuted, alloc)
                    }
                };
                result.counterexample = Some(evidence);
                result
            }
            BvTranslationVerdict::BudgetExceeded { conflicts } => {
                let mode = if control { "control" } else { "validation" };
                bv_budget_report(
                    pass_name, kind, budget, conflicts, pass_name,
                    format_args!("BV LIR {mode} exceeded conflict budget ({conflicts})"), alloc,
                )
            }
            BvTranslationVerdict::Refused { reason } => refused(reason.as_str()),
        },
    };
    with alloc = alloc { reports.push(report) };
}

/// Runs Blaze's built-in live symbolic LIR translation validation suite (`--validate-lir`).
pub(crate) fn run_lir_validation_suite<'a>(
    opts: CertValidateOpts,
    budget: ProveBudget,
    alloc: Alloc<'a>,
    reports: &mut Scratch<'a, ObligationReport<'a>>,
) {
    const I1: LirTy = LirTy::I1;
    const I32: LirTy = LirTy::I32;
    const I64: LirTy = LirTy::I64;

    let symbolic = LirSolver::Symbolic(opts);
    let bit_vector = LirSolver::BitVector(bv_options(budget, opts.round_trip_export));
    let mut check = |name: &str, control, solver, before, after| {
        record_lir_pair(name, control, solver, budget, (before, after), alloc, reports);
    };
    let identity = || build_lir(alloc, [I64], I64, |_, [x]| x);
    let add_const = |value| build_lir(alloc, [I64], I64, |b, [x]| {
        let constant = b.iconst(I64, value);
        b.binary(Op::Add, LirFlags::NONE, x, constant)
    });

    check("lir::add_zero_identity", false, symbolic, add_const(0), identity());
    check(
        "lir::xor_self_zero", false, symbolic,
        build_lir(alloc, [I64], I64, |b, [x]| b.binary(Op::Xor, LirFlags::NONE, x, x)),
        build_lir(alloc, [I64], I64, |b, _| b.iconst(I64, 0)),
    );
    check(
        "lir::add_commutativity", false, symbolic,
        build_lir(alloc, [I64, I64], I64, |b, [x, y]| b.binary(Op::Add, LirFlags::NONE, x, y)),
        build_lir(alloc, [I64, I64], I64, |b, [x, y]| b.binary(Op::Add, LirFlags::NONE, y, x)),
    );
    check(
        "lir::select_same_arms", false, symbolic,
        build_lir(alloc, [I1, I64], I64, |b, [c, a]| b.select(LirFlags::NONE, c, a, a)),
        build_lir(alloc, [I1, I64], I64, |_, [_, a]| a),
    );
    check(
        "lir::const_fold_add", false, symbolic,
        build_lir(alloc, [I64], I64, |b, _| {
            let a = b.iconst(I64, 17);
            let c = b.iconst(I64, 25);
            b.binary(Op::Add, LirFlags::NONE, a, c)
        }),
        build_lir(alloc, [I64], I64, |b, _| b.iconst(I64, 42)),
    );
    check(
        "lir::semproof_guard_elision", false, symbolic,
        build_lir(alloc, [I64], I64, |b, [x]| {
            let eq = b.icmp(IntCond::Eq, x, x);
            let zero = b.iconst(I64, 0);
            b.select(LirFlags::NONE, eq, x, zero)
        }),
        identity(),
    );
    // The two planted controls must be refuted by their respective solvers.
    check("lir::planted_bug_control", true, symbolic, add_const(1), add_const(2));
    check(
        "lir::bv_add_sub_cancel_i64", false, bit_vector,
        build_lir(alloc, [I64, I64], I64, |b, [x, y]| {
            let sum = b.binary(Op::Add, LirFlags::NONE, x, y);
            b.binary(Op::Sub, LirFlags::NONE, sum, y)
        }),
        build_lir(alloc, [I64, I64], I64, |_, [x, _]| x),
    );
    // select(icmp_ugt(x + 1, x), 1, 0) -> 1 fails at u32::MAX.
    check(
        "lir::bv_planted_u32_overflow_control", true, bit_vector,
        build_lir(alloc, [I32], I32, |b, [x]| {
            let one = b.iconst(I32, 1);
            let zero = b.iconst(I32, 0);
            let inc = b.binary(Op::Add, LirFlags::NONE, x, one);
            let gt = b.icmp(IntCond::Ugt, inc, x);
            b.select(LirFlags::NONE, gt, one, zero)
        }),
        build_lir(alloc, [I32], I32, |b, _| b.iconst(I32, 1)),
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
        name: with alloc = alloc { blaze_cert::Guarded::from_str("world::bounded_retry") },
        init_holds_wf,
        step_preserves_wf,
        wf_implies_prop,
    }
}

/// Combine the final LRAT certificate with any initiation or induction bases.
/// Clamp the step count once, after accumulating all certificates.
fn report_verified_lrat<'a>(
    item: &str,
    kind: ObligationKind,
    cert: &LratCert<'_>,
    bases: &[LratCert<'_>],
    envelope: &blaze_cert::pcc::PccEnvelope<'a>,
    verified: &VerifiedArtifact<'a>,
    alloc: Alloc<'a>,
) -> ObligationReport<'a> {
    if verified.envelope_blake3() != envelope.envelope_blake3 {
        return report_refused(item, kind, copy_text("LRAT envelope differs from verified proof", alloc), alloc);
    }
    let wire = with alloc = alloc { copy_text(serialize_envelope(envelope).as_str(), alloc) };
    let mut proof_steps = cert.num_proof_steps;
    let mut fuel_used = cert.conflicts;
    for base in bases {
        let Some(steps) = proof_steps.checked_add(base.num_proof_steps) else {
            return report_refused(item, kind, copy_text("LRAT step count overflow", alloc), alloc);
        };
        let Some(conflicts) = fuel_used.checked_add(base.conflicts) else {
            return report_refused(item, kind, copy_text("LRAT conflict count overflow", alloc), alloc);
        };
        proof_steps = steps;
        fuel_used = conflicts;
    }
    ObligationReport {
        round_trip_verified: true,
        fuel_used,
        proof_steps: proof_steps.max(1),
        cert_blake3: Some(bytes_to_hex(&verified.envelope_blake3(), alloc)),
        export_text: Some(copy_text(wire.0.as_str(), alloc)),
        pcc_wire: Some(wire),
        ..ObligationReport::new(item, kind, ProveStatus::Proved, alloc)
    }
}

fn world_violation<'a>(
    item: &str,
    ce: &BvCounterexample<'_>,
    reason: Guarded<'a, CapString>,
    alloc: Alloc<'a>,
) -> ObligationReport<'a> {
    ObligationReport {
        counterexample: Some(format_bv_counterexample(ce, None, alloc)),
        reason: Some(reason),
        ..ObligationReport::new(item, ObligationKind::WorldMachine, ProveStatus::Refuted, alloc)
    }
}

fn report_from_coind_verdict<'a>(
    fallback_name: &str,
    verdict: CoindVerdict<'a>,
    budget: ProveBudget,
    alloc: Alloc<'a>,
) -> ObligationReport<'a> {
    let kind = ObligationKind::WorldMachine;
    match verdict {
        CoindVerdict::Proved { name, init_cert, step_cert, envelope, verified } => {
            report_verified_lrat(
                name.as_str(), kind, &step_cert, core::slice::from_ref(&init_cert),
                &envelope, &verified, alloc,
            )
        }
        CoindVerdict::InitViolated(ce) => world_violation(
            fallback_name, &ce, copy_text("coinductive initiation invariant violated", alloc), alloc,
        ),
        CoindVerdict::StepViolated(ce) => world_violation(
            fallback_name, &ce, copy_text("coinductive consecution step violated invariant", alloc), alloc,
        ),
        CoindVerdict::BudgetExceeded { phase, conflicts } => bv_budget_report(
            fallback_name, kind, budget, conflicts, "state",
            format_args!("coinductive phase `{phase}` exceeded CDCL conflict budget ({conflicts})"),
            alloc,
        ),
        CoindVerdict::Refused { reason } => {
            report_refused(fallback_name, kind, copy_text(reason.as_str(), alloc), alloc)
        }
    }
}

fn report_verified_k_induction<'a>(
    item: &str,
    kind: ObligationKind,
    verified: &VerifiedKInduction<'a>,
    alloc: Alloc<'a>,
) -> ObligationReport<'a> {
    ObligationReport {
        round_trip_verified: true,
        proof_steps: verified.checked_steps().max(1),
        fuel_used: verified.checked_steps(),
        cert_blake3: Some(bytes_to_hex(&verified.envelope_blake3(), alloc)),
        export_text: Some(copy_text(verified.wire(), alloc)),
        pcc_wire: Some(copy_text(verified.wire(), alloc)),
        reason: Some(format_scratch(alloc, format_args!(
            "k-induction proved at k={} ({} base proofs verified)",
            verified.k(), verified.base_count(),
        ))),
        ..ObligationReport::new(item, kind, ProveStatus::Proved, alloc)
    }
}

fn report_from_kind_verdict<'a>(
    item_name: &str,
    verdict: KIndVerdict<'a>,
    budget: ProveBudget,
    alloc: Alloc<'a>,
) -> ObligationReport<'a> {
    let kind = ObligationKind::WorldMachine;
    match verdict {
        KIndVerdict::Proved { verified, .. } => {
            report_verified_k_induction(item_name, kind, &verified, alloc)
        }
        KIndVerdict::ReachableViolation { violation_step, counterexample } => world_violation(
            item_name,
            &counterexample,
            format_scratch(alloc, format_args!(
                "k-induction reachable safety violation at step {violation_step}"
            )),
            alloc,
        ),
        KIndVerdict::BudgetExceeded { k_tried, conflicts } => bv_budget_report(
            item_name, kind, budget, conflicts, "state",
            format_args!("k-induction exceeded budget at k={k_tried} ({conflicts} conflicts)"),
            alloc,
        ),
        KIndVerdict::Refused { reason } => {
            report_refused(item_name, kind, copy_text(reason.as_str(), alloc), alloc)
        }
    }
}

fn report_from_liveness_verdict<'a>(
    item_name: &str,
    verdict: LivenessVerdict<'a>,
    budget: ProveBudget,
    alloc: Alloc<'a>,
) -> ObligationReport<'a> {
    let kind = ObligationKind::WorldMachine;
    match verdict {
        LivenessVerdict::Proved { name: _, rank_cert, envelope, verified } => {
            let mut report = report_verified_lrat(
                item_name, kind, &rank_cert, &[], &envelope, &verified, alloc,
            );
            report.reason = Some(copy_text(
                "well-founded unsigned ranking function strictly decreases on every non-done step",
                alloc,
            ));
            report
        }
        LivenessVerdict::Livelock(ce) => world_violation(
            item_name,
            &ce,
            copy_text("livelock counterexample: rank failed to decrease on non-done transition", alloc),
            alloc,
        ),
        LivenessVerdict::BudgetExceeded { conflicts } => bv_budget_report(
            item_name, kind, budget, conflicts, "state",
            format_args!("liveness rank proof exceeded budget ({conflicts} conflicts)"),
            alloc,
        ),
        LivenessVerdict::Refused { reason } => {
            report_refused(item_name, kind, copy_text(reason.as_str(), alloc), alloc)
        }
    }
}

/// Runs Blaze's built-in sans-IO world/state-machine induction, coinductive 1-step & k-induction,
/// and well-founded liveness ranking proof suite (`--validate-worlds`).
pub(crate) fn run_world_validation_suite<'a>(
    opts: ProveOpts,
    budget: ProveBudget,
    alloc: Alloc<'a>,
    reports: &mut Scratch<'a, ObligationReport<'a>>,
) {
    let retry = build_bounded_retry_world(alloc);
    let verdict = prove_world_machine(&retry, opts, alloc);
    with alloc = alloc { reports.push(report_from_verdict(
        retry.name.as_str(),
        ObligationKind::WorldMachine,
        verdict,
        budget,
        first_param(&retry.step_preserves_wf),
        alloc,
    )) };

    let bv_opts = bv_options(budget, opts.round_trip_export);

    let ring_verdict = prove_coinductive_invariant(&RingBufferMachine, bv_opts, alloc);
    with alloc = alloc { reports.push(report_from_coind_verdict(
        "coind::ring_buffer",
        ring_verdict,
        budget,
        alloc,
    )) };

    let retry_coind_verdict = prove_coinductive_invariant(&BoundedRetryMachine, bv_opts, alloc);
    with alloc = alloc { reports.push(report_from_coind_verdict(
        "coind::bounded_retry",
        retry_coind_verdict,
        budget,
        alloc,
    )) };

    let pipeline_k_verdict = prove_coinductive_k_induction(&PipelineStageMachine, 4, bv_opts, alloc);
    with alloc = alloc { reports.push(report_from_kind_verdict(
        "coind::pipeline_k2",
        pipeline_k_verdict,
        budget,
        alloc,
    )) };

    let countdown_live_verdict = prove_liveness_rank(&CountdownProgressMachine, bv_opts, alloc);
    with alloc = alloc { reports.push(report_from_liveness_verdict(
        "liveness::countdown",
        countdown_live_verdict,
        budget,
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
    budget: ProveBudget,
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
            let mut report = report_verified_lrat(
                name.as_str(), ObligationKind::Synthesized, &cert, &[], &envelope, &verified, alloc,
            );
            report.round_trip_verified = cert.fresh_verified;
            report.synthesized_expr = Some(copy_text(rust_source.as_str(), alloc));
            report.reason = Some(format_scratch(alloc, format_args!(
                "cegis rounds={cegis_rounds} pruned={candidates_pruned}"
            )));
            report
        }
        SynthVerdict::NotFound { candidates_checked, cegis_rounds } => ObligationReport {
            fuel_used: candidates_checked,
            hint: Some(if budget.step_fuel == 0 || u64::from(candidates_checked) >= budget.step_fuel {
                ProofHint::fuel_exhausted(
                    u64::from(candidates_checked), budget.step_fuel, 0, budget.conflict_fuel, fallback_name,
                )
            } else {
                ProofHint::opaque_operation(
                    "CEGIS candidate search",
                    "Prove a helper lemma for one result case, then split ensures(...) into cases that constrain the candidate.",
                )
            }),
            reason: Some(format_scratch(alloc, format_args!(
                "CEGIS did not find a verified implementation (checked={candidates_checked}, rounds={cegis_rounds})"
            ))),
            ..ObligationReport::new(fallback_name, ObligationKind::Synthesized, ProveStatus::Open, alloc)
        },
    }
}

/// Runs Blaze's built-in Proof-Carrying CEGIS synthesis demos (`max_u8`, `double_u16`,
/// `branchless_xor_swap_cancel_u16`), appending verified `ObligationKind::Synthesized` reports
/// carrying synthesized Rust expressions and `BLAZE-PCC-V1` envelopes.
pub(crate) fn run_synthesis_suite<'a>(
    settings: ProveSettings,
    alloc: Alloc<'a>,
    reports: &mut Scratch<'a, ObligationReport<'a>>,
) {
    let opts = settings.cegis();
    for (name, verdict) in [
        (MaxU8Spec.name(), synthesize_verified_impl(&MaxU8Spec, opts, alloc)),
        (DoubleU16Spec.name(), synthesize_verified_impl(&DoubleU16Spec, opts, alloc)),
        (XorSwapCancelU16Spec.name(), synthesize_verified_impl(&XorSwapCancelU16Spec, opts, alloc)),
    ] {
        with alloc = alloc { reports.push(report_from_synth_verdict(name, verdict, settings.budget, alloc)) };
    }
}

// ============================================================================
// Part C3: Language Safety Metatheorems (`--verify-language`) & PCC Audit (`--verify-pcc`)
// ============================================================================

// The certificate suites expose distinct report types with the same evidence fields.
macro_rules! append_suite {
    ($alloc:ident, $reports:ident, $suite:ident, $planted:path, $control:ident, $normal:ident) => {{
        let suite = with alloc = $alloc { $suite() };
        for rep in suite.as_slice() {
            let kind = if rep.kind == $planted {
                ObligationKind::$control
            } else {
                ObligationKind::$normal
            };
            push_suite_report(
                rep.name.as_str(),
                kind,
                rep.passed,
                rep.summary.as_str(),
                rep.verified.as_ref(),
                rep.pcc_wire.as_ref().map(|wire| wire.as_str()),
                rep.counterexample.as_ref().map(|text| text.as_str()),
                $alloc,
                $reports,
            );
        }
    }};
}

/// Runs Blaze's 6 machine-checked language safety metatheorems and 3 causal planted-soundness-hole
/// controls (`--verify-language`), appending all 9 structured reports into `reports`.
pub fn run_language_safety_suite<'a>(
    alloc: Alloc<'a>,
    reports: &mut Scratch<'a, ObligationReport<'a>>,
) {
    append_suite!(
        alloc, reports, verify_language_safety_suite,
        LangPropertyKind::PlantedSoundnessControl, LanguageControl, LanguageSafety
    );
}

fn push_suite_report<'a>(
    item: &str,
    kind: ObligationKind,
    passed: bool,
    summary: &str,
    verified: Option<&VerifiedArtifact<'a>>,
    pcc_wire: Option<&str>,
    counterexample: Option<&str>,
    alloc: Alloc<'a>,
    reports: &mut Scratch<'a, ObligationReport<'a>>,
) {
    let control = matches!(kind, ObligationKind::LanguageControl | ObligationKind::FlowControl
        | ObligationKind::BackendControl | ObligationKind::MemoryControl | ObligationKind::CertifiedOptControl);
    if passed && !control && (verified.is_none() || pcc_wire.is_none()) {
        with alloc = alloc { reports.push(report_refused(
            item, kind, copy_text("missing verified suite certificate or wire", alloc), alloc,
        )) };
        return;
    }
    let status = if passed {
        ProveStatus::Proved
    } else if counterexample.is_some() {
        ProveStatus::Refuted
    } else {
        ProveStatus::Refused
    };
    let mut report = ObligationReport::new(item, kind, status, alloc);
    report.reason = Some(copy_text(summary, alloc));
    report.counterexample = counterexample.map(|text| copy_text(text, alloc));
    if passed {
        let (digest, steps) = match verified {
            Some(v) => (bytes_to_hex(&v.envelope_blake3(), alloc), v.checked_steps().max(1)),
            None => (blake3_hex(summary.as_bytes(), alloc), 1),
        };
        report.round_trip_verified = true;
        report.cert_blake3 = Some(digest);
        report.proof_steps = steps;
        report.export_text = pcc_wire.map(|wire| copy_text(wire, alloc));
        report.pcc_wire = pcc_wire.map(|wire| copy_text(wire, alloc));
    }
    with alloc = alloc { reports.push(report) };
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
    run_suites_with_conflict_limit(
        prove_opts, cert_opts, DEFAULT_BUDGET.conflict_fuel, alloc, reports,
    );
}

fn run_suites_with_conflict_limit<'a>(
    prove_opts: ProveOpts,
    cert_opts: CertValidateOpts,
    conflict_fuel: u64,
    alloc: Alloc<'a>,
    reports: &mut Scratch<'a, ObligationReport<'a>>,
) {
    run_language_safety_suite(alloc, reports);

    append_suite!(
        alloc, reports, verify_flow_soundness_suite,
        FlowSoundnessKind::PlantedSoundnessRegressionControl, FlowControl, FlowSoundness
    );
    append_suite!(
        alloc, reports, verify_backend_and_runtime_suite,
        BackendRuntimeKind::PlantedBugControl, BackendControl, BackendRuntime
    );
    append_suite!(
        alloc, reports, verify_memory_and_array_suite,
        MemoryArrayKind::PlantedOobControl, MemoryControl, MemoryArray
    );

    let rewrites = with alloc = alloc { guard(verify_optimizer_rewrite_suite(), alloc) };
    for rep in rewrites.0.as_slice() {
        let kind = if rep.is_planted_control {
            ObligationKind::CertifiedOptControl
        } else {
            ObligationKind::CertifiedOpt
        };
        push_suite_report(
            rep.name.as_str(),
            kind,
            rep.passed,
            rep.summary.as_str(),
            rep.verified.as_ref(),
            rep.pcc_wire.as_ref().map(|wire| wire.as_str()),
            None,
            alloc,
            reports,
        );
    }

    let lir = ProveBudget::new(u64::from(cert_opts.fuel), conflict_fuel, cert_opts.seed);
    let budget = ProveBudget::new(u64::from(prove_opts.fuel), conflict_fuel, prove_opts.seed);
    run_lir_validation_suite(cert_opts, lir, alloc, reports);
    run_world_validation_suite(prove_opts, budget, alloc, reports);
    run_synthesis_suite(
        ProveSettings { budget, round_trip: prove_opts.round_trip_export }, alloc, reports,
    );
}

/// Audits either proof-carrying wire format against [`EffectManifest::pure_total`].
pub fn verify_pcc_file_text<'a>(
    label: &str,
    wire: &str,
    alloc: Alloc<'a>,
    reports: &mut Scratch<'a, ObligationReport<'a>>,
) {
    let policy = EffectManifest::pure_total();
    let report = match verify_any_pcc_wire(wire, &policy, alloc) {
        Ok(VerifiedWire::KInduction(verified)) => {
            report_verified_k_induction(label, ObligationKind::PccAudit, &verified, alloc)
        }
        Ok(VerifiedWire::Pcc(verified)) => ObligationReport {
            round_trip_verified: true,
            proof_steps: verified.checked_steps().max(1),
            cert_blake3: Some(bytes_to_hex(&verified.envelope_blake3(), alloc)),
            pcc_wire: Some(copy_text(wire, alloc)),
            reason: Some(format_scratch(alloc, format_args!(
                "verified BLAZE-PCC-V1 item `{}` ({:?}, {} checked steps)",
                verified.item(), verified.kind(), verified.checked_steps(),
            ))),
            ..ObligationReport::new(label, ObligationKind::PccAudit, ProveStatus::Proved, alloc)
        },
        Err(err) => report_refused(label, ObligationKind::PccAudit, copy_text(err.as_str(), alloc), alloc),
    };
    with alloc = alloc { reports.push(report) };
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
        // Both positions are in the original slice since 1 <= kept <= read < len.
        let slice = values.as_slice();
        let Some((last, next)) = slice.get(kept - 1).zip(slice.get(read)) else {
            return;
        };
        if !same(last, next) {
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
    let mut items: Scratch<'_, (bool, &str)> = with alloc = Alloc::of(frame) {
        Scratch::with_capacity(entries.len().min(4096))
    };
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
            EntryKind::File | EntryKind::Link | EntryKind::Other
            | EntryKind::Gone | EntryKind::Unknown => {}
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
            Ok(Some(_)) | Ok(None) | Err(_) => {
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
    let mut out = with alloc = Alloc::of(frame) { guard(CapString::with_capacity(raw.len().min(4096)), alloc) };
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
    let capacity = base.len().saturating_add(1).saturating_add(clean_r.0.len()).min(4096);
    let mut combined = with alloc = Alloc::of(frame) { guard(CapString::with_capacity(capacity), alloc) };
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

struct TcbAudit<'r, 'a> {
    file: &'r str,
    alloc: Alloc<'a>,
    out: &'r mut Scratch<'a, TcbAuditEntry<'a>>,
}

impl<'a> TcbAudit<'_, 'a> {
    fn record(
        &mut self,
        item: Guarded<'a, CapString>,
        kind: TcbEntryKind,
        reason: Guarded<'a, CapString>,
        span_text: &str,
        byte_offset: u32,
    ) {
        let alloc = self.alloc;
        let blake3_hex = tcb_entry_digest(
            self.file, item.0.as_str(), kind, reason.0.as_str(), span_text, alloc,
        );
        with alloc = alloc {
            self.out.push(TcbAuditEntry {
                file: copy_text(self.file, alloc),
                item,
                kind,
                reason,
                blake3_hex,
                byte_offset,
            })
        };
    }

    fn unsafe_site(
        &mut self,
        tree: &CstTree<'_, 'a>,
        node: u32,
        parent: Option<u32>,
        item: Guarded<'a, CapString>,
        covered: bool,
    ) {
        let Some(site) = tree.get(node) else { return };
        let (proof, trust) = unsafe_attributes(tree, node, parent, self.alloc);
        let (trusted, unproven) = if site.kind == SyntaxKind::IMPL {
            (TcbEntryKind::TrustedUnsafeImpl, TcbEntryKind::UnprovenUnsafeImpl)
        } else {
            (TcbEntryKind::TrustedUnsafeBlock, TcbEntryKind::UnprovenUnsafeBlock)
        };
        let (kind, reason) = if let Some(reason) = trust {
            (trusted, reason)
        } else if !covered && proof.map_or(true, is_vacuous_proof_pred) {
            let missing = "missing #[blaze::proof(..)] or #[blaze::trust(unsafe, reason = \"..\")]";
            (unproven, copy_text(missing, self.alloc))
        } else {
            return;
        };
        self.record(item, kind, reason, node_source(tree, node), site.start);
    }
}

/// Walks a function body collecting `#[blaze::trust]` and unproven `unsafe { ... }` TCB entries.
fn collect_tcb_unsafe_blocks_rec<'a>(
    tree: &CstTree<'_, 'a>,
    node: u32,
    parent: Option<u32>,
    audit: &mut TcbAudit<'_, 'a>,
    fn_name: &str,
    covered: bool,
    block_counter: &mut usize,
    depth: u32,
) {
    if depth >= MAX_EXPR_DEPTH || tree.get(node).is_none() {
        audit.record(
            copy_text(fn_name, audit.alloc),
            TcbEntryKind::UnprovenUnsafeBlock,
            copy_text("incomplete unsafe block traversal", audit.alloc),
            node_source(tree, node),
            tree.get(node).map_or(0, |n| n.start),
        );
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
        let idx = *block_counter;
        *block_counter += 1;
        let item = format_scratch(audit.alloc, format_args!("{fn_name}::unsafe#{idx}"));
        audit.unsafe_site(tree, node, parent, item, covered);
    }
    for c in tree.children(node) {
        collect_tcb_unsafe_blocks_rec(
            tree, c, Some(node), audit, fn_name, covered, block_counter, depth + 1,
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
    let mut audit = TcbAudit { file: display_path, alloc, out };
    if tree.parse_errors != 0 || tree.nodes.is_empty() {
        audit.record(
            copy_text("<source>", alloc),
            TcbEntryKind::UnprovenUnsafeBlock,
            copy_text("could not parse source for unsafe audit", alloc),
            source,
            0,
        );
        return;
    }

    // CST nodes are appended on entry in nondecreasing start order. Among extern
    // blocks starting at or before a function, only the greatest end matters.
    let mut extern_blocks = tree.nodes.as_slice().iter()
        .filter(|node| node.kind == SyntaxKind::EXTERN_BLOCK)
        .peekable();
    let mut extern_end: Option<u32> = None;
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
                        if !tree.get(item_id).is_some_and(|ch| ch.kind == SyntaxKind::FN) {
                            continue;
                        }
                        if let Some(fname) = tree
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
                audit.record(
                    fns_buf, TcbEntryKind::ExternFfiBlock, copy_text("extern FFI boundary", alloc),
                    node_source(&tree, node_id), node.start,
                );
            }
            SyntaxKind::IMPL => {
                if tree.first_child_of_kind(node_id, SyntaxKind::UNSAFE_KW).is_none() {
                    continue;
                }
                let span_text = node_source(&tree, node_id);
                let header = match span_text.find('{') {
                    Some(pos) => span_text.get(..pos).unwrap_or(span_text).trim(),
                    None => span_text,
                };
                audit.unsafe_site(&tree, node_id, None, copy_text(header, alloc), false);
            }
            SyntaxKind::FN => {
                while let Some(block) = extern_blocks.next_if(|b| b.start <= node.start) {
                    extern_end = Some(extern_end.unwrap_or(0).max(block.end));
                }
                if extern_end.is_some_and(|end| node.end <= end) {
                    continue;
                }
                let body = tree.first_child_of_kind(node_id, SyntaxKind::BLOCK_EXPR);
                let is_unsafe_fn = tree.first_child_of_kind(node_id, SyntaxKind::UNSAFE_KW).is_some();
                let abi_node = tree.first_child_of_kind(node_id, SyntaxKind::ABI);
                if body.is_none() && !is_unsafe_fn && abi_node.is_none() {
                    continue;
                }
                let fn_name = tree
                    .first_child_of_kind(node_id, SyntaxKind::NAME)
                    .and_then(|n| tree.find_token(n, SyntaxKind::IDENT, 0))
                    .unwrap_or("<anonymous>");

                let mut trust_reason: Option<Guarded<'a, CapString>> = None;
                let mut has_requires = false;
                let mut has_any_contract = false;
                for c in tree.children(node_id) {
                    let Some(ch) = tree.get(c) else { continue };
                    if ch.kind == SyntaxKind::ATTR && trust_reason.is_none() {
                        trust_reason = extract_blaze_trust_reason(&tree, c, alloc);
                    } else if ch.kind == SyntaxKind::SPEC_CLAUSE {
                        has_any_contract = true;
                        if tree.children(c).next().and_then(|id| tree.get(id))
                            .is_some_and(|k| k.kind == SyntaxKind::REQUIRES_KW)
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
                    let reason = format_scratch(alloc, format_args!("extern FFI function ({abi_str})"));
                    audit.record(
                        copy_text(fn_name, alloc), TcbEntryKind::ExternFfiFn, reason, span_text, node.start,
                    );
                }

                let fn_has_trust = trust_reason.is_some();
                if let Some(reason) = trust_reason {
                    audit.record(
                        copy_text(fn_name, alloc), TcbEntryKind::TrustedUnsafeFn, reason, span_text, node.start,
                    );
                } else if is_unsafe_fn && !has_requires {
                    let reason = copy_text(
                        "missing requires(..) contract or #[blaze::trust(unsafe, reason = \"..\")]",
                        alloc,
                    );
                    audit.record(
                        copy_text(fn_name, alloc), TcbEntryKind::UnprovenUnsafeFn, reason, span_text, node.start,
                    );
                }

                if let Some(body_node) = body {
                    let mut block_counter = 0usize;
                    collect_tcb_unsafe_blocks_rec(
                        &tree, body_node, None, &mut audit, fn_name, has_any_contract || fn_has_trust,
                        &mut block_counter, 0,
                    );
                }
            }
            proof_syntax!(types) | proof_syntax!(operators) | proof_syntax!(expressions) | proof_syntax!(literals)
            | proof_syntax!(patterns) | proof_syntax!(statements) | SyntaxKind::SELF_PARAM | SyntaxKind::PARAM
            | SyntaxKind::REQUIRES_KW | SyntaxKind::ENSURES_KW | SyntaxKind::RECOMMENDS_KW
            | SyntaxKind::DECREASES_KW | proof_syntax!(remaining) => {}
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
        guard(CapString::with_capacity(entries.len().min(256) * 160 + 256), alloc)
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
        guard(CapString::with_capacity(entries.len().min(256) * 220 + 256), alloc)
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
            write_json_optional(&mut out, rep.cert_blake3.as_ref());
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

/// Exclusions from both workspace resolution and receipts are sorted for the walk.
fn is_excluded_dir(rel_path: &str, excluded_dirs: &[&str]) -> bool {
    !rel_path.is_empty() && excluded_dirs.binary_search(&rel_path).is_ok()
}

/// One source buffer and one set of sinks per scan, shared across targets and dirty files.
/// Receipts are per walk since incremental scans already have stamps for known files.
struct VerifyScan<'r, 'f> {
    cx: &'r Cx,
    size_policy: SizeLimitPolicy,
    prove_opts: ProveSettings,
    scratch: Bytes<'f>,
    err: &'r Out,
    frame: &'f Frame,
    alloc: Alloc<'static>,
    stats: &'r mut VerifyScanStats,
    reports: &'r mut Scratch<'static, ObligationReport<'static>>,
    tcb_audit: Option<&'r mut Scratch<'static, TcbAuditEntry<'static>>>,
}

impl<'r, 'f> VerifyScan<'r, 'f> {
    fn oversized(
        &mut self,
        display: &str,
        len: impl core::fmt::Display,
        receipt: Option<&mut ReceiptCollector<'f>>,
    ) -> Result<(), CliError> {
        match self.size_policy {
            SizeLimitPolicy::FailLoudly => {
                let msg = format_scratch(Alloc::of(self.frame), format_args!(
                    "error: `{display}` ({len} bytes) exceeds `blaze prove` single-file limit ({MAX_SOURCE_FILE_BYTES} bytes)\n"
                ));
                self.err.write_all(self.cx, msg.0.as_bytes())?;
                Err(CliError::Text {
                    what: "source file exceeds `blaze prove` single-file size limit",
                })
            }
            SizeLimitPolicy::SkipAndCount => {
                self.stats.skipped_oversized += 1;
                if let Some(rec) = receipt {
                    rec.complete = false;
                }
                Ok(())
            }
        }
    }

    /// Use a walk or batched look when available. Check size again after reading in
    /// case the file grew, and audit before filtering out files without obligations.
    fn source_file(
        &mut self,
        dir: &Dir<ReadWrite>,
        path: &Path,
        display: &str,
        known_look: Option<Look>,
        mut receipt: Option<&mut ReceiptCollector<'f>>,
    ) -> Result<(), CliError> {
        self.stats.files_walked += 1;
        let pre_stamp = if let Some(look) = known_look {
            Some((look.len, stamp_from_look(look)))
        } else {
            dir.stat(self.cx, path)?.map(|meta| (meta.len, meta.stamp))
        };
        if let Some((meta_len, stamp)) = pre_stamp {
            if meta_len > MAX_SOURCE_FILE_BYTES_U64 {
                return self.oversized(display, meta_len, receipt);
            }
            if let Some(rec) = receipt.as_deref_mut() {
                rec.record_meta(path.as_str(), ReceiptEntryKind::SourceFile, stamp, self.frame);
            }
        } else if let Some(rec) = receipt.as_deref_mut() {
            rec.complete = false;
        }

        self.scratch.truncate(0);
        dir.read_all(self.cx, path, &mut self.scratch)?;
        self.stats.files_read += 1;
        let len = self.scratch.as_slice().len();
        if len > MAX_SOURCE_FILE_BYTES {
            return self.oversized(display, len, receipt);
        }

        if !matches!(pre_stamp, Some((expected, _)) if usize::try_from(expected) == Ok(len)) {
            return Err(CliError::Text { what: "missing source metadata or source length changed during verification" });
        }
        let text = core::str::from_utf8(self.scratch.as_slice()).map_err(|_| CliError::Text {
            what: "source file is not valid UTF-8",
        })?;
        if let Some(audit_out) = self.tcb_audit.as_deref_mut() {
            collect_tcb_audit_entries(display, text, self.alloc, audit_out);
        }
        if self.size_policy == SizeLimitPolicy::FailLoudly || self.tcb_audit.is_some()
            || source_may_have_verification_obligations(text)
        {
            self.stats.files_parsed += 1;
            prove_source_text(display, text, self.prove_opts, self.alloc, self.reports);
        }
        Ok(())
    }

    /// Discover files in walk order, recording directory stamps before file stamps.
    fn walk(
        &mut self,
        dir: &Dir<ReadWrite>,
        start_rel: Option<&Path>,
        start_kind: ReceiptEntryKind,
        prefix: &str,
        excluded_dirs: &[&str],
        mut receipt: Option<&mut ReceiptCollector<'f>>,
    ) -> Result<(), CliError> {
        let frame = self.frame;
        if let Some(start) = start_rel {
            if let Some(rec) = receipt.as_deref_mut() {
                rec.record_path(self.cx, dir, start, start_kind, frame);
            }
        } else if let Some(rec) = receipt.as_deref_mut() {
            match dir.own_entries(self.cx) {
                Ok(own) => rec.set_root_entries_hex(compute_root_entries_hex(&own, excluded_dirs, frame)),
                Err(e) => {
                    bstd::error::ignored(e, VerifyIgnore::ReceiptCacheBestEffort);
                    rec.complete = false;
                }
            }
        }

        let mut rs_files: Scratch<'f, (Path, Look)> = with alloc = Alloc::of(frame) { Scratch::new() };
        let mut visited_dirs: Scratch<'f, (Path, Look)> = with alloc = Alloc::of(frame) { Scratch::new() };
        let mut incomplete = false;
        dir.walk(self.cx, start_rel, WALK_LIMITS, frame, |entries, enter| {
            for (i, (name, kind)) in entries.iter().enumerate() {
                match kind {
                    EntryKind::Dir if !should_skip_dir(name) => {
                        let path = entries.path(i)?;
                        if !is_excluded_dir(path.as_str(), excluded_dirs) {
                            with alloc = Alloc::of(frame) { visited_dirs.push((path, entries.look(i))) };
                            enter.enter(i);
                        }
                    }
                    EntryKind::File if name.ends_with(".rs") => {
                        let path = entries.path(i)?;
                        with alloc = Alloc::of(frame) { rs_files.push((path, entries.look(i))) };
                    }
                    EntryKind::Gone | EntryKind::Unknown => incomplete = true,
                    EntryKind::Link | EntryKind::Other if name.ends_with(".rs") => incomplete = true,
                    EntryKind::Dir | EntryKind::File | EntryKind::Link | EntryKind::Other => {}
                }
            }
            Ok::<(), bstd::path::PathError>(())
        })
        .map_err(|e| match e {
            bstd::fs::WalkError::Fs(fs_err) => CliError::Fs(fs_err),
            bstd::fs::WalkError::Name(p_err) | bstd::fs::WalkError::Visit(p_err) => {
                CliError::Path(p_err)
            }
            bstd::fs::WalkError::Limit { .. }
            | bstd::fs::WalkError::NotAFolder { .. }
            | bstd::fs::WalkError::NoSuchEntry { .. } => CliError::Text {
                what: "directory walk exceeded `blaze prove` bounds",
            },
        })?;

        if incomplete {
            return Err(CliError::Text { what: "incomplete or unsupported source directory entry" });
        }
        if let Some(rec) = receipt.as_deref_mut() {
            for (dpath, look) in visited_dirs.iter() {
                rec.record_meta(dpath.as_str(), ReceiptEntryKind::SubDir, stamp_from_look(*look), frame);
            }
        }

        for (path, look) in rs_files.iter() {
            let prefixed = if prefix.is_empty() {
                None
            } else {
                Some(format_scratch(Alloc::of(frame), format_args!("{prefix}/{}", path.as_str())))
            };
            let display = prefixed.as_ref().map_or(path.as_str(), |name| name.0.as_str());
            self.source_file(dir, path, display, Some(*look), receipt.as_deref_mut())?;
        }
        Ok(())
    }

    /// Absolute targets use the parent directory capability. Relative targets use the checkout.
    fn target_path(&mut self, fs: &Fs, raw: &str) -> Result<(), CliError> {
        if raw.starts_with('/') {
            let trimmed = raw.trim_end_matches('/');
            let Some((folder, leaf)) = trimmed.rsplit_once('/') else {
                return Err(CliError::Text {
                    what: "prove target path has no parent directory",
                });
            };
            let is_file = leaf.ends_with(".rs");
            let (parent, name) = if is_file {
                folder.rsplit_once('/').ok_or(CliError::Text {
                    what: "prove target file is not beneath a directory",
                })?
            } else {
                (folder, leaf)
            };
            let home = if parent.is_empty() { "/" } else { parent };
            let dir = fs.home(self.cx, home, &Path::new(name)?).map_err(|_| CliError::Text {
                what: "prove target directory could not be opened",
            })?;
            if is_file {
                return self.source_file(&dir, &Path::new(leaf)?, trimmed, None, None);
            }
            return self.walk(&dir, None, ReceiptEntryKind::TargetDir, trimmed, &[], None);
        }

        let cleaned = clean_rel(raw, self.frame);
        let root = fs.root();
        let start = if cleaned.0.is_empty() {
            // Default directory `.`: prefer `src/` if present, otherwise walk `.`.
            let src = Path::new("src")?;
            if root.stat(self.cx, &src)?.is_some_and(|meta| meta.dir) {
                Some(src)
            } else {
                None
            }
        } else {
            let path = Path::new(cleaned.0.as_str())?;
            match root.stat(self.cx, &path)? {
                Some(meta) if meta.dir => Some(path),
                Some(_) => return self.source_file(&root, &path, cleaned.0.as_str(), None, None),
                None => return Err(CliError::Text { what: "prove target path not found" }),
            }
        };
        self.walk(&root, start.as_ref(), ReceiptEntryKind::TargetDir, "", &[], None)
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

/// Compare leaf names modulo Cargo's `-`/`_` equivalence without allocating normalized strings.
fn compare_pkg_names(left: &str, right: &str) -> core::cmp::Ordering {
    let normalize = |b: u8| if b == b'_' { b'-' } else { b };
    left.bytes().map(normalize).cmp(right.bytes().map(normalize))
}

/// Probe literal members lazily in request order, preserving manifest order for equal leaves.
/// A single cursor per equivalent leaf and a cache of exact matches let every member be read
/// at most once, even when many requested names differ only in hyphens and underscores.
fn probe_literal_members<'f>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    requested: &[&str],
    pending: &mut [(&str, bool)],
    members: &[&'f str],
    targets: &mut Scratch<'f, &'f str>,
    frame: &'f Frame,
) -> Result<(), CliError> {
    struct Candidate<'a> {
        leaf: &'a str,
        order: usize,
        consumed: usize,
    }

    let mut index = with alloc = Alloc::of(frame) { Scratch::with_capacity(members.len().min(4096)) };
    for (order, &dir) in members.iter().enumerate() {
        let leaf = dir.rsplit('/').next().unwrap_or(dir);
        with alloc = Alloc::of(frame) { index.push(Candidate { leaf, order, consumed: 0 }) };
    }
    index.sort_unstable_by(|a, b| compare_pkg_names(a.leaf, b.leaf).then(a.order.cmp(&b.order)));

    for &pkg in requested {
        let Ok(slot) = pending.binary_search_by(|&(name, _)| name.cmp(pkg)) else {
            continue;
        };
        let first = index.as_slice().partition_point(|entry| compare_pkg_names(entry.leaf, pkg).is_lt());
        let candidates = index.as_mut_slice().get_mut(first..).ok_or(CliError::Text {
            what: "invalid workspace candidate range",
        })?;
        while !pending.get(slot).ok_or(CliError::Text {
            what: "invalid requested package slot",
        })?.1 {
            let Some(cursor) = candidates.first().map(|head| head.consumed) else {
                break;
            };
            let Some(entry) = candidates.get(cursor) else {
                break;
            };
            if !compare_pkg_names(entry.leaf, pkg).is_eq() {
                break;
            }
            let &dir = members.get(entry.order).ok_or(CliError::Text {
                what: "invalid workspace member order",
            })?;
            // A successful lookup proves cursor < candidates.len().
            candidates.first_mut().ok_or(CliError::Text {
                what: "missing workspace candidate head",
            })?.consumed = cursor + 1;
            let manifest = join_rel(dir, "Cargo.toml", frame);
            let Some(name) = read_manifest_pkg_name(cx, root, manifest.0.as_str(), frame)?
                .filter(|name| compare_pkg_names(name, pkg).is_eq()) else { continue };
            let Ok(found) = pending.binary_search_by(|&(key, _)| key.cmp(name)) else { continue };
            let (_, selected) = pending.get_mut(found).ok_or(CliError::Text {
                what: "invalid matched package slot",
            })?;
            if !*selected {
                *selected = true;
                with alloc = Alloc::of(frame) { targets.push(dir) };
            }
        }
    }
    Ok(())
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
fn manifest_str<'a>(units: &'a LayoutUnits<'a>, id: u32) -> Result<&'a str, CliError> {
    let idx = usize::try_from(id).map_err(|_| CliError::Text { what: "manifest index overflow" })?;
    units.manifests.get(idx).map(|s| s.as_str()).filter(|s| !s.is_empty())
        .ok_or(CliError::Text { what: "missing verification manifest" })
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
                        let mut out = with alloc = Alloc::of(frame) { Scratch::with_capacity(listing.dirs.len().min(4096)) };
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
    /// child directories to skip during descent (including independently walked targets),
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

    // A member invocation without selectors needs no root manifest probe.
    let requested: &[&str] = if packages.is_empty() {
        if !located.member.is_empty() {
            let mut member_dirs = with alloc = Alloc::of(frame) { Scratch::with_capacity(1) };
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
        &[]
    } else {
        match crate::pkg_selector::expand_package_specs(cx, &root, packages, frame, alloc)? {
            crate::pkg_selector::ExpandedPackages::Plain => packages,
            crate::pkg_selector::ExpandedPackages::Query { packages: names } => {
                if names.is_empty() {
                    return Ok(ResolvedVerifyScope::Skip);
                }
                names
            }
        }
    };

    let mut literal_members: Scratch<'f, &'f str> = with alloc = Alloc::of(frame) { Scratch::new() };
    let mut glob_parent_dirs: Scratch<'f, &'f str> = with alloc = Alloc::of(frame) { Scratch::new() };
    let mut has_root_glob = false;
    let mut has_globs = false;
    let mut has_exclude = false;
    let mut is_workspace = false;
    let mut has_root_pkg = false;
    let mut root_pkg_name: Option<&'f str> = None;
    let mut malformed_members = false;
    let mut root_bytes = Bytes::new_in(frame, "verify root manifest");
    match root.read_all(cx, &Path::new(manifest_rel)?, &mut root_bytes) {
        Ok(_) => match core::str::from_utf8(root_bytes.as_slice()) {
            Ok(root_text) => {
                if let Err(e) = blaze_toml::Document::with_parsed(root_text, blaze_toml::Limits::CARGO, frame, |doc| {
                    let tbl = doc.root();
                    if let Some(package) = tbl.get("package") {
                        has_root_pkg = true;
                        if let Some(name) = package.get("name").and_then(|v| v.as_str()).filter(|s| !s.is_empty()) {
                            root_pkg_name = Some(frame.alloc_str(name));
                        }
                    }
                    if let Some(ws) = tbl.get("workspace") {
                        is_workspace = true;
                        has_exclude = ws.get("exclude").is_some();
                        if let Some(members) = ws.get("members") {
                            if !members.is_array() {
                                malformed_members = true;
                                return;
                            }
                            for item in members.children() {
                                let Some(raw) = item.as_str().filter(|s| !s.is_empty()) else {
                                    malformed_members = true;
                                    return;
                                };
                                if !is_glob_member(raw) {
                                    let joined = join_rel(ws_start, raw, frame);
                                    with alloc = Alloc::of(frame) { literal_members.push(&*frame.alloc_str(joined.0.as_str())) };
                                    continue;
                                }
                                has_globs = true;
                                if requested.is_empty() {
                                    let parent = glob_member_parent_dir(ws_start, raw, frame);
                                    if parent.0.is_empty() {
                                        has_root_glob = true;
                                    } else {
                                        with alloc = Alloc::of(frame) { glob_parent_dirs.push(&*frame.alloc_str(parent.0.as_str())) };
                                    }
                                }
                            }
                        }
                    }
                }) {
                    return Err(CliError::Program(crate::ManifestRefused::of(&e, frame)));
                }
            }
            Err(_) => return Err(CliError::Text { what: "verification manifest is not UTF-8" }),
        },
        Err(e) => return Err(CliError::Fs(e)),
    }
    if malformed_members {
        return Err(CliError::Text { what: "malformed verification workspace member list" });
    }

    let mut target_dirs: Scratch<'f, &'f str> = with alloc = Alloc::of(frame) { Scratch::with_capacity(requested.len().min(4096)) };
    let mut excluded_dirs: Scratch<'f, &'f str> = with alloc = Alloc::of(frame) { Scratch::new() };
    if !requested.is_empty() {
        let mut selected_root = false;
        let mut pending = with alloc = Alloc::of(frame) { Scratch::with_capacity(requested.len().min(4096)) };
        for &pkg in requested {
            if root_pkg_name == Some(pkg) {
                selected_root = true;
            } else {
                with alloc = Alloc::of(frame) { pending.push((pkg, false)) };
            }
        }
        if selected_root {
            with alloc = Alloc::of(frame) { target_dirs.push(frame.alloc_str(ws_start)) };
        }
        pending.sort_unstable();
        dedup_sorted(&mut pending);
        if !pending.is_empty() {
            probe_literal_members(
                cx, &root, requested, pending.as_mut_slice(), literal_members.as_slice(), &mut target_dirs, frame,
            )?;
        }

        // Layout supplies non-literal matches and exact child exclusions for a selected root.
        if pending.iter().any(|&(_, found)| !found) || (selected_root && is_workspace && has_globs) {
            with_verify_layout(cx, &root, ws_start, frame, |units| {
                for member in units.members.iter() {
                    let name = member.name.as_str();
                    let Ok(slot) = pending.binary_search_by(|&(key, _)| key.cmp(name)) else {
                        continue;
                    };
                    let (_, selected) = pending.as_mut_slice().get_mut(slot).ok_or(CliError::Text {
                        what: "invalid layout package slot",
                    })?;
                    if !*selected {
                        *selected = true;
                        let dir_name = parent_rel(manifest_str(units, member.manifest.0)?);
                        selected_root |= dir_name == ws_start;
                        with alloc = Alloc::of(frame) { target_dirs.push(frame.alloc_str(dir_name)) };
                    }
                }
                if selected_root && is_workspace {
                    for member in units.members.iter() {
                        let dir_name = parent_rel(manifest_str(units, member.manifest.0)?);
                        if !dir_name.is_empty() && dir_name != ws_start {
                            with alloc = Alloc::of(frame) { excluded_dirs.push(frame.alloc_str(dir_name)) };
                        }
                    }
                }
                Ok(())
            })?;
        } else if selected_root && is_workspace {
            for &member in literal_members.as_slice() {
                if !member.is_empty() && member != ws_start {
                    with alloc = Alloc::of(frame) { excluded_dirs.push(member) };
                }
            }
        }
        if pending.iter().any(|&(_, found)| !found) {
            return Err(CliError::Text { what: "requested package missing from verification scope" });
        }
    } else if !is_workspace {
        with alloc = Alloc::of(frame) { target_dirs.push(frame.alloc_str(ws_start)) };
    } else if !has_globs && !has_exclude && !has_root_pkg && !literal_members.is_empty() {
        target_dirs = literal_members;
    } else {
        with_verify_layout(cx, &root, ws_start, frame, |units| {
            for member in units.members.iter() {
                let path = manifest_str(units, member.manifest.0)?;
                with alloc = Alloc::of(frame) { target_dirs.push(frame.alloc_str(parent_rel(path))) };
            }
            Ok(())
        })?;
    }

    if target_dirs.is_empty() {
        return Ok(ResolvedVerifyScope::Skip);
    }
    target_dirs.sort_unstable();
    dedup_sorted(&mut target_dirs);
    glob_parent_dirs.sort_unstable();
    dedup_sorted(&mut glob_parent_dirs);
    // Each target has its own walk and receipt stamp. Skip it when descending
    // from another target so a root and its members never verify the same file twice.
    for &target in target_dirs.as_slice() {
        if !target.is_empty() {
            with alloc = Alloc::of(frame) { excluded_dirs.push(target) };
        }
    }
    excluded_dirs.sort_unstable();
    dedup_sorted(&mut excluded_dirs);

    Ok(ResolvedVerifyScope::Workspace {
        root,
        manifest_rel,
        target_dirs,
        excluded_dirs,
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
    let mut sorted: Scratch<'_, &str> = with alloc = Alloc::of(frame) { Scratch::with_capacity(packages.len().min(4096)) };
    for &p in packages {
        with alloc = Alloc::of(frame) { sorted.push(p) };
    }
    sorted.sort_unstable();
    dedup_sorted(&mut sorted);

    let mut buf = guard(CapString::new(), Alloc::of(frame));
    with alloc = buf.1 { buf.0.push_str(VERIFY_RECEIPT_HEADER) };
    with alloc = buf.1 { buf.0.push('\n') };
    with alloc = buf.1 { format_into(&mut buf.0, format_args!("D:{:?}:", dir.map(str::len))) };
    if let Some(d) = dir {
        with alloc = buf.1 { buf.0.push_str(d) };
    }
    with alloc = buf.1 { buf.0.push('\n') };
    with alloc = buf.1 { format_into(&mut buf.0, format_args!("M:{:?}:", manifest_path.map(str::len))) };
    if let Some(m) = manifest_path {
        with alloc = buf.1 { buf.0.push_str(m) };
    }
    with alloc = buf.1 { buf.0.push('\n') };
    for &p in sorted.as_slice() {
        with alloc = buf.1 { format_into(&mut buf.0, format_args!("P:{}:", p.len())) };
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
fn process_moved_dir_listing<'f>(
    scan: &mut VerifyScan<'_, 'f>,
    root: &Dir<ReadWrite>,
    listed: &Entries,
    known_dirs: &[&str],
    known_files: &[&str],
    excluded_dirs: &[&str],
    new_collector: &mut ReceiptCollector<'f>,
) -> Result<(), CliError> {
    scan.stats.dirs_listed += 1;
    for (i, (name, kind)) in listed.iter().enumerate() {
        match kind {
            EntryKind::Dir if !should_skip_dir(name) => {
                let child_path = listed.path(i)?;
                if !is_excluded_dir(child_path.as_str(), excluded_dirs)
                    && known_dirs.binary_search(&child_path.as_str()).is_err()
                {
                    scan.walk(
                        root,
                        Some(&child_path),
                        ReceiptEntryKind::SubDir,
                        "",
                        excluded_dirs,
                        Some(new_collector),
                    )?;
                }
            }
            EntryKind::File if name.ends_with(".rs") => {
                let child_path = listed.path(i)?;
                if known_files.binary_search(&child_path.as_str()).is_err() {
                    scan.source_file(
                        root,
                        &child_path,
                        child_path.as_str(),
                        Some(listed.look(i)),
                        Some(new_collector),
                    )?;
                }
            }
            EntryKind::Gone | EntryKind::Unknown => {
                return Err(CliError::Text { what: "incomplete incremental directory listing" });
            }
            EntryKind::Link | EntryKind::Other if name.ends_with(".rs") => {
                return Err(CliError::Text { what: "unsupported incremental source directory entry" });
            }
            EntryKind::Dir | EntryKind::File | EntryKind::Link | EntryKind::Other => {}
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
    prove_opts: ProveSettings,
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
        Ok(None) | Err(_) => {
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
    // A prefix ending exactly at a record boundary must never qualify as a clean walk.
    let Some((body, digest)) = text.strip_suffix('\n').and_then(|s| s.rsplit_once("\nblake3 ")) else {
        return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
    };
    if digest != blake3_hex(body.as_bytes(), Alloc::of(frame)).0.as_str() || body.contains('\r') {
        return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
    }
    let mut lines = body.lines();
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
            return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
        }
        if let Some(hex) = line.strip_prefix("root_entries ") {
            if expected_root_entries.is_some() || !excluded_dirs.is_empty() || !entries.is_empty()
                || hex.len() != 64 || !hex.bytes().all(|b| b.is_ascii_hexdigit())
            {
                return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
            }
            expected_root_entries = Some(hex);
            continue;
        }
        if let Some(excl) = line.strip_prefix("X\t") {
            if excl.is_empty() || excl.contains('\t') || Path::new(excl).is_err()
                || excluded_dirs.len() >= MAX_RECEIPT_ENTRIES || !entries.is_empty()
                || excluded_dirs.as_slice().last().is_some_and(|previous| *previous >= excl)
            {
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
        if ino == 0 || rel_path.is_empty() || rel_path.contains('\t') || entries.len() >= MAX_RECEIPT_ENTRIES
            || (kind == ReceiptEntryKind::SourceFile && !rel_path.ends_with(".rs"))
            || entries.as_slice().last().is_some_and(|prev| {
                (prev.kind.tag(), prev.path.as_str()) >= (kind.tag(), rel_path)
            })
        {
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

    if !entries.iter().any(|e| e.kind == ReceiptEntryKind::Manifest)
        || (expected_root_entries.is_none() && !entries.iter().any(|e| e.kind == ReceiptEntryKind::TargetDir))
    {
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
                EntryKind::Dir | EntryKind::File | EntryKind::Link
                | EntryKind::Other | EntryKind::Unknown => {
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
                EntryKind::Dir | EntryKind::File | EntryKind::Link
                | EntryKind::Other | EntryKind::Unknown => {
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
        if own.iter().any(|(name, kind)| matches!(kind, EntryKind::Gone | EntryKind::Unknown)
            || (name.ends_with(".rs") && matches!(kind, EntryKind::Link | EntryKind::Other))) {
            return Ok(IncrementalVerifyOutcome::FallbackFullWalk { saw_receipt: true });
        }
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
        with alloc = Alloc::of(frame) { Scratch::with_capacity(moved_dirs.len().min(4096)) };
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

    let mut scan = VerifyScan {
        cx,
        size_policy,
        prove_opts,
        scratch: Bytes::new_in(frame, "blaze prove incremental source"),
        err,
        frame,
        alloc,
        stats,
        reports,
        tcb_audit: None,
    };

    // 1. Re-verify ONLY the `.rs` files whose live stamp moved.
    for &(file_idx, look) in dirty_files.as_slice() {
        let Some(file_entry) = entries.get(file_idx) else {
            return Err(CliError::Text { what: "missing incremental source receipt entry" });
        };
        scan.source_file(root, &file_entry.path, file_entry.path.as_str(), Some(look), None)?;
    }

    // 2. Scan ONLY directories whose directory stamp moved (or root entries when `""` is targeted)
    //    to discover newly added `.rs` files or newly added subdirectories.
    let mut new_collector = ReceiptCollector::new(frame);
    if !moved_listings.is_empty() || root_changed_entries.is_some() {
        let mut known_dirs: Scratch<'_, &str> =
            with alloc = Alloc::of(frame) { Scratch::with_capacity(live_dir_indices.len().min(4096)) };
        for &idx in live_dir_indices.as_slice() {
            if let Some(entry) = entries.get(idx) {
                with alloc = Alloc::of(frame) { known_dirs.push(entry.path.as_str()) };
            }
        }
        known_dirs.sort_unstable();

        let mut known_files: Scratch<'_, &str> =
            with alloc = Alloc::of(frame) { Scratch::with_capacity(live_file_indices.len().min(4096)) };
        for &idx in live_file_indices.as_slice() {
            if let Some(entry) = entries.get(idx) {
                with alloc = Alloc::of(frame) { known_files.push(entry.path.as_str()) };
            }
        }
        known_files.sort_unstable();

        for listed in moved_listings.as_slice().iter().chain(root_changed_entries.as_ref()) {
            process_moved_dir_listing(
                &mut scan,
                root,
                listed,
                known_dirs.as_slice(),
                known_files.as_slice(),
                excluded_dirs.as_slice(),
                &mut new_collector,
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
    if !collector.complete || collector.entries.is_empty()
        || collector.entries.iter().any(|entry| entry.rel_path.0.as_str().contains(['\r', '\n', '\t']))
        || collector.excluded_dirs.iter().any(|dir| dir.0.as_str().contains(['\r', '\n', '\t']))
    {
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

    let mut body = with alloc = Alloc::of(frame) { guard(CapString::with_capacity(collector.entries.len().saturating_mul(96).saturating_add(256).min(65536)), alloc) };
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
    let Some(payload) = body.0.as_str().strip_suffix('\n') else {
        remove_clean_verify_receipt(cx, root);
        return;
    };
    let digest = blake3_hex(payload.as_bytes(), Alloc::of(frame));
    with alloc = body.1 { format_into(&mut body.0, format_args!("blake3 {}\n", digest.0.as_str())) };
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
    if dir.is_some_and(|raw| {
        blaze_fetch::remote_spec::is_any_remote_spec(raw) || crate::single_file::is_script_arg(raw)
    }) {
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
    let mut prefix = with alloc = Alloc::of(frame) { guard(CapString::with_capacity(cleaned.0.len().min(65536)), alloc) };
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
    let mut name = with alloc = Alloc::of(frame) { guard(CapString::with_capacity(item.len().saturating_add(ext.len()).min(65536)), alloc) };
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

#[derive(Clone, Copy)]
enum CertificateFormat {
    Export,
    Pcc,
}

/// Audit each PCC envelope immediately before publishing it.
fn write_certificates(
    cx: &Cx,
    fs: &Fs,
    raw_dir: Option<&str>,
    format: CertificateFormat,
    reports: &[ObligationReport<'_>],
    frame: &Frame,
    alloc: Alloc<'_>,
) -> Result<Option<usize>, CliError> {
    let Some(raw_path) = raw_dir else { return Ok(None) };
    let dir = open_or_create_export_dir(cx, fs, raw_path, frame)?;
    let policy = EffectManifest::pure_total();
    let mut written = 0usize;
    for rep in reports {
        if rep.status != ProveStatus::Proved {
            continue;
        }
        let (ext, payload) = match format {
            CertificateFormat::Export => (".export", rep.export_text.as_ref()),
            CertificateFormat::Pcc => (".pcc", rep.pcc_wire.as_ref()),
        };
        let Some(text) = payload.filter(|value| !value.0.is_empty()) else { continue };
        // A .export can be a plain CIC export or a proof envelope.
        let is_envelope = matches!(format, CertificateFormat::Pcc)
            || text.0.as_str().starts_with("BLAZE-");
        if is_envelope {
            let digest = match verify_any_pcc_wire(text.0.as_str(), &policy, alloc) {
                Ok(VerifiedWire::Pcc(v)) => v.envelope_blake3(),
                Ok(VerifiedWire::KInduction(v)) => v.envelope_blake3(),
                Err(_) => {
                    return Err(CliError::Text { what: "emitted proof envelope failed load-time verification audit" });
                }
            };
            if rep.cert_blake3.as_ref().map(|hex| hex.0.as_str()) != Some(bytes_to_hex(&digest, alloc).0.as_str()) {
                return Err(CliError::Text { what: "emitted envelope differs from the verified report" });
            }
        }
        let fname = sanitized_filename_with_ext(rep.item.0.as_str(), ext, frame);
        let path = Path::new(fname.0.as_str())?;
        dir.publish_unsynced(cx, &path, Content::bytes(text.0.as_bytes()), Unsynced::No)?;
        written += 1;
    }
    Ok(Some(written))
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

fn write_json_optional(out: &mut Guarded<'_, CapString>, value: Option<&Guarded<'_, CapString>>) {
    match value {
        Some(text) => write_json_escaped(out, text.0.as_str()),
        None => with alloc = out.1 { out.0.push_str("null") },
    }
}

fn write_json_hint(out: &mut Guarded<'_, CapString>, hint: Option<&ProofHint>) {
    let Some(hint) = hint else {
        with alloc = out.1 { out.0.push_str("null") };
        return;
    };
    with alloc = out.1 { out.0.push_str("{\"kind\":") };
    write_json_escaped(out, hint.kind_tag());
    let (detail_key, detail, suggestion_key) = match hint {
        ProofHint::MissingLoopInvariant { modified_vars, .. } => {
            ("modified_vars", modified_vars.kept(), "suggested_clause")
        }
        ProofHint::MissingCalleeContract { callee, .. } => {
            ("callee", callee.kept(), "suggested_ensures")
        }
        ProofHint::OpaqueOperation { op_desc, .. } => {
            ("op_desc", op_desc.kept(), "suggested_assert")
        }
        ProofHint::FuelExhausted {
            used_steps, limit_steps, used_conflicts, limit_conflicts, hotspot_var, ..
        } => {
            with alloc = out.1 {
                format_into(&mut out.0, format_args!(
                    ",\"used_steps\":{used_steps},\"limit_steps\":{limit_steps},\"used_conflicts\":{used_conflicts},\"limit_conflicts\":{limit_conflicts}"
                ));
            }
            ("hotspot_var", hotspot_var.kept(), "suggestion")
        }
    };
    for (key, value) in [(detail_key, detail), (suggestion_key, hint.suggestion_text())] {
        with alloc = out.1 { format_into(&mut out.0, format_args!(",\"{key}\":")); }
        write_json_escaped(out, value);
    }
    with alloc = out.1 { out.0.push('}') };
}

/// Renders obligations in deterministic JSON format.
pub(crate) fn render_json<'f>(
    reports: &[ObligationReport<'_>],
    counts: &SummaryCounts,
    frame: &'f Frame,
) -> Guarded<'f, CapString> {
    let mut out = with alloc = Alloc::of(frame) { guard(CapString::with_capacity(reports.len().saturating_mul(256).saturating_add(128).min(65536)), alloc) };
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
        write_json_optional(&mut out, rep.cert_blake3.as_ref());
        for (key, value) in [
            (",\"counterexample\":", &rep.counterexample),
            (",\"reason\":", &rep.reason),
            (",\"synthesized_expr\":", &rep.synthesized_expr),
        ] {
            with alloc = out.1 { out.0.push_str(key) };
            write_json_optional(&mut out, value.as_ref());
        }
        with alloc = out.1 { out.0.push_str(",\"proof_hint\":") };
        write_json_hint(&mut out, rep.hint.as_ref());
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
    let mut out = with alloc = Alloc::of(frame) { guard(CapString::with_capacity(reports.len().saturating_mul(160).saturating_add(96).min(65536)), alloc) };
    for rep in reports {
        with alloc = out.1 {
            out.0.push_str(rep.status.label_upper());
            out.0.push('\t');
        }
        push_tab_cell(&mut out, rep.item.0.as_str());
        // Fuel hints reserve steps=used/limit for search, distinct from certificate length.
        let steps_key = if matches!(rep.hint.as_ref(), Some(ProofHint::FuelExhausted { .. })) {
            "proof_steps"
        } else {
            "steps"
        };
        with alloc = out.1 { format_into(&mut out.0, format_args!("\t{}\taxioms={}\tround_trip={}\t{steps_key}={}\tfuel={}",
            rep.kind.as_str(),
            rep.axioms.len(),
            if rep.round_trip_verified { "ok" } else { "no" },
            rep.proof_steps,
            rep.fuel_used)); }
        if let Some(short) = rep.short_digest() {
            with alloc = out.1 { format_into(&mut out.0, format_args!("\tblake3={short}")); }
        }
        for (key, value) in [
            ("\tsynth=", &rep.synthesized_expr),
            ("\tcounterexample=", &rep.counterexample),
            ("\treason=", &rep.reason),
        ] {
            if let Some(text) = value.as_ref() {
                with alloc = out.1 { out.0.push_str(key) };
                push_tab_cell(&mut out, text.0.as_str());
            }
        }
        if let Some(hint) = rep.hint.as_ref() {
            with alloc = out.1 {
                format_into(&mut out.0, format_args!("\thint_kind={}\thint=", hint.kind_tag()));
            }
            push_tab_cell(&mut out, hint.suggestion_text());
            let (key, detail) = match hint {
                ProofHint::MissingLoopInvariant { modified_vars, .. } => {
                    ("\tmodified_vars=", modified_vars.kept())
                }
                ProofHint::MissingCalleeContract { callee, .. } => ("\tcallee=", callee.kept()),
                ProofHint::OpaqueOperation { op_desc, .. } => ("\top=", op_desc.kept()),
                ProofHint::FuelExhausted {
                    used_steps, limit_steps, used_conflicts, limit_conflicts, hotspot_var, ..
                } => {
                    with alloc = out.1 {
                        format_into(&mut out.0, format_args!(
                            "\tsteps={used_steps}/{limit_steps}\tconflicts={used_conflicts}/{limit_conflicts}"
                        ));
                    }
                    ("\thotspot=", hotspot_var.kept())
                }
            };
            with alloc = out.1 { out.0.push_str(key) };
            push_tab_cell(&mut out, detail);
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
    let mut out = with alloc = Alloc::of(frame) { guard(CapString::with_capacity(reports.len().saturating_mul(160).saturating_add(128).min(65536)), alloc) };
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
                if let Some(short) = rep.short_digest() {
                    with alloc = out.1 { format_into(&mut out.0, format_args!("  blake3:{short}")); }
                }
                if let Some(expr) = rep.synthesized_expr.as_ref() {
                    with alloc = out.1 { format_into(&mut out.0, format_args!("  synth: {}", expr.0.as_str())); }
                }
            }
            ProveStatus::Refuted => {
                if let Some(ce) = rep.counterexample.as_ref() {
                    with alloc = out.1 { format_into(&mut out.0, format_args!("  counterexample: {}", ce.0.as_str())); }
                }
            }
            ProveStatus::Vacuous | ProveStatus::Open | ProveStatus::Refused => {
                if rep.fuel_used > 0 {
                    with alloc = out.1 { format_into(&mut out.0, format_args!("  fuel: {}", rep.fuel_used)); }
                }
            }
        }
        if let Some(reason) = rep.reason.as_ref() {
            let text = reason.0.as_str();
            if matches!(rep.status, ProveStatus::Proved | ProveStatus::Refuted) {
                with alloc = out.1 { format_into(&mut out.0, format_args!("  ({text})")); }
            } else {
                with alloc = out.1 { format_into(&mut out.0, format_args!("  {text}")); }
            }
        }
        with alloc = out.1 { out.0.push('\n') };
        if let (ProveStatus::Open, Some(hint)) = (rep.status, rep.hint.as_ref()) {
            with alloc = out.1 { out.0.push_str(ansi_start) };
            hint.write_human_to(|chunk| {
                with alloc = out.1 { out.0.push_str(chunk) };
            });
            with alloc = out.1 { out.0.push_str(ansi_end) };
            with alloc = out.1 { out.0.push('\n') };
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

    let prove_opts = ProveSettings { budget: cli.budget, round_trip: cli.round_trip };
    let cert_opts = prove_opts.cert();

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
        let mut scan_stats = VerifyScanStats::default();
        let mut scan = VerifyScan {
            cx,
            size_policy: SizeLimitPolicy::FailLoudly,
            prove_opts,
            scratch: Bytes::new_in(frame, "blaze prove source"),
            err,
            frame,
            alloc,
            stats: &mut scan_stats,
            reports: &mut reports,
            tcb_audit: if cli.tcb_audit { Some(&mut tcb_entries) } else { None },
        };
        if cli.paths.is_empty() {
            scan.target_path(fs, ".")?;
        } else {
            for &raw in cli.paths.as_slice() {
                scan.target_path(fs, raw)?;
            }
        }
    }

    if cli.budget.step_fuel == 0 && (cli.verify_all || cli.verify_language
        || cli.validate_lir || cli.validate_worlds || cli.synthesize)
    {
        return Err(CliError::Text { what: "verification suite fuel exhausted" });
    }
    if cli.verify_all {
        if cli.budget.conflict_fuel == DEFAULT_BUDGET.conflict_fuel {
            run_all_verification_suites(prove_opts.cic(), cert_opts, alloc, &mut reports);
        } else {
            run_suites_with_conflict_limit(
                prove_opts.cic(), cert_opts, cli.budget.conflict_fuel, alloc, &mut reports,
            );
        }
    } else {
        // 2. Live LIR optimizer certification (`--validate-lir`).
        if cli.validate_lir {
            run_lir_validation_suite(cert_opts, cli.budget, alloc, &mut reports);
        }

        // 3. Live sans-IO world/state-machine induction, k-induction & liveness (`--validate-worlds`).
        if cli.validate_worlds {
            run_world_validation_suite(prove_opts.cic(), cli.budget, alloc, &mut reports);
        }

        // 4. Proof-Carrying CEGIS synthesis (`--synthesize`).
        if cli.synthesize {
            run_synthesis_suite(prove_opts, alloc, &mut reports);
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

    let exported_count = write_certificates(
        cx, fs, cli.export_certs, CertificateFormat::Export, reports.as_slice(), frame, alloc,
    )?;
    let pcc_count = write_certificates(
        cx, fs, cli.emit_pcc, CertificateFormat::Pcc, reports.as_slice(), frame, alloc,
    )?;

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

    if tcb_entries.as_slice().iter().any(|entry| entry.kind.is_unproven()) {
        return Ok(Status(1));
    }
    if counts.all_proved() || (cli.tcb_audit && reports.is_empty()) {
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
    if scan_stats.skipped_oversized > 0 {
        err.line(cx, format_args!(
            "verification incomplete, {} oversized source file(s) skipped", scan_stats.skipped_oversized,
        ))?;
    }
    if reports.is_empty() {
        return Ok(VerifyCheckOutcome {
            status: if scan_stats.skipped_oversized == 0 { Status::OK } else { Status(1) },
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

    let status = if counts.all_proved() && scan_stats.skipped_oversized == 0 {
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
    let prove_opts = ProveSettings { budget: DEFAULT_BUDGET, round_trip: true };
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
            return Err(CliError::Text {
                what: "verification scope could not be resolved to local targets",
            });
        }
        ResolvedVerifyScope::SingleFile(script_path) => {
            let mut scan = VerifyScan {
                cx: &cx,
                size_policy,
                prove_opts,
                scratch: Bytes::new_in(frame, "blaze prove script"),
                err,
                frame,
                alloc,
                stats: &mut scan_stats,
                reports: &mut reports,
                tcb_audit: None,
            };
            scan.target_path(fs, script_path)?;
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

            let mut scan = VerifyScan {
                cx: &cx,
                size_policy,
                prove_opts,
                scratch: Bytes::new_in(frame, "blaze prove source"),
                err,
                frame,
                alloc,
                stats: &mut scan_stats,
                reports: &mut reports,
                tcb_audit: None,
            };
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
            collector.record_path(&cx, &root, &Path::new(manifest_rel)?, ReceiptEntryKind::Manifest, frame);
            // Pin parent directories of any `[workspace].members` globs (e.g. `crates` for
            // `crates/*`) so adding a brand-new member crate busts the receipt cleanly.
            for &gdir in glob_parent_dirs.as_slice() {
                collector.record_path(&cx, &root, &Path::new(gdir)?, ReceiptEntryKind::GlobParent, frame);
            }
            for &target_dir in target_dirs.as_slice() {
                if !target_dir.is_empty() {
                    let pkg_manifest = join_rel(target_dir, "Cargo.toml", frame);
                    if pkg_manifest.0.as_str() != manifest_rel {
                        collector.record_path(
                            &cx, &root, &Path::new(pkg_manifest.0.as_str())?, ReceiptEntryKind::Manifest, frame,
                        );
                    }
                }
                let start = if target_dir.is_empty() { None } else { Some(Path::new(target_dir)?) };
                scan.walk(
                    &root,
                    start.as_ref(),
                    ReceiptEntryKind::TargetDir,
                    "",
                    excluded_dirs.as_slice(),
                    Some(&mut collector),
                )?;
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
    use blaze_cert::pcc::verify_pcc_wire;
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::mem::TASK_FRAME;
    use bstd::test::BUDGET;

    fn test_opts() -> ProveSettings {
        ProveSettings { budget: DEFAULT_BUDGET, round_trip: true }
    }

    fn prove_fixture(path: &str, src: &str) -> Scratch<'static, ObligationReport<'static>> {
        prove_fixture_with(path, src, test_opts())
    }

    fn prove_fixture_with(
        path: &str,
        src: &str,
        opts: ProveSettings,
    ) -> Scratch<'static, ObligationReport<'static>> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut reports = with alloc = alloc { Scratch::new() };
        prove_source_text(path, src, opts, alloc, &mut reports);
        reports
    }

    // Change one hex digit without moving any of the envelope fields.
    fn tamper_digest<'a>(wire: &str, missing: &str, alloc: Alloc<'a>) -> Guarded<'a, CapString> {
        let needle = "envelope_blake3: ";
        let pos = wire.find(needle).expect(missing) + needle.len();
        let flipped = if wire.as_bytes()[pos] == b'0' { '1' } else { '0' };
        let mut tampered = with alloc = alloc { guard(CapString::with_capacity(wire.len()), alloc) };
        with alloc = tampered.1 {
            tampered.0.push_str(&wire[..pos]);
            tampered.0.push(flipped);
            tampered.0.push_str(&wire[pos + 1..]);
        };
        tampered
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
        let reports = prove_fixture("c_theorem.rs", src);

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
        let reports = prove_fixture("c_verify_clauses.rs", src);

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
        let reports = prove_fixture("c_contract_test.rs", src);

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

#[blaze::theorem]
fn early_return(x: bool) -> bool {
    return x;
    true
}

#[blaze::theorem]
fn nested_return(x: bool) -> bool {
    let _ = { return x; };
    true
}
"#;
        let reports = prove_fixture("inline.rs", src);

        assert_eq!(reports.len(), 4);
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
        assert_eq!(reports[2].status, ProveStatus::Refuted);
        assert_eq!(reports[3].status, ProveStatus::Refused);
        assert!(reports[3].reason.as_ref().is_some_and(|r| r.0.as_str().contains("RETURN_EXPR")));
    }

    #[test]
    fn lir_validation_suite_certifies_passes_and_catches_planted_bug() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut reports = with alloc = alloc { Scratch::new() };
        run_lir_validation_suite(test_opts().cert(), DEFAULT_BUDGET, alloc, &mut reports);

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
        run_world_validation_suite(test_opts().cic(), DEFAULT_BUDGET, alloc, &mut reports);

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
                .unwrap_or_else(|| panic!("expected proof wire for `{expected}`"));
            let wire = wire.0.as_str();
            let verified = verify_any_pcc_wire(wire, &EffectManifest::pure_total(), alloc)
                .unwrap_or_else(|e| panic!("PCC wire audit failed for `{expected}`: {}", e.as_str()));
            match verified {
                VerifiedWire::Pcc(_) => assert_ne!(expected, "coind::pipeline_k2"),
                VerifiedWire::KInduction(proof) => {
                    assert_eq!(expected, "coind::pipeline_k2");
                    assert!(wire.starts_with("BLAZE-KIND-V1\n"));
                    assert_eq!(proof.k(), 2);
                    assert_eq!(proof.base_count(), 2);
                    assert_eq!(proof.wire(), wire);
                    assert_eq!(rep.export_text.as_ref().map(|s| s.0.as_str()), Some(wire));
                    assert_eq!(rep.proof_steps, proof.checked_steps().max(1));
                    assert_eq!(rep.fuel_used, proof.checked_steps());
                    let mut audits = with alloc = alloc { Scratch::new() };
                    verify_pcc_file_text("pipeline.pcc", wire, alloc, &mut audits);
                    let [audit] = audits.as_slice() else { panic!("expected a single audit") };
                    assert_eq!(audit.kind, ObligationKind::PccAudit);
                    assert_eq!(audit.status, ProveStatus::Proved);
                    assert_eq!(audit.pcc_wire.as_ref().map(|s| s.0.as_str()), Some(wire));
                }
            }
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
        let reports = prove_fixture("refl.rs", src);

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
    fn deterministic_bv_prover_refutes_buggy_signed_shift_and_proves_biased_shift() {
        // Specify truncation independently of the sign-mask implementation.
        let src = r#"
#![feature(blaze_verify)]
fn half_buggy(x: i32) -> (r: i32)
    ensures(r == ((x + (if x < 0 { 1 } else { 0 })) >> 1))
{
    x >> 1
}
fn half_fixed(x: i32) -> (r: i32)
    ensures(r == ((x + (if x < 0 { 1 } else { 0 })) >> 1))
{
    (x + ((x >> 31) & 1)) >> 1
}
"#;
        let reports = prove_fixture("half.rs", src);
        let repeated = prove_fixture("half.rs", src);
        assert_eq!(reports.len(), 2);
        assert_eq!(repeated.len(), 2);
        assert_eq!(reports[0].status, ProveStatus::Refuted);
        let ce = reports[0].counterexample.as_ref().expect("signed counterexample");
        let x = ce.0.as_str()
            .strip_prefix("inputs=[x=")
            .and_then(|s| s.strip_suffix(']'))
            .expect("single input")
            .parse::<i32>()
            .expect("signed i32");
        assert!(x < 0 && x & 1 == 1);
        assert_ne!(x >> 1, x / 2);
        assert_eq!(reports[1].status, ProveStatus::Proved);
        assert!(reports[1].round_trip_verified);
        let wire = reports[1].pcc_wire.as_ref().expect("LRAT certificate");
        let verified = verify_pcc_wire(
            wire.0.as_str(), &EffectManifest::pure_total(), blaze_own::testing::heap().alloc(),
        ).expect("check LRAT certificate");
        assert_eq!(verified.kind(), blaze_cert::pcc::CertKind::BitVecLrat);
        let mut counts = SummaryCounts::default();
        for (first, second) in reports.as_slice().iter().zip(repeated.as_slice()) {
            counts.record(first);
            assert_eq!(first.hint, None);
            assert_eq!(
                first.pcc_wire.as_ref().map(|s| s.0.as_str()),
                second.pcc_wire.as_ref().map(|s| s.0.as_str()),
            );
            assert_eq!(
                first.export_text.as_ref().map(|s| s.0.as_str()),
                second.export_text.as_ref().map(|s| s.0.as_str()),
            );
        }
        let frame = Frame::with_reserve(1 << 16, bstd::mem::Tag::Other).expect("frame");
        let json = render_json(reports.as_slice(), &counts, &frame);
        let replay = render_json(repeated.as_slice(), &counts, &frame);
        assert_eq!(json.0.as_str(), replay.0.as_str());
        assert_eq!(json.0.as_str().matches("\"proof_hint\":null").count(), 2);
    }

    #[test]
    fn deterministic_prove_budget_and_proof_hint_rendering() {
        let heap = blaze_own::testing::heap();
        let frame = Frame::with_reserve(1 << 18, bstd::mem::Tag::Other).expect("frame");
        let parse_budget = |argv: &[&str]| {
            let args = Args::from_list(bstd::args::ArgList::from_slices_in(argv, heap.shared()));
            let parsed = parse_prove_args(&args, &frame).expect("prove args");
            parsed.budget
        };
        assert_eq!(
            parse_budget(&["blaze", "prove"]),
            ProveBudget::new(u64::from(DEFAULT_FUEL), 20_000, DEFAULT_SEED),
        );
        assert_eq!(
            parse_budget(&["blaze", "prove", "--seed", "37"]),
            ProveBudget::new(u64::from(DEFAULT_FUEL), 20_000, 37),
        );
        assert_eq!(
            bv_options(ProveBudget::from_fuel(u64::MAX, 37), true).max_conflicts,
            u32::MAX,
        );
        let budget = parse_budget(&["blaze", "prove", "--fuel", "1", "--seed", "37"]);
        assert_eq!(budget, ProveBudget::new(1, 1, 37));
        // Distribution needs at least one non-root SAT conflict.
        let src = r#"
#[blaze::theorem]
fn distribute(x: u8, y: u8, z: u8) -> bool {
    (x & (y | z)) == ((x & y) | (x & z))
}
"#;
        let opts = ProveSettings { budget, round_trip: true };
        assert_eq!((opts.cic().fuel, opts.cic().seed), (1, 37));
        assert_eq!((opts.cert().fuel, opts.cert().seed), (1, 37));
        assert_eq!(opts.cegis().bv_opts.max_conflicts, 1);
        let first = prove_fixture_with("distribute.rs", src, opts);
        let second = prove_fixture_with("distribute.rs", src, opts);
        assert_eq!(first.len(), 1);
        assert_eq!(second.len(), 1);
        assert_eq!(first[0].status, ProveStatus::Open);
        assert_eq!(second[0].status, ProveStatus::Open);
        let fuel = ProofHint::fuel_exhausted(0, 1, 1, 1, "x");
        assert_eq!(first[0].hint, Some(fuel));
        assert_eq!(second[0].hint, first[0].hint);

        for (hint, agent_field, json_field, json_fix) in [
            (
                fuel,
                "steps=0/1\tconflicts=1/1\thotspot=x",
                r#""used_steps":0,"limit_steps":1,"used_conflicts":1,"limit_conflicts":1,"hotspot_var":"x""#,
                "\"suggestion\":",
            ),
            (
                ProofHint::missing_loop_invariant("i, acc", "invariant(i >= 0)"),
                "modified_vars=i, acc", "\"modified_vars\":\"i, acc\"", "\"suggested_clause\":",
            ),
            (
                ProofHint::missing_callee_contract("helper", "ensures(r >= 0)"),
                "callee=helper", "\"callee\":\"helper\"", "\"suggested_ensures\":",
            ),
            (
                ProofHint::opaque_operation("x\t*\nx", "assert(x * x >= 0)"),
                "op=x * x", "\"op_desc\":\"x\\t*\\nx\"", "\"suggested_assert\":",
            ),
        ] {
            let reports = [ObligationReport {
                hint: Some(hint),
                ..ObligationReport::new("demo", ObligationKind::Theorem, ProveStatus::Open, heap.alloc())
            }];
            let mut counts = SummaryCounts::default();
            counts.record(&reports[0]);
            let person = render_person(&reports, &counts, false, &frame);
            let agent = render_agent(&reports, &counts, &frame);
            let json = render_json(&reports, &counts, &frame);
            for output in [person.0.as_str(), agent.0.as_str(), json.0.as_str()] {
                assert!(output.contains(hint.kind_tag()), "{output}");
                assert!(output.contains(hint.suggestion_text()), "{output}");
            }
            assert!(person.0.as_str().contains("proof hint ["));
            assert!(person.0.as_str().contains("fix: "));
            assert_eq!(agent.0.as_str().lines().count(), 2);
            assert!(agent.0.as_str().contains("\thint_kind="));
            assert!(agent.0.as_str().contains("\thint="));
            assert!(agent.0.as_str().contains(agent_field));
            assert!(json.0.as_str().contains("\"proof_hint\":{\"kind\":"));
            assert!(json.0.as_str().contains(json_field));
            assert!(json.0.as_str().contains(json_fix));
        }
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
        let reports = prove_fixture("overflow.rs", src);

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
    fn synthesis_not_found_distinguishes_exhausted_fuel_from_incomplete_search() {
        let alloc = blaze_own::testing::heap().alloc();
        let hint = |candidates_checked, limit| {
            report_from_synth_verdict(
                "demo",
                SynthVerdict::NotFound { candidates_checked, cegis_rounds: 0 },
                ProveBudget::new(limit, 17, 37),
                alloc,
            ).hint
        };
        assert_eq!(hint(0, 0), Some(ProofHint::fuel_exhausted(0, 0, 0, 17, "demo")));
        assert_eq!(hint(2, 2), Some(ProofHint::fuel_exhausted(2, 2, 0, 17, "demo")));
        assert_eq!(hint(3, 2), Some(ProofHint::fuel_exhausted(3, 2, 0, 17, "demo")));
        assert!(matches!(hint(1, 2), Some(ProofHint::OpaqueOperation { .. })));
    }

    #[test]
    fn e2e_2040_cegis_synthesis_produces_pcc_verified_rust() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut reports = with alloc = alloc { Scratch::new() };
        run_synthesis_suite(test_opts(), alloc, &mut reports);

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
        let reports = prove_fixture("tamper.rs", src);

        assert_eq!(reports.len(), 1);
        assert_eq!(reports[0].status, ProveStatus::Proved);
        let wire = reports[0]
            .pcc_wire
            .as_ref()
            .expect("proved report must emit BLAZE-PCC-V1 wire");
        verify_pcc_wire(wire.0.as_str(), &EffectManifest::pure_total(), alloc)
            .expect("untampered PCC wire must verify");

        let tampered = tamper_digest(
            wire.0.as_str(), "BLAZE-PCC-V1 wire must contain envelope_blake3 header", alloc,
        );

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
        let reports = prove_fixture("refine_synth.rs", src);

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
        let reports = prove_fixture("unsafe_pcc.rs", src);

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
        let reports = prove_fixture("a_implicit_overflow.rs", src);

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
    fn checked_arithmetic_covers_negation_shift_and_signed_div_rem() {
        let reports = prove_fixture("checked.rs", r#"
#![deny(blaze::implicit_overflow)]
fn negate(x: i8) -> i8 { -x }
fn shift(x: i8, k: i8) -> i8 { x >> k }
fn quotient(x: i8) -> i8 { x / -1 }
fn remainder(x: i8) -> i8 { x % -1 }
fn unsigned_div(x: u8, d: u8) -> u8 { x / d }
fn unsigned_rem(x: u8, d: u8) -> u8 { x % d }
fn crosses_zero(x: i8, d: i8) -> i8 {
    if d >= -1 && d <= 1 { 1 / d } else { x }
}
fn unused(x: u8) -> u8 { let _ = x + 1; return x; }
fn eager(x: u8) -> u8 { let y = x + 1; if x < 255 { y } else { x } }
fn safe_shift(x: i8, k: i8) -> i8 {
    if k >= 0 && k < 8 { x << k } else { x }
}
fn safe_rem(x: i8, d: i8) -> i8 {
    if d == 0 || d == -1 { 0 } else { x % d }
}
"#);
        assert_eq!(reports.len(), 11);
        for (index, report) in reports.as_slice().iter().enumerate() {
            assert_eq!(report.kind, ObligationKind::OverflowSafety);
            let expected = if index < 9 { ProveStatus::Refuted } else { ProveStatus::Proved };
            assert_eq!(report.status, expected, "{}", report.item.0.as_str());
        }
    }

    #[test]
    fn shift_counts_keep_their_own_width_until_checked() {
        let reports = prove_fixture("shift_width.rs", r#"
#![deny(blaze::implicit_overflow)]
fn wide(x: u8, k: u16) -> u8 { if k == 256 { x << k } else { x } }
fn negative(x: u16, k: i8) -> u16 { if k == -1 { x >> k } else { x } }
fn guarded(x: u16, k: i8) -> u16 { if k >= 0 && k < 16 { x >> k } else { x } }
fn lost_width(x: u16) -> u16 { x << ((255u8 + 1) % 2) }
"#);
        assert_eq!(reports.len(), 4);
        assert_eq!(reports[0].status, ProveStatus::Refuted);
        assert_eq!(reports[1].status, ProveStatus::Refuted);
        assert_eq!(reports[2].status, ProveStatus::Proved);
        assert_eq!(reports[3].status, ProveStatus::Refused);
    }

    #[test]
    fn let_arithmetic_requires_a_width_in_cic() {
        let reports = prove_fixture("local_width.rs", r#"
#![deny(blaze::implicit_overflow)]
fn annotated() -> u8 { let _: u8 = 255 + 1; 0 }
fn suffix() -> u8 { let _ = 255u8 + 1; 0 }
fn typed(x: u8) -> u8 { let _: u8 = x + 1; 0 }
"#);
        assert_eq!(reports.len(), 3);
        assert_eq!(reports[0].status, ProveStatus::Refused);
        assert_eq!(reports[1].status, ProveStatus::Refused);
        assert_eq!(reports[2].status, ProveStatus::Refuted);
    }

    #[test]
    fn signed_div_rem_truncate_toward_zero() {
        let reports = prove_fixture("signed.rs", r#"
#[blaze::theorem]
fn truncates(x: i8) -> bool {
    x != -7 || (x / 3 == -2 && x % 3 == -1 && x / -3 == 2 && x % -3 == -1)
}
"#);
        assert_eq!(reports.len(), 1);
        assert_eq!(reports[0].status, ProveStatus::Proved);
    }

    #[test]
    fn constant_time_checks_short_circuit_and_divisor_branches() {
        let reports = prove_fixture("ct_branches.rs", r#"
fn and_leak(#[blaze::secret] s: bool, p: bool) -> bool { s && p }
fn or_leak(#[blaze::secret] s: bool, p: bool) -> bool { s || p }
fn div_leak(n: u8, #[blaze::secret] d: u8) -> u8 { n / d }
fn rem_leak(n: u8, #[blaze::secret] d: u8) -> u8 { n % d }
fn public_divisor(#[blaze::secret] n: u8, d: u8) -> u8 { n / d }
fn public_gate(p: bool, #[blaze::secret] s: bool) -> bool { p && s }
"#);
        assert_eq!(reports.len(), 6);
        for (i, report) in reports.as_slice().iter().enumerate() {
            assert_eq!(report.kind, ObligationKind::ConstantTime);
            let expected = if i < 4 { ProveStatus::Refuted } else { ProveStatus::Proved };
            assert_eq!(report.status, expected, "{}", report.item.0.as_str());
        }
    }

    #[test]
    fn counterexample_uses_variable_order_for_signedness() {
        let reports = prove_fixture("ct_suffix.rs", r#"
fn suffix(flag: bool, x: i8, x_1: u8, #[blaze::secret] s: i8) -> bool {
    if flag && x < 0 && x_1 == 255 && s < 0 { true } else { false }
}
"#);
        assert_eq!(reports.len(), 1);
        assert_eq!(reports[0].status, ProveStatus::Refuted);
        let ce = reports[0].counterexample.as_ref().expect("secret sign must affect the branch");
        let text = ce.0.as_str();
        assert!(text.contains("x=-") && text.contains("x_1=255"), "{text}");
        assert_ne!(text.contains("s_1=-"), text.contains("s_2=-"), "{text}");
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
        let reports = prove_fixture("ct_2040.rs", src);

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

        let tampered = tamper_digest(
            valid_wire.0.as_str(), "wire must contain envelope_blake3 header", alloc,
        );

        verify_pcc_file_text("tampered.pcc", tampered.0.as_str(), alloc, &mut pcc_reports);
        assert_eq!(pcc_reports.len(), 2);
        assert_eq!(pcc_reports[1].kind, ObligationKind::PccAudit);
        assert_eq!(pcc_reports[1].status, ProveStatus::Refused);
    }

    #[test]
    fn e2e_2040_verify_all_end_to_end_stack() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut reports = with alloc = alloc { Scratch::new() };
        run_all_verification_suites(test_opts().cic(), test_opts().cert(), alloc, &mut reports);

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
                ObligationKind::Theorem
                | ObligationKind::Contract
                | ObligationKind::LirPass
                | ObligationKind::LirControl
                | ObligationKind::WorldMachine
                | ObligationKind::Synthesized
                | ObligationKind::UnsafeProof
                | ObligationKind::OverflowSafety
                | ObligationKind::ConstantTime
                | ObligationKind::LanguageSafety
                | ObligationKind::LanguageControl
                | ObligationKind::PccAudit => {}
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
        for sample in [
            "fn ordinary() { let spec = 1; let proof = 2; }",
            "fn proof(spec: usize, ghost: usize) { let proof = ghost; }",
            "fn ordinary(proof: bool) { if proof {} }",
            "fn ordinary(ghost: bool) { while ghost {} }",
            "fn ordinary(ghost: u8) { if 2 > ghost {} }",
            "fn ordinary() { let proof {} = value; }",
            "struct ghost {} struct proof {}",
            "fn proof_fn() { spec_fn(); proof(); ghost(); }",
            "fn ordinary() { let ghost = 0; let x = ghost as i64; }",
            "/* proof fn /* ghost let x */ */ // spec fn",
            r##"let s = r#"proof { ghost let x } spec fn a()"#;"##,
            r#"let s = "proof fn p() {} ghost { }";"#,
        ] {
            assert!(!source_may_have_verification_obligations(sample), "{sample}");
        }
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
            "spec /* definition */ fn plus(x: int) -> int { x + 1 }",
            "pub proof // lemma\n fn lemma() {}",
            "pub(crate) proof fn private_lemma() {}",
            "fn f() { let x = ghost { 1 }; }",
            "fn f() { let n = 1 + ghost { 2 }; }",
            "fn f() { let n = 8 / /* divisor */ ghost { 2 }; }",
            "fn f() { let n = -ghost { 3 }; }",
            "fn f() { proof /* nested /* trivia */ */ { assert(true); } }",
            "fn f() { let ghost old = 1; }",
            "fn f() { ghost let old = 1; }",
            "fn f(ghost x: int) {}",
            "fn f() { ghost {} }",
            "fn f() { consume(ghost { 1 }); }",
            "fn f() -> bool { return ghost { true }; }",
            "proof\u{2003}fn lemma() {}",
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

    const PKG_A_TOML: &str = "[package]\nname = \"pkg_a\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";

    struct CheckFixture {
        cx: Cx,
        fs: Fs,
        out: Out,
        err: Out,
    }

    impl CheckFixture {
        fn new(seed: u64) -> Self {
            let io = Io::simulated(SimWorld::new(seed, Limits::USUAL));
            Self {
                cx: io.cx(BUDGET, TASK_FRAME).expect("cx"),
                fs: io.need_fs().expect("fs"),
                out: io.need_out().expect("out"),
                err: io.need_err().expect("err"),
            }
        }

        fn verify(&self, packages: &[&str], explicit: bool) -> Result<VerifyCheckOutcome, CliError> {
            run_verify_after_check_with_stats(
                &self.cx, &self.fs, None, None, packages, explicit, Some(View::Agent),
                Choice::Never, false, &self.out, &self.err, blaze_own::testing::heap(),
            )
        }

        fn publish(&self, rel: &str, bytes: &[u8], path_msg: &str, write_msg: &str) {
            let path = Path::new(rel).expect(path_msg);
            self.fs.root().publish(&self.cx, &path, Content::bytes(bytes), Durable::No)
                .expect(write_msg);
        }

        fn populate(&self, files: &[(&str, &str)]) {
            for &(rel, text) in files {
                self.publish(rel, text.as_bytes(), "path", "write fixture");
            }
        }
    }

    #[test]
    fn check_verify_scoped_package_ignores_oversized_sibling_and_catches_selected_contract() {
        let fixture = CheckFixture::new(7);
        let heap = blaze_own::testing::heap();
        let ws_toml = "[workspace]\nmembers = [\"crates/pkg_a\", \"crates/pkg_b\", \"crates/pkg_bad\"]\n";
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
            ("crates/pkg_a/Cargo.toml", PKG_A_TOML.as_bytes()),
            ("crates/pkg_a/src/lib.rs", pkg_a_lib.as_bytes()),
            ("crates/pkg_b/Cargo.toml", pkg_b_toml.as_bytes()),
            ("crates/pkg_b/src/lib.rs", oversized.0.as_slice()),
            ("crates/pkg_bad/Cargo.toml", pkg_bad_toml.as_bytes()),
            ("crates/pkg_bad/src/lib.rs", pkg_bad_lib.as_bytes()),
        ] {
            fixture.publish(rel, bytes, "path", "write fixture file");
        }

        // 1. Selecting `-p pkg_a` MUST succeed, touch ONLY `pkg_a`'s 1 `.rs` file, and NEVER
        //    walk or fail on `pkg_b`'s oversized file or `pkg_bad`'s failing contract.
        let ok_a = fixture.verify(&["pkg_a"], false).expect("pkg_a verify must succeed");
        bstd::test::assert_eq!(ok_a.status, Status::OK);
        assert!(!ok_a.stats.warm_cache_hit, "first cold run must not hit warm cache");
        bstd::test::assert_eq!(ok_a.stats.files_walked, 1, "must walk ONLY pkg_a's single .rs file");
        bstd::test::assert_eq!(ok_a.stats.files_read, 1, "must read ONLY pkg_a's single .rs file");
        bstd::test::assert_eq!(ok_a.stats.files_parsed, 0, "pre-filter must skip CST parse for plain Rust");
        bstd::test::assert_eq!(ok_a.stats.obligations, 0);

        // 2. Selecting `-p pkg_b` with explicit `--verify` MUST fail loudly on the oversized file.
        let err_b = fixture.verify(&["pkg_b"], true);
        match err_b {
            Err(CliError::Text { what: "source file exceeds `blaze prove` single-file size limit" }) => {}
            Err(error) => Err::<(), _>(error).expect("unexpected error verifying oversized pkg_b"),
            Ok(_) => panic!("explicit --verify on oversized pkg_b must fail loudly"),
        }

        // 3. Auto-verification counts the skip but must report incomplete verification.
        let skip_b = fixture.verify(&["pkg_b"], false)
            .expect("default auto-verify must not crash on oversized generated file");
        bstd::test::assert_eq!(skip_b.status, Status(1));
        bstd::test::assert_eq!(skip_b.stats.skipped_oversized, 1);
        bstd::test::assert_eq!(skip_b.stats.files_read, 0, "oversized file must be caught via stat before read");

        // 4. Negative soundness control: selecting `-p pkg_bad` MUST catch the failing contract.
        let bad = fixture.verify(&["pkg_bad"], false)
            .expect("pkg_bad verify must return Status(1) rather than IO error");
        bstd::test::assert_eq!(bad.status, Status(1), "refuted contract in selected package must exit 1");
        bstd::test::assert_eq!(bad.stats.obligations, 1);
        bstd::test::assert_eq!(bad.stats.files_parsed, 1);
    }

    #[test]
    fn check_verify_root_and_member_walk_each_file_once() {
        let fixture = CheckFixture::new(17);
        fixture.populate(&[
            ("Cargo.toml", "[package]\nname = \"root\"\nversion = \"0.1.0\"\n[workspace]\nmembers = [\"pkg_a\"]\n"),
            ("src/lib.rs", "pub fn root() {}\n"),
            ("pkg_a/Cargo.toml", PKG_A_TOML),
            ("pkg_a/src/lib.rs", "pub fn member() {}\n"),
        ]);
        let packages = ["root", "pkg_a"];
        let cold = fixture.verify(&packages, false).expect("verify both targets");
        bstd::test::assert_eq!(cold.status, Status::OK);
        bstd::test::assert_eq!(cold.stats.files_walked, 2);

        fixture.populate(&[("pkg_a/new.rs", "pub fn added() {}\n")]);
        let changed = fixture.verify(&packages, false).expect("discover new member file");
        assert!(changed.stats.incremental_cache_hit);
        bstd::test::assert_eq!(changed.stats.files_walked, 1);
    }

    #[test]
    fn check_verify_warm_noop_hits_clean_receipt_and_catches_edits_and_no_verify() {
        let fixture = CheckFixture::new(11);
        let ws_toml = "[workspace]\nmembers = [\"crates/pkg_a\"]\n";
        let clean_lib = "pub fn id(x: u32) -> u32 { x }\n";

        fixture.populate(&[
            ("Cargo.toml", ws_toml),
            ("crates/pkg_a/Cargo.toml", PKG_A_TOML),
            ("crates/pkg_a/src/lib.rs", clean_lib),
        ]);

        // 1. Cold run: scans `pkg_a`, writes `.blaze/answer` clean receipt.
        let cold = fixture.verify(&["pkg_a"], false).expect("cold run");
        bstd::test::assert_eq!(cold.status, Status::OK);
        assert!(!cold.stats.warm_cache_hit);
        bstd::test::assert_eq!(cold.stats.files_read, 1);
        bstd::test::assert_eq!(cold.stats.files_parsed, 0);

        // Simulate `engine_check` certifying on the subsequent warm no-op run.
        fixture.publish(
            crate::print::PROFILE, b"certificate stood: nothing the stored answer read moved\n",
            "profile path", "write certified profile",
        );

        // 2. Warm no-op run: MUST hit the clean receipt with ZERO `.rs` reads or parses (Rule 23).
        let warm = fixture.verify(&["pkg_a"], false).expect("warm no-op run");
        bstd::test::assert_eq!(warm.status, Status::OK);
        assert!(warm.stats.warm_cache_hit, "warm no-op MUST hit clean receipt fast path");
        bstd::test::assert_eq!(warm.stats.files_walked, 0, "warm no-op must walk 0 files");
        bstd::test::assert_eq!(warm.stats.files_read, 0, "warm no-op must read 0 files");
        bstd::test::assert_eq!(warm.stats.files_parsed, 0, "warm no-op must parse 0 files");

        // 3. Explicit `--verify` MUST bypass the warm skip and re-scan the package.
        let forced = fixture.verify(&["pkg_a"], true).expect("explicit --verify run");
        bstd::test::assert_eq!(forced.status, Status::OK);
        assert!(!forced.stats.warm_cache_hit, "explicit --verify must never skip");
        bstd::test::assert_eq!(forced.stats.files_read, 1);

        // 4. `--no-verify` invalidation clears the clean receipt so the next run re-verifies.
        invalidate_check_verify_cache(&fixture.cx, &fixture.fs, None, None);
        let after_inval = fixture.verify(&["pkg_a"], false).expect("post-invalidation run");
        bstd::test::assert_eq!(after_inval.status, Status::OK);
        assert!(!after_inval.stats.warm_cache_hit, "invalidated receipt must miss");
        bstd::test::assert_eq!(after_inval.stats.files_read, 1);

        // 5. Soundness control: edit `pkg_a/src/lib.rs` to add a failing contract EVEN WHILE
        //    `.blaze/profile.txt` still claims `certificate stood:` (simulating an out-of-band
        //    edit + `blaze build`). Stamp mismatch MUST bust the receipt and catch the bug!
        let bad_lib = "#![feature(blaze_verify)]\nfn bad(x: u32) -> (r: u32)\n    ensures r > x\n{\n    x + 1\n}\n";
        fixture.publish(
            "crates/pkg_a/src/lib.rs", bad_lib.as_bytes(),
            "lib path", "overwrite lib.rs with failing contract",
        );

        let caught = fixture.verify(&["pkg_a"], false).expect("edited failing contract run");
        assert!(!caught.stats.warm_cache_hit, "edited file stamp must invalidate receipt");
        bstd::test::assert_eq!(caught.status, Status(1), "refuted contract after edit must exit 1");
        bstd::test::assert_eq!(caught.stats.obligations, 1);

        // 6. Repeat run with failing contract STILL present and certified profile STILL present:
        //    receipt was cleared on failure, so it MUST STILL exit 1 (zero soundness hole!).
        let repeat_bad = fixture.verify(&["pkg_a"], false).expect("repeat failing contract run");
        assert!(!repeat_bad.stats.warm_cache_hit);
        bstd::test::assert_eq!(repeat_bad.status, Status(1), "repeat run with failing contract must still exit 1");
    }

    #[test]
    fn check_verify_incremental_single_file_edit_reads_only_edited_file_and_updates_receipt() {
        let fixture = CheckFixture::new(23);
        let ws_toml = "[workspace]\nmembers = [\"crates/pkg_multi\"]\n";
        let pkg_toml = "[package]\nname = \"pkg_multi\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
        fixture.populate(&[
            ("Cargo.toml", ws_toml),
            ("crates/pkg_multi/Cargo.toml", pkg_toml),
            ("crates/pkg_multi/src/lib.rs", "pub mod a; pub mod b; pub mod c; pub mod d; pub mod sub;\n"),
            ("crates/pkg_multi/src/a.rs", "pub fn a(x: u32) -> u32 { x }\n"),
            ("crates/pkg_multi/src/b.rs", "pub fn b(x: u32) -> u32 { x }\n"),
            ("crates/pkg_multi/src/c.rs", "pub fn c(x: u32) -> u32 { x }\n"),
            ("crates/pkg_multi/src/d.rs", "pub fn d(x: u32) -> u32 { x }\n"),
            ("crates/pkg_multi/src/sub/mod.rs", "pub fn e(x: u32) -> u32 { x }\n"),
        ]);

        // 1. Cold run: walks and reads all 6 `.rs` files, writes `.blaze/answer` (`verify-clean-v2`).
        let cold = fixture.verify(&["pkg_multi"], false).expect("cold run");
        bstd::test::assert_eq!(cold.status, Status::OK);
        assert!(!cold.stats.warm_cache_hit);
        assert!(!cold.stats.incremental_cache_hit);
        bstd::test::assert_eq!(cold.stats.files_read, 6);
        bstd::test::assert_eq!(cold.stats.files_parsed, 0);

        // 2. Edit 1 clean `.rs` file (`src/b.rs`) WITHOUT `"certificate stood:"` in profile:
        //    MUST hit incremental path, read ONLY that 1 edited file (`files_read == 1`, NOT 6!),
        //    update `.blaze/answer`, and exit 0.
        fixture.publish(
            "crates/pkg_multi/src/b.rs", b"pub fn b(x: u32) -> u32 { x.wrapping_add(1) }\n",
            "b path", "edit b.rs",
        );

        let inc = fixture.verify(&["pkg_multi"], false).expect("incremental 1-file edit");
        bstd::test::assert_eq!(inc.status, Status::OK);
        assert!(!inc.stats.warm_cache_hit);
        assert!(inc.stats.incremental_cache_hit, "1-file edit MUST hit incremental receipt fast path");
        bstd::test::assert_eq!(inc.stats.files_walked, 1, "must verify ONLY the 1 edited file");
        bstd::test::assert_eq!(inc.stats.files_read, 1, "must read ONLY the 1 edited file, not all 6");
        bstd::test::assert_eq!(inc.stats.files_parsed, 0);

        // 3. Subsequent no-op run immediately after incremental edit: `.blaze/answer` was updated,
        //    so it hits warm no-op with 0 reads and 0 dir listings!
        let warm = fixture.verify(&["pkg_multi"], false)
            .expect("warm no-op after incremental edit");
        bstd::test::assert_eq!(warm.status, Status::OK);
        assert!(warm.stats.warm_cache_hit, "updated receipt must serve subsequent warm no-op");
        bstd::test::assert_eq!(warm.stats.dirs_listed, 0);
        bstd::test::assert_eq!(warm.stats.files_read, 0);

        // 4. Negative soundness control: edit 1 file (`src/sub/mod.rs`) to add a failing `ensures`
        //    contract — MUST catch it immediately reading ONLY that 1 file, exit 1, and clear receipt!
        let bad_sub = "#![feature(blaze_verify)]\npub fn bad_e(x: u32) -> (r: u32)\n    ensures r > x\n{\n    x + 1\n}\n";
        fixture.publish(
            "crates/pkg_multi/src/sub/mod.rs", bad_sub.as_bytes(),
            "sub path", "edit sub/mod.rs with failing contract",
        );

        let caught = fixture.verify(&["pkg_multi"], false)
            .expect("failing contract incremental edit");
        bstd::test::assert_eq!(caught.status, Status(1), "refuted contract in edited file must exit 1");
        assert!(caught.stats.incremental_cache_hit, "must catch edited failing contract incrementally");
        bstd::test::assert_eq!(caught.stats.files_read, 1, "must read ONLY the edited file");
        bstd::test::assert_eq!(caught.stats.files_parsed, 1);
        bstd::test::assert_eq!(caught.stats.obligations, 1);
    }

    #[test]
    fn check_verify_incremental_catches_new_file_new_subdir_and_glob_member() {
        let fixture = CheckFixture::new(29);
        let ws_toml = "[workspace]\nmembers = [\"crates/*\"]\n";
        fixture.populate(&[
            ("Cargo.toml", ws_toml),
            ("crates/pkg_a/Cargo.toml", PKG_A_TOML),
            ("crates/pkg_a/src/lib.rs", "pub mod a; pub mod b;\n"),
            ("crates/pkg_a/src/a.rs", "pub fn a(x: u32) -> u32 { x }\n"),
            ("crates/pkg_a/src/b.rs", "pub fn b(x: u32) -> u32 { x }\n"),
        ]);

        // 1. Cold run on `-p pkg_a`: seeds `.blaze/answer`.
        let cold = fixture.verify(&["pkg_a"], false).expect("cold pkg_a");
        bstd::test::assert_eq!(cold.status, Status::OK);
        bstd::test::assert_eq!(cold.stats.files_read, 3);

        // 2. Add a brand-new clean `.rs` file in existing `src/` directory: directory stamp moves,
        //    incremental verify lists ONLY `src/` and reads ONLY the 1 new file!
        fixture.publish(
            "crates/pkg_a/src/c.rs", b"pub fn c(x: u32) -> u32 { x }\n",
            "c.rs", "add clean c.rs",
        );

        let add_clean = fixture.verify(&["pkg_a"], false).expect("incremental add clean file");
        bstd::test::assert_eq!(add_clean.status, Status::OK);
        assert!(add_clean.stats.incremental_cache_hit);
        bstd::test::assert_eq!(add_clean.stats.dirs_listed, 1, "must list ONLY the 1 moved dir");
        bstd::test::assert_eq!(add_clean.stats.files_read, 1, "must read ONLY the 1 newly added file");

        // 3. Negative soundness control: add a brand-new `.rs` file with a failing `ensures`
        //    contract in existing `src/` directory — directory stamp change MUST catch it!
        let bad_contract = "#![feature(blaze_verify)]\npub fn bad_add(x: u32) -> (r: u32)\n    ensures r > x\n{\n    x + 1\n}\n";
        fixture.publish(
            "crates/pkg_a/src/new_bad.rs", bad_contract.as_bytes(),
            "new_bad.rs", "add new_bad.rs",
        );

        let caught_new_file = fixture.verify(&["pkg_a"], false)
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
        fixture.fs.root()
            .remove(&fixture.cx, &Path::new("crates/pkg_a/src/new_bad.rs").expect("rm new_bad"), Durable::No)
            .expect("remove new_bad.rs");
        let reseed = fixture.verify(&["pkg_a"], false).expect("reseed receipt");
        bstd::test::assert_eq!(reseed.status, Status::OK);

        // 4. Negative soundness control: add a brand-new nested subdirectory containing a failing
        //    contract — MUST discover and walk the new subdir and exit 1!
        fixture.publish(
            "crates/pkg_a/src/fresh_sub/deep_bad.rs", bad_contract.as_bytes(),
            "deep_bad.rs", "add fresh_sub/deep_bad.rs",
        );

        let caught_new_dir = fixture.verify(&["pkg_a"], false)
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
        fixture.fs.root()
            .remove(&fixture.cx, &Path::new("crates/pkg_a/src/fresh_sub/deep_bad.rs").expect("rm deep_bad"), Durable::No)
            .expect("remove deep_bad.rs");

        // 5. Whole-workspace run with `members = ["crates/*"]`: seeds receipt pinning `crates` as
        //    `GlobParent`. Adding a brand-new member `crates/pkg_new` moves `crates`'s stamp,
        //    busting the receipt and catching the new member's failing contract!
        let ws_cold = fixture.verify(&[], false).expect("whole workspace cold");
        bstd::test::assert_eq!(ws_cold.status, Status::OK);

        let pkg_new_toml = "[package]\nname = \"pkg_new\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
        fixture.publish(
            "crates/pkg_new/Cargo.toml", pkg_new_toml.as_bytes(),
            "pkg_new Cargo.toml", "add pkg_new Cargo.toml",
        );
        fixture.publish(
            "crates/pkg_new/src/lib.rs", bad_contract.as_bytes(),
            "pkg_new lib.rs", "add pkg_new lib.rs",
        );

        let ws_caught = fixture.verify(&[], false)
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
        let reports = prove_fixture("callsite_requires.rs", src);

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
    fn unsafe_guards_do_not_transfer_to_shadowing_bindings() {
        let reports = prove_fixture("shadow.rs", r#"
#![feature(blaze_verify)]
fn parameter(s: &[u8], i: usize) -> u8 {
    if i < s.len() {
        let i = s.len();
        unsafe { *s.get_unchecked(i) }
    } else { 0 }
}
fn local(s: &[u8]) -> u8 {
    let i = 0;
    if i < s.len() {
        let i = s.len();
        unsafe { *s.get_unchecked(i) }
    } else { 0 }
}
"#);
        bstd::test::assert_eq!(reports.len(), 2);
        for report in reports.as_slice() {
            assert_eq!(report.status, ProveStatus::Refused);
            assert!(report.reason.as_ref().is_some_and(|s| s.0.as_str().contains("shadowed binding `i`")));
        }
    }

    #[test]
    fn unsafe_contract_lookup_refuses_ambiguous_names() {
        let reports = prove_fixture("modules.rs", r#"
#![feature(blaze_verify)]
mod a { pub unsafe fn read(i: usize) -> usize requires(i == 0) { i } }
mod b { pub unsafe fn read(i: usize) -> usize requires(i > 0) { i } }
fn caller() -> usize { unsafe { b::read(0) } }
"#);
        bstd::test::assert_eq!(reports.len(), 1);
        assert_eq!(reports[0].status, ProveStatus::Refused);
        assert!(reports[0].reason.as_ref().is_some_and(|s| s.0.as_str().contains("ambiguous unsafe callee `read`")));
    }

    #[test]
    fn unsafe_depth_exhaustion_never_certifies_a_partial_walk() {
        let alloc = blaze_own::testing::heap().alloc();
        for (prefix, expr, suffix) in [
            ("", "unsafe { *p }", ""),
            ("unsafe { core::hint::assume(true); ", "*p", " }"),
        ] {
            let mut src = copy_text("#![feature(blaze_verify)]\nfn f(p: *const u8) -> u8 { ", alloc);
            with alloc = src.1 {
                src.0.push_str(prefix);
                for _ in 0..MAX_EXPR_DEPTH { src.0.push('('); }
                src.0.push_str(expr);
                for _ in 0..MAX_EXPR_DEPTH { src.0.push(')'); }
                src.0.push_str(suffix);
                src.0.push('}');
            }
            let reports = prove_fixture("depth.rs", src.0.as_str());
            bstd::test::assert_eq!(reports.len(), 1);
            assert_eq!(reports[0].status, ProveStatus::Refused);
            assert!(reports[0].reason.as_ref().is_some_and(|s| s.0.as_str().contains("depth limit")));
        }
    }

    #[test]
    fn unsafe_contract_requires_exact_callee_bindings() {
        let reports = prove_fixture("bindings.rs", r#"
#![feature(blaze_verify)]
mod inner {
    const limit: usize = 0;
    pub unsafe fn checked() -> usize requires(limit > 0) { limit }
    pub unsafe fn positive(i: usize) -> usize requires(i > 0) { i }
}
fn capture(limit: usize) -> usize requires(limit > 0) { unsafe { inner::checked() } }
fn missing(i: usize) -> usize requires(i > 0) { unsafe { inner::positive() } }
fn exact(j: usize) -> usize requires(j > 0) { unsafe { inner::positive(j) } }
fn shadow(i: usize) -> usize requires(i > 0) { unsafe { let i = 0; inner::positive(i) } }
fn changed(mut i: usize) -> usize requires(i > 0) { i = 0; unsafe { inner::positive(i) } }
"#);
        bstd::test::assert_eq!(reports.len(), 5);
        assert_eq!(reports[0].status, ProveStatus::Refused);
        assert_eq!(reports[1].status, ProveStatus::Refused);
        assert_eq!(reports[2].status, ProveStatus::Proved);
        assert_eq!(reports[3].status, ProveStatus::Refused);
        assert_eq!(reports[4].status, ProveStatus::Refused);
    }

    #[test]
    fn volatile_reads_require_valid_bits_for_both_call_forms() {
        let reports = prove_fixture("volatile.rs", r#"
#![feature(blaze_verify)]
fn direct(c: &UnsafeCell<u32>) -> u32 { unsafe { core::ptr::read_volatile(c.get()) } }
fn method(c: &UnsafeCell<u32>) -> u32 { unsafe { c.get().read_volatile() } }
fn valid(r: &u32) -> u32 { unsafe { core::ptr::read_volatile(r) } }
"#);
        bstd::test::assert_eq!(reports.len(), 3);
        assert_eq!(reports[0].status, ProveStatus::Refuted);
        assert_eq!(reports[1].status, ProveStatus::Refuted);
        assert_eq!(reports[2].status, ProveStatus::Proved);
    }

    #[test]
    fn unsafe_predicate_requires_a_complete_expression() {
        let alloc = blaze_own::testing::heap().alloc();
        for src in ["true;", "true false", "true /*"] {
            let tree = CstTree::parse_with_entry(src, TopEntryPoint::Expr, alloc);
            assert!(tree.expression_root().is_none(), "accepted prefix of {src}");
        }
    }

    #[test]
    fn unsafe_proofs_require_current_values_and_each_access() {
        let reports = prove_fixture("unsafe_values.rs", r#"
#![feature(blaze_verify)]
fn shadow(i: u32 where i < 16) -> u32 {
    let i = 16;
    #[blaze::proof(i < 16)]
    unsafe { i }
}
fn wraps(i: usize) { unsafe { core::hint::assume(i + 1 > i) } }
unsafe fn raw(p: *const u8) -> *const u8 requires(!p.is_null()) { p }
fn load(p: *const u8) -> u8 requires(!p.is_null()) { unsafe { *raw(p) } }
fn overlap(s: &mut [u8]) requires(s.len() > 0) {
    let p = s.as_mut_ptr();
    unsafe { core::ptr::copy_nonoverlapping(p, p, 1) }
}
"#);
        bstd::test::assert_eq!(reports.len(), 4);
        for report in reports.as_slice() {
            assert_eq!(report.status, ProveStatus::Refused);
        }
    }

    #[test]
    fn raw_slice_deref_requires_a_nonempty_slice() {
        let reports = prove_fixture("raw_slice_deref.rs", r#"
#![feature(blaze_verify)]
fn first_unproven(s: &[u8]) -> u8 { unsafe { *s.as_ptr() } }
fn first_proved(s: &[u8]) -> u8 requires(s.len() > 0) { unsafe { *s.as_ptr() } }
"#);
        bstd::test::assert_eq!(reports.len(), 2);
        assert_eq!(reports[0].status, ProveStatus::Refuted);
        assert!(reports[0].counterexample.as_ref().is_some_and(|ce| ce.0.as_str().contains("s_len=0")));
        assert_eq!(reports[1].status, ProveStatus::Proved);
    }

    #[test]
    fn pointer_bounds_distinguish_offsets_and_copy_extents() {
        let reports = prove_fixture("pointer_bounds.rs", r#"
#![feature(blaze_verify)]
fn end(s: &[u8]) -> *const u8 { unsafe { s.as_ptr().add(s.len()) } }
fn before(r: &u8) -> *const u8 { unsafe { core::ptr::from_ref(r).sub(1) } }
fn copy_short(r: &u8, dst: &mut [u8]) {
    unsafe { dst.as_mut_ptr().copy_from(r, 1) }
}
"#);
        bstd::test::assert_eq!(reports.len(), 3);
        assert_eq!(reports[0].status, ProveStatus::Proved);
        assert_eq!(reports[1].status, ProveStatus::Refuted);
        assert_eq!(reports[2].status, ProveStatus::Refuted);
        assert!(reports[2].counterexample.as_ref().is_some_and(|ce| ce.0.as_str().contains("dst_len=0")));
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
        let reports = prove_fixture("valid_entry.rs", src);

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
        BrandedAlloc::scope(alloc, |branded| {
            let mut db = LinearGuard::new(ProofDb::new(ProofDbLimits::SHIPPED), |d: ProofDb<'_>| {
                d.free(branded);
            });

            let mut t1 = UnsafeProveTelemetry::default();
            let mut r1 = with alloc = alloc { Scratch::new() };
            prove_source_text_with_db("mod_cache.rs", v1, test_opts(), alloc, branded, &mut db, &mut t1, &mut r1);
            bstd::test::assert_eq!(r1.len(), 1);
            assert_eq!(r1[0].status, ProveStatus::Proved);
            bstd::test::assert_eq!(t1.fresh_proofs, 1);
            bstd::test::assert_eq!(t1.cache_hits, 0);

            let mut t2 = UnsafeProveTelemetry::default();
            let mut r2 = with alloc = alloc { Scratch::new() };
            prove_source_text_with_db("mod_cache.rs", v2_same_spec, test_opts(), alloc, branded, &mut db, &mut t2, &mut r2);
            bstd::test::assert_eq!(r2.len(), 1);
            assert_eq!(r2[0].status, ProveStatus::Proved);
            bstd::test::assert_eq!(t2.cache_hits, 1, "callee body edit with same spec MUST hit modular ProofDb cache");
            bstd::test::assert_eq!(t2.fresh_proofs, 0);
            assert_eq!(r1[0].cert_blake3.as_ref().map(|s| s.0.as_str()), r2[0].cert_blake3.as_ref().map(|s| s.0.as_str()));

            let mut t3 = UnsafeProveTelemetry::default();
            let mut r3 = with alloc = alloc { Scratch::new() };
            prove_source_text_with_db("mod_cache.rs", v3_changed_spec, test_opts(), alloc, branded, &mut db, &mut t3, &mut r3);
            bstd::test::assert_eq!(r3.len(), 1);
            assert_eq!(r3[0].status, ProveStatus::Refuted, "strengthened callee requires must bust cache and refute caller");
            bstd::test::assert_eq!(t3.cache_hits, 0);

            // Same caller spec, span, and callee as v1. Only the argument in the body changes.
            let changed_caller = r#"
unsafe fn read_idx(len: usize, idx: usize) -> usize
    requires(len > 0 && idx < len)
{
    idx
}

fn caller(len: usize, idx: usize) -> usize
    requires(len > 0 && idx < len)
{
    unsafe { read_idx(len, len) }
}
"#;
            let mut t4 = UnsafeProveTelemetry::default();
            let mut r4 = with alloc = alloc { Scratch::new() };
            prove_source_text_with_db("mod_cache.rs", changed_caller, test_opts(), alloc, branded, &mut db, &mut t4, &mut r4);
            bstd::test::assert_eq!(r4.len(), 1);
            assert_eq!(r4[0].status, ProveStatus::Refuted);
            bstd::test::assert_eq!(t4.cache_hits, 0);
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
        let reports = prove_fixture("src/ffi.rs", src);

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
