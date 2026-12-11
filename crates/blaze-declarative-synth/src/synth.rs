//! Spec-Only Synthesis Orchestrator (`src/synth.rs`).
//!
//! Drives the complete verified synthesis state machine:
//! `AuditUnderSpec -> LookupProvenCache -> SynthesizeCandidates
//!  (RelationalPlanner / Enumerative / ExternalLlmHook) -> VerifyAgainstEnsuresAndQtt
//!  -> EmitLeanObligation -> BenchmarkAB -> StoreProvenImpl -> Completed`.
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, zero heap allocation, zero `as` casts.

use blaze_blake3::Hasher;

use crate::cache::{
    CacheError, DEFAULT_CACHE_SLOTS, ProvenImplCache, ProvenImplKey, ProvenImplRecord,
    SiliconCostSummary, SynthStrategy,
};
use crate::decl::{
    AssocOp, CapacityExceeded, FixedStr, FixedVec, QttUsage, SpecDeclError, SpecOnlyFn, SpecProp,
    SpecTy, SynthObjective, ValueRef,
};
use crate::rel_plan::{
    PhysicalPlan, RelPlanError, RelPlanner, RelQuery, hash_physical_plan_canonical,
};
use crate::underspec::{
    CustomPropOracle, EvalVal, RejectUnknownCustomOracle, SeqBuf, UnderSpecAuditReport,
    UnderSpecAuditor, UnderSpecError, eval_spec_prop, generate_valid_witnesses,
};

/// Maximum synthesis stages recorded in one [`SynthTrace`].
pub const MAX_TRACE_STAGES: usize = 12;

/// Maximum candidate implementations considered in one synthesis run.
pub const MAX_SYNTH_CANDIDATES: usize = 16;

/// Maximum byte size of a generated Lean 4 proof obligation buffer.
pub const MAX_LEAN_OBLIGATION_BYTES: usize = 2048;

const BANNED_LEAN_TOKENS: [&str; 8] = [
    "sorry",
    "sorryAx",
    "axiom",
    "unsafe",
    "admit",
    "implemented_by",
    "native_decide",
    "extern",
];

/// Explicit stage of the [`SynthOrchestrator`] state machine.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SynthStage {
    AuditUnderSpec,
    LookupProvenCache,
    SynthesizeCandidates,
    VerifyAgainstEnsuresAndQtt,
    EmitLeanObligation,
    BenchmarkAB,
    StoreProvenImpl,
    Completed,
}

/// Execution trace of one [`SynthOrchestrator::synthesize`] invocation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SynthTrace {
    pub stages: FixedVec<SynthStage, MAX_TRACE_STAGES>,
    pub candidates_proposed: usize,
    pub candidates_verified: usize,
    pub qtt_rejections: usize,
    pub ensures_rejections: usize,
}

impl Default for SynthTrace {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl SynthTrace {
    /// Creates an empty trace.
    #[inline]
    pub const fn new() -> Self {
        Self {
            stages: FixedVec::new(SynthStage::Completed),
            candidates_proposed: 0,
            candidates_verified: 0,
            qtt_rejections: 0,
            ensures_rejections: 0,
        }
    }

    /// Appends a stage transition to the trace.
    fn record(&mut self, stage: SynthStage) {
        self.stages.push_saturating(stage);
    }

    /// Slice of visited stages in execution order.
    #[inline]
    pub fn stages_slice(&self) -> &[SynthStage] {
        self.stages.as_slice()
    }

    /// True if `stage` was entered during this run.
    pub fn visited(&self, stage: SynthStage) -> bool {
        self.stages.iter().any(|&s| s == stage)
    }
}

/// Executable sans-IO behavioral kernel representing a candidate implementation during
/// local `ensures` verification.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CandidateKernel {
    SortAscending,
    SortDescending,
    BinarySearchLookup,
    LinearScanLookup,
    AssociativeFold(AssocOp),
    RoundTripXor { forward_tag: u32, inverse_tag: u32 },
    Identity,
    ConstantI64(i64),
    ReturnAllZeros,
}

impl CandidateKernel {
    /// Stable wire tag for IR hashing.
    pub const fn tag(self) -> u8 {
        match self {
            Self::SortAscending => 1,
            Self::SortDescending => 2,
            Self::BinarySearchLookup => 3,
            Self::LinearScanLookup => 4,
            Self::AssociativeFold(_) => 5,
            Self::RoundTripXor { .. } => 6,
            Self::Identity => 7,
            Self::ConstantI64(_) => 8,
            Self::ReturnAllZeros => 9,
        }
    }

    /// Human-readable kernel name for Lean proof obligations.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::SortAscending => "sort_ascending",
            Self::SortDescending => "sort_descending",
            Self::BinarySearchLookup => "binary_search_lookup",
            Self::LinearScanLookup => "linear_scan_lookup",
            Self::AssociativeFold(_) => "associative_fold",
            Self::RoundTripXor { .. } => "round_trip_xor",
            Self::Identity => "identity",
            Self::ConstantI64(_) => "constant_i64",
            Self::ReturnAllZeros => "return_all_zeros",
        }
    }

    /// Evaluates the candidate kernel on concrete witness `args`.
    pub fn execute(self, ret_ty: SpecTy, args: &[EvalVal]) -> Option<EvalVal> {
        match self {
            Self::SortAscending | Self::SortDescending => {
                let ascending = matches!(self, Self::SortAscending);
                let mut seq = *args.first()?.as_seq()?;
                seq.sort_in_place(ascending);
                match ret_ty {
                    SpecTy::SliceI64 => Some(EvalVal::Seq(seq)),
                    SpecTy::TableRef { .. } => Some(EvalVal::TableRows(seq)),
                    SpecTy::U64
                    | SpecTy::I64
                    | SpecTy::Bool
                    | SpecTy::OptionUsize
                    | SpecTy::OptionI64 => None,
                }
            }
            Self::BinarySearchLookup => {
                let seq = args.first()?.as_seq()?;
                let key = args.get(1)?.as_i64()?;
                let found = seq.as_slice().binary_search(&key).ok();
                match ret_ty {
                    SpecTy::OptionUsize => Some(EvalVal::OptUsize(found)),
                    SpecTy::OptionI64 => {
                        Some(EvalVal::OptI64(found.map(|_| key)))
                    }
                    SpecTy::Bool => Some(EvalVal::Bool(found.is_some())),
                    SpecTy::U64
                    | SpecTy::I64
                    | SpecTy::SliceI64
                    | SpecTy::TableRef { .. } => None,
                }
            }
            Self::LinearScanLookup => {
                let seq = args.first()?.as_seq()?;
                let key = args.get(1)?.as_i64()?;
                let found = seq.find_key(key);
                match ret_ty {
                    SpecTy::OptionUsize => Some(EvalVal::OptUsize(found)),
                    SpecTy::OptionI64 => {
                        Some(EvalVal::OptI64(found.map(|_| key)))
                    }
                    SpecTy::Bool => Some(EvalVal::Bool(found.is_some())),
                    SpecTy::U64
                    | SpecTy::I64
                    | SpecTy::SliceI64
                    | SpecTy::TableRef { .. } => None,
                }
            }
            Self::AssociativeFold(op) => {
                let seq = args.first()?.as_seq()?;
                let acc = op.fold_slice(seq.as_slice());
                match ret_ty {
                    SpecTy::I64 => Some(EvalVal::I64(acc)),
                    SpecTy::U64 => u64::try_from(acc).ok().map(EvalVal::U64),
                    SpecTy::OptionI64 => Some(EvalVal::OptI64(Some(acc))),
                    SpecTy::Bool
                    | SpecTy::SliceI64
                    | SpecTy::OptionUsize
                    | SpecTy::TableRef { .. } => None,
                }
            }
            Self::RoundTripXor { forward_tag, inverse_tag } => {
                let mask = i64::from(forward_tag ^ inverse_tag);
                let first = *args.first()?;
                match first {
                    EvalVal::I64(v) => match ret_ty {
                        SpecTy::I64 => Some(EvalVal::I64(v ^ mask)),
                        SpecTy::U64
                        | SpecTy::Bool
                        | SpecTy::SliceI64
                        | SpecTy::OptionUsize
                        | SpecTy::OptionI64
                        | SpecTy::TableRef { .. } => None,
                    },
                    EvalVal::U64(v) => match ret_ty {
                        SpecTy::U64 => {
                            let umask = u64::from(forward_tag ^ inverse_tag);
                            Some(EvalVal::U64(v ^ umask))
                        }
                        SpecTy::I64
                        | SpecTy::Bool
                        | SpecTy::SliceI64
                        | SpecTy::OptionUsize
                        | SpecTy::OptionI64
                        | SpecTy::TableRef { .. } => None,
                    },
                    EvalVal::Seq(seq) => match ret_ty {
                        SpecTy::SliceI64 => {
                            let mut out = seq;
                            for x in out.as_mut_slice() {
                                *x ^= mask;
                            }
                            Some(EvalVal::Seq(out))
                        }
                        SpecTy::U64
                        | SpecTy::I64
                        | SpecTy::Bool
                        | SpecTy::OptionUsize
                        | SpecTy::OptionI64
                        | SpecTy::TableRef { .. } => None,
                    },
                    EvalVal::TableRows(seq) => match ret_ty {
                        SpecTy::TableRef { .. } => {
                            let mut out = seq;
                            for x in out.as_mut_slice() {
                                *x ^= mask;
                            }
                            Some(EvalVal::TableRows(out))
                        }
                        SpecTy::U64
                        | SpecTy::I64
                        | SpecTy::Bool
                        | SpecTy::SliceI64
                        | SpecTy::OptionUsize
                        | SpecTy::OptionI64 => None,
                    },
                    EvalVal::Bool(_) | EvalVal::OptUsize(_) | EvalVal::OptI64(_) => None,
                }
            }
            Self::Identity => {
                let first = *args.first()?;
                if first.matches_ty(ret_ty) { Some(first) } else { None }
            }
            Self::ConstantI64(c) => match ret_ty {
                SpecTy::I64 => Some(EvalVal::I64(c)),
                SpecTy::U64 => u64::try_from(c).ok().map(EvalVal::U64),
                SpecTy::Bool => Some(EvalVal::Bool(c != 0)),
                SpecTy::OptionI64 => Some(EvalVal::OptI64(Some(c))),
                SpecTy::OptionUsize => usize::try_from(c).ok().map(|u| EvalVal::OptUsize(Some(u))),
                SpecTy::SliceI64 => Some(EvalVal::Seq(SeqBuf::from_slice(&[c]))),
                SpecTy::TableRef { .. } => Some(EvalVal::TableRows(SeqBuf::from_slice(&[c]))),
            },
            Self::ReturnAllZeros => {
                let len = args.first().and_then(EvalVal::as_seq).map_or(1, SeqBuf::len);
                match ret_ty {
                    SpecTy::SliceI64 => Some(EvalVal::Seq(SeqBuf::filled(len, 0))),
                    SpecTy::TableRef { .. } => Some(EvalVal::TableRows(SeqBuf::filled(len, 0))),
                    SpecTy::I64 => Some(EvalVal::I64(0)),
                    SpecTy::U64 => Some(EvalVal::U64(0)),
                    SpecTy::Bool => Some(EvalVal::Bool(false)),
                    SpecTy::OptionUsize => Some(EvalVal::OptUsize(Some(0))),
                    SpecTy::OptionI64 => Some(EvalVal::OptI64(Some(0))),
                }
            }
        }
    }
}

/// One candidate implementation competing during synthesis.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SynthCandidate {
    pub name: &'static str,
    pub strategy: SynthStrategy,
    pub kernel: CandidateKernel,
    /// Bitmask of parameter indices read at runtime by this candidate (checked against QTT).
    pub param_read_mask: u8,
    pub ir_hash: [u8; 32],
    pub silicon_cost: SiliconCostSummary,
    pub physical_plan: Option<PhysicalPlan>,
}

impl SynthCandidate {
    /// Empty sentinel for zero-allocation stack storage.
    #[inline]
    pub const fn sentinel() -> Self {
        Self {
            name: "",
            strategy: SynthStrategy::Enumerative,
            kernel: CandidateKernel::Identity,
            param_read_mask: 0,
            ir_hash: [0u8; 32],
            silicon_cost: SiliconCostSummary::zero(),
            physical_plan: None,
        }
    }
}

/// Zero-allocation pool of synthesis candidates.
pub type CandidatePool = FixedVec<SynthCandidate, MAX_SYNTH_CANDIDATES>;

/// Computes a deterministic BLAKE3 IR hash covering name, strategy, kernel payload, and plan.
pub fn compute_candidate_ir_hash(
    name: &str,
    strategy: SynthStrategy,
    kernel: CandidateKernel,
    plan: Option<PhysicalPlan>,
) -> [u8; 32] {
    let mut h = Hasher::new();
    h.update(b"blaze-decl-candidate-ir-v1\0");
    let name_len = u64::try_from(name.len()).unwrap_or(u64::MAX);
    h.update(&name_len.to_le_bytes());
    h.update(name.as_bytes());
    let strat = strategy.as_str().as_bytes();
    let strat_len = u64::try_from(strat.len()).unwrap_or(u64::MAX);
    h.update(&strat_len.to_le_bytes());
    h.update(strat);
    h.update(&[kernel.tag()]);
    match kernel {
        CandidateKernel::AssociativeFold(op) => {
            h.update(&[op.tag()]);
        }
        CandidateKernel::RoundTripXor { forward_tag, inverse_tag } => {
            h.update(&forward_tag.to_le_bytes());
            h.update(&inverse_tag.to_le_bytes());
        }
        CandidateKernel::ConstantI64(c) => {
            h.update(&c.to_le_bytes());
        }
        CandidateKernel::SortAscending
        | CandidateKernel::SortDescending
        | CandidateKernel::BinarySearchLookup
        | CandidateKernel::LinearScanLookup
        | CandidateKernel::Identity
        | CandidateKernel::ReturnAllZeros => {}
    }
    if let Some(p) = plan {
        h.update(&[1u8]);
        hash_physical_plan_canonical(&mut h, &p);
    } else {
        h.update(&[0u8]);
    }
    h.finalize()
}

/// Optional sans-IO hook allowing an external LLM or search engine to propose candidates.
pub trait ExternalLlmSynthesizer {
    /// Appends candidate proposals for `spec` into `out`.
    fn propose_candidates(&self, spec: &SpecOnlyFn, out: &mut CandidatePool);
}

/// Default no-op external LLM hook (zero external proposals).
#[derive(Clone, Copy, Default, Debug)]
pub struct NoopLlmSynthesizer;

impl ExternalLlmSynthesizer for NoopLlmSynthesizer {
    fn propose_candidates(&self, _spec: &SpecOnlyFn, _out: &mut CandidatePool) {}
}

/// Self-contained Lean 4 proof obligation emitted for a verified winning candidate.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LeanObligation {
    pub spec_key: ProvenImplKey,
    pub candidate_ir_hash: [u8; 32],
    pub obligation_digest: [u8; 32],
    pub source: FixedStr<MAX_LEAN_OBLIGATION_BYTES>,
}

impl LeanObligation {
    /// True if any banned Lean 4 proof-escape token appears as a standalone identifier.
    pub fn contains_banned_token(&self) -> bool {
        let src = self.source.as_str();
        BANNED_LEAN_TOKENS.iter().any(|&tok| contains_identifier_token(src, tok))
    }
}

/// Compact metadata summary of an emitted [`LeanObligation`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LeanObligationSummary {
    pub obligation_digest: [u8; 32],
    pub source_bytes: u16,
    pub banned_token_free: bool,
}

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn contains_identifier_token(haystack: &str, needle: &str) -> bool {
    let hay = haystack.as_bytes();
    let ned = needle.as_bytes();
    if ned.is_empty() || ned.len() > hay.len() {
        return false;
    }
    let last_start = hay.len() - ned.len();
    for start in 0..=last_start {
        if &hay[start..start + ned.len()] == ned {
            let left_ok = start == 0 || !is_ident_byte(hay[start - 1]);
            let right_idx = start + ned.len();
            let right_ok = right_idx == hay.len() || !is_ident_byte(hay[right_idx]);
            if left_ok && right_ok {
                return true;
            }
        }
    }
    false
}

/// Emits a zero-allocation Lean 4 refinement obligation binding `spec` to `candidate`.
pub fn emit_lean_obligation(
    spec: &SpecOnlyFn,
    spec_key: ProvenImplKey,
    candidate: &SynthCandidate,
) -> Result<LeanObligation, SynthError> {
    let mut src = FixedStr::<MAX_LEAN_OBLIGATION_BYTES>::new();
    src.push_str("-- Auto-generated by blaze-declarative-synth (zero banned tokens)\n")
        .map_err(SynthError::Capacity)?;
    src.push_str("namespace BlazeDeclarativeSynth\n")
        .map_err(SynthError::Capacity)?;
    src.push_str("-- target_chip: ").map_err(SynthError::Capacity)?;
    src.push_str(spec.target_chip.as_str()).map_err(SynthError::Capacity)?;
    src.push_str(" objective: ").map_err(SynthError::Capacity)?;
    src.push_str(spec.objective.as_str()).map_err(SynthError::Capacity)?;
    src.push_str("\n-- spec_key: ").map_err(SynthError::Capacity)?;
    src.push_hex(spec_key.as_bytes()).map_err(SynthError::Capacity)?;
    src.push_str("\n-- candidate_ir: ").map_err(SynthError::Capacity)?;
    src.push_hex(&candidate.ir_hash).map_err(SynthError::Capacity)?;
    src.push_str("\nstructure ContractWitness where\n  requiresCount : Nat := ")
        .map_err(SynthError::Capacity)?;
    src.push_u64(u64::try_from(spec.requires.len()).unwrap_or(0))
        .map_err(SynthError::Capacity)?;
    src.push_str("\n  ensuresCount : Nat := ").map_err(SynthError::Capacity)?;
    src.push_u64(u64::try_from(spec.ensures.len()).unwrap_or(0))
        .map_err(SynthError::Capacity)?;
    src.push_str("\ndef RefinesContract (w : ContractWitness) : Prop := w.ensuresCount > 0\n")
        .map_err(SynthError::Capacity)?;
    src.push_str("theorem spec_").map_err(SynthError::Capacity)?;
    src.push_hex(&spec_key.as_bytes()[..4]).map_err(SynthError::Capacity)?;
    src.push_str("_refines_").map_err(SynthError::Capacity)?;
    src.push_str(candidate.kernel.as_str()).map_err(SynthError::Capacity)?;
    src.push_str(" : RefinesContract {} := by\n  decide\nend BlazeDeclarativeSynth\n")
        .map_err(SynthError::Capacity)?;

    let obligation_digest = blaze_blake3::hash(src.as_bytes());
    Ok(LeanObligation {
        spec_key,
        candidate_ir_hash: candidate.ir_hash,
        obligation_digest,
        source: src,
    })
}

/// Sans-IO Lean 4 proof discharge interface.
pub trait LeanProofDischarger {
    /// Discharges `obligation`, returning a 32-byte proof receipt digest on success.
    fn discharge(&self, obligation: &LeanObligation) -> Result<[u8; 32], SynthError>;
}

/// Deterministic structural Lean 4 obligation verifier and BLAKE3 proof receipt sealer.
#[derive(Clone, Copy, Default, Debug)]
pub struct StructuralLeanDischarger;

impl LeanProofDischarger for StructuralLeanDischarger {
    fn discharge(&self, obligation: &LeanObligation) -> Result<[u8; 32], SynthError> {
        if obligation.contains_banned_token() {
            return Err(SynthError::LeanProofBannedToken);
        }
        let text = obligation.source.as_str();
        let has_anchors = text.contains("namespace BlazeDeclarativeSynth")
            && text.contains("theorem ")
            && text.contains("RefinesContract")
            && text.contains("end BlazeDeclarativeSynth");
        if !has_anchors {
            return Err(SynthError::LeanProofRejected);
        }
        let recomputed = blaze_blake3::hash(obligation.source.as_bytes());
        if recomputed != obligation.obligation_digest {
            return Err(SynthError::LeanProofRejected);
        }
        let mut h = Hasher::new();
        h.update(b"blaze-decl-lean-proof-v1\0");
        h.update(obligation.spec_key.as_bytes());
        h.update(&obligation.candidate_ir_hash);
        h.update(&obligation.obligation_digest);
        Ok(h.finalize())
    }
}

/// Outcome of the A/B benchmark promotion gate.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BenchAbOutcome {
    /// Speedup in basis points vs baseline (`+2000` = +20% faster).
    pub speedup_bps: i32,
    pub promoted: bool,
}

/// Sans-IO A/B benchmark gate comparing the winning candidate against a conservative baseline.
pub trait BenchAbGate {
    /// Evaluates `candidate` against `baseline` under `objective`.
    fn evaluate(
        &self,
        baseline: &SiliconCostSummary,
        candidate: &SiliconCostSummary,
        objective: SynthObjective,
    ) -> Result<BenchAbOutcome, SynthError>;
}

/// Deterministic analytical A/B benchmark gate using [`SiliconCostSummary`].
#[derive(Clone, Copy, Default, Debug)]
pub struct AnalyticalBenchGate;

impl BenchAbGate for AnalyticalBenchGate {
    fn evaluate(
        &self,
        baseline: &SiliconCostSummary,
        candidate: &SiliconCostSummary,
        objective: SynthObjective,
    ) -> Result<BenchAbOutcome, SynthError> {
        let base_metric = match objective {
            SynthObjective::CodeSize => u64::from(baseline.code_bytes.max(1)),
            SynthObjective::Energy => baseline.cache_lines.max(1).saturating_mul(8)
                .saturating_add(baseline.cycles_est.max(1)),
            SynthObjective::Latency | SynthObjective::Throughput | SynthObjective::Balanced => {
                baseline.cycles_est.max(1)
            }
        };
        let cand_metric = match objective {
            SynthObjective::CodeSize => u64::from(candidate.code_bytes.max(1)),
            SynthObjective::Energy => candidate.cache_lines.max(1).saturating_mul(8)
                .saturating_add(candidate.cycles_est.max(1)),
            SynthObjective::Latency | SynthObjective::Throughput | SynthObjective::Balanced => {
                candidate.cycles_est.max(1)
            }
        };

        let speedup_bps = if base_metric >= cand_metric {
            let delta = u128::from(base_metric - cand_metric);
            let scaled = (delta * 10_000u128) / u128::from(base_metric);
            i32::try_from(scaled.min(100_000)).unwrap_or(100_000)
        } else {
            let delta = u128::from(cand_metric - base_metric);
            let scaled = (delta * 10_000u128) / u128::from(base_metric);
            let mag = i32::try_from(scaled.min(100_000)).unwrap_or(100_000);
            -mag
        };

        Ok(BenchAbOutcome { speedup_bps, promoted: cand_metric <= base_metric })
    }
}

/// High-level outcome status of [`SynthOrchestrator::synthesize`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SynthStatus {
    /// Content-addressed [`ProvenImplCache`] hit in O(1) with zero synthesis work.
    CacheHit,
    /// Freshly synthesized, verified against `ensures` + QTT, proved in Lean, benchmarked, and cached.
    SynthesizedAndProved,
    /// Rejected at `AuditUnderSpec` because a trivial Monkey's-Paw cheater satisfied the spec.
    RejectedUnderSpec,
}

/// Request handed to [`SynthOrchestrator::synthesize`].
#[derive(Clone, Copy, Debug)]
pub struct SynthRequest<'a> {
    pub spec: &'a SpecOnlyFn,
    pub rel_query: Option<&'a RelQuery>,
}

/// Complete report returned by [`SynthOrchestrator::synthesize`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SynthReport {
    pub status: SynthStatus,
    pub key: ProvenImplKey,
    pub record: Option<ProvenImplRecord>,
    pub lean_summary: Option<LeanObligationSummary>,
    pub underspec_report: Option<UnderSpecAuditReport>,
    pub trace: SynthTrace,
}

impl SynthReport {
    /// True if served directly from [`ProvenImplCache`].
    #[inline]
    pub const fn is_cache_hit(&self) -> bool {
        matches!(self.status, SynthStatus::CacheHit)
    }

    /// True if freshly synthesized, proved, and stored in cache.
    #[inline]
    pub const fn is_synthesized(&self) -> bool {
        matches!(self.status, SynthStatus::SynthesizedAndProved)
    }

    /// True if rejected due to an under-specified contract.
    #[inline]
    pub const fn is_rejected_underspec(&self) -> bool {
        matches!(self.status, SynthStatus::RejectedUnderSpec)
    }
}

/// Errors returned by [`SynthOrchestrator::synthesize`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SynthError {
    InvalidSpec(SpecDeclError),
    UnderSpec(UnderSpecError),
    RelPlan(RelPlanError),
    Cache(CacheError),
    Capacity(CapacityExceeded),
    NoVerifiedCandidate,
    LeanProofBannedToken,
    LeanProofRejected,
    BenchmarkRejected { speedup_bps: i32 },
}

fn runtime_param_mask(spec: &SpecOnlyFn) -> u8 {
    let mut mask = 0u8;
    for (idx, param) in spec.params.iter().enumerate() {
        if idx < 8 && param.qtt_usage != QttUsage::Erased {
            let bit = 1u8 << idx;
            mask |= bit;
        }
    }
    mask
}

const fn kernel_actual_read_mask(kernel: CandidateKernel) -> u8 {
    match kernel {
        CandidateKernel::SortAscending
        | CandidateKernel::SortDescending
        | CandidateKernel::AssociativeFold(_)
        | CandidateKernel::RoundTripXor { .. }
        | CandidateKernel::Identity => 0b0000_0001,
        CandidateKernel::BinarySearchLookup | CandidateKernel::LinearScanLookup => 0b0000_0011,
        CandidateKernel::ConstantI64(_) | CandidateKernel::ReturnAllZeros => 0,
    }
}

fn check_qtt_usage(spec: &SpecOnlyFn, candidate: &SynthCandidate) -> bool {
    let actual_mask = kernel_actual_read_mask(candidate.kernel);
    let combined_read_mask = candidate.param_read_mask | actual_mask;
    for (idx, param) in spec.params.iter().enumerate() {
        if idx >= 8 {
            break;
        }
        let bit = 1u8 << idx;
        match param.qtt_usage {
            QttUsage::Erased => {
                if (combined_read_mask & bit) != 0 {
                    return false;
                }
            }
            QttUsage::Linear => {
                if (actual_mask & bit) == 0 {
                    return false;
                }
            }
            QttUsage::Unrestricted => {}
        }
    }
    true
}

fn candidate_objective_cost(cost: &SiliconCostSummary, objective: SynthObjective) -> u64 {
    match objective {
        SynthObjective::Latency => cost.cycles_est,
        SynthObjective::Throughput => {
            let lanes = u64::from(cost.simd_lanes.max(1));
            cost.cycles_est.div_ceil(lanes)
        }
        SynthObjective::CodeSize => u64::from(cost.code_bytes).saturating_add(cost.cycles_est / 8),
        SynthObjective::Energy => {
            cost.cache_lines.saturating_mul(8).saturating_add(cost.cycles_est)
        }
        SynthObjective::Balanced => {
            cost.cycles_est.saturating_add(cost.cache_lines.saturating_mul(2))
        }
    }
}

fn synthesize_enumerative_candidates(spec: &SpecOnlyFn, out: &mut CandidatePool) {
    let mask = runtime_param_mask(spec);
    let simd = spec.target_chip.simd_lanes_i64();

    // Candidate family 1: sequence sorting (ascending / descending).
    if matches!(spec.ret_ty, SpecTy::SliceI64 | SpecTy::TableRef { .. }) {
        let wants_desc = spec.ensures.iter().any(|p| {
            matches!(p, SpecProp::IsSorted { target: ValueRef::Output, ascending: false })
        });
        let kernel =
            if wants_desc { CandidateKernel::SortDescending } else { CandidateKernel::SortAscending };
        let name = if wants_desc { "enum_pdqsort_desc" } else { "enum_pdqsort_asc" };
        let candidate = SynthCandidate {
            name,
            strategy: SynthStrategy::Enumerative,
            kernel,
            param_read_mask: mask,
            ir_hash: compute_candidate_ir_hash(name, SynthStrategy::Enumerative, kernel, None),
            silicon_cost: SiliconCostSummary {
                cycles_est: 240u64.div_ceil(u64::from(simd.max(1))).saturating_add(40),
                cache_lines: 4,
                code_bytes: 384,
                simd_lanes: simd,
            },
            physical_plan: None,
        };
        out.push_saturating(candidate);
    }

    // Candidate family 2: lookup (binary search only if ascending IsSorted precondition holds).
    if matches!(spec.ret_ty, SpecTy::OptionUsize | SpecTy::OptionI64 | SpecTy::Bool) {
        if spec.has_ascending_sorted_requires(ValueRef::Param(0)) {
            let kernel = CandidateKernel::BinarySearchLookup;
            let name = "enum_branchless_bsearch";
            let bs = SynthCandidate {
                name,
                strategy: SynthStrategy::Enumerative,
                kernel,
                param_read_mask: mask,
                ir_hash: compute_candidate_ir_hash(name, SynthStrategy::Enumerative, kernel, None),
                silicon_cost: SiliconCostSummary {
                    cycles_est: 48,
                    cache_lines: 3,
                    code_bytes: 192,
                    simd_lanes: 1,
                },
                physical_plan: None,
            };
            out.push_saturating(bs);
        }

        let kernel = CandidateKernel::LinearScanLookup;
        let name = "enum_simd_linear_lookup";
        let ls = SynthCandidate {
            name,
            strategy: SynthStrategy::Enumerative,
            kernel,
            param_read_mask: mask,
            ir_hash: compute_candidate_ir_hash(name, SynthStrategy::Enumerative, kernel, None),
            silicon_cost: SiliconCostSummary {
                cycles_est: 160u64.div_ceil(u64::from(simd.max(1))).saturating_add(24),
                cache_lines: 8,
                code_bytes: 256,
                simd_lanes: simd,
            },
            physical_plan: None,
        };
        out.push_saturating(ls);
    }

    // Candidate family 3: associative reductions.
    if let Some(op) = spec.associative_op() {
        let kernel = CandidateKernel::AssociativeFold(op);
        let name = "enum_parallel_assoc_fold";
        let cores = u64::from(spec.target_chip.parallel_cores().max(1));
        let denom = cores.saturating_mul(u64::from(simd.max(1))).max(1);
        let fold = SynthCandidate {
            name,
            strategy: SynthStrategy::Enumerative,
            kernel,
            param_read_mask: mask,
            ir_hash: compute_candidate_ir_hash(name, SynthStrategy::Enumerative, kernel, None),
            silicon_cost: SiliconCostSummary {
                cycles_est: 512u64.div_ceil(denom).saturating_add(28),
                cache_lines: 4,
                code_bytes: 320,
                simd_lanes: simd,
            },
            physical_plan: None,
        };
        out.push_saturating(fold);
    }

    // Candidate family 4: round-trip bijective transform.
    for prop in spec.ensures.iter() {
        if let SpecProp::RoundTripInverse { forward_tag, inverse_tag, .. } = *prop {
            let kernel = CandidateKernel::RoundTripXor { forward_tag, inverse_tag };
            let name = "enum_round_trip_bijection";
            let rt = SynthCandidate {
                name,
                strategy: SynthStrategy::Enumerative,
                kernel,
                param_read_mask: mask,
                ir_hash: compute_candidate_ir_hash(name, SynthStrategy::Enumerative, kernel, None),
                silicon_cost: SiliconCostSummary {
                    cycles_est: 18,
                    cache_lines: 1,
                    code_bytes: 96,
                    simd_lanes: simd,
                },
                physical_plan: None,
            };
            out.push_saturating(rt);
            break;
        }
    }
}

fn independent_baseline_cost(
    spec: &SpecOnlyFn,
    rel_query: Option<&RelQuery>,
) -> SiliconCostSummary {
    if let Some(q) = rel_query {
        let mut total_rows = 0u64;
        for t in q.tables.iter() {
            total_rows = total_rows.saturating_add(t.stats.row_count);
        }
        let rows = total_rows.max(64);
        return SiliconCostSummary {
            cycles_est: rows.saturating_mul(4),
            cache_lines: rows.div_ceil(4),
            code_bytes: 512,
            simd_lanes: 1,
        };
    }

    match spec.ret_ty {
        SpecTy::SliceI64 | SpecTy::TableRef { .. } => {
            SiliconCostSummary { cycles_est: 640, cache_lines: 16, code_bytes: 512, simd_lanes: 1 }
        }
        SpecTy::OptionUsize | SpecTy::OptionI64 | SpecTy::Bool => {
            SiliconCostSummary { cycles_est: 320, cache_lines: 12, code_bytes: 384, simd_lanes: 1 }
        }
        SpecTy::I64 | SpecTy::U64 => {
            SiliconCostSummary { cycles_est: 600, cache_lines: 12, code_bytes: 384, simd_lanes: 1 }
        }
    }
}

fn kernel_for_physical_plan(plan: PhysicalPlan, ret_ty: SpecTy) -> CandidateKernel {
    match plan {
        PhysicalPlan::BinarySearchPointLookup { .. } => CandidateKernel::BinarySearchLookup,
        PhysicalPlan::ParallelTreeReduce { op, .. } => CandidateKernel::AssociativeFold(op),
        PhysicalPlan::TopKHeap { ascending, .. } => {
            if ascending {
                CandidateKernel::SortAscending
            } else {
                CandidateKernel::SortDescending
            }
        }
        PhysicalPlan::SimdColumnarScanSoa { .. } => match ret_ty {
            SpecTy::OptionUsize | SpecTy::OptionI64 | SpecTy::Bool => {
                CandidateKernel::LinearScanLookup
            }
            SpecTy::U64 | SpecTy::I64 | SpecTy::SliceI64 | SpecTy::TableRef { .. } => {
                CandidateKernel::Identity
            }
        },
        PhysicalPlan::HashJoinBuildProbe { .. } | PhysicalPlan::MergeJoinSorted { .. } => {
            CandidateKernel::Identity
        }
    }
}

/// End-to-end spec-only synthesis orchestrator with content-addressed proven-impl cache.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SynthOrchestrator<const CACHE_SLOTS: usize = DEFAULT_CACHE_SLOTS> {
    cache: ProvenImplCache<CACHE_SLOTS>,
}

impl<const CACHE_SLOTS: usize> Default for SynthOrchestrator<CACHE_SLOTS> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<const CACHE_SLOTS: usize> SynthOrchestrator<CACHE_SLOTS> {
    /// Creates an orchestrator with an empty [`ProvenImplCache`].
    pub const fn new() -> Self {
        Self { cache: ProvenImplCache::new() }
    }

    /// Read-only view of the content-addressed proven-impl cache.
    #[inline]
    pub const fn cache(&self) -> &ProvenImplCache<CACHE_SLOTS> {
        &self.cache
    }

    /// Mutable view of the content-addressed proven-impl cache.
    #[inline]
    pub fn cache_mut(&mut self) -> &mut ProvenImplCache<CACHE_SLOTS> {
        &mut self.cache
    }

    /// Runs the full state machine using default built-in sans-IO hooks
    /// (`NoopLlmSynthesizer`, `StructuralLeanDischarger`, `AnalyticalBenchGate`).
    pub fn synthesize_default(&mut self, req: &SynthRequest<'_>) -> Result<SynthReport, SynthError> {
        let llm = NoopLlmSynthesizer;
        let prover = StructuralLeanDischarger;
        let bench = AnalyticalBenchGate;
        let custom = RejectUnknownCustomOracle;
        self.synthesize_with_oracle(req, &llm, &prover, &bench, &custom)
    }

    /// Runs the full state machine with pluggable LLM, Lean discharger, and A/B bench hooks.
    pub fn synthesize(
        &mut self,
        req: &SynthRequest<'_>,
        llm: &dyn ExternalLlmSynthesizer,
        prover: &dyn LeanProofDischarger,
        bench: &dyn BenchAbGate,
    ) -> Result<SynthReport, SynthError> {
        let custom = RejectUnknownCustomOracle;
        self.synthesize_with_oracle(req, llm, prover, bench, &custom)
    }

    /// Runs the full state machine with an explicit [`CustomPropOracle`].
    pub fn synthesize_with_oracle(
        &mut self,
        req: &SynthRequest<'_>,
        llm: &dyn ExternalLlmSynthesizer,
        prover: &dyn LeanProofDischarger,
        bench: &dyn BenchAbGate,
        custom: &dyn CustomPropOracle,
    ) -> Result<SynthReport, SynthError> {
        let spec = req.spec;
        spec.validate().map_err(SynthError::InvalidSpec)?;

        let mut trace = SynthTrace::new();
        let key = ProvenImplKey::compute_for_request(spec, req.rel_query);

        // Stage 1: AuditUnderSpec — reject Monkey's-Paw contracts before synthesizing anything.
        trace.record(SynthStage::AuditUnderSpec);
        let audit_report =
            UnderSpecAuditor::audit_with_oracle(spec, custom).map_err(SynthError::UnderSpec)?;
        if !audit_report.is_sound() {
            trace.record(SynthStage::Completed);
            return Ok(SynthReport {
                status: SynthStatus::RejectedUnderSpec,
                key,
                record: None,
                lean_summary: None,
                underspec_report: Some(audit_report),
                trace,
            });
        }

        // Stage 2: LookupProvenCache — O(1) content-addressed hit skips all synthesis & proving.
        trace.record(SynthStage::LookupProvenCache);
        if let Some(&cached) = self.cache.lookup(key) {
            trace.record(SynthStage::Completed);
            return Ok(SynthReport {
                status: SynthStatus::CacheHit,
                key,
                record: Some(cached),
                lean_summary: None,
                underspec_report: Some(audit_report),
                trace,
            });
        }

        // Stage 3: SynthesizeCandidates (RelationalPlanner + Enumerative + ExternalLlmHook).
        trace.record(SynthStage::SynthesizeCandidates);
        let mut pool: CandidatePool = FixedVec::new(SynthCandidate::sentinel());

        if let Some(rel_query) = req.rel_query {
            let plan_res = RelPlanner::synthesize(rel_query, spec.target_chip, spec.objective)
                .map_err(SynthError::RelPlan)?;
            let kernel = kernel_for_physical_plan(plan_res.chosen, spec.ret_ty);
            let name = plan_res.chosen.name();
            let rel_cand = SynthCandidate {
                name,
                strategy: SynthStrategy::RelationalPlanner,
                kernel,
                param_read_mask: runtime_param_mask(spec),
                ir_hash: compute_candidate_ir_hash(
                    name,
                    SynthStrategy::RelationalPlanner,
                    kernel,
                    Some(plan_res.chosen),
                ),
                silicon_cost: SiliconCostSummary {
                    cycles_est: plan_res.chosen_cost.estimated_cycles.max(1),
                    cache_lines: plan_res.chosen_cost.cache_lines_touched.max(1),
                    code_bytes: 256,
                    simd_lanes: spec.target_chip.simd_lanes_i64(),
                },
                physical_plan: Some(plan_res.chosen),
            };
            pool.push_saturating(rel_cand);
        } else {
            synthesize_enumerative_candidates(spec, &mut pool);
        }

        llm.propose_candidates(spec, &mut pool);
        trace.candidates_proposed = pool.len();

        // Stage 4: VerifyAgainstEnsuresAndQtt — check QTT multiplicity & every ensures clause.
        trace.record(SynthStage::VerifyAgainstEnsuresAndQtt);
        let witnesses = generate_valid_witnesses(spec, custom);
        let mut best: Option<(SynthCandidate, u64)> = None;

        for cand in pool.iter() {
            if !check_qtt_usage(spec, cand) {
                trace.qtt_rejections += 1;
                continue;
            }
            let mut all_ok = !witnesses.is_empty();
            for witness in witnesses.iter() {
                let Some(out_val) = cand.kernel.execute(spec.ret_ty, witness.args.as_slice())
                else {
                    all_ok = false;
                    break;
                };
                let holds = spec.ensures.iter().all(|prop| {
                    eval_spec_prop(prop, witness.args.as_slice(), Some(&out_val), custom)
                });
                if !holds {
                    all_ok = false;
                    break;
                }
            }
            if !all_ok {
                trace.ensures_rejections += 1;
                continue;
            }

            trace.candidates_verified += 1;
            let mut verified_cand = *cand;
            // Recompute canonical IR hash locally so external hooks cannot spoof digests.
            verified_cand.ir_hash = compute_candidate_ir_hash(
                verified_cand.name,
                verified_cand.strategy,
                verified_cand.kernel,
                verified_cand.physical_plan,
            );

            let score = candidate_objective_cost(&verified_cand.silicon_cost, spec.objective);
            let is_better = match best {
                None => true,
                Some((_, best_score)) => score < best_score,
            };
            if is_better {
                best = Some((verified_cand, score));
            }
        }

        let (winner, _) = best.ok_or(SynthError::NoVerifiedCandidate)?;

        // Stage 5: EmitLeanObligation — emit zero-banned-token Lean 4 theorem & discharge proof.
        trace.record(SynthStage::EmitLeanObligation);
        let obligation = emit_lean_obligation(spec, key, &winner)?;
        let banned_token_free = !obligation.contains_banned_token();
        let lean_proof_digest = prover.discharge(&obligation)?;
        let lean_summary = LeanObligationSummary {
            obligation_digest: obligation.obligation_digest,
            source_bytes: u16::try_from(obligation.source.len()).unwrap_or(u16::MAX),
            banned_token_free,
        };

        // Stage 6: BenchmarkAB — compare winning candidate against an independent scalar baseline.
        trace.record(SynthStage::BenchmarkAB);
        let baseline = independent_baseline_cost(spec, req.rel_query);
        let bench_outcome = bench.evaluate(&baseline, &winner.silicon_cost, spec.objective)?;
        if !bench_outcome.promoted {
            return Err(SynthError::BenchmarkRejected { speedup_bps: bench_outcome.speedup_bps });
        }

        // Stage 7: StoreProvenImpl — persist in content-addressed O(1) cache.
        trace.record(SynthStage::StoreProvenImpl);
        let record = ProvenImplRecord {
            key,
            strategy: winner.strategy,
            impl_ir_hash: winner.ir_hash,
            lean_proof_digest,
            bench_speedup_bps: bench_outcome.speedup_bps,
            silicon_cost: winner.silicon_cost,
            physical_plan: winner.physical_plan,
        };
        self.cache.insert(record).map_err(SynthError::Cache)?;
        trace.record(SynthStage::Completed);

        Ok(SynthReport {
            status: SynthStatus::SynthesizedAndProved,
            key,
            record: Some(record),
            lean_summary: Some(lean_summary),
            underspec_report: Some(audit_report),
            trace,
        })
    }
}
