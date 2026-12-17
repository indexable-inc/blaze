//! Persisted cross-run PGO profile storage in the CAS store (Rule 86, Rule 30).
//!
//! Unifies primary slot-based JIT + persisted PGO execution (`blaze run`, `blaze test`, and
//! `blaze build --jit`) with opt-in experimental standalone AOT export (`blaze build --aot-experimental`):
//! - Every JIT run merges its executed function symbols into a content-addressed `BPG3` record
//!   under `pgo_ptr_key(program_shape)` using exponential decay (`7/8`), keeping both the pointer
//!   and record rooted under the program's CAS root.
//! - `blaze build --aot-experimental` loads the BPG1 table embedded in the persisted BPG3 record
//!   under that checkout-path-free key and hands it to `export_lto::optimize_export_all_par_with_calls`
//!   (as `ExportLtoOpts::pgo_bytes`).

use core::fmt;

use blaze_bpg2::{Bpg2Error, Bpg2Profile, BranchEntropyEntry, ValueProfileEntry};
use blaze_cas::Key as CasKey;
use blaze_cas::plain::{Lent, LentError, Namespace};
use blaze_core::Driver;
use blaze_hash::{BuildKeyHasher, ByHash};
use blaze_hash::cap::Map;
use crate::guarded::{Scratch, guard};
use blaze_ids::ContentId;
use blaze_keyed::kind::ReservedTag;
pub(crate) use blaze_ladder::run::make_one::CallContextKey;
use blaze_lir::body::BodyId;
use blaze_lir::pgo::{
    BodyIdentity, BodyWeight, MAX_PGO_BODIES, PgoRecordError, PgoSiteTable, StaleMatchPolicy,
    StaleMatchStats,
};
use blaze_lir::portable_pgo::{
    BodyObservation, PgoSourceBucket, PortableBodyKey, PortablePgo, PortablePgoError,
    ProjectedPortableWeights, SourceBucketWeights, StaleBodyQuery, decode_blzpgo, encode_blzpgo,
    project_verified_weights, project_weights,
};
use blaze_own::fixed::FixedString;
use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, BrandedAlloc, DropWith, LinearGuard, Vec};
use blaze_run::guarded::GuardedVec;
use blaze_text::Writes as _;
use bstd::Cx;
use bstd::fs::{Content, Durable, Fs, FsError, FsKind, HomeError, HomeWhy};
use bstd::mem::{Bytes, Frame};
use bstd::path::{Path, PathError as BstdPathError};

use crate::pgo_guard::{
    DEFAULT_GUARD_LAMBDA_MILLI, GuardDecision, GuardPolicy, GuardStats, PgoBodyGuard, PgoContextGuard,
};
use crate::pgo_sketch::{
    CONTEXT_SKETCH_CAP, ContextSketch, FN_CALLSITE_SKETCH_CAP, FnCallsiteKey, FnCallsiteSketch,
    SketchKey,
};
use crate::store::plain_place::StoreAlloc;

const PGO_PTR_DOMAIN: &str = "blaze-cli bpg3 profile ptr 1";
const PGO_REC_DOMAIN: &str = "blaze-cli bpg3 profile rec 1";
const BPG2_PTR_DOMAIN: &str = "blaze-cli bpg2 profile ptr 1";
const BPG2_REC_DOMAIN: &str = "blaze-cli bpg2 profile rec 1";
const MAX_CALL_CONTEXTS: usize = 1 << 20;
const MAX_FLAT_PROFILE_BYTES: usize = 256 << 20;
const CONTEXT_BYTES: usize = 104;
const PGO_HEADER_BYTES: usize = 12;

/// Decision made for one witness-generic call context.  Contexts are keyed by the
/// complete caller/callee/type-shape tuple, so a hot caller can be specialized while
/// another caller of the same callee keeps using the shared witness body.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg(test)]
pub(crate) enum WitnessSpecialization {
    Specialize,
    KeepSharedWitness,
}

/// Selects the highest-weight witness contexts within the specialization budget.
pub(crate) struct WitnessSpecializationPlanner<'a> {
    selected: Scratch<'a, CallContextKey>,
    guard_stats: GuardStats,
}

impl<'a> WitnessSpecializationPlanner<'a> {
    pub(crate) fn new(
        profile: Option<&PgoRecord<'_>>,
        threshold: u64,
        budget: usize,
        alloc: Alloc<'a>,
    ) -> Self {
        let mut selected = with alloc = alloc { Scratch::new() };
        let mut guard = PgoContextGuard::new(0, DEFAULT_GUARD_LAMBDA_MILLI);
        if let Some(profile) = profile.filter(|_| budget != 0) {
            let mut candidates = with alloc = alloc {
                let mut candidates = Scratch::new();
                candidates.extend_from_iter(profile.contexts().filter(|&(_, weight)| weight >= threshold));
                candidates
            };
            let rank = |a: &(CallContextKey, u64), b: &(CallContextKey, u64)| {
                b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0))
            };
            if budget < candidates.len() {
                candidates.as_mut_slice().select_nth_unstable_by(budget, rank);
                candidates.truncate(budget);
            }
            with alloc = alloc {
                selected.extend_from_iter(candidates.iter().filter_map(|&(key, weight)| {
                    GuardPolicy::should_admit_hot(&mut guard, key, weight, threshold).then_some(key)
                }));
            }
            selected.sort_unstable();
        }
        Self { selected, guard_stats: guard.stats() }
    }

    pub(crate) fn selected(&self) -> &[CallContextKey] {
        self.selected.as_slice()
    }

    #[cfg_attr(not(test), expect(dead_code, reason = "cross-lane GUARD telemetry inspection"))]
    pub(crate) fn guard_stats(&self) -> GuardStats {
        self.guard_stats
    }

    #[must_use]
    #[cfg(test)]
    pub(crate) fn decide(&self, key: CallContextKey) -> WitnessSpecialization {
        if self.selected().binary_search(&key).is_ok() {
            WitnessSpecialization::Specialize
        } else {
            WitnessSpecialization::KeepSharedWitness
        }
    }
}

/// Maximum number of hot witness call contexts admitted into one specialization plan.
pub(crate) const WITNESS_SPECIALIZATION_BUDGET: usize = 64;

/// Branded, canonical `(CodeBuilder, start_list::ListName)` pair derived from a
/// [`WitnessSpecializationPlanner`] (Rule 30, Rule 54).
///
/// Constructed ONLY via [`PgoKeyBundle::derive`] or [`PgoKeyBundle::derive_for_store`] so
/// `run_own`, `probe_direct_mmap_for_start`, `renew_program`, and `build/jit.rs` (`--bundle`,
/// `--compile-all`, PGO pre-warm) cannot drift on either `CodeRecord` producer keys or start-list
/// / GC root names at compile time.
///
/// When `plan.selected().is_empty()`, derivation is the exact identity on
/// `(base_producer, base_name)` so cold/unspecialized `blaze run` / `jit-exec` achieve 100%
/// `CodeRecord` reuse with `--bundle` / `--compile-all` and 100% warm `DirectMmap` hits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct PgoKeyBundle {
    producer: blaze_ids::producer::ProducerId<blaze_ids::producer::CodeBuilder>,
    start_list: crate::start_list::ListName,
    has_specializations: bool,
}

impl PgoKeyBundle {
    /// Derives the canonical `(CodeBuilder, ListName)` pair for `plan`.
    ///
    /// Returns `(base_producer, base_name)` **unmutated** when `plan.selected().is_empty()`.
    #[must_use]
    pub(crate) fn derive(
        base_producer: blaze_ids::producer::ProducerId<blaze_ids::producer::CodeBuilder>,
        base_name: crate::start_list::ListName,
        plan: &WitnessSpecializationPlanner<'_>,
    ) -> Self {
        let selected = plan.selected();
        if selected.is_empty() {
            return Self {
                producer: base_producer,
                start_list: base_name,
                has_specializations: false,
            };
        }
        let mut digest = blaze_ids::Hasher::new("blaze witness profiling plan 3");
        digest.id(base_producer.id());
        for context in selected {
            digest.id(&context.caller_body_digest);
            digest.id(&context.callee_body_digest);
            digest.id(&context.type_arg_shape_digest);
        }
        let digest = digest.finish();
        let producer = blaze_ids::producer::Producers::of_code(
            &[],
            &[(blaze_ids::producer::Row::CodeBuilder, digest.0)],
        )
        .get();
        let mut start = blaze_ids::Hasher::new("blaze witness specialization start list 1");
        start.id(&base_name.id());
        start.id(&digest);
        let start_list = crate::start_list::ListName::of(&start.finish());
        Self { producer, start_list, has_specializations: true }
    }

    /// Loads any persisted BPG3 record at `pgo_key`, plans witness specializations with the single
    /// canonical threshold/budget, and derives the matching [`PgoKeyBundle`].
    pub(crate) fn derive_for_store<'a, D: Driver>(
        lent: &Lent<D, StoreAlloc>,
        base_producer: blaze_ids::producer::ProducerId<blaze_ids::producer::CodeBuilder>,
        base_name: crate::start_list::ListName,
        pgo_key: Option<&CasKey>,
        alloc: Alloc<'a>,
    ) -> Result<(Self, WitnessSpecializationPlanner<'a>), PgoStoreError> {
        let record = match pgo_key {
            Some(key) => load_pgo_record(lent, key)?,
            None => None,
        };
        let plan = WitnessSpecializationPlanner::new(
            record.as_ref().map(|(_, rec)| rec),
            PGO_OPT_PROMOTE_THRESHOLD,
            WITNESS_SPECIALIZATION_BUDGET,
            alloc,
        );
        let bundle = Self::derive(base_producer, base_name, &plan);
        Ok((bundle, plan))
    }

    #[must_use]
    pub(crate) const fn producer(&self) -> blaze_ids::producer::ProducerId<blaze_ids::producer::CodeBuilder> {
        self.producer
    }

    #[must_use]
    pub(crate) const fn start_list(&self) -> &crate::start_list::ListName {
        &self.start_list
    }

    #[must_use]
    pub(crate) const fn has_specializations(&self) -> bool {
        self.has_specializations
    }

    /// Applies both derived keys to `builder` and `today` atomically so they can never diverge.
    pub(crate) fn apply_to(
        &self,
        builder: &mut blaze_ladder::code_records::Builder,
        today: &mut crate::start_list::Today,
    ) {
        builder.producer = self.producer;
        today.name = self.start_list;
    }
}

/// A BPG3 envelope with canonical, sorted context weights and an embedded BPG1 table.
pub(crate) struct PgoRecord<'a> {
    flat: &'a [u8],
    contexts: &'a [u8],
}

impl<'a> PgoRecord<'a> {
    #[must_use]
    pub(crate) const fn flat_bytes(&self) -> &'a [u8] {
        self.flat
    }
    fn verify(key: CasKey, bytes: &'a [u8]) -> Result<Self, PgoRecordError> {
        let Some(header) = bytes.get(..PGO_HEADER_BYTES) else {
            return Err(PgoRecordError::TooShort);
        };
        if &header[..4] != b"BPG3" {
            return Err(PgoRecordError::BadMagic);
        }
        let flat_len = u32::from_le_bytes(header[4..8].try_into().map_err(|_| PgoRecordError::TooShort)?);
        let flat_len = usize::try_from(flat_len).map_err(|_| PgoRecordError::LimitExceeded)?;
        let count = u32::from_le_bytes(header[8..12].try_into().map_err(|_| PgoRecordError::TooShort)?);
        let count = usize::try_from(count).map_err(|_| PgoRecordError::LimitExceeded)?;
        if count > MAX_CALL_CONTEXTS || flat_len > MAX_FLAT_PROFILE_BYTES {
            return Err(PgoRecordError::LimitExceeded);
        }
        let flat_end = PGO_HEADER_BYTES.checked_add(flat_len).ok_or(PgoRecordError::LimitExceeded)?;
        let context_len = count.checked_mul(CONTEXT_BYTES).ok_or(PgoRecordError::LimitExceeded)?;
        let contexts = bytes.get(flat_end..).ok_or(PgoRecordError::LengthMismatch)?;
        if contexts.len() != context_len {
            return Err(PgoRecordError::LengthMismatch);
        }
        if key != CasKey(ContentId::of(PGO_REC_DOMAIN, bytes)) {
            return Err(PgoRecordError::BadDigest);
        }
        let flat = bytes.get(PGO_HEADER_BYTES..flat_end).ok_or(PgoRecordError::LengthMismatch)?;
        let record = Self { flat, contexts };
        let mut previous = None;
        for (context, weight) in record.contexts() {
            if weight == 0 || previous.map_or(false, |prior| prior >= context) {
                return Err(PgoRecordError::MalformedEntry);
            }
            previous = Some(context);
        }
        Ok(record)
    }

    fn contexts(&self) -> impl Iterator<Item = (CallContextKey, u64)> + '_ {
        self.contexts.chunks_exact(CONTEXT_BYTES).map(Self::context_row)
    }

    fn context_row(row: &[u8]) -> (CallContextKey, u64) {
        // chunks_exact supplies three consecutive 32-byte digests and an 8-byte weight.
        let mut key = CallContextKey::EMPTY;
        key.caller_body_digest.0.copy_from_slice(&row[..32]);
        key.callee_body_digest.0.copy_from_slice(&row[32..64]);
        key.type_arg_shape_digest.0.copy_from_slice(&row[64..96]);
        let mut weight = [0; 8];
        weight.copy_from_slice(&row[96..]);
        (key, u64::from_le_bytes(weight))
    }

    #[cfg(test)]
    pub(crate) fn context_weight(&self, key: CallContextKey) -> u64 {
        self.contexts().find(|&(context, _)| context == key).map_or(0, |(_, weight)| weight)
    }
}

/// Verify the address and both profile formats before admitting a remote BPG3 record.
pub(crate) fn verify_pgo_record(
    key: CasKey,
    bytes: &[u8],
    alloc: Alloc<'_>,
) -> Result<(), PgoRecordError> {
    let profile = PgoRecord::verify(key, bytes)?;
    PgoSiteTable::decode(profile.flat, alloc)?;
    Ok(())
}

/// Maximum per-run body weight awarded to a cold function whose observed call count stayed below
/// `TIER_UP_CALL_THRESHOLD`: its `7/8` exponential-decay steady-state fixed point
/// (`48 / (1/8) = 384`, integer floor `377`) stays strictly below `PGO_OPT_PROMOTE_THRESHOLD = 400`
/// so cold functions never creep into proactive opt promotion across repeated runs, while hotter
/// cold functions still rank strictly above colder ones.
pub(crate) const MAX_COLD_CALL_WEIGHT: u64 = 48;

/// Weight awarded to each function promoted to opt (or crossing `TIER_UP_CALL_THRESHOLD`) during
/// one JIT run so cross-run PGO prioritizes hot functions for speculative compile and proactive
/// opt promotion.
pub(crate) const JIT_HOT_BODY_WEIGHT: u64 = 1000;

/// Minimum decayed `BPG1` body weight eligible for PGO-guided startup JIT warm-up.
pub(crate) const PGO_WARMUP_MIN_WEIGHT: u64 = 1;

/// Minimum decayed `BPG1` body weight for proactive startup Tier-1 opt promotion without
/// waiting for `TIER_UP_CALL_THRESHOLD` runtime calls.
pub(crate) const PGO_OPT_PROMOTE_THRESHOLD: u64 = 400;

/// Converts an observed per-run call count (`calls > 0`) into a bounded `BPG1` body weight:
/// - `0` -> `0` (not executed; not recorded)
/// - `1..TIER_UP_CALL_THRESHOLD` -> `min(calls, MAX_COLD_CALL_WEIGHT)` (monotonic real heat,
///   steady-state `< PGO_OPT_PROMOTE_THRESHOLD`)
/// - `>= TIER_UP_CALL_THRESHOLD` -> `JIT_HOT_BODY_WEIGHT` (`1000`)
pub(crate) fn weight_for_calls(calls: u32) -> u64 {
    if calls == 0 {
        0
    } else if calls >= blaze_launch::wire::tier_up::TIER_UP_CALL_THRESHOLD {
        JIT_HOT_BODY_WEIGHT
    } else {
        u64::from(calls).min(MAX_COLD_CALL_WEIGHT)
    }
}

/// Cross-run exponential decay (`7/8`, matching `blaze_ladder::run::make_one::export_lto`).
const PGO_DECAY_NUM: u64 = 7;
const PGO_DECAY_DEN: u64 = 8;

/// Checkout-path-free CAS pointer key for a program's persisted `BPG3` PGO profile.
pub(crate) fn pgo_ptr_key(program_shape: ContentId) -> CasKey {
    let mut h = blaze_ids::Hasher::new(PGO_PTR_DOMAIN);
    h.id(&program_shape);
    CasKey(h.finish())
}

/// Checkout-path-free CAS pointer key for a program's persisted `BPG2` branch-entropy and
/// value-specialization sidecar profile alongside `BPG1`.
pub(crate) fn bpg2_ptr_key(program_shape: ContentId) -> CasKey {
    let mut h = blaze_ids::Hasher::new(BPG2_PTR_DOMAIN);
    h.id(&program_shape);
    CasKey(h.finish())
}

/// Why reading or persisting a `BPG1`, `BPG2`, or portable `BLZPGO01` PGO profile failed (Rule 3: never silently swallow).
#[derive(Debug)]
pub(crate) enum PgoStoreError {
    Store(LentError),
    Decode(PgoRecordError),
    Bpg2(Bpg2Error),
    Portable(&'static str),
    Fs(FsError),
}

/// Human-readable label for a [`PortablePgoError`] (zero `core::fmt`).
pub(crate) const fn portable_pgo_error_label(err: PortablePgoError) -> &'static str {
    match err {
        PortablePgoError::TooShort => "blzpgo profile is truncated (too short)",
        PortablePgoError::TooLarge => "blzpgo profile exceeds 256 MiB limit",
        PortablePgoError::BadMagic => "blzpgo profile has invalid magic (expected BLZPGO01)",
        PortablePgoError::BadVersion { .. } => "blzpgo profile has unsupported schema version",
        PortablePgoError::NonZeroReserved => "blzpgo profile has non-zero reserved flags",
        PortablePgoError::LimitExceeded => "blzpgo profile exceeds entry count cap",
        PortablePgoError::LengthMismatch => "blzpgo profile length disagrees with section counts",
        PortablePgoError::BadDigest => "blzpgo profile failed BLAKE3 integrity trailer check",
        PortablePgoError::InvalidSourceBucket { .. } => "blzpgo profile contains unknown source bucket tag",
        PortablePgoError::ZeroObservation => "blzpgo profile contains forbidden zero observation",
        PortablePgoError::UnsortedOrDuplicateEntry => "blzpgo profile entries are unsorted or duplicated",
        PortablePgoError::AllocFailure => "blzpgo profile allocation failed",
    }
}

impl fmt::Display for PgoStoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PgoStoreError::Store(why) => write!(f, "persisted PGO profile store error: {why}"),
            PgoStoreError::Decode(why) => write!(f, "persisted PGO record refused: {why}"),
            PgoStoreError::Bpg2(why) => write!(f, "persisted BPG2 PGO sidecar refused: {why}"),
            PgoStoreError::Portable(label) => f.write_str(label),
            PgoStoreError::Fs(_) => f.write_str("portable PGO file IO error"),
        }
    }
}

impl core::error::Error for PgoStoreError {}

/// Projects the embedded BPG1 bytes for flat-profile consumers and returns the BPG3 CAS root key.
pub(crate) fn load_pgo<'m, D: Driver>(
    lent: &'m Lent<D, StoreAlloc>,
    ptr_key: &CasKey,
) -> Result<Option<(CasKey, &'m [u8])>, PgoStoreError> {
    Ok(load_pgo_record(lent, ptr_key)?.map(|(key, profile)| (key, profile.flat)))
}

pub(crate) fn load_pgo_record<'m, D: Driver>(
    lent: &'m Lent<D, StoreAlloc>,
    ptr_key: &CasKey,
) -> Result<Option<(CasKey, PgoRecord<'m>)>, PgoStoreError> {
    let tag = ReservedTag::Drive.tag();
    let rec_key = match lent.pointed(tag, ptr_key) {
        Ok(Some(key)) => key,
        Ok(None) | Err(LentError::TargetGone { .. }) => return Ok(None),
        Err(why) => return Err(PgoStoreError::Store(why)),
    };
    let Some(held) = lent.get(&rec_key).map_err(PgoStoreError::Store)? else {
        return Ok(None);
    };
    let profile = PgoRecord::verify(rec_key, held.bytes).map_err(PgoStoreError::Decode)?;
    Ok(Some((rec_key, profile)))
}

/// Loads and strictly validates a persisted `BPG2` branch-entropy / value-specialization sidecar
/// pointed to by `ptr_key`.
///
/// Returns `Ok(None)` only when no `BPG2` sidecar exists yet (or its target expired); corrupt
/// magic, version, length, or BLAKE3 integrity digest fails loudly with [`PgoStoreError::Bpg2`]
/// (Rule 3, Rule 74).
pub(crate) fn load_bpg2<'m, D: Driver>(
    lent: &'m Lent<D, StoreAlloc>,
    ptr_key: &CasKey,
    alloc: Alloc<'_>,
) -> Result<Option<(CasKey, &'m [u8])>, PgoStoreError> {
    let Some((rec_key, bytes)) = addressed_bpg2(lent, ptr_key)? else {
        return Ok(None);
    };
    Bpg2Profile::decode_bytes(bytes, alloc).map_err(PgoStoreError::Bpg2)?.drop_with(alloc);
    Ok(Some((rec_key, bytes)))
}

// The internal BPG2 checksum alone does not bind a valid sidecar to its CAS address.
fn addressed_bpg2<'m, D: Driver>(
    lent: &'m Lent<D, StoreAlloc>,
    ptr_key: &CasKey,
) -> Result<Option<(CasKey, &'m [u8])>, PgoStoreError> {
    let tag = ReservedTag::Drive.tag();
    let rec_key = match lent.pointed(tag, ptr_key) {
        Ok(Some(key)) => key,
        Ok(None) | Err(LentError::TargetGone { .. }) => return Ok(None),
        Err(why) => return Err(PgoStoreError::Store(why)),
    };
    let Some(held) = lent.get(&rec_key).map_err(PgoStoreError::Store)? else {
        return Ok(None);
    };
    if rec_key != CasKey(ContentId::of(BPG2_REC_DOMAIN, held.bytes)) {
        return Err(PgoStoreError::Bpg2(Bpg2Error::BadDigest));
    }
    Ok(Some((rec_key, held.bytes)))
}

/// Loads and decodes a persisted `BPG2` sidecar into a verified [`Bpg2Profile`], refusing corrupt
/// bytes loudly (Rule 3).
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cross-lane decoded BPG2 sidecar loader for opt codegen / own_process.rs")
)]
pub(crate) fn load_bpg2_profile<'a, D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    ptr_key: &CasKey,
    alloc: Alloc<'a>,
) -> Result<Option<(CasKey, LinearGuard<Bpg2Profile, impl FnOnce(Bpg2Profile) + 'a>)>, PgoStoreError> {
    let Some((rec_key, bytes)) = addressed_bpg2(lent, ptr_key)? else {
        return Ok(None);
    };
    let profile: LinearGuard<Bpg2Profile, _> = LinearGuard::new(
        Bpg2Profile::decode_bytes(bytes, alloc).map_err(PgoStoreError::Bpg2)?,
        move |profile: Bpg2Profile| profile.drop_with(alloc),
    );
    Ok(Some((rec_key, profile)))
}

/// Sans-IO `7/8` exponential-decay merge of fresh branch-entropy and value-specialization entries
/// onto an optional prior `BPG2` sidecar, returning deterministic BLAKE3-sealed `BPG2` bytes.
/// Refuses corrupt prior `BPG2` bytes loudly (Rule 3).
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cross-lane BPG2 exponential-decay merge helper for JIT telemetry persistence")
)]
pub(crate) fn merge_bpg2_profiles<'a>(
    existing_bpg2: Option<&[u8]>,
    fresh_branches: &[BranchEntropyEntry],
    fresh_values: &[ValueProfileEntry],
    alloc: Alloc<'a>,
) -> Result<Vec<u8, Alloc<'a>>, PgoStoreError> {
    let release = move |profile: Bpg2Profile| profile.drop_with(alloc);
    let fresh: LinearGuard<Bpg2Profile, _> =
        LinearGuard::new(Bpg2Profile::new_in(fresh_branches, fresh_values, alloc), release);
    let merged: LinearGuard<Bpg2Profile, _> = match existing_bpg2 {
        Some(bytes) => {
            let prev: LinearGuard<Bpg2Profile, _> = LinearGuard::new(
                Bpg2Profile::decode_bytes(bytes, alloc).map_err(PgoStoreError::Bpg2)?,
                release,
            );
            LinearGuard::new(
                prev.merge_decayed(&fresh, PGO_DECAY_NUM, PGO_DECAY_DEN, alloc),
                release,
            )
        }
        None => fresh,
    };
    Ok(merged.encode_bytes(alloc))
}

/// Merges and persists `BPG2` branch-entropy / value-specialization telemetry into CAS under
/// `ptr_key` (sidecar alongside `BPG1`), returning `Some((ptr_key, rec_key))` for GC rooting.
/// Refuses corrupt prior `BPG2` bytes loudly (Rule 3).
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cross-lane BPG2 CAS sidecar writer for JIT branch/value telemetry in own_process.rs")
)]
pub(crate) fn save_bpg2<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    ptr_key: &CasKey,
    branches: &[BranchEntropyEntry],
    values: &[ValueProfileEntry],
    alloc: Alloc<'_>,
) -> Result<Option<(CasKey, CasKey)>, PgoStoreError> {
    if branches.is_empty() && values.is_empty() {
        return Ok(None);
    }
    let existing = load_bpg2(lent, ptr_key, alloc)?.map(|(_, bytes)| bytes);
    let encoded = merge_bpg2_profiles(existing, branches, values, alloc)?;
    let rec_key = CasKey(ContentId::of(BPG2_REC_DOMAIN, encoded.as_slice()));
    let tag = ReservedTag::Drive.tag();
    let current = match lent.pointed(tag, ptr_key) {
        Ok(current) => current,
        Err(LentError::TargetGone { .. }) => None,
        Err(why) => return Err(PgoStoreError::Store(why)),
    };
    if current != Some(rec_key) {
        lent.put(&rec_key, Namespace::LOCAL, tag, encoded.as_slice()).map_err(PgoStoreError::Store)?;
        lent.point(tag, ptr_key, &rec_key).map_err(PgoStoreError::Store)?;
    }
    Ok(Some((*ptr_key, rec_key)))
}

/// Resolves a persisted `BPG1` record against `current` build function identities using 2-tier
/// Wax/BOLT-style stale-profile matching (Tier 1 exact -> Tier 2a exact CFG shape -> Tier 2b
/// symbol fallback with confidence decay), returning re-sealed `BPG1` bytes and causal
/// [`StaleMatchStats`] (Rule 23). Refuses corrupt `BPG1` bytes loudly (Rule 3).
pub(crate) fn resolve_bpg1_with_stale<'a>(
    bpg1_bytes: &[u8],
    current: &[BodyIdentity],
    policy: StaleMatchPolicy,
    alloc: Alloc<'a>,
) -> Result<(Vec<u8, Alloc<'a>>, StaleMatchStats), PgoRecordError> {
    let table = PgoSiteTable::decode(bpg1_bytes, alloc)?;
    let (resolved, stats) = table.resolve_for_identities_in(current, policy, alloc);
    Ok((resolved.encode(alloc), stats))
}

/// Sans-IO merge of real observed per-run call counts (`call_counts`: `(symbol, calls)` where
/// `calls > 0`) and hot/opt-promoted symbols (`JIT_HOT_BODY_WEIGHT`) onto an optional prior
/// `BPG1` record using `7/8` exponential decay, returning canonical sealed `BPG1` bytes.
pub(crate) fn merge_jit_call_counts<'a>(
    existing_bpg1: Option<&[u8]>,
    call_counts: &[([u8; 32], u32)],
    hot_symbols: &[[u8; 32]],
    alloc: Alloc<'a>,
) -> Result<Vec<u8, Alloc<'a>>, PgoRecordError> {
    if call_counts.len().saturating_add(hot_symbols.len()) <= FN_CALLSITE_SKETCH_CAP {
        let mut counts_sketch = FnCallsiteSketch::new();
        for &(sym, calls) in call_counts {
            counts_sketch.merge_entry(FnCallsiteKey::body_only(sym), weight_for_calls(calls), 0);
        }
        let mut hot_sketch = FnCallsiteSketch::new();
        for &sym in hot_symbols {
            hot_sketch.merge_entry(FnCallsiteKey::body_only(sym), JIT_HOT_BODY_WEIGHT, 0);
        }
        let merged = FnCallsiteSketch::merge_all(&[counts_sketch, hot_sketch]);
        return encode_projected_bodies(existing_bpg1, &merged, alloc);
    }

    let mut weights = guard(Map::with_hasher(BuildKeyHasher::default()), alloc);
    for &(sym, calls) in call_counts {
        let w = weight_for_calls(calls);
        if w == 0 {
            continue;
        }
        let prev = weights.0.get(&sym).copied().unwrap_or(0);
        if w > prev {
            with alloc = alloc { weights.0.insert(sym, w); }
        }
    }
    for &sym in hot_symbols {
        with alloc = alloc { weights.0.insert(sym, JIT_HOT_BODY_WEIGHT); }
    }
    let bodies = with alloc = alloc {
        let mut bodies = Scratch::with_capacity(weights.0.len());
        for (&sym, &weight) in weights.0.iter() {
            bodies.push(BodyWeight { body: BodyId(sym), weight });
        }
        bodies
    };
    encode_decayed_bodies(existing_bpg1, bodies.as_slice(), alloc)
}

fn encode_projected_bodies<'a>(
    existing_bpg1: Option<&[u8]>,
    sketch: &FnCallsiteSketch,
    alloc: Alloc<'a>,
) -> Result<Vec<u8, Alloc<'a>>, PgoRecordError> {
    let mut projected = [([0; 32], 0); FN_CALLSITE_SKETCH_CAP];
    let n = sketch.project_body_weights(&mut projected);
    let mut bodies = [BodyWeight { body: BodyId([0; 32]), weight: 0 }; FN_CALLSITE_SKETCH_CAP];
    for (body, &(sym, weight)) in bodies.iter_mut().zip(&projected[..n]) {
        *body = BodyWeight { body: BodyId(sym), weight };
    }
    encode_decayed_bodies(existing_bpg1, &bodies[..n], alloc)
}

fn encode_decayed_bodies<'a>(
    existing_bpg1: Option<&[u8]>,
    bodies: &[BodyWeight],
    alloc: Alloc<'a>,
) -> Result<Vec<u8, Alloc<'a>>, PgoRecordError> {
    let fresh = PgoSiteTable::new_in(&[], bodies, 1, alloc);
    let merged = match existing_bpg1 {
        Some(bytes) => {
            let prev = PgoSiteTable::decode(bytes, alloc)?;
            prev.merge_decayed(&fresh, PGO_DECAY_NUM, PGO_DECAY_DEN, alloc)
        }
        None => fresh,
    };
    if merged.body_entries().len() > MAX_PGO_BODIES {
        return Err(PgoRecordError::LimitExceeded);
    }
    Ok(merged.encode(alloc))
}

fn ranked_body_entries<'a>(
    weights: impl Iterator<Item = ([u8; 32], u64)>,
) -> Scratch<'a, ([u8; 32], u64)> using alloc: Alloc<'a> {
    let mut entries = Scratch::with_capacity(weights.size_hint().0);
    entries.extend_from_iter(weights);
    entries.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    entries
}

/// Decodes `bpg1_bytes` into a deterministically ordered list of `(symbol, weight)` entries
/// with `weight >= PGO_WARMUP_MIN_WEIGHT`, sorted descending by weight with lexicographic symbol
/// tie-breaking. Refuses corrupt `BPG1` records (Rule 3).
pub(crate) fn pgo_body_entries_in<'a>(
    bpg1_bytes: &[u8],
    alloc: Alloc<'a>,
) -> Result<Scratch<'a, ([u8; 32], u64)>, PgoRecordError> {
    let table = PgoSiteTable::decode(bpg1_bytes, alloc)?;
    let weights = table.body_entries().iter()
        .filter(|entry| entry.weight >= PGO_WARMUP_MIN_WEIGHT)
        .map(|entry| (entry.body.0, entry.weight));
    with alloc = alloc { Ok(ranked_body_entries(weights)) }
}

/// Decodes `bpg1_bytes` into an O(1) `symbol -> weight` map in `alloc` for startup PGO-weighted
/// speculative scheduling and proactive opt promotion (`weight >= PGO_OPT_PROMOTE_THRESHOLD`).
pub(crate) fn hot_symbols_in<'a>(
    bpg1_bytes: &[u8],
    alloc: Alloc<'a>,
) -> Result<ByHash<[u8; 32], u64, Alloc<'a>>, PgoRecordError> {
    let entries = pgo_body_entries_in(bpg1_bytes, alloc)?;
    let mut map: ByHash<[u8; 32], u64, Alloc<'a>> = ByHash::new_in(alloc);
    let mut tier = PgoBodyGuard::new(0, DEFAULT_GUARD_LAMBDA_MILLI);
    for &(sym, weight) in entries.iter() {
        let admitted_weight = match tier.admission(sym, weight, PGO_OPT_PROMOTE_THRESHOLD) {
            GuardDecision::Bypass => weight.min(PGO_OPT_PROMOTE_THRESHOLD - 1),
            GuardDecision::Hit | GuardDecision::Admit => weight,
        };
        map.insert(sym, admitted_weight);
    }
    Ok(map)
}

/// Records real observed per-slot call counts (`call_counts`) and hot/opt-promoted symbols
/// (`JIT_HOT_BODY_WEIGHT`) from a finished JIT run into the program's persisted `BPG3` CAS
/// profile, returning `Some((ptr_key, rec_key))` so the caller roots both under `keep_program`.
#[cfg(test)]
pub(crate) fn record_jit_pgo_call_counts<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    ptr_key: &CasKey,
    call_counts: &[([u8; 32], u32)],
    hot_symbols: &[[u8; 32]],
    alloc: Alloc<'_>,
) -> Result<Option<(CasKey, CasKey)>, PgoStoreError> {
    record_jit_pgo_observations(lent, ptr_key, call_counts, hot_symbols, &[], alloc)
}

pub(crate) fn record_jit_pgo_observations<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    ptr_key: &CasKey,
    call_counts: &[([u8; 32], u32)],
    hot_symbols: &[[u8; 32]],
    call_contexts: &[(CallContextKey, u64)],
    alloc: Alloc<'_>,
) -> Result<Option<(CasKey, CasKey)>, PgoStoreError> {
    if call_contexts.len() > MAX_CALL_CONTEXTS {
        return Err(PgoStoreError::Decode(PgoRecordError::LimitExceeded));
    }
    let any_positive = call_counts.iter().any(|&(_, calls)| calls > 0);
    if !any_positive && hot_symbols.is_empty() && !call_contexts.iter().any(|&(_, weight)| weight > 0) {
        return Ok(None);
    }
    let existing = load_pgo_record(lent, ptr_key)?.map(|(_, profile)| profile);
    let flat = merge_jit_call_counts(existing.as_ref().map(|p| p.flat), call_counts, hot_symbols, alloc)
        .map_err(PgoStoreError::Decode)?;
    let encoded = with alloc = alloc {
        encode_pgo_record(flat.as_slice(), existing.as_ref(), call_contexts)
    }.map_err(PgoStoreError::Decode)?;
    persist_pgo_record(lent, ptr_key, encoded.as_slice()).map(Some)
}

#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cross-lane per-core SpaceSavingSketch BPG3 persistence entrypoint")
)]
pub(crate) fn encode_bpg3_from_sketches<'a>(
    prior: Option<&PgoRecord<'_>>,
    body_sketches: &[FnCallsiteSketch],
    context_sketches: &[ContextSketch],
    alloc: Alloc<'a>,
) -> Result<Scratch<'a, u8>, PgoRecordError> {
    let merged_bodies = FnCallsiteSketch::merge_all(body_sketches);
    let flat = encode_projected_bodies(prior.map(|p| p.flat), &merged_bodies, alloc)?;
    let merged_contexts = ContextSketch::merge_all(context_sketches);
    let mut rows = [(CallContextKey::EMPTY, 0); CONTEXT_SKETCH_CAP];
    let n = merged_contexts.write_bpg3_context_rows(&mut rows);
    with alloc = alloc { encode_pgo_record(flat.as_slice(), prior, &rows[..n]) }
}

#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cross-lane per-core SpaceSavingSketch BPG3 persistence entrypoint")
)]
pub(crate) fn record_jit_pgo_sketches<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    ptr_key: &CasKey,
    body_sketches: &[FnCallsiteSketch],
    context_sketches: &[ContextSketch],
    alloc: Alloc<'_>,
) -> Result<Option<(CasKey, CasKey)>, PgoStoreError> {
    if body_sketches.iter().all(|sketch| sketch.len() == 0)
        && context_sketches.iter().all(|sketch| sketch.len() == 0)
    {
        return Ok(None);
    }
    let prior = load_pgo_record(lent, ptr_key)?.map(|(_, profile)| profile);
    let encoded = encode_bpg3_from_sketches(prior.as_ref(), body_sketches, context_sketches, alloc)
        .map_err(PgoStoreError::Decode)?;
    persist_pgo_record(lent, ptr_key, encoded.as_slice()).map(Some)
}

fn persist_pgo_record<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    ptr_key: &CasKey,
    encoded: &[u8],
) -> Result<(CasKey, CasKey), PgoStoreError> {
    let rec_key = CasKey(ContentId::of(PGO_REC_DOMAIN, encoded));
    let tag = ReservedTag::Drive.tag();
    // A failed read of the pointer is the store's error, not "points elsewhere". A pointer whose
    // target compaction let go is pointed again below, over the record put anew.
    let current = match lent.pointed(tag, ptr_key) {
        Ok(current) => current,
        Err(blaze_cas::plain::LentError::TargetGone { .. }) => None,
        Err(why) => return Err(PgoStoreError::Store(why)),
    };
    if current != Some(rec_key) {
        lent.put(&rec_key, Namespace::LOCAL, tag, encoded).map_err(PgoStoreError::Store)?;
        lent.point(tag, ptr_key, &rec_key).map_err(PgoStoreError::Store)?;
    }
    Ok((*ptr_key, rec_key))
}

fn encode_pgo_record<'a>(
    flat: &[u8],
    prior: Option<&PgoRecord<'_>>,
    fresh: &[(CallContextKey, u64)],
) -> Result<Scratch<'a, u8>, PgoRecordError> using alloc: Alloc<'a> {
    if flat.len() > MAX_FLAT_PROFILE_BYTES {
        return Err(PgoRecordError::LimitExceeded);
    }
    let mut contexts = Scratch::new();
    if fresh.len() <= CONTEXT_SKETCH_CAP {
        let mut sketch = ContextSketch::new();
        for &(key, weight) in fresh {
            sketch.observe(key, weight);
        }
        let mut rows = [(CallContextKey::EMPTY, 0); CONTEXT_SKETCH_CAP];
        let n = sketch.write_bpg3_context_rows(&mut rows);
        contexts.extend_from_slice(&rows[..n]);
    } else {
        contexts.extend_from_slice(fresh);
    }
    if let Some(prior) = prior {
        for (key, weight) in prior.contexts() {
            let decay = weight / PGO_DECAY_DEN + u64::from(weight % PGO_DECAY_DEN != 0);
            contexts.push((key, weight - decay));
        }
    }
    contexts.sort_unstable_by_key(|&(key, _)| key);
    let mut encoded = Scratch::new();
    encoded.extend_from_slice(b"BPG3");
    let flat_len = u32::try_from(flat.len()).map_err(|_| PgoRecordError::LimitExceeded)?;
    encoded.extend_from_slice(&flat_len.to_le_bytes());
    encoded.extend_from_slice(&0u32.to_le_bytes());
    encoded.extend_from_slice(flat);
    let mut count = 0u32;
    for rows in crate::adjacent_runs(contexts.as_slice(), |a, b| a.0 == b.0) {
        let weight = rows.iter().fold(0u64, |sum, &(_, weight)| sum.saturating_add(weight));
        if weight == 0 {
            continue;
        }
        count += 1;
        if usize::try_from(count).map_err(|_| PgoRecordError::LimitExceeded)? > MAX_CALL_CONTEXTS {
            return Err(PgoRecordError::LimitExceeded);
        }
        let key = rows.first().ok_or(PgoRecordError::MalformedEntry)?.0;
        encoded.extend_from_slice(&key.caller_body_digest.0);
        encoded.extend_from_slice(&key.callee_body_digest.0);
        encoded.extend_from_slice(&key.type_arg_shape_digest.0);
        encoded.extend_from_slice(&weight.to_le_bytes());
    }
    encoded[8..12].copy_from_slice(&count.to_le_bytes());
    Ok(encoded)
}

/// Portable body key for a JIT symbol digest and target/program CFG shape digest.
#[inline]
pub(crate) const fn portable_body_key(
    symbol: [u8; 32],
    cfg_shape_digest: [u8; 32],
) -> PortableBodyKey {
    PortableBodyKey { item_body_digest: symbol, cfg_shape_digest }
}

/// Builds a canonical local-run [`PortablePgo`] observation lattice from real JIT call counts and
/// promoted hot symbols (Rule 11, zero `core::fmt`, zero `as` casts).
pub(crate) fn build_local_portable_pgo<'id>(
    call_counts: &[([u8; 32], u32)],
    hot_symbols: &[[u8; 32]],
    cfg_shape_digest: [u8; 32],
    local_bucket_id: u32,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<PortablePgo<'id>, PortablePgoError> {
    let source = PgoSourceBucket::LocalRun(local_bucket_id);
    let owner = *alloc.alloc();
    let mut raw = guard(CompactVec::new(), owner);
    for &(sym, calls) in call_counts {
        let w = weight_for_calls(calls);
        if w == 0 {
            continue;
        }
        with alloc = owner {
            raw.0.try_push(BodyObservation {
                key: portable_body_key(sym, cfg_shape_digest),
                source,
                count: w,
            })
        }
        .map_err(|_| PortablePgoError::AllocFailure)?;
    }
    for &sym in hot_symbols {
        with alloc = owner {
            raw.0.try_push(BodyObservation {
                key: portable_body_key(sym, cfg_shape_digest),
                source,
                count: JIT_HOT_BODY_WEIGHT,
            })
        }
        .map_err(|_| PortablePgoError::AllocFailure)?;
    }
    PortablePgo::from_observations(raw.0.as_slice(), &[], &[], &[], alloc)
}

/// Join-semilattice merge of optional persisted `.blzpgo`, optional external CI/attested `.blzpgo`
/// (`--pgo-profile`), and fresh local [`PortablePgo`], encoding canonical `BLZPGO01` bytes.
///
/// Commutative, associative, and idempotent: re-merging the same CI/attested `.blzpgo` produces
/// bit-identical output without double-counting.
pub(crate) fn merge_portable_pgo_bytes<'a, 'id>(
    existing_blzpgo: Option<&[u8]>,
    external_blzpgo: Option<&[u8]>,
    local_pgo: &PortablePgo<'_>,
    alloc: &BrandedAlloc<'id, Alloc<'a>>,
) -> Result<blaze_ladder::Covariant<'a, blaze_own::cap::Vec<u8>>, PortablePgoError> {
    let mut acc = LinearGuard::new(PortablePgo::empty(), move |p: PortablePgo<'id>| p.free(alloc));

    if let Some(bytes) = existing_blzpgo {
        let verified = decode_blzpgo(bytes)?;
        let decoded = LinearGuard::new(verified.to_portable(alloc)?, move |p: PortablePgo<'id>| {
            p.free(alloc);
        });
        let joined = acc.join(&decoded, alloc)?;
        let prev = blaze_own::replace_linear(&mut *acc, joined);
        prev.free(alloc);
    }

    if let Some(bytes) = external_blzpgo {
        let verified = decode_blzpgo(bytes)?;
        let decoded = LinearGuard::new(verified.to_portable(alloc)?, move |p: PortablePgo<'id>| {
            p.free(alloc);
        });
        let joined = acc.join(&decoded, alloc)?;
        let prev = blaze_own::replace_linear(&mut *acc, joined);
        prev.free(alloc);
    }

    if !local_pgo.is_empty() {
        let joined = acc.join(local_pgo, alloc)?;
        let prev = blaze_own::replace_linear(&mut *acc, joined);
        prev.free(alloc);
    }

    let owner = *alloc.alloc();
    let bytes = with alloc = owner { encode_blzpgo(&acc) }?;
    Ok(blaze_ladder::Covariant::new(bytes, owner))
}

/// Verifies `blzpgo_bytes` once (Rule 74), projects across source buckets via
/// [`project_weights`], and returns deterministic `(symbol_digest, weight)` pairs sorted
/// descending by weight with ascending symbol tie-break.
pub(crate) fn project_blzpgo_body_weights<'a>(
    blzpgo_bytes: &[u8],
    bucket_weights: SourceBucketWeights,
    alloc: Alloc<'a>,
) -> Result<Scratch<'a, ([u8; 32], u64)>, PortablePgoError> {
    let verified = decode_blzpgo(blzpgo_bytes)?;
    BrandedAlloc::scope(alloc, |ba| {
        let pgo = LinearGuard::new(verified.to_portable(ba)?, |p: PortablePgo<'_>| p.free(ba));
        let projected = LinearGuard::new(
            project_weights(&pgo, bucket_weights, ba)?,
            |w: ProjectedPortableWeights<'_>| w.free(ba),
        );
        let mut by_sym = guard(Map::with_hasher(BuildKeyHasher::default()), alloc);
        for row in projected.bodies() {
            if row.weight < PGO_WARMUP_MIN_WEIGHT {
                continue;
            }
            let sym = row.key.item_body_digest;
            let prev = by_sym.0.get(&sym).copied().unwrap_or(0u64);
            with alloc = alloc { by_sym.0.insert(sym, prev.saturating_add(row.weight)); }
        }
        let weights = by_sym.0.iter().map(|(&sym, &weight)| (sym, weight));
        with alloc = alloc { Ok(ranked_body_entries(weights)) }
    })
}

/// Verifies `blzpgo_bytes` once (Rule 74), projects across source buckets via
/// [`project_verified_weights`], and resolves `queries` with 2-tier Wax/BOLT-style stale-profile
/// matching (Tier 1 exact -> Tier 2a exact CFG shape -> Tier 2b symbol fallback with decay),
/// returning deterministic `(body_digest, weight)` pairs and causal [`StaleMatchStats`] (Rule 23).
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cross-lane stale .blzpgo body-weight resolver for JIT/build callers")
)]
pub(crate) fn project_blzpgo_body_weights_stale<'a>(
    blzpgo_bytes: &[u8],
    queries: &[StaleBodyQuery],
    bucket_weights: SourceBucketWeights,
    policy: StaleMatchPolicy,
    alloc: Alloc<'a>,
) -> Result<(Scratch<'a, ([u8; 32], u64)>, StaleMatchStats), PortablePgoError> {
    let verified = decode_blzpgo(blzpgo_bytes)?;
    BrandedAlloc::scope(alloc, |ba| {
        let projected = LinearGuard::new(
            project_verified_weights(&verified, bucket_weights, ba)?,
            |w: ProjectedPortableWeights<'_>| w.free(ba),
        );
        let mut stats = StaleMatchStats::ZERO;
        let mut by_sym = guard(Map::with_hasher(BuildKeyHasher::default()), alloc);
        for &query in queries {
            if let Some(m) = projected.match_body(query, policy, &mut stats)
                .filter(|m| m.decayed_weight >= PGO_WARMUP_MIN_WEIGHT)
            {
                let sym = query.key.item_body_digest;
                let prev = by_sym.0.get(&sym).copied().unwrap_or(0);
                if m.decayed_weight > prev {
                    with alloc = alloc { by_sym.0.insert(sym, m.decayed_weight); }
                }
            }
        }
        let weights = by_sym.0.iter().map(|(&sym, &weight)| (sym, weight));
        with alloc = alloc { Ok((ranked_body_entries(weights), stats)) }
    })
}

/// Merges projected portable `.blzpgo` weights (preserving [`BodyIdentity`] `cfg_shape_digest`
/// metadata for downstream 2-tier stale matching) into an optional existing `BPG1` record using
/// pointwise `max` per body symbol (idempotent across repeated `--pgo-profile` builds), returning
/// sealed `BPG1` bytes directly consumable by `blaze run` and `blaze build`.
pub(crate) fn merge_bpg1_with_blzpgo<'a>(
    existing_bpg1: Option<&[u8]>,
    blzpgo_bytes: &[u8],
    bucket_weights: SourceBucketWeights,
    alloc: Alloc<'a>,
) -> Result<Vec<u8, Alloc<'a>>, PgoStoreError> {
    let verified = decode_blzpgo(blzpgo_bytes)
        .map_err(|e| PgoStoreError::Portable(portable_pgo_error_label(e)))?;
    let mut weights = guard(Map::with_hasher(BuildKeyHasher::default()), alloc);
    let mut sites = GuardedVec::new_in(alloc);
    let mut indirects = GuardedVec::new_in(alloc);
    let mut identities = GuardedVec::new_in(alloc);

    if let Some(bpg1) = existing_bpg1 {
        let prev = PgoSiteTable::decode(bpg1, alloc).map_err(PgoStoreError::Decode)?;
        sites.extend_from_slice(prev.site_entries());
        indirects.extend_from_slice(prev.indirect_site_entries());
        identities.extend_from_slice(prev.identity_entries());
        for entry in prev.body_entries() {
            if entry.weight > 0 {
                with alloc = alloc { weights.0.insert(entry.body.0, entry.weight); }
            }
        }
    }

    let mut blzpgo_by_sym = guard(Map::with_hasher(BuildKeyHasher::default()), alloc);
    BrandedAlloc::scope(alloc, |ba| {
        let projected = LinearGuard::new(
            project_verified_weights(&verified, bucket_weights, ba)?,
            |w: ProjectedPortableWeights<'_>| w.free(ba),
        );
        with alloc = alloc {
            for row in projected.bodies() {
                if row.weight < PGO_WARMUP_MIN_WEIGHT {
                    continue;
                }
                let sym = row.key.item_body_digest;
                let prev = blzpgo_by_sym.0.get(&sym).copied().unwrap_or(0u64);
                blzpgo_by_sym.0.insert(sym, prev.saturating_add(row.weight));
                let id = BodyIdentity {
                    body: BodyId(sym),
                    item_path_hash: [0u8; 32],
                    cfg_shape_digest: row.key.cfg_shape_digest,
                };
                if id.is_valid() {
                    identities.push(id);
                }
            }
        }
        Ok(())
    })
    .map_err(|e| PgoStoreError::Portable(portable_pgo_error_label(e)))?;

    let bodies = with alloc = alloc {
        for (&sym, &weight) in blzpgo_by_sym.0.iter() {
            let prev = weights.0.get(&sym).copied().unwrap_or(0);
            if weight > prev {
                weights.0.insert(sym, weight);
            }
        }
        let mut bodies = Scratch::with_capacity(weights.0.len());
        for (&sym, &weight) in weights.0.iter() {
            bodies.push(BodyWeight { body: BodyId(sym), weight });
        }
        bodies
    };
    let table = PgoSiteTable::new_with_identities_in(
        sites.as_slice(),
        bodies.as_slice(),
        indirects.as_slice(),
        identities.as_slice(),
        1,
        alloc,
    );
    Ok(table.encode(alloc))
}

/// Computes the relative path `<home-blaze-root>/pgo` without duplicating the `.blaze` literal.
fn home_pgo_dir_rel() -> FixedString<32> {
    let mut rel = FixedString::<32>::new();
    let _ = rel.str(blaze_paths::home::ROOT).str("/pgo");
    rel
}

/// Computes `<64-hex(program_shape)>.blzpgo` filename.
fn portable_pgo_file_name(program_shape: ContentId) -> FixedString<80> {
    let mut hex_buf = [0u8; 64];
    let hex_str = blaze_hex::encode_array_str::<32, 64>(&program_shape.0, &mut hex_buf);
    let mut name = FixedString::<80>::new();
    let _ = name.str(hex_str).str(".blzpgo");
    name
}

/// Reads and verifies an external `--pgo-profile <path.blzpgo>` file via `bstd::fs::Fs` (Rule 74).
pub(crate) fn load_external_blzpgo<'f>(
    cx: &Cx,
    fs: &Fs,
    raw_path: &str,
    frame: &'f Frame,
) -> Result<(Bytes<'f>, [u8; 32]), crate::CliError> {
    let err_msg = |label: &str| {
        let mut msg = FixedString::<256>::new();
        let _ = msg.str("--pgo-profile `").str(raw_path).str("`: ").str(label);
        crate::CliError::PgoProfile(msg)
    };
    let mut bytes = Bytes::new_in(frame, "external .blzpgo profile");
    if raw_path.starts_with('/') {
        let Some((parent, file)) = blaze_paths::split_parent(raw_path) else {
            return Err(err_msg("path has no parent directory"));
        };
        let Some((grand, leaf)) = blaze_paths::split_parent(parent) else {
            return Err(err_msg("path must live inside a directory"));
        };
        let grand_root = if grand.is_empty() { "/" } else { grand };
        let leaf_rel =
            Path::new(leaf).map_err(|_: BstdPathError| err_msg("invalid parent directory"))?;
        let file_rel = Path::new(file).map_err(|_: BstdPathError| err_msg("invalid filename"))?;
        let dir = fs
            .home(cx, grand_root, &leaf_rel)
            .map_err(|_: HomeError| err_msg("cannot open profile directory"))?;
        dir.read_all_confined(cx, &file_rel, &mut bytes)
            .map_err(|_: FsError| err_msg("cannot read `.blzpgo` file"))?;
    } else {
        let rel = Path::new(raw_path).map_err(|_: BstdPathError| err_msg("invalid relative path"))?;
        fs.root()
            .read_all_confined(cx, &rel, &mut bytes)
            .map_err(|_: FsError| err_msg("cannot read `.blzpgo` file"))?;
    };
    let verified = decode_blzpgo(bytes.as_slice())
        .map_err(|e| err_msg(portable_pgo_error_label(e)))?;
    let digest = verified.digest();
    Ok((bytes, digest))
}

/// Loads an existing persisted `<blaze_home>/pgo/<64-hex>.blzpgo` profile if present.
pub(crate) fn load_home_blzpgo<'f>(
    cx: &Cx,
    fs: &Fs,
    home_root: crate::store::HomeRoot<'_>,
    program_shape: ContentId,
    frame: &'f Frame,
) -> Result<Option<Bytes<'f>>, PgoStoreError> {
    let dir_rel_str = home_pgo_dir_rel();
    let dir = match home_root.open_subpath(cx, fs, dir_rel_str.as_str(), frame) {
        Ok(d) => d,
        Err(HomeError { why: HomeWhy::Fs(e), .. }) if matches!(e.kind, FsKind::NotFound) => {
            return Ok(None);
        }
        Err(_) => return Err(PgoStoreError::Portable("cannot open home `.blaze/pgo` directory")),
    };
    let file_name = portable_pgo_file_name(program_shape);
    let file_rel = Path::new(file_name.as_str())
        .map_err(|_| PgoStoreError::Portable("invalid home pgo file path"))?;
    let mut bytes = Bytes::new_in(frame, "persisted home .blzpgo profile");
    match dir.read_all_confined(cx, &file_rel, &mut bytes) {
        Ok(_) => Ok(Some(bytes)),
        Err(e) if matches!(e.kind, FsKind::NotFound) => Ok(None),
        Err(e) => Err(PgoStoreError::Fs(e)),
    }
}

/// Exports canonical deterministic `BLZPGO01` profile bytes to `<blaze_home>/pgo/<64-hex>.blzpgo`.
pub(crate) fn export_home_blzpgo(
    cx: &Cx,
    fs: &Fs,
    home_root: crate::store::HomeRoot<'_>,
    program_shape: ContentId,
    blzpgo_bytes: &[u8],
    frame: &Frame,
) -> Result<(), PgoStoreError> {
    let dir_rel_str = home_pgo_dir_rel();
    let dir = home_root
        .open_subpath(cx, fs, dir_rel_str.as_str(), frame)
        .map_err(|_: HomeError| PgoStoreError::Portable("cannot open home `.blaze/pgo` directory"))?;
    let file_name = portable_pgo_file_name(program_shape);
    let Ok(file_rel) = Path::new(file_name.as_str()) else {
        return Err(PgoStoreError::Portable("invalid home pgo file path"));
    };
    dir.publish(cx, &file_rel, Content::bytes(blzpgo_bytes), Durable::No)
        .map_err(PgoStoreError::Fs)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_cas::plain::{Liveness, Settings as StoreSettings};
    use blaze_core::FileName;
    use blaze_core::sim::{Faults, Sim};
    use crate::store::plain_place::{Facts, config, open};

    fn must_ok<T, E>(#[blaze::consumes] result: Result<T, E>, message: &str) -> T {
        match result {
            Ok(value) => value,
            Err(_) => panic!("{message}"),
        }
    }

    #[test]
    fn pgo_witness_specialization_requires_context_heat_and_budget() {
        use WitnessSpecialization::{KeepSharedWitness, Specialize};

        let alloc = blaze_own::testing::heap().alloc();
        let sim = Sim::new(45, Faults::default());
        let mut cfg = config(FileName::new("store").expect("dir"), &StoreSettings::default(), Facts { boot: Some(1), nonce: 1 }, alloc);
        cfg.liveness = Liveness::Reached;
        let lent = must_ok(open(sim, cfg, alloc), "open store");
        let profiled = pgo_ptr_key(ContentId::of("pgo witness test", b"profiled"));
        let control = pgo_ptr_key(ContentId::of("pgo witness test", b"control"));
        let hot = CallContextKey {
            caller_body_digest: ContentId([1; 32]),
            callee_body_digest: ContentId([2; 32]),
            type_arg_shape_digest: ContentId([3; 32]),
        };
        let cold = CallContextKey { caller_body_digest: ContentId([4; 32]), ..hot };
        let also_hot = CallContextKey { type_arg_shape_digest: ContentId([5; 32]), ..hot };
        let counts = [([2; 32], 25)];
        let hot_symbols = [[2; 32]];
        must_ok(record_jit_pgo_observations(
            &lent, &profiled, &counts, &hot_symbols, &[(hot, 800), (cold, 1), (also_hot, 700)], alloc,
        ), "record context weights").expect("profile record");
        must_ok(record_jit_pgo_call_counts(&lent, &control, &counts, &hot_symbols, alloc), "record control").expect("control record");
        let (_, profile) = must_ok(load_pgo_record(&lent, &profiled), "load profile").expect("profile");
        let (_, control_profile) = must_ok(load_pgo_record(&lent, &control), "load control").expect("control profile");
        assert_eq!(profile.flat, control_profile.flat);

        let planner = WitnessSpecializationPlanner::new(Some(&profile), 400, 1, alloc);
        assert_eq!(planner.decide(cold), KeepSharedWitness);
        assert_eq!(planner.decide(also_hot), KeepSharedWitness);
        assert_eq!(planner.decide(hot), Specialize);
        let stats = planner.guard_stats();
        assert!(stats.guard_advice_followed > 0);
        assert_eq!(stats.guard_robust_overrides, 0);
        assert_eq!(
            stats.guard_competitive_ratio_bound,
            crate::pgo_guard::guard_competitive_ratio_bound_milli(
                CONTEXT_SKETCH_CAP,
                DEFAULT_GUARD_LAMBDA_MILLI,
            ),
        );

        let planner = WitnessSpecializationPlanner::new(Some(&control_profile), 400, 1, alloc);
        assert_eq!(planner.decide(hot), KeepSharedWitness);
    }

    #[test]
    fn pgo_store_preserves_call_contexts_and_checks_record_address() {
        let alloc = blaze_own::testing::heap().alloc();
        let sim = Sim::new(44, Faults::default());
        let mut cfg = config(FileName::new("store").expect("dir"), &StoreSettings::default(), Facts { boot: Some(1), nonce: 1 }, alloc);
        cfg.liveness = Liveness::Reached;
        let lent = must_ok(open(sim, cfg, alloc), "open store");
        let ptr = pgo_ptr_key(ContentId::of("pgo context test", b"program"));
        let key = CallContextKey {
            caller_body_digest: ContentId([1; 32]),
            callee_body_digest: ContentId([2; 32]),
            type_arg_shape_digest: ContentId([3; 32]),
        };
        let other_caller = CallContextKey { caller_body_digest: ContentId([4; 32]), ..key };
        let (_, record) = must_ok(
            record_jit_pgo_observations(&lent, &ptr, &[([2; 32], 25)], &[], &[(key, 800)], alloc),
            "persist observations"
        ).expect("record");
        let (_, profile) = must_ok(load_pgo_record(&lent, &ptr), "load profile").expect("present");
        assert_eq!(profile.context_weight(key), 800);
        assert_eq!(profile.context_weight(other_caller), 0);
        let flat = PgoSiteTable::decode(profile.flat, alloc).expect("flat profile");
        assert_eq!(flat.body_weight(BodyId([2; 32])), 25);

        let (_, next) = must_ok(
            record_jit_pgo_call_counts(&lent, &ptr, &[([2; 32], 1)], &[], alloc),
            "decay observations"
        ).expect("record");
        assert_ne!(record, next);
        let (_, profile) = must_ok(load_pgo_record(&lent, &ptr), "load decayed").expect("present");
        assert_eq!(profile.context_weight(key), 700);
        let bytes = must_ok(lent.get(&next), "read record").expect("present").bytes;
        assert!(verify_pgo_record(next, bytes, alloc).is_ok());
        assert!(PgoRecord::verify(record, bytes).is_err());
        assert!(PgoRecord::verify(next, &bytes[..bytes.len() - 1]).is_err());

        let mut malformed_flat = Vec::from_slice_in(bytes, alloc);
        malformed_flat[PGO_HEADER_BYTES] ^= 0x80;
        let malformed_flat_key = CasKey(ContentId::of(PGO_REC_DOMAIN, malformed_flat.as_slice()));
        assert!(matches!(verify_pgo_record(malformed_flat_key, malformed_flat.as_slice(), alloc), Err(PgoRecordError::BadMagic)));

        let mut tampered = Vec::from_slice_in(bytes, alloc);
        let last = tampered.len() - 1;
        tampered[last] ^= 0x80;
        assert!(matches!(PgoRecord::verify(next, tampered.as_slice()), Err(PgoRecordError::BadDigest)));
        tampered[last + 1 - 8..].fill(0);
        let malformed = CasKey(ContentId::of(PGO_REC_DOMAIN, tampered.as_slice()));
        assert!(matches!(PgoRecord::verify(malformed, tampered.as_slice()), Err(PgoRecordError::MalformedEntry)));
    }

    #[test]
    fn pgo_store_persists_decays_and_refuses_corrupt_bpg1() {
        let alloc = blaze_own::testing::heap().alloc();
        let sim = Sim::new(42, Faults::default());
        let mut cfg = config(FileName::new("store").expect("dir"), &StoreSettings::default(), Facts { boot: Some(1), nonce: 1 }, alloc);
        cfg.liveness = Liveness::Reached;
        let lent = must_ok(open(sim, cfg, alloc), "open store");

        let shape = ContentId::of("pgo test shape", b"hello");
        let ptr = pgo_ptr_key(shape);
        assert!(must_ok(load_pgo(&lent, &ptr), "empty").is_none());

        let sym_a = [0xAA; 32];
        let sym_b = [0xBB; 32];
        let (p1, r1) = must_ok(record_jit_pgo_call_counts(&lent, &ptr, &[(sym_a, 25)], &[], alloc), "write 1")
            .expect("some");
        assert_eq!(p1, ptr);
        let (loaded_r1, bytes1) = must_ok(load_pgo(&lent, &ptr), "load 1").expect("present");
        assert_eq!(loaded_r1, r1);
        let t1 = PgoSiteTable::decode(bytes1, alloc).expect("decode 1");
        assert_eq!(t1.body_weight(BodyId(sym_a)), 25);
        assert_eq!(t1.body_weight(BodyId(sym_b)), 0);

        // Second run executes sym_a (25 calls) and sym_b (10 calls):
        // sym_a decays (25 * 7 / 8 = 21) + 25 = 46, sym_b = 10.
        let (_, r2) = must_ok(record_jit_pgo_call_counts(&lent, &ptr, &[(sym_a, 25), (sym_b, 10)], &[], alloc), "write 2")
            .expect("some");
        assert_ne!(r2, r1);
        let (_, bytes2) = must_ok(load_pgo(&lent, &ptr), "load 2").expect("present");
        let t2 = PgoSiteTable::decode(bytes2, alloc).expect("decode 2");
        assert!(t2.body_weight(BodyId(sym_a)) > t2.body_weight(BodyId(sym_b)));
        assert_eq!(t2.body_weight(BodyId(sym_b)), 10);

        // Zero-call symbols are never recorded.
        let zero_only = must_ok(record_jit_pgo_call_counts(&lent, &ptr, &[(sym_b, 0)], &[], alloc), "zero");
        assert!(zero_only.is_none());

        // Corrupt BPG1 bytes must be refused cleanly (Rule 3).
        let mut corrupt = Vec::new_in(alloc);
        corrupt.extend_from_slice(bytes2);
        let last = corrupt.len() - 1;
        corrupt[last] ^= 0xFF;
        assert!(merge_jit_call_counts(Some(corrupt.as_slice()), &[(sym_a, 1)], &[], alloc).is_err());
    }

    #[test]
    fn weighted_pgo_ranks_hot_above_promote_threshold_and_decays_cleanly() {
        use blaze_cas::plain::{Liveness, Settings as StoreSettings};
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use crate::store::plain_place::{Facts, config, open};

        let alloc = blaze_own::testing::heap().alloc();
        let sim = Sim::new(77, Faults::default());
        let mut cfg = config(
            FileName::new("store").expect("dir"),
            &StoreSettings::default(),
            Facts { boot: Some(1), nonce: 2 },
            alloc,
        );
        cfg.liveness = Liveness::Reached;
        let lent = must_ok(open(sim, cfg, alloc), "open store");

        let shape = ContentId::of("pgo weighted shape", b"weighted");
        let ptr = pgo_ptr_key(shape);
        let cold_low = [0x10; 32];
        let cold_high = [0x11; 32];
        let hot_sym = [0x22; 32];

        // Real call counts rank hotter cold functions strictly above colder ones, and hot_sym >= 400.
        let (_, rec1) = must_ok(
            record_jit_pgo_call_counts(
                &lent,
                &ptr,
                &[(cold_low, 3), (cold_high, 40), (hot_sym, 64)],
                &[hot_sym],
                alloc,
            ),
            "write weighted"
        )
        .expect("some");
        let (loaded_rec, bytes1) = must_ok(load_pgo(&lent, &ptr), "load").expect("present");
        assert_eq!(loaded_rec, rec1);

        let weights = hot_symbols_in(bytes1, alloc).expect("hot_symbols_in");
        assert_eq!(weights.get(&cold_low).copied(), Some(3));
        assert_eq!(weights.get(&cold_high).copied(), Some(40));
        assert_eq!(weights.get(&hot_sym).copied(), Some(JIT_HOT_BODY_WEIGHT));
        assert!(weights.get(&cold_high).copied().unwrap_or(0) > weights.get(&cold_low).copied().unwrap_or(0));
        assert!(weights.get(&hot_sym).copied().unwrap_or(0) >= PGO_OPT_PROMOTE_THRESHOLD);
        assert!(weights.get(&cold_high).copied().unwrap_or(0) < PGO_OPT_PROMOTE_THRESHOLD);

        // Second run executes cold_high (40 calls) only: hot_sym decays 1000 * 7 / 8 = 875 (still >= 400),
        // cold_high decays 40 * 7 / 8 + 40 = 75.
        let _ = must_ok(record_jit_pgo_call_counts(&lent, &ptr, &[(cold_high, 40)], &[], alloc), "write 2");
        let (_, bytes2) = must_ok(load_pgo(&lent, &ptr), "load 2").expect("present");
        let weights2 = hot_symbols_in(bytes2, alloc).expect("hot_symbols_in 2");
        assert_eq!(weights2.get(&hot_sym).copied(), Some(875));
        assert_eq!(weights2.get(&cold_high).copied(), Some(75));

        // Corrupt bytes refused by `hot_symbols_in`.
        assert!(hot_symbols_in(&bytes2[..bytes2.len() - 1], alloc).is_err());
    }

    #[test]
    fn cold_executed_weight_never_reaches_opt_promote_threshold_after_50_runs() {
        let alloc = blaze_own::testing::heap().alloc();
        let cold_sym = [0x33; 32];
        let hot_sym = [0x44; 32];
        let sub_threshold_calls = blaze_launch::wire::tier_up::TIER_UP_CALL_THRESHOLD - 1;

        // Run 1: both execute; only `hot_sym` crosses threshold / is promoted (`JIT_HOT_BODY_WEIGHT`).
        let mut bpg1 = merge_jit_call_counts(
            None,
            &[(cold_sym, sub_threshold_calls), (hot_sym, blaze_launch::wire::tier_up::TIER_UP_CALL_THRESHOLD)],
            &[hot_sym],
            alloc,
        )
        .expect("run 1");

        // Runs 2..=50: cold_sym executes at `threshold - 1` every run (`hot_sym` decays).
        for run in 2..=50usize {
            bpg1 = merge_jit_call_counts(Some(bpg1.as_slice()), &[(cold_sym, sub_threshold_calls)], &[], alloc)
                .expect("merge");
            let weights = hot_symbols_in(bpg1.as_slice(), alloc).expect("decode");
            let cold_w = weights.get(&cold_sym).copied().unwrap_or(0);
            let hot_w = weights.get(&hot_sym).copied().unwrap_or(0);
            assert!(
                cold_w < PGO_OPT_PROMOTE_THRESHOLD,
                "run {run}: cold executed weight {cold_w} must stay strictly below PGO_OPT_PROMOTE_THRESHOLD ({PGO_OPT_PROMOTE_THRESHOLD})"
            );
            assert!(
                cold_w <= 384,
                "run {run}: cold executed weight {cold_w} must stay bounded by steady-state ceiling 384"
            );
            if run <= 7 {
                assert!(
                    hot_w >= PGO_OPT_PROMOTE_THRESHOLD,
                    "run {run}: hot weight {hot_w} must stay >= PGO_OPT_PROMOTE_THRESHOLD across 7 runs"
                );
            }
        }
    }

    #[test]
    fn pgo_body_entries_orders_deterministically_and_refuses_corrupt_bpg1() {
        let alloc = blaze_own::testing::heap().alloc();
        let sym_zero = [0x01; 32];
        let sym_tie_hi = [0x40; 32];
        let sym_tie_lo = [0x20; 32];
        let sym_hot = [0x99; 32];
        let sym_warm = [0x10; 32];

        let table = PgoSiteTable::new_in(
            &[],
            &[
                BodyWeight { body: BodyId(sym_zero), weight: 0 },
                BodyWeight { body: BodyId(sym_tie_hi), weight: 500 },
                BodyWeight { body: BodyId(sym_warm), weight: PGO_WARMUP_MIN_WEIGHT },
                BodyWeight { body: BodyId(sym_hot), weight: 1200 },
                BodyWeight { body: BodyId(sym_tie_lo), weight: 500 },
            ],
            1,
            alloc,
        );
        let encoded = table.encode(alloc);

        let entries = pgo_body_entries_in(encoded.as_slice(), alloc).expect("decode valid BPG1");
        assert_eq!(
            entries.as_slice(),
            &[
                (sym_hot, 1200),
                (sym_tie_lo, 500),
                (sym_tie_hi, 500),
                (sym_warm, PGO_WARMUP_MIN_WEIGHT),
            ],
            "entries must filter < PGO_WARMUP_MIN_WEIGHT and sort (weight DESC, symbol ASC)"
        );

        // Corrupt magic, truncated payload, and flipped digest byte must all be refused (Rule 3).
        assert!(pgo_body_entries_in(b"NOPE", alloc).is_err());
        assert!(pgo_body_entries_in(&encoded[..encoded.len() - 1], alloc).is_err());
        let mut flipped = Vec::new_in(alloc);
        flipped.extend_from_slice(encoded.as_slice());
        let last = flipped.len() - 1;
        flipped[last] ^= 0x5A;
        assert!(pgo_body_entries_in(flipped.as_slice(), alloc).is_err());
    }

    #[test]
    fn blzpgo_portable_lattice_round_trips_merges_idempotently_and_projects_into_bpg1() {
        let alloc = blaze_own::testing::heap().alloc();
        let sym_a = [0xA1; 32];
        let sym_b = [0xB2; 32];
        let cfg_shape = [0x07; 32];

        BrandedAlloc::scope(alloc, |ba| {

            // Build a CI shard `.blzpgo` profile.
            let ci_obs = [
                BodyObservation {
                    key: portable_body_key(sym_a, cfg_shape),
                    source: PgoSourceBucket::CiShard(1),
                    count: 500,
                },
                BodyObservation {
                    key: portable_body_key(sym_b, cfg_shape),
                    source: PgoSourceBucket::ReleaseAttested(1),
                    count: 300,
                },
            ];
            let Ok(ci_pgo_raw) = PortablePgo::from_observations(&ci_obs, &[], &[], &[], ba) else {
                panic!("ci portable pgo");
            };
            let ci_pgo = LinearGuard::new(ci_pgo_raw, |p: PortablePgo<'_>| p.free(ba));
            let Ok(ci_bytes_raw) = (with alloc = alloc { encode_blzpgo(&ci_pgo) }) else {
                panic!("encode ci blzpgo");
            };
            let ci_bytes = blaze_ladder::Covariant::new(ci_bytes_raw, alloc);

            // Build local JIT observation lattice.
            let Ok(local_raw) = build_local_portable_pgo(
                &[(sym_a, 20)],
                &[sym_a],
                cfg_shape,
                0,
                ba,
            ) else {
                panic!("build local portable pgo");
            };
            let local_pgo = LinearGuard::new(local_raw, |p: PortablePgo<'_>| p.free(ba));

            // Lattice merge local + CI shard -> canonical `BLZPGO01` bytes.
            let Ok(merged1_raw) =
                merge_portable_pgo_bytes(None, Some(ci_bytes.as_slice()), &local_pgo, ba)
            else {
                panic!("merge 1");
            };
            let merged1: &[u8] = &merged1_raw;

            // Re-merging the exact same CI shard + local observations MUST be bit-identical (idempotence!).
            let Ok(merged2_raw) = merge_portable_pgo_bytes(
                Some(merged1),
                Some(ci_bytes.as_slice()),
                &local_pgo,
                ba,
            ) else {
                panic!("merge 2");
            };
            let merged2: &[u8] = &merged2_raw;
            assert_eq!(merged1, merged2);

            // Projected weights combine distinct buckets (CiShard=1x, ReleaseAttested=2x, LocalRun=4x):
            // sym_a = 500*1 + 1000*4 = 4500, sym_b = 300*2 = 600.
            let Ok(projected) =
                project_blzpgo_body_weights(merged1, SourceBucketWeights::DEFAULT, alloc)
            else {
                panic!("project weights");
            };
            assert_eq!(projected.as_slice(), &[(sym_a, 4500), (sym_b, 600)]);

            // Merging `.blzpgo` into `BPG1` makes weights directly consumable by JIT + AOT.
            let bpg1 = must_ok(
                merge_bpg1_with_blzpgo(None, merged1, SourceBucketWeights::DEFAULT, alloc),
                "merge into bpg1"
            );
            let map = hot_symbols_in(bpg1.as_slice(), alloc).expect("decode merged bpg1");
            assert_eq!(map.get(&sym_a).copied(), Some(4500));
            assert_eq!(map.get(&sym_b).copied(), Some(600));

            // 1-bit tamper in `.blzpgo` is refused loudly.
            let mut tampered = Vec::new_in(alloc);
            tampered.extend_from_slice(merged1);
            let last = tampered.len() - 1;
            tampered[last] ^= 0x01;
            assert!(
                project_blzpgo_body_weights(tampered.as_slice(), SourceBucketWeights::DEFAULT, alloc)
                    .is_err()
            );
        });
    }

    #[test]
    fn bpg2_sidecar_persists_decays_and_refuses_corrupt_bytes() {
        let alloc = blaze_own::testing::heap().alloc();
        let sim = Sim::new(91, Faults::default());
        let mut cfg = config(
            FileName::new("store").expect("dir"),
            &StoreSettings::default(),
            Facts { boot: Some(1), nonce: 9 },
            alloc,
        );
        cfg.liveness = Liveness::Reached;
        let lent = must_ok(open(sim, cfg, alloc), "open store");

        let shape = ContentId::of("bpg2 test shape", b"branch-entropy");
        let ptr = bpg2_ptr_key(shape);
        assert!(must_ok(load_bpg2(&lent, &ptr, alloc), "empty bpg2").is_none());

        let body_a = [0xA1; 32];
        let br1 = [BranchEntropyEntry {
            body: body_a,
            br_inst: 5,
            taken: 400,
            not_taken: 400,
            mispredicts: 80,
        }];
        let val1 = [ValueProfileEntry {
            body: body_a,
            param_idx: 1,
            hot_value: 1,
            hits: 900,
            total: 1000,
        }];

        let (p1, r1) = must_ok(save_bpg2(&lent, &ptr, &br1, &val1, alloc), "save bpg2 1")
            .expect("some");
        assert_eq!(p1, ptr);

        let (loaded_r1, bytes1_ref) =
            must_ok(load_bpg2(&lent, &ptr, alloc), "load bpg2 1").expect("present");
        assert_eq!(loaded_r1, r1);
        let mut bytes1 = Vec::with_capacity_in(bytes1_ref.len(), alloc);
        bytes1.extend_from_slice(bytes1_ref);
        let (_, prof1) =
            must_ok(load_bpg2_profile(&lent, &ptr, alloc), "load bpg2 profile 1").expect("some");
        let entry1 = prof1.branch_policy(body_a, 5).expect("branch entry");
        assert_eq!(entry1.taken, 400);
        assert!(entry1.should_if_convert(blaze_bpg2::DEFAULT_IF_CONVERT_PERMILLE));
        assert_eq!(prof1.hot_value_hints(body_a).len(), 1);

        // Second run merges with 7/8 exponential decay: 400 * 7 / 8 + 100 = 450.
        let br2 = [BranchEntropyEntry {
            body: body_a,
            br_inst: 5,
            taken: 100,
            not_taken: 100,
            mispredicts: 10,
        }];
        let (_, r2) = must_ok(save_bpg2(&lent, &ptr, &br2, &[], alloc), "save bpg2 2")
            .expect("some");
        assert_ne!(r2, r1);
        let (_, prof2) =
            must_ok(load_bpg2_profile(&lent, &ptr, alloc), "load bpg2 profile 2").expect("some");
        assert_eq!(prof2.branch_policy(body_a, 5).map(|e| e.taken), Some(450));

        // Corrupt BPG2 bytes (bad magic, bad version, truncated, flipped BLAKE3) fail loudly.
        let mut bad_magic = Vec::new_in(alloc);
        bad_magic.extend_from_slice(bytes1.as_slice());
        bad_magic[0] = b'Z';
        match merge_bpg2_profiles(Some(bad_magic.as_slice()), &br1, &[], alloc) {
            Err(PgoStoreError::Bpg2(Bpg2Error::BadMagic)) => {}
            Err(error) => panic!("bad BPG2 magic returned {error}"),
            Ok(_) => panic!("bad BPG2 magic was accepted"),
        }

        let mut bad_ver = Vec::new_in(alloc);
        bad_ver.extend_from_slice(bytes1.as_slice());
        bad_ver[4..8].copy_from_slice(&99u32.to_le_bytes());
        match merge_bpg2_profiles(Some(bad_ver.as_slice()), &br1, &[], alloc) {
            Err(PgoStoreError::Bpg2(Bpg2Error::BadVersion(99))) => {}
            Err(error) => panic!("bad BPG2 version returned {error}"),
            Ok(_) => panic!("bad BPG2 version was accepted"),
        }

        let mut bad_digest = Vec::new_in(alloc);
        bad_digest.extend_from_slice(bytes1.as_slice());
        let last = bad_digest.len() - 1;
        bad_digest[last] ^= 0xFF;
        match merge_bpg2_profiles(Some(bad_digest.as_slice()), &br1, &[], alloc) {
            Err(PgoStoreError::Bpg2(Bpg2Error::BadDigest)) => {}
            Err(error) => panic!("bad BPG2 digest returned {error}"),
            Ok(_) => panic!("bad BPG2 digest was accepted"),
        }

        // Corrupt BPG2 persisted directly in CAS MUST be refused loudly on load_bpg2 (Rule 3).
        let corrupt_key = CasKey(ContentId::of(BPG2_REC_DOMAIN, bad_digest.as_slice()));
        let tag = ReservedTag::Drive.tag();
        must_ok(lent.put(&corrupt_key, Namespace::LOCAL, tag, bad_digest.as_slice()), "put corrupt");
        must_ok(lent.point(tag, &ptr, &corrupt_key), "point corrupt");
        match load_bpg2(&lent, &ptr, alloc) {
            Err(PgoStoreError::Bpg2(Bpg2Error::BadDigest)) => {}
            Err(error) => panic!("loading corrupt BPG2 returned {error}"),
            Ok(_) => panic!("corrupt BPG2 was accepted from CAS"),
        }
        let wrong_key = CasKey(ContentId::of("other bpg2 record", bytes1.as_slice()));
        must_ok(lent.put(&wrong_key, Namespace::LOCAL, tag, bytes1.as_slice()), "put misaddressed");
        must_ok(lent.point(tag, &ptr, &wrong_key), "point misaddressed");
        assert!(matches!(load_bpg2(&lent, &ptr, alloc), Err(PgoStoreError::Bpg2(Bpg2Error::BadDigest))));
        assert!(matches!(load_bpg2_profile(&lent, &ptr, alloc), Err(PgoStoreError::Bpg2(Bpg2Error::BadDigest))));
    }

    #[test]
    fn stale_profile_resolution_in_pgo_store_preserves_edited_function_weights() {
        let alloc = blaze_own::testing::heap().alloc();
        let sym_foo = [0xA1; 32];
        let body_foo_old = [0x11; 32];
        let body_foo_edited = [0x12; 32];
        let sym_bar = [0xB2; 32];
        let shape_foo = [0x51; 32];
        let shape_bar = [0x52; 32];
        let shape_bar_edited = [0x59; 32];

        BrandedAlloc::scope(alloc, |ba| {
            let obs = [
                BodyObservation {
                    key: portable_body_key(body_foo_old, shape_foo),
                    source: PgoSourceBucket::CiShard(0),
                    count: 1000,
                },
                BodyObservation {
                    key: portable_body_key(sym_bar, shape_bar),
                    source: PgoSourceBucket::CiShard(0),
                    count: 600,
                },
            ];
            let Ok(pgo_raw) = PortablePgo::from_observations(&obs, &[], &[], &[], ba) else {
                panic!("pgo");
            };
            let pgo = LinearGuard::new(pgo_raw, |p: PortablePgo<'_>| p.free(ba));
            let Ok(bytes_raw) = (with alloc = alloc { encode_blzpgo(&pgo) }) else {
                panic!("encode");
            };
            let blzpgo_bytes = blaze_ladder::Covariant::new(bytes_raw, alloc);

            // Stale `.blzpgo` projection:
            // - body_foo_edited has unique CFG shape `shape_foo` -> StaleShapeExact (75% = 750).
            // - sym_bar changed CFG shape to `shape_bar_edited` -> StaleSymbol (50% = 300).
            let Ok((resolved, stats)) = project_blzpgo_body_weights_stale(
                blzpgo_bytes.as_slice(),
                &[
                    StaleBodyQuery::new(portable_body_key(body_foo_edited, shape_foo), None),
                    StaleBodyQuery::new(
                        portable_body_key(sym_bar, shape_bar_edited),
                        Some(sym_bar),
                    ),
                ],
                SourceBucketWeights::EQUAL,
                StaleMatchPolicy::DEFAULT,
                alloc,
            ) else {
                panic!("stale project");
            };
            assert_eq!(stats.stale_shape_hits, 1);
            assert_eq!(stats.stale_symbol_hits, 1);
            assert_eq!(stats.exact_hits, 0);
            assert_eq!(resolved.as_slice(), &[(body_foo_edited, 750), (sym_bar, 300)]);

            // Merging `.blzpgo` into `BPG1` preserves BodyIdentity so `resolve_bpg1_with_stale`
            // also hits StaleShapeExact after a 1-line edit!
            let bpg1 = must_ok(
                merge_bpg1_with_blzpgo(
                    None,
                    blzpgo_bytes.as_slice(),
                    SourceBucketWeights::EQUAL,
                    alloc,
                ),
                "merge bpg1"
            );
            let (resolved_bpg1, bpg1_stats) = resolve_bpg1_with_stale(
                bpg1.as_slice(),
                &[BodyIdentity {
                    body: BodyId(body_foo_edited),
                    item_path_hash: sym_foo,
                    cfg_shape_digest: shape_foo,
                }],
                StaleMatchPolicy::DEFAULT,
                alloc,
            )
            .expect("resolve bpg1 stale");
            assert_eq!(bpg1_stats.stale_shape_hits, 1);
            let map = hot_symbols_in(resolved_bpg1.as_slice(), alloc).expect("hot_symbols_in");
            assert_eq!(map.get(&body_foo_edited).copied(), Some(750));
        });
    }

    #[test]
    fn pgo_key_bundle_is_identity_when_empty_and_canonical_when_specialized() {
        let alloc = blaze_own::testing::heap().alloc();
        let base_producer: blaze_ids::producer::ProducerId<blaze_ids::producer::CodeBuilder> =
            blaze_ids::producer::Producers::of_code(
                &[],
                &[(blaze_ids::producer::Row::CodeBuilder, [0x42; 32])],
            )
            .get();
        let base_name = crate::start_list::ListName::of(&ContentId([0x77; 32]));

        // Causal case (a): empty plan (`None` record, or record with only below-threshold contexts)
        // MUST preserve exact identity so `blaze run`/`jit-exec` reuse 100% of `--bundle` /
        // `--compile-all` `CodeRecord`s and hit `DirectMmap` on warm start.
        let empty_plan = WitnessSpecializationPlanner::new(None, PGO_OPT_PROMOTE_THRESHOLD, WITNESS_SPECIALIZATION_BUDGET, alloc);
        let empty_bundle = PgoKeyBundle::derive(base_producer, base_name, &empty_plan);
        assert!(!empty_bundle.has_specializations());
        assert_eq!(empty_bundle.producer(), base_producer, "empty PGO plan must not mutate CodeBuilder producer");
        assert_eq!(*empty_bundle.start_list(), base_name, "empty PGO plan must not mutate start-list ListName");

        // Causal case (b): non-empty specialized plan deterministically derives identical
        // `(producer, start_list)` across every caller (`run_own`, `probe_direct_mmap_for_start`,
        // `renew_program`, `build/jit.rs`), distinct from the unspecialized base.
        let ctx = CallContextKey {
            caller_body_digest: ContentId([0x11; 32]),
            callee_body_digest: ContentId([0x22; 32]),
            type_arg_shape_digest: ContentId([0x33; 32]),
        };
        let encoded = with alloc = alloc {
            encode_pgo_record(b"", None, &[(ctx, PGO_OPT_PROMOTE_THRESHOLD + 50)])
        }.expect("encode bpg3");
        let rec_key = CasKey(ContentId::of(PGO_REC_DOMAIN, encoded.as_slice()));
        let rec = PgoRecord::verify(rec_key, encoded.as_slice()).expect("verify bpg3");
        let hot_plan = WitnessSpecializationPlanner::new(
            Some(&rec),
            PGO_OPT_PROMOTE_THRESHOLD,
            WITNESS_SPECIALIZATION_BUDGET,
            alloc,
        );
        assert_eq!(hot_plan.selected(), &[ctx]);
        let hot_a = PgoKeyBundle::derive(base_producer, base_name, &hot_plan);
        let hot_b = PgoKeyBundle::derive(base_producer, base_name, &hot_plan);
        assert!(hot_a.has_specializations());
        assert_eq!(hot_a, hot_b, "derived PgoKeyBundle must be deterministic across callers");
        assert_ne!(hot_a.producer(), base_producer, "active witness specialization must distinguish CodeBuilder producer");
        assert_ne!(*hot_a.start_list(), base_name, "active witness specialization must distinguish start-list ListName");
    }
}
