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
use blaze_cli_core::list_name::ListName;
use blaze_cli_core::store_consts::StoreAlloc;
use blaze_cli_ui::util::adjacent_runs;
use blaze_core::Driver;
use blaze_hash::{BuildKeyHasher, ByHash};
use blaze_hash::cap::Map;
use blaze_ids::ContentId;
use blaze_keyed::kind::ReservedTag;
use blaze_lir::body::BodyId;
use blaze_lir::pgo::{
    BodyIdentity, BodyWeight, MAX_PGO_BODIES, MAX_PGO_IDENTITIES, PgoRecordError, PgoSiteTable,
    StaleMatchPolicy, StaleMatchStats,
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
use blaze_tool_rt::guarded::{Scratch, guard};
use blaze_tool_rt::home::HomeRoot;
use bstd::Cx;
use bstd::fs::{Content, Durable, Fs, FsError, FsKind, HomeError, HomeWhy};
use bstd::mem::{Bytes, Frame};
use bstd::path::{Path, PathError as BstdPathError};

use crate::guard::{
    DEFAULT_GUARD_LAMBDA_MILLI, GuardDecision, GuardPolicy, GuardStats, PgoBodyGuard, PgoContextGuard,
};
pub use crate::key::CallContextKey;
use crate::sketch::{
    CONTEXT_SKETCH_CAP, ContextSketch, FN_CALLSITE_SKETCH_CAP, FnCallsiteKey, FnCallsiteSketch,
    SketchKey,
};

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
pub enum WitnessSpecialization {
    Specialize,
    KeepSharedWitness,
}

/// Selects the highest-weight witness contexts within the specialization budget.
pub struct WitnessSpecializationPlanner<'a> {
    selected: Scratch<'a, CallContextKey>,
    guard_stats: GuardStats,
}

impl<'a> WitnessSpecializationPlanner<'a> {
    pub fn new(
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

    pub fn selected(&self) -> &[CallContextKey] {
        self.selected.as_slice()
    }

    pub fn guard_stats(&self) -> GuardStats {
        self.guard_stats
    }

    #[must_use]
    #[cfg(test)]
    pub fn decide(&self, key: CallContextKey) -> WitnessSpecialization {
        if self.selected().binary_search(&key).is_ok() {
            WitnessSpecialization::Specialize
        } else {
            WitnessSpecialization::KeepSharedWitness
        }
    }
}

/// Maximum number of hot witness call contexts admitted into one specialization plan.
pub const WITNESS_SPECIALIZATION_BUDGET: usize = 64;

/// Receives the start-list name paired with the selected code producer.
pub trait PgoStartListTarget {
    fn set_list_name(&mut self, name: ListName);
}

/// Branded, canonical `(CodeBuilder, ListName)` pair derived from a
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
pub struct PgoKeyBundle {
    producer: blaze_ids::producer::ProducerId<blaze_ids::producer::CodeBuilder>,
    start_list: ListName,
    has_specializations: bool,
}

impl PgoKeyBundle {
    /// Derives the canonical `(CodeBuilder, ListName)` pair for `plan`.
    ///
    /// Returns `(base_producer, base_name)` **unmutated** when `plan.selected().is_empty()`.
    #[must_use]
    pub fn derive(
        base_producer: blaze_ids::producer::ProducerId<blaze_ids::producer::CodeBuilder>,
        base_name: ListName,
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
        let start_list = ListName::of(&start.finish());
        Self { producer, start_list, has_specializations: true }
    }

    /// Loads any persisted BPG3 record at `pgo_key`, plans witness specializations with the single
    /// canonical threshold/budget, and derives the matching [`PgoKeyBundle`].
    pub fn derive_for_store<'a, D: Driver>(
        lent: &Lent<D, StoreAlloc>,
        base_producer: blaze_ids::producer::ProducerId<blaze_ids::producer::CodeBuilder>,
        base_name: ListName,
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
    pub const fn producer(&self) -> blaze_ids::producer::ProducerId<blaze_ids::producer::CodeBuilder> {
        self.producer
    }

    #[must_use]
    pub const fn start_list(&self) -> &ListName {
        &self.start_list
    }

    #[must_use]
    pub const fn has_specializations(&self) -> bool {
        self.has_specializations
    }

    /// Updates the code producer and its matching start-list name together.
    pub fn apply_to(
        &self,
        builder: &mut blaze_ladder::code_records::Builder,
        today: &mut impl PgoStartListTarget,
    ) {
        builder.producer = self.producer;
        today.set_list_name(self.start_list);
    }
}

/// A BPG3 envelope with canonical, sorted context weights and an embedded BPG1 table.
pub struct PgoRecord<'a> {
    flat: &'a [u8],
    contexts: &'a [u8],
}

impl<'a> PgoRecord<'a> {
    #[must_use]
    pub const fn flat_bytes(&self) -> &'a [u8] {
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
    pub fn context_weight(&self, key: CallContextKey) -> u64 {
        self.contexts().find(|&(context, _)| context == key).map_or(0, |(_, weight)| weight)
    }
}

/// Verify the address and both profile formats before admitting a remote BPG3 record.
pub fn verify_pgo_record(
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
pub const MAX_COLD_CALL_WEIGHT: u64 = 48;

/// Weight awarded to each function promoted to opt (or crossing `TIER_UP_CALL_THRESHOLD`) during
/// one JIT run so cross-run PGO prioritizes hot functions for speculative compile and proactive
/// opt promotion.
pub const JIT_HOT_BODY_WEIGHT: u64 = 1000;

/// Minimum decayed `BPG1` body weight eligible for PGO-guided startup JIT warm-up.
pub const PGO_WARMUP_MIN_WEIGHT: u64 = 1;

/// Minimum decayed `BPG1` body weight for proactive startup Tier-1 opt promotion without
/// waiting for `TIER_UP_CALL_THRESHOLD` runtime calls.
pub const PGO_OPT_PROMOTE_THRESHOLD: u64 = 400;

/// Converts an observed per-run call count (`calls > 0`) into a bounded `BPG1` body weight:
/// - `0` -> `0` (not executed; not recorded)
/// - `1..TIER_UP_CALL_THRESHOLD` -> `min(calls, MAX_COLD_CALL_WEIGHT)` (monotonic real heat,
///   steady-state `< PGO_OPT_PROMOTE_THRESHOLD`)
/// - `>= TIER_UP_CALL_THRESHOLD` -> `JIT_HOT_BODY_WEIGHT` (`1000`)
pub fn weight_for_calls(calls: u32) -> u64 {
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
pub fn pgo_ptr_key(program_shape: ContentId) -> CasKey {
    let mut h = blaze_ids::Hasher::new(PGO_PTR_DOMAIN);
    h.id(&program_shape);
    CasKey(h.finish())
}

/// Checkout-path-free CAS pointer key for a program's persisted `BPG2` branch-entropy and
/// value-specialization sidecar profile alongside `BPG1`.
pub fn bpg2_ptr_key(program_shape: ContentId) -> CasKey {
    let mut h = blaze_ids::Hasher::new(BPG2_PTR_DOMAIN);
    h.id(&program_shape);
    CasKey(h.finish())
}

/// Why reading or persisting a `BPG1`, `BPG2`, or portable `BLZPGO01` PGO profile failed (Rule 3: never silently swallow).
#[derive(Debug)]
pub enum PgoStoreError {
    Store(LentError),
    Decode(PgoRecordError),
    Bpg2(Bpg2Error),
    Portable(&'static str),
    Fs(FsError),
}

/// Human-readable label for a [`PortablePgoError`] (zero `core::fmt`).
pub const fn portable_pgo_error_label(err: PortablePgoError) -> &'static str {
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
pub fn load_pgo<'m, D: Driver>(
    lent: &'m Lent<D, StoreAlloc>,
    ptr_key: &CasKey,
) -> Result<Option<(CasKey, &'m [u8])>, PgoStoreError> {
    Ok(load_pgo_record(lent, ptr_key)?.map(|(key, profile)| (key, profile.flat)))
}

pub fn load_pgo_record<'m, D: Driver>(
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
pub fn load_bpg2<'m, D: Driver>(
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
pub fn load_bpg2_profile<'a, D: Driver>(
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
pub fn merge_bpg2_profiles<'a>(
    existing_bpg2: Option<&[u8]>,
    fresh_branches: &[BranchEntropyEntry],
    fresh_values: &[ValueProfileEntry],
    alloc: Alloc<'a>,
) -> Result<Vec<u8, Alloc<'a>>, PgoStoreError> {
    let release = move |profile: Bpg2Profile| profile.drop_with(alloc);
    let fresh: LinearGuard<Bpg2Profile, _> =
        LinearGuard::new(Bpg2Profile::new_in(fresh_branches, fresh_values, alloc), release);
    // Construction and decay both signal allocation failure with an empty profile.
    // Coalescing always keeps at least one row from nonempty fresh observations.
    let has_fresh = !fresh_branches.is_empty() || !fresh_values.is_empty();
    if has_fresh && fresh.branches().is_empty() && fresh.values().is_empty() {
        return Err(PgoStoreError::Portable("BPG2 fresh profile allocation failed"));
    }
    let merged: LinearGuard<Bpg2Profile, _> = match existing_bpg2 {
        Some(bytes) => {
            let prev: LinearGuard<Bpg2Profile, _> = LinearGuard::new(
                Bpg2Profile::decode_bytes(bytes, alloc).map_err(PgoStoreError::Bpg2)?,
                release,
            );
            let merged = LinearGuard::new(
                prev.merge_decayed(&fresh, PGO_DECAY_NUM, PGO_DECAY_DEN, alloc),
                release,
            );
            if merged.branches().is_empty() && merged.values().is_empty() {
                // An old counter survives exactly when its decayed value rounds down to at least one.
                let minimum = PGO_DECAY_DEN.div_ceil(PGO_DECAY_NUM);
                if has_fresh
                    || prev.branches().iter().any(|e| e.taken >= minimum || e.not_taken >= minimum)
                    || prev.values().iter().any(|e| e.total >= minimum)
                {
                    return Err(PgoStoreError::Portable("BPG2 merged profile size or allocation failed"));
                }
            }
            merged
        }
        None => fresh,
    };
    let encoded = merged.encode_bytes(alloc);
    // Even a profile with no rows has a header and a digest.
    if encoded.len() < 16 + 32 {
        return Err(PgoStoreError::Bpg2(Bpg2Error::TooShort));
    }
    Ok(encoded)
}

/// Merges and persists `BPG2` branch-entropy / value-specialization telemetry into CAS under
/// `ptr_key` (sidecar alongside `BPG1`), returning `Some((ptr_key, rec_key))` for GC rooting.
/// Refuses corrupt prior `BPG2` bytes loudly (Rule 3).
pub fn save_bpg2<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    ptr_key: &CasKey,
    branches: &[BranchEntropyEntry],
    values: &[ValueProfileEntry],
    alloc: Alloc<'_>,
) -> Result<Option<(CasKey, CasKey)>, PgoStoreError> {
    if branches.is_empty() && values.is_empty() {
        return Ok(None);
    }
    let existing = addressed_bpg2(lent, ptr_key)?.map(|(_, bytes)| bytes);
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
pub fn resolve_bpg1_with_stale<'a>(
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
pub fn merge_jit_call_counts<'a>(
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
    entries.sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    entries
}

/// Decodes `bpg1_bytes` into a deterministically ordered list of `(symbol, weight)` entries
/// with `weight >= PGO_WARMUP_MIN_WEIGHT`, sorted descending by weight with lexicographic symbol
/// tie-breaking. Refuses corrupt `BPG1` records (Rule 3).
pub fn pgo_body_entries_in<'a>(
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
pub fn hot_symbols_in<'a>(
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
pub fn record_jit_pgo_call_counts<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    ptr_key: &CasKey,
    call_counts: &[([u8; 32], u32)],
    hot_symbols: &[[u8; 32]],
    alloc: Alloc<'_>,
) -> Result<Option<(CasKey, CasKey)>, PgoStoreError> {
    record_jit_pgo_observations(lent, ptr_key, call_counts, hot_symbols, &[], alloc)
}

pub fn record_jit_pgo_observations<D: Driver>(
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

pub fn encode_bpg3_from_sketches<'a>(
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

pub fn record_jit_pgo_sketches<D: Driver>(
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
    for rows in adjacent_runs(contexts.as_slice(), |a, b| a.0 == b.0) {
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
pub const fn portable_body_key(
    symbol: [u8; 32],
    cfg_shape_digest: [u8; 32],
) -> PortableBodyKey {
    PortableBodyKey { item_body_digest: symbol, cfg_shape_digest }
}

/// Builds a canonical local-run [`PortablePgo`] observation lattice from real JIT call counts and
/// promoted hot symbols (Rule 11, zero `core::fmt`, zero `as` casts).
pub fn build_local_portable_pgo<'id>(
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
pub fn merge_portable_pgo_bytes<'a, 'id>(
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
pub fn project_blzpgo_body_weights<'a>(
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
pub fn project_blzpgo_body_weights_stale<'a>(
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
pub fn merge_bpg1_with_blzpgo<'a>(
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
    if table.body_entries().len() > MAX_PGO_BODIES
        || table.identity_entries().len() > MAX_PGO_IDENTITIES
    {
        return Err(PgoStoreError::Decode(PgoRecordError::LimitExceeded));
    }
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
pub fn load_external_blzpgo<'f>(
    cx: &Cx,
    fs: &Fs,
    raw_path: &str,
    frame: &'f Frame,
) -> Result<(Bytes<'f>, [u8; 32]), FixedString<256>> {
    let err_msg = |label: &str| {
        let mut msg = FixedString::<256>::new();
        let _ = msg.str("--pgo-profile `").str(raw_path).str("`: ").str(label);
        msg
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
pub fn load_home_blzpgo<'f>(
    cx: &Cx,
    fs: &Fs,
    home_root: HomeRoot<'_>,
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
pub fn export_home_blzpgo(
    cx: &Cx,
    fs: &Fs,
    home_root: HomeRoot<'_>,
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
mod tests;
#[cfg(test)]
mod sketch_tests;
