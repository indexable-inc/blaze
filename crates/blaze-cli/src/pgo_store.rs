//! Persisted cross-run `BPG1` PGO profile storage in the CAS store (Rule 86, Rule 30).
//!
//! Unifies primary slot-based JIT + persisted PGO execution (`blaze run`, `blaze test`, and
//! `blaze build --jit`) with opt-in experimental standalone AOT export (`blaze build --aot-experimental`):
//! - Every JIT run merges its executed function symbols into a content-addressed `BPG1` record
//!   under `pgo_ptr_key(program_shape)` using exponential decay (`7/8`), keeping both the pointer
//!   and record rooted under the program's CAS root.
//! - `blaze build --aot-experimental` loads the persisted `BPG1` record under that same
//!   checkout-path-free key and hands it to `export_lto::optimize_export_all_par_with_calls` (as
//!   `ExportLtoOpts::pgo_bytes`).

use core::fmt;

use blaze_cas::Key as CasKey;
use blaze_cas::plain::{Lent, LentError, Namespace};
use blaze_core::Driver;
use blaze_hash::ByHash;
use blaze_ids::ContentId;
use blaze_keyed::kind::ReservedTag;
use blaze_lir::body::BodyId;
use blaze_lir::pgo::{BodyWeight, PgoRecordError, PgoSiteTable};
use blaze_own::{AVec, Alloc, Vec};

use crate::store::plain_place::StoreAlloc;

const PGO_PTR_DOMAIN: &str = "blaze-cli pgo profile ptr 3";
const PGO_REC_DOMAIN: &str = "blaze-cli pgo profile rec 3";

/// Maximum per-run body weight awarded to a cold function whose observed call count stayed below
/// `TIER_UP_CALL_THRESHOLD`: its `7/8` exponential-decay steady-state fixed point
/// (`48 / (1/8) = 384`, integer floor `377`) stays strictly below `PGO_SOTA_PROMOTE_THRESHOLD = 400`
/// so cold functions never creep into proactive SOTA promotion across repeated runs, while hotter
/// cold functions still rank strictly above colder ones.
pub(crate) const MAX_COLD_CALL_WEIGHT: u64 = 48;

/// Weight awarded to each function promoted to SOTA (or crossing `TIER_UP_CALL_THRESHOLD`) during
/// one JIT run so cross-run PGO prioritizes hot functions for speculative compile and proactive
/// SOTA promotion.
pub(crate) const JIT_HOT_BODY_WEIGHT: u64 = 1000;

/// Minimum decayed `BPG1` body weight eligible for PGO-guided startup JIT warm-up.
pub(crate) const PGO_WARMUP_MIN_WEIGHT: u64 = 1;

/// Minimum decayed `BPG1` body weight for proactive startup Tier-1 SOTA promotion without
/// waiting for `TIER_UP_CALL_THRESHOLD` runtime calls.
pub(crate) const PGO_SOTA_PROMOTE_THRESHOLD: u64 = 400;

/// Converts an observed per-run call count (`calls > 0`) into a bounded `BPG1` body weight:
/// - `0` -> `0` (not executed; not recorded)
/// - `1..TIER_UP_CALL_THRESHOLD` -> `min(calls, MAX_COLD_CALL_WEIGHT)` (monotonic real heat,
///   steady-state `< PGO_SOTA_PROMOTE_THRESHOLD`)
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

/// Checkout-path-free CAS pointer key for a program's persisted `BPG1` PGO profile.
pub(crate) fn pgo_ptr_key(program_shape: ContentId) -> CasKey {
    let mut h = blaze_ids::Hasher::new(PGO_PTR_DOMAIN);
    h.id(&program_shape);
    CasKey(h.finish())
}

/// Why reading or persisting a `BPG1` PGO profile failed (Rule 3: never silently swallow).
#[derive(Debug)]
pub(crate) enum PgoStoreError {
    Store(LentError),
    Decode(PgoRecordError),
}

impl fmt::Display for PgoStoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PgoStoreError::Store(why) => write!(f, "persisted PGO profile store error: {why}"),
            PgoStoreError::Decode(why) => write!(f, "persisted BPG1 PGO record refused: {why}"),
        }
    }
}

impl core::error::Error for PgoStoreError {}

/// Loads the persisted `BPG1` PGO record bytes (and its record key, for GC rooting) pointed to by
/// `ptr_key`, returning `Ok(None)` when no profile has been recorded yet or its target expired.
pub(crate) fn load_pgo<'m, D: Driver>(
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
    Ok(Some((rec_key, held.bytes)))
}

/// Sans-IO merge of real observed per-run call counts (`call_counts`: `(symbol, calls)` where
/// `calls > 0`) and hot/SOTA-promoted symbols (`JIT_HOT_BODY_WEIGHT`) onto an optional prior
/// `BPG1` record using `7/8` exponential decay, returning canonical sealed `BPG1` bytes.
pub(crate) fn merge_jit_call_counts<'a>(
    existing_bpg1: Option<&[u8]>,
    call_counts: &[([u8; 32], u32)],
    hot_symbols: &[[u8; 32]],
    alloc: Alloc<'a>,
) -> Result<Vec<u8, Alloc<'a>>, PgoRecordError> {
    let mut weights: ByHash<[u8; 32], u64, Alloc<'a>> = ByHash::new_in(alloc);
    for &(sym, calls) in call_counts {
        let w = weight_for_calls(calls);
        if w == 0 {
            continue;
        }
        let prev = weights.get(&sym).copied().unwrap_or(0);
        if w > prev {
            weights.insert(sym, w);
        }
    }
    for &sym in hot_symbols {
        weights.insert(sym, JIT_HOT_BODY_WEIGHT);
    }
    let mut bodies = Vec::with_capacity_in(weights.len(), alloc);
    for (&sym, &weight) in weights.iter() {
        bodies.push(BodyWeight { body: BodyId(sym), weight });
    }
    let fresh = PgoSiteTable::new_in(&[], bodies.as_slice(), 1, alloc);
    let merged = match existing_bpg1 {
        Some(bytes) => {
            let prev = PgoSiteTable::decode(bytes, alloc)?;
            prev.merge_decayed(&fresh, PGO_DECAY_NUM, PGO_DECAY_DEN, alloc)
        }
        None => fresh,
    };
    Ok(merged.encode(alloc))
}

/// Decodes `bpg1_bytes` into a deterministically ordered list of `(symbol, weight)` entries
/// with `weight >= PGO_WARMUP_MIN_WEIGHT`, sorted descending by weight with lexicographic symbol
/// tie-breaking. Refuses corrupt `BPG1` records (Rule 3).
pub(crate) fn pgo_body_entries_in<'a>(
    bpg1_bytes: &[u8],
    alloc: Alloc<'a>,
) -> Result<AVec<'a, ([u8; 32], u64)>, PgoRecordError> {
    let table = PgoSiteTable::decode(bpg1_bytes, alloc)?;
    let mut entries: AVec<'a, ([u8; 32], u64)> = Vec::new_in(alloc);
    for entry in table.body_entries() {
        if entry.weight >= PGO_WARMUP_MIN_WEIGHT {
            entries.push((entry.body.0, entry.weight));
        }
    }
    entries.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    Ok(entries)
}

/// Decodes `bpg1_bytes` into an O(1) `symbol -> weight` map in `alloc` for startup PGO-weighted
/// speculative scheduling and proactive SOTA promotion (`weight >= PGO_SOTA_PROMOTE_THRESHOLD`).
pub(crate) fn hot_symbols_in<'a>(
    bpg1_bytes: &[u8],
    alloc: Alloc<'a>,
) -> Result<ByHash<[u8; 32], u64, Alloc<'a>>, PgoRecordError> {
    let entries = pgo_body_entries_in(bpg1_bytes, alloc)?;
    let mut map: ByHash<[u8; 32], u64, Alloc<'a>> = ByHash::new_in(alloc);
    for (sym, weight) in entries {
        map.insert(sym, weight);
    }
    Ok(map)
}

/// Records real observed per-slot call counts (`call_counts`) and hot/SOTA-promoted symbols
/// (`JIT_HOT_BODY_WEIGHT`) from a finished JIT run into the program's persisted `BPG1` CAS
/// profile, returning `Some((ptr_key, rec_key))` so the caller roots both under `keep_program`.
pub(crate) fn record_jit_pgo_call_counts<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    ptr_key: &CasKey,
    call_counts: &[([u8; 32], u32)],
    hot_symbols: &[[u8; 32]],
    alloc: Alloc<'_>,
) -> Result<Option<(CasKey, CasKey)>, PgoStoreError> {
    let any_positive = call_counts.iter().any(|&(_, calls)| calls > 0);
    if !any_positive && hot_symbols.is_empty() {
        return Ok(None);
    }
    let existing = load_pgo(lent, ptr_key)?.map(|(_, bytes)| bytes);
    let encoded = merge_jit_call_counts(existing, call_counts, hot_symbols, alloc)
        .map_err(PgoStoreError::Decode)?;
    let rec_key = CasKey(ContentId::of(PGO_REC_DOMAIN, encoded.as_slice()));
    let tag = ReservedTag::Drive.tag();
    // A failed read of the pointer is the store's error, not "points elsewhere". A pointer whose
    // target compaction let go is pointed again below, over the record put anew.
    let current = match lent.pointed(tag, ptr_key) {
        Ok(current) => current,
        Err(blaze_cas::plain::LentError::TargetGone { .. }) => None,
        Err(why) => return Err(PgoStoreError::Store(why)),
    };
    if current != Some(rec_key) {
        lent.put(&rec_key, Namespace::LOCAL, tag, encoded.as_slice()).map_err(PgoStoreError::Store)?;
        lent.point(tag, ptr_key, &rec_key).map_err(PgoStoreError::Store)?;
    }
    Ok(Some((*ptr_key, rec_key)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_cas::plain::{Liveness, Settings as StoreSettings};
    use blaze_core::FileName;
    use blaze_core::sim::{Faults, Sim};
    use crate::store::plain_place::{Facts, config, open};

    #[test]
    fn pgo_store_persists_decays_and_refuses_corrupt_bpg1() {
        let alloc = blaze_own::testing::heap().alloc();
        let sim = Sim::new(42, Faults::default());
        let mut cfg = config(FileName::new("store").expect("dir"), &StoreSettings::default(), Facts { boot: Some(1), nonce: 1 }, alloc);
        cfg.liveness = Liveness::Reached;
        let lent = open(sim, cfg, alloc).expect("open store");

        let shape = ContentId::of("pgo test shape", b"hello");
        let ptr = pgo_ptr_key(shape);
        assert!(load_pgo(&lent, &ptr).expect("empty").is_none());

        let sym_a = [0xAA; 32];
        let sym_b = [0xBB; 32];
        let (p1, r1) = record_jit_pgo_call_counts(&lent, &ptr, &[(sym_a, 25)], &[], alloc)
            .expect("write 1")
            .expect("some");
        assert_eq!(p1, ptr);
        let (loaded_r1, bytes1) = load_pgo(&lent, &ptr).expect("load 1").expect("present");
        assert_eq!(loaded_r1, r1);
        let t1 = PgoSiteTable::decode(bytes1, alloc).expect("decode 1");
        assert_eq!(t1.body_weight(BodyId(sym_a)), 25);
        assert_eq!(t1.body_weight(BodyId(sym_b)), 0);

        // Second run executes sym_a (25 calls) and sym_b (10 calls):
        // sym_a decays (25 * 7 / 8 = 21) + 25 = 46, sym_b = 10.
        let (_, r2) = record_jit_pgo_call_counts(&lent, &ptr, &[(sym_a, 25), (sym_b, 10)], &[], alloc)
            .expect("write 2")
            .expect("some");
        assert_ne!(r2, r1);
        let (_, bytes2) = load_pgo(&lent, &ptr).expect("load 2").expect("present");
        let t2 = PgoSiteTable::decode(bytes2, alloc).expect("decode 2");
        assert!(t2.body_weight(BodyId(sym_a)) > t2.body_weight(BodyId(sym_b)));
        assert_eq!(t2.body_weight(BodyId(sym_b)), 10);

        // Zero-call symbols are never recorded.
        let zero_only = record_jit_pgo_call_counts(&lent, &ptr, &[(sym_b, 0)], &[], alloc).expect("zero");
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
        let lent = open(sim, cfg, alloc).expect("open store");

        let shape = ContentId::of("pgo weighted shape", b"weighted");
        let ptr = pgo_ptr_key(shape);
        let cold_low = [0x10; 32];
        let cold_high = [0x11; 32];
        let hot_sym = [0x22; 32];

        // Real call counts rank hotter cold functions strictly above colder ones, and hot_sym >= 400.
        let (_, rec1) = record_jit_pgo_call_counts(
            &lent,
            &ptr,
            &[(cold_low, 3), (cold_high, 40), (hot_sym, 64)],
            &[hot_sym],
            alloc,
        )
        .expect("write weighted")
        .expect("some");
        let (loaded_rec, bytes1) = load_pgo(&lent, &ptr).expect("load").expect("present");
        assert_eq!(loaded_rec, rec1);

        let weights = hot_symbols_in(bytes1, alloc).expect("hot_symbols_in");
        assert_eq!(weights.get(&cold_low).copied(), Some(3));
        assert_eq!(weights.get(&cold_high).copied(), Some(40));
        assert_eq!(weights.get(&hot_sym).copied(), Some(JIT_HOT_BODY_WEIGHT));
        assert!(weights.get(&cold_high).copied().unwrap_or(0) > weights.get(&cold_low).copied().unwrap_or(0));
        assert!(weights.get(&hot_sym).copied().unwrap_or(0) >= PGO_SOTA_PROMOTE_THRESHOLD);
        assert!(weights.get(&cold_high).copied().unwrap_or(0) < PGO_SOTA_PROMOTE_THRESHOLD);

        // Second run executes cold_high (40 calls) only: hot_sym decays 1000 * 7 / 8 = 875 (still >= 400),
        // cold_high decays 40 * 7 / 8 + 40 = 75.
        let _ = record_jit_pgo_call_counts(&lent, &ptr, &[(cold_high, 40)], &[], alloc).expect("write 2");
        let (_, bytes2) = load_pgo(&lent, &ptr).expect("load 2").expect("present");
        let weights2 = hot_symbols_in(bytes2, alloc).expect("hot_symbols_in 2");
        assert_eq!(weights2.get(&hot_sym).copied(), Some(875));
        assert_eq!(weights2.get(&cold_high).copied(), Some(75));

        // Corrupt bytes refused by `hot_symbols_in`.
        assert!(hot_symbols_in(&bytes2[..bytes2.len() - 1], alloc).is_err());
    }

    #[test]
    fn cold_executed_weight_never_reaches_sota_promote_threshold_after_50_runs() {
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
                cold_w < PGO_SOTA_PROMOTE_THRESHOLD,
                "run {run}: cold executed weight {cold_w} must stay strictly below PGO_SOTA_PROMOTE_THRESHOLD ({PGO_SOTA_PROMOTE_THRESHOLD})"
            );
            assert!(
                cold_w <= 384,
                "run {run}: cold executed weight {cold_w} must stay bounded by steady-state ceiling 384"
            );
            if run <= 7 {
                assert!(
                    hot_w >= PGO_SOTA_PROMOTE_THRESHOLD,
                    "run {run}: hot weight {hot_w} must stay >= PGO_SOTA_PROMOTE_THRESHOLD across 7 runs"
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
}
