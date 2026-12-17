use blaze_bpg2::{Bpg2Error, BranchEntropyEntry, ValueProfileEntry};
use blaze_cas::Key as CasKey;
use blaze_cas::plain::{Driven, Lent, Liveness, LockStep, Namespace, PlainConfig, Settings, Visibility};
use blaze_cli_core::list_name::ListName;
use blaze_cli_core::store_consts::StoreAlloc;
use blaze_core::FileName;
use blaze_core::sim::{Faults, Sim};
use blaze_ids::ContentId;
use blaze_keyed::kind::ReservedTag;
use blaze_lir::body::BodyId;
use blaze_lir::pgo::{BodyIdentity, BodyWeight, PgoRecordError, PgoSiteTable, StaleMatchPolicy};
use blaze_lir::portable_pgo::{
    BodyObservation, PgoSourceBucket, PortablePgo, SourceBucketWeights, StaleBodyQuery, encode_blzpgo,
};
use blaze_own::{BrandedAlloc, LinearGuard, Vec};

use crate::guard::DEFAULT_GUARD_LAMBDA_MILLI;
use crate::sketch::CONTEXT_SKETCH_CAP;
use super::{
    BPG2_REC_DOMAIN, CallContextKey, JIT_HOT_BODY_WEIGHT, PGO_HEADER_BYTES, PGO_OPT_PROMOTE_THRESHOLD,
    PGO_REC_DOMAIN, PGO_WARMUP_MIN_WEIGHT, PgoKeyBundle, PgoRecord, PgoStoreError,
    WITNESS_SPECIALIZATION_BUDGET, WitnessSpecialization, WitnessSpecializationPlanner,
    bpg2_ptr_key, build_local_portable_pgo, encode_pgo_record, hot_symbols_in, load_bpg2,
    load_bpg2_profile, load_pgo, load_pgo_record, merge_bpg1_with_blzpgo, merge_bpg2_profiles,
    merge_jit_call_counts, merge_portable_pgo_bytes, pgo_body_entries_in, pgo_ptr_key,
    portable_body_key, project_blzpgo_body_weights, project_blzpgo_body_weights_stale,
    record_jit_pgo_call_counts, record_jit_pgo_observations, resolve_bpg1_with_stale, save_bpg2,
    verify_pgo_record,
};

pub(super) fn open_store(seed: u64, alloc: StoreAlloc) -> Lent<Sim, StoreAlloc> {
    let Some(dir) = FileName::new("store") else { panic!("invalid test store directory") };
    let settings = Settings::default();
    let cfg = PlainConfig {
        dir,
        tags: 1 << 50,
        cap_bytes: settings.cap_bytes(),
        boot: 1,
        nonce: seed,
        durable: settings.durable,
        machine: PlainConfig::empty_machine(alloc),
        writes: settings.writes(alloc),
        reads: settings.reads(alloc),
        liveness: Liveness::Reached,
        lock_step: LockStep::Backoff,
    };
    let sim = Sim::new(seed, Faults::default());
    let store = must_ok(Driven::with(sim, "/".as_ref(), cfg, alloc), "open simulated store");
    // Reads in the same run must see freshly published profiles before commit.
    Lent::with_visibility(store, alloc, Visibility::InArena {
        shared: blaze_mem::Kept(blaze_mem::Tag::Store),
    })
}

fn must_load<T, E>(#[blaze::consumes] result: Result<Option<T>, E>, message: &str) -> T {
    let Some(value) = must_ok(result, message) else { panic!("{message} returned no record") };
    value
}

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
    let lent = open_store(45, alloc);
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
    must_load(record_jit_pgo_observations(
        &lent, &profiled, &counts, &hot_symbols, &[(hot, 800), (cold, 1), (also_hot, 700)], alloc,
    ), "record context weights");
    must_load(record_jit_pgo_call_counts(&lent, &control, &counts, &hot_symbols, alloc), "record control");
    let (_, profile) = must_load(load_pgo_record(&lent, &profiled), "load profile");
    let (_, control_profile) = must_load(load_pgo_record(&lent, &control), "load control");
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
        crate::guard::guard_competitive_ratio_bound_milli(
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
    let lent = open_store(44, alloc);
    let ptr = pgo_ptr_key(ContentId::of("pgo context test", b"program"));
    let key = CallContextKey {
        caller_body_digest: ContentId([1; 32]),
        callee_body_digest: ContentId([2; 32]),
        type_arg_shape_digest: ContentId([3; 32]),
    };
    let other_caller = CallContextKey { caller_body_digest: ContentId([4; 32]), ..key };
    let (_, record) = must_load(
        record_jit_pgo_observations(&lent, &ptr, &[([2; 32], 25)], &[], &[(key, 800)], alloc),
        "persist observations"
    );
    let (_, profile) = must_load(load_pgo_record(&lent, &ptr), "load profile");
    assert_eq!(profile.context_weight(key), 800);
    assert_eq!(profile.context_weight(other_caller), 0);
    let flat = must_ok(PgoSiteTable::decode(profile.flat, alloc), "flat profile");
    assert_eq!(flat.body_weight(BodyId([2; 32])), 25);

    let (_, next) = must_load(
        record_jit_pgo_call_counts(&lent, &ptr, &[([2; 32], 1)], &[], alloc),
        "decay observations"
    );
    assert_ne!(record, next);
    let (_, profile) = must_load(load_pgo_record(&lent, &ptr), "load decayed");
    assert_eq!(profile.context_weight(key), 700);
    let bytes = must_load(lent.get(&next), "read record").bytes;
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
    let lent = open_store(42, alloc);

    let shape = ContentId::of("pgo test shape", b"hello");
    let ptr = pgo_ptr_key(shape);
    assert!(must_ok(load_pgo(&lent, &ptr), "empty").is_none());

    let sym_a = [0xAA; 32];
    let sym_b = [0xBB; 32];
    let (p1, r1) = must_load(record_jit_pgo_call_counts(&lent, &ptr, &[(sym_a, 25)], &[], alloc), "write 1");
    assert_eq!(p1, ptr);
    let (loaded_r1, bytes1) = must_load(load_pgo(&lent, &ptr), "load 1");
    assert_eq!(loaded_r1, r1);
    let t1 = must_ok(PgoSiteTable::decode(bytes1, alloc), "decode 1");
    assert_eq!(t1.body_weight(BodyId(sym_a)), 25);
    assert_eq!(t1.body_weight(BodyId(sym_b)), 0);

    // Second run executes sym_a (25 calls) and sym_b (10 calls):
    // sym_a decays (25 * 7 / 8 = 21) + 25 = 46, sym_b = 10.
    let (_, r2) = must_load(record_jit_pgo_call_counts(&lent, &ptr, &[(sym_a, 25), (sym_b, 10)], &[], alloc), "write 2");
    assert_ne!(r2, r1);
    let (_, bytes2) = must_load(load_pgo(&lent, &ptr), "load 2");
    let t2 = must_ok(PgoSiteTable::decode(bytes2, alloc), "decode 2");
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
    let alloc = blaze_own::testing::heap().alloc();
    let lent = open_store(77, alloc);

    let shape = ContentId::of("pgo weighted shape", b"weighted");
    let ptr = pgo_ptr_key(shape);
    let cold_low = [0x10; 32];
    let cold_high = [0x11; 32];
    let hot_sym = [0x22; 32];

    // Real call counts rank hotter cold functions strictly above colder ones, and hot_sym >= 400.
    let (_, rec1) = must_load(
        record_jit_pgo_call_counts(
            &lent,
            &ptr,
            &[(cold_low, 3), (cold_high, 40), (hot_sym, 64)],
            &[hot_sym],
            alloc,
        ),
        "write weighted"
    );
    let (loaded_rec, bytes1) = must_load(load_pgo(&lent, &ptr), "load");
    assert_eq!(loaded_rec, rec1);

    let weights = must_ok(hot_symbols_in(bytes1, alloc), "hot_symbols_in");
    assert_eq!(weights.get(&cold_low).copied(), Some(3));
    assert_eq!(weights.get(&cold_high).copied(), Some(40));
    assert_eq!(weights.get(&hot_sym).copied(), Some(JIT_HOT_BODY_WEIGHT));
    assert!(weights.get(&cold_high).copied().unwrap_or(0) > weights.get(&cold_low).copied().unwrap_or(0));
    assert!(weights.get(&hot_sym).copied().unwrap_or(0) >= PGO_OPT_PROMOTE_THRESHOLD);
    assert!(weights.get(&cold_high).copied().unwrap_or(0) < PGO_OPT_PROMOTE_THRESHOLD);

    // Second run executes cold_high (40 calls) only: hot_sym decays 1000 * 7 / 8 = 875 (still >= 400),
    // cold_high decays 40 * 7 / 8 + 40 = 75.
    let _ = must_ok(record_jit_pgo_call_counts(&lent, &ptr, &[(cold_high, 40)], &[], alloc), "write 2");
    let (_, bytes2) = must_load(load_pgo(&lent, &ptr), "load 2");
    let weights2 = must_ok(hot_symbols_in(bytes2, alloc), "hot_symbols_in 2");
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
    let mut bpg1 = must_ok(merge_jit_call_counts(
        None,
        &[(cold_sym, sub_threshold_calls), (hot_sym, blaze_launch::wire::tier_up::TIER_UP_CALL_THRESHOLD)],
        &[hot_sym],
        alloc,
    ), "run 1");

    // Runs 2..=50: cold_sym executes at `threshold - 1` every run (`hot_sym` decays).
    for run in 2..=50usize {
        bpg1 = must_ok(merge_jit_call_counts(Some(bpg1.as_slice()), &[(cold_sym, sub_threshold_calls)], &[], alloc), "merge");
        let weights = must_ok(hot_symbols_in(bpg1.as_slice(), alloc), "decode");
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

    let entries = must_ok(pgo_body_entries_in(encoded.as_slice(), alloc), "decode valid BPG1");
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
        let map = must_ok(hot_symbols_in(bpg1.as_slice(), alloc), "decode merged bpg1");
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
    let lent = open_store(91, alloc);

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

    let (p1, r1) = must_load(save_bpg2(&lent, &ptr, &br1, &val1, alloc), "save bpg2 1");
    assert_eq!(p1, ptr);

    let (loaded_r1, bytes1_ref) =
        must_load(load_bpg2(&lent, &ptr, alloc), "load bpg2 1");
    assert_eq!(loaded_r1, r1);
    let mut bytes1 = Vec::with_capacity_in(bytes1_ref.len(), alloc);
    bytes1.extend_from_slice(bytes1_ref);
    let (_, prof1) =
        must_load(load_bpg2_profile(&lent, &ptr, alloc), "load bpg2 profile 1");
    let Some(entry1) = prof1.branch_policy(body_a, 5) else { panic!("missing branch entry") };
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
    let (_, r2) = must_load(save_bpg2(&lent, &ptr, &br2, &[], alloc), "save bpg2 2");
    assert_ne!(r2, r1);
    let (_, prof2) =
        must_load(load_bpg2_profile(&lent, &ptr, alloc), "load bpg2 profile 2");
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
        let (resolved_bpg1, bpg1_stats) = must_ok(resolve_bpg1_with_stale(
            bpg1.as_slice(),
            &[BodyIdentity {
                body: BodyId(body_foo_edited),
                item_path_hash: sym_foo,
                cfg_shape_digest: shape_foo,
            }],
            StaleMatchPolicy::DEFAULT,
            alloc,
        ), "resolve bpg1 stale");
        assert_eq!(bpg1_stats.stale_shape_hits, 1);
        let map = must_ok(hot_symbols_in(resolved_bpg1.as_slice(), alloc), "hot_symbols_in");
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
    let base_name = ListName::of(&ContentId([0x77; 32]));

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
    let encoded = must_ok(with alloc = alloc {
        encode_pgo_record(b"", None, &[(ctx, PGO_OPT_PROMOTE_THRESHOLD + 50)])
    }, "encode bpg3");
    let rec_key = CasKey(ContentId::of(PGO_REC_DOMAIN, encoded.as_slice()));
    let rec = must_ok(PgoRecord::verify(rec_key, encoded.as_slice()), "verify bpg3");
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

