//! Byte budget, soft/hard watermark hysteresis, and root-level LRU eviction proven on the
//! deterministic simulation (rules 43 and 64):
//!
//! 1. Under the high watermark (85% of budget), nothing is evicted early, and after eviction
//!    down toward the low watermark (75%), growth between 75% and 85% triggers no eviction
//!    (hysteresis).
//! 2. Over budget, oldest-touched roots are evicted first (using their existing expiry and
//!    generation timestamps, zero per-read writes), while roots touched by the current
//!    command, permanent (`NEVER`) roots, and roots under active leases are never evicted, and
//!    the active (newest) toolchain root (`tool.*`) is preserved last (after answers, programs,
//!    and older toolchains).
//! 3. Concurrent lock-free readers keep reading their mapped generation cleanly throughout
//!    root-LRU eviction and sweeping; concurrent writers that reuse records from an evicted
//!    root carry them forward with zero holed roots; power cuts at every completion step of an
//!    evicting wave preserve every surviving root byte-for-byte.
//! 4. A root and the roots named `<it>.<part>` are one FATE GROUP (core.rs `fate_head`):
//!    eviction takes a group whole, ranked by its newest member, and its members expire with
//!    it, so a head rewritten by every save never outlives a member only renewed in place
//!    (`an_evicted_group_goes_whole_and_its_head_never_dangles`).
//! 5. Controls plant one bug each (`LruEvictsNewest`, `LruEvictsTouched`,
//!    `LruEvictsToolchainFirst`, `CarrySkipped`, `FateSplit`) and prove the oracle catches
//!    every one.

use core::time::Duration;

use blaze_core::{
    Driver, FileName,
    sim::{Faults, Sim},
    wait::Deadline,
};
use blaze_data::Cursor;
use blaze_hash::{BuildKeyHasher, Map, MapOpts};
use blaze_ids::ContentId;
use blaze_keyed::kind::{Namespace, Tag};
use blaze_mem::Frame;
use blaze_own::FixedVec;

use super::{
    Driven,
    core::{
        DEFAULT_MAX_STORE_BYTES, GRACE_NS, LEASE_NS, Liveness, Plain, PlainConfig, Plant, ROOT_LIFE_NS, TAGS, WATERMARK_HIGH_PCT, WATERMARK_LOW_PCT, watermark_bytes,
    },
    settings::Settings,
    test_root,
};
use crate::{Key, must_err, must_ok, must_some};

const TAG: Tag = Tag(1);
const HOUR: Duration = Duration::from_secs(60 * 60);
const MINUTE: Duration = Duration::from_secs(60);

fn dir() -> FileName {
    must_some(FileName::new("plain"), "a name")
}

fn cfg(n: u64, boot: u64, cap_bytes: u64, durable: bool, root: &Frame) -> PlainConfig<&Frame> {
    let settings = Settings::default();
    PlainConfig {
        dir: dir(),
        tags: (n + 1) * TAGS,
        cap_bytes,
        boot,
        nonce: 7000 + n,
        durable,
        machine: PlainConfig::empty_machine(root),
        writes: settings.writes(root),
        reads: settings.reads(root),
        liveness: Liveness::Reached,
        lock_step: crate::plain::LockStep::Backoff,
    }
}

fn key(n: u32) -> Key {
    Key(ContentId::of("plain budget test key", &n.to_le_bytes()))
}

/// Deterministic payload of `size` bytes uniquely keyed by `n`.
fn value(n: u32, size: usize, root: &Frame) -> &[u8] {
    let start = n.to_le_bytes()[0].wrapping_mul(31);
    root.alloc_slice_fill_with(size, |i| start.wrapping_add(i.to_le_bytes()[0]))
}

/// Drives one store to `ready()` on `sim`.
fn settle(sim: &mut Sim, store: &mut Plain<&Frame>, effects: &mut super::core::EffectList) {
    let mut done = core::default::Default::default();
    for _ in 0..100_000u32 {
        if !effects.is_empty() {
            sim.submit(effects);
        }
        if store.ready() && effects.is_empty() && sim.in_flight() == 0 {
            return;
        }
        let now = sim.now();
        sim.poll(&mut done, Deadline::after(now, Duration::from_secs(3600)));
        let wall = sim.wall_ns();
        for c in done.drain(..) {
            if store.owns(c.tag) {
                store.complete(c, wall, effects);
            }
        }
        if store.broken().is_some() {
            return;
        }
    }
    panic!("store did not settle (phase: {})", store.what());
}

fn open_whole<'f>(sim: &mut Sim, n: u64, boot: u64, cap_bytes: u64, durable: bool, plant: Plant, root: &'f Frame) -> Plain<&'f Frame> {
    let mut store = Plain::planted(cfg(n, boot, cap_bytes, durable, root), root, plant);
    let mut effects = core::default::Default::default();
    store.open_whole(&mut effects);
    settle(sim, &mut store, &mut effects);
    assert!(store.broken().is_none(), "open failed: {:?}", store.broken());
    store.handed();
    store
}

fn commit_ok(sim: &mut Sim, store: &mut Plain<&Frame>) {
    let mut effects = core::default::Default::default();
    let wall = sim.wall_ns();
    must_ok(store.commit(&[], wall, &mut effects), "commit starts");
    settle(sim, store, &mut effects);
    assert!(store.broken().is_none(), "commit broke: {:?}", store.broken());
    match store.take_committed() {
        Some(Ok(_)) => {}
        other => panic!("commit failed: {other:?}"),
    }
}

fn compact_until_clean(sim: &mut Sim, store: &mut Plain<&Frame>, max_slices: u32) -> (u32, u32) {
    let mut effects = core::default::Default::default();
    let mut slices = 0u32;
    let mut evicted = 0u32;
    for _ in 0..max_slices {
        assert!(store.compact(&mut effects), "compact starts");
        settle(sim, store, &mut effects);
        assert!(store.broken().is_none(), "compact broke: {:?}", store.broken());
        let sliced = must_some(store.take_sliced(), "sliced outcome");
        slices += 1;
        evicted += sliced.evicted_roots;
        if !sliced.more || sliced.aborted || (sliced.segments == 0 && sliced.evicted_roots == 0 && sliced.removed == 0) {
            break;
        }
    }
    (slices, evicted)
}

#[test]
fn compaction_maps_merge_candidates_without_mapping_an_unrelated_namespace() {
    let root = test_root();
    let mut sim = Sim::new(35, Faults::default());
    let mut effects = core::default::Default::default();
    let mut writer_cfg = cfg(0, 1, u64::MAX, false, &root);
    writer_cfg.liveness = Liveness::Everything;
    if !writer_cfg.writes.contains(&Namespace::PUBLIC) {
        writer_cfg.writes.push(Namespace::PUBLIC);
    }
    let mut writer = Plain::planted(writer_cfg, &root, Plant::None);
    writer.open_whole(&mut effects);
    settle(&mut sim, &mut writer, &mut effects);
    writer.handed();
    must_ok(writer.put(key(100), Namespace::PUBLIC, TAG, value(100, 64, &root)), "put public record");
    commit_ok(&mut sim, &mut writer);
    let unrelated = writer.named_rows()[0].id;
    let candidates = must_ok(u32::try_from(super::core::Tiers::STORE.most() + 1), "candidate count fits u32");
    for n in 0..candidates {
        must_ok(writer.put(key(n), Namespace::LOCAL, TAG, value(n, 64, &root)), "put merge candidate");
        commit_ok(&mut sim, &mut writer);
    }

    let mut gc_cfg = cfg(1, 2, u64::MAX, false, &root);
    gc_cfg.liveness = Liveness::Everything;
    let mut gc = Plain::planted(gc_cfg, &root, Plant::None);
    gc.open(&mut effects);
    settle(&mut sim, &mut gc, &mut effects);
    gc.handed();
    assert_eq!(gc.mapped_segments(Namespace::LOCAL).count(), 0);
    assert!(gc.compact(&mut effects));
    settle(&mut sim, &mut gc, &mut effects);
    let slice = must_some(gc.take_sliced(), "GC outcome");
    assert!(slice.merged);
    assert_eq!(slice.segments, candidates);
    assert_eq!(slice.merge_passes, 1);
    assert!(must_some(gc.segment(unrelated), "unrelated segment remains").1.is_none());
    assert_eq!(gc.checks().full, u64::from(candidates));
    for n in 0..candidates {
        let found = loop {
            match must_ok(gc.find(&[Namespace::LOCAL], &key(n), sim.wall_ns(), &mut effects), "find merged record") {
                super::Probe::Hit(found) => break found,
                super::Probe::Map => settle(&mut sim, &mut gc, &mut effects),
                super::Probe::Absent => panic!("merged record {n} was not served from the new segment"),
            }
        };
        assert_eq!(gc.got(found).bytes, value(n, 64, &root));
    }
}

#[test]
fn lazy_dry_run_cannot_poison_reach_or_rewrite_a_fully_live_tiny_run() {
    let root = test_root();
    let mut sim = Sim::new(336, Faults::default());
    let mut writer = open_whole(&mut sim, 1, 1, u64::MAX, false, Plant::None, &root);
    must_ok(writer.put(key(1), Namespace::LOCAL, TAG, b"x"), "put");
    let permanent = must_ok(writer.root("perm", &[key(1)]), "root");
    writer.release_lease();
    commit_ok(&mut sim, &mut writer);

    let mut gc = Plain::new(cfg(2, 2, u64::MAX, false, &root), &root);
    let mut effects = core::default::Default::default();
    gc.open(&mut effects);
    settle(&mut sim, &mut gc, &mut effects);
    gc.handed();
    assert_eq!(gc.mapped_segments(Namespace::LOCAL).count(), 0);
    let now = sim.wall_ns();
    assert!(matches!(gc.plan_gc(now), Err(blaze_keyed::store::StoreError::Unfinished { .. })));
    while must_ok(gc.map_compact_reach(now, true, &mut effects), "prepare dry run") {
        settle(&mut sim, &mut gc, &mut effects);
    }
    assert_eq!(must_ok(gc.plan_gc(now), "prepared plan").evict_roots, 0);
    assert!(gc.compact(&mut effects));
    settle(&mut sim, &mut gc, &mut effects);
    let slice = must_some(gc.take_sliced(), "GC outcome");
    assert!(!slice.aborted, "an aborted slice cannot prove that a live run was spared");
    assert_eq!((slice.evicted_roots, slice.segments), (0, 0));
    assert_eq!(gc.root_named("perm"), Some(permanent));
}

#[test]
fn s3_fifo_keeps_reused_roots_through_a_one_hit_flood() {
    let root = test_root();
    const CAP: u64 = 28 << 10;
    let names = ["hot.0", "hot.1", "hot.2", "hot.3"];
    let run = |plant| {
        let mut sim = Sim::new(337, Faults::default());
        for i in 0..16u32 {
            sim.advance(HOUR);
            if i == 4 {
                let mut reader = open_whole(&mut sim, 100, 1, u64::MAX, false, Plant::None, &root);
                for name in names {
                    let key = must_some(reader.root_named(name), "hot root admitted");
                    for _ in 0..2 {
                        assert!(reader.get(&key).is_some(), "read before flood");
                        reader.note_root_hit(name, key);
                    }
                }
                reader.release_lease();
                commit_ok(&mut sim, &mut reader);
            }
            let mut writer = open_whole(&mut sim, u64::from(i + 1), 1, u64::MAX, false, Plant::None, &root);
            let name = if i < 4 { names[must_ok(usize::try_from(i), "hot root index fits usize")].to_owned() } else { format!("scan.{i}") };
            let k = key(i);
            must_ok(writer.put(k, Namespace::LOCAL, TAG, value(i, 3000, &root)), "put");
            must_ok(writer.root_for(&name, &[k], ROOT_LIFE_NS), "admit");
            writer.release_lease();
            commit_ok(&mut sim, &mut writer);
        }
        let mut gc = open_whole(&mut sim, 200, 1, CAP, false, plant, &root);
        assert!(compact_until_clean(&mut sim, &mut gc, 32).1 > 0, "the trace must cause cap eviction");
        let reader = open_whole(&mut sim, 201, 1, CAP, false, Plant::None, &root);
        names.iter().filter(|name| reader.root_named(name).is_some_and(|key| reader.get(&key).is_some())).count()
    };
    let fifo = run(Plant::None);
    let lru = run(Plant::RootLru);
    assert_eq!((fifo, lru), (4, 0), "reused-root hit rates {fifo}/4 for S3-FIFO and {lru}/4 for LRU");
}

/// Verifies that every surviving unexpired root in `store` reads back every key it names
/// with byte-for-byte equality against `model`.
fn verify_surviving_roots(store: &Plain<&Frame>, now_ns: u64, model: &Map<[u8; 32], (u32, usize), BuildKeyHasher, &Frame>, root: &Frame) -> u32 {
    let mut checked_records = 0u32;
    for (name, root_key, exp) in store.roots_expiring() {
        if exp <= now_ns {
            continue;
        }
        let got_root = store.get(&root_key).unwrap_or_else(|| panic!("surviving root '{name}' record missing"));
        for chunk in got_root.bytes.chunks_exact(32) {
            let raw: [u8; 32] = must_ok(chunk.try_into(), "32 bytes");
            let rec_key = Key(ContentId(raw));
            let got = store.get(&rec_key).unwrap_or_else(|| panic!("surviving root '{name}' has hole at {rec_key:?}"));
            if let Some(&(n, size)) = model.get(&raw) {
                let want = value(n, size, root);
                assert_eq!(got.bytes, want, "corrupt bytes for surviving root '{name}' record {n}");
                checked_records += 1;
            }
        }
    }
    checked_records
}

#[test]
fn settings_budget_defaults_and_watermarks() {
    let root = test_root();
    assert_eq!(Settings::default().cap_bytes(), DEFAULT_MAX_STORE_BYTES);
    assert_eq!(Settings { max_store_bytes: Some(0), ..Settings::default() }.cap_bytes(), u64::MAX);
    assert_eq!(Settings { cap_mib: Some(0), ..Settings::default() }.cap_bytes(), u64::MAX);
    assert_eq!(
        Settings { cap_mib: Some(10), max_store_bytes: Some(4096), ..Settings::default() }.cap_bytes(),
        4096,
        "max_store_bytes takes precedence over cap_mib"
    );
    assert_eq!(Settings { cap_mib: Some(16), ..Settings::default() }.cap_bytes(), 16 << 20);

    // JSON round-trip with max_store_bytes.
    let json = br#"{"max_store_bytes": 8589934592, "durable": false}"#;
    let parsed = must_ok(blaze_json::read_in(json, blaze_json::Limits::DEFAULT, &root), "parse json");
    let settings = must_ok(Cursor::root(&parsed, &root).get::<Settings>(), "decode Settings");
    assert_eq!(settings.max_store_bytes, Some(8 << 30));
    assert_eq!(settings.cap_bytes(), 8 << 30);

    // Watermarks: exact 85% / 75%, unlimited stays u64::MAX.
    assert_eq!(watermark_bytes(u64::MAX, WATERMARK_HIGH_PCT), u64::MAX);
    assert_eq!(watermark_bytes(u64::MAX, WATERMARK_LOW_PCT), u64::MAX);
    assert_eq!(watermark_bytes(100_000, WATERMARK_HIGH_PCT), 85_000);
    assert_eq!(watermark_bytes(100_000, WATERMARK_LOW_PCT), 75_000);
    assert_eq!(watermark_bytes(32 << 30, WATERMARK_LOW_PCT), 24 << 30);
}

/// (a) Under budget nothing is evicted early; over 85% high watermark oldest roots are evicted
/// down to <= 75% low watermark; subsequent growth between 75% and 85% triggers NO eviction
/// (hysteresis).
#[test]
fn under_budget_evicts_nothing_and_hysteresis_holds() {
    let root = test_root();
    let mut sim = Sim::new(101, Faults::default());
    // Budget = 20 KiB -> high watermark = 17,408 B (85%), low watermark = 15,360 B (75%).
    const CAP: u64 = 20 << 10;
    let high = watermark_bytes(CAP, WATERMARK_HIGH_PCT);
    let low = watermark_bytes(CAP, WATERMARK_LOW_PCT);
    let mut model: Map<[u8; 32], (u32, usize), BuildKeyHasher, &Frame> = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: &root, capacity: None });

    // Write 4 roots of ~3 KiB each (~13 KiB total < 17,408 B high watermark).
    for i in 0..4u32 {
        sim.advance(HOUR);
        let mut s = open_whole(&mut sim, u64::from(i) + 1, 1, CAP, false, Plant::None, &root);
        let k = key(i);
        let v = value(i, 3000, &root);
        model.insert(k.0.0, (i, 3000));
        must_ok(s.put(k, Namespace::LOCAL, TAG, v), "put");
        let name = if i == 0 { "r0" } else if i == 1 { "r1" } else if i == 2 { "r2" } else { "r3" };
        must_ok(s.root_for(name, &[k], ROOT_LIFE_NS), "root");
        s.release_lease();
        commit_ok(&mut sim, &mut s);
    }

    // Under budget: compact evicts NOTHING and all 4 roots survive.
    let mut gc = open_whole(&mut sim, 10, 1, CAP, false, Plant::None, &root);
    assert!(gc.bytes() <= high, "expected under high watermark: {} vs {high}", gc.bytes());
    assert!(!gc.over_budget(), "under budget must not report over_budget");
    let (_, evicted) = compact_until_clean(&mut sim, &mut gc, 8);
    assert_eq!(evicted, 0, "under budget must evict 0 roots");
    assert_eq!(gc.roots().len(), 4, "all 4 roots survive under budget");

    // Push over high watermark: add 3 more roots of 3 KiB each (~22 KiB > 17,408 B).
    for i in 4..7u32 {
        sim.advance(HOUR);
        let mut s = open_whole(&mut sim, u64::from(i) + 20, 1, CAP, false, Plant::None, &root);
        let k = key(i);
        let v = value(i, 3000, &root);
        model.insert(k.0.0, (i, 3000));
        must_ok(s.put(k, Namespace::LOCAL, TAG, v), "put");
        let name = if i == 4 { "r4" } else if i == 5 { "r5" } else { "r6" };
        must_ok(s.root_for(name, &[k], ROOT_LIFE_NS), "root");
        s.release_lease();
        commit_ok(&mut sim, &mut s);
    }

    let mut gc = open_whole(&mut sim, 30, 1, CAP, false, Plant::None, &root);
    assert!(gc.over_budget(), "should be over high watermark: {} vs {high}", gc.bytes());
    let plan = must_ok(gc.plan_gc(sim.wall_ns()), "plan_gc");
    assert!(plan.evict_roots >= 2, "dry-run plan should report budget evictions: {plan:?}");
    let (_, evicted) = compact_until_clean(&mut sim, &mut gc, 16);
    assert!(evicted >= 2, "expected oldest roots evicted, got {evicted}");
    assert!(gc.bytes() <= low + 1024, "after eviction + sweep bytes ({}) should be near/below low watermark ({low})", gc.bytes());
    assert!(gc.root_named("r0").is_none(), "oldest root r0 must be evicted");
    assert!(gc.root_named("r1").is_none(), "second oldest root r1 must be evicted");
    assert!(gc.root_named("r6").is_some(), "newest root r6 must survive");
    assert!(gc.root_named("r5").is_some(), "recent root r5 must survive");
    verify_surviving_roots(&gc, sim.wall_ns(), &model, &root);

    // Hysteresis: add 1 small 1 KiB root staying between 75% and 85% -> 0 evictions!
    sim.advance(HOUR);
    let mut s = open_whole(&mut sim, 40, 1, CAP, false, Plant::None, &root);
    let k7 = key(7);
    let v7 = value(7, 1024, &root);
    model.insert(k7.0.0, (7, 1024));
    must_ok(s.put(k7, Namespace::LOCAL, TAG, v7), "put");
    must_ok(s.root_for("r7", &[k7], ROOT_LIFE_NS), "root");
    s.release_lease();
    commit_ok(&mut sim, &mut s);

    let mut gc2 = open_whole(&mut sim, 41, 1, CAP, false, Plant::None, &root);
    if gc2.bytes() <= high {
        let (_, evicted2) = compact_until_clean(&mut sim, &mut gc2, 8);
        assert_eq!(evicted2, 0, "hysteresis band (between 75% and 85%) must not evict");
    }
    verify_surviving_roots(&gc2, sim.wall_ns(), &model, &root);
}

/// Runs the priority-order scenario under `plant` and returns which roots survived:
/// - `perm`: permanent NEVER root (must ALWAYS survive)
/// - `tool.old`: older toolchain root (evicted AFTER regular answers, BEFORE active toolchain)
/// - `tool.active`: active (newest) toolchain root (preserved LAST)
/// - `ans.0`: oldest regular root, RENEWED/TOUCHED by the compacting process (must ALWAYS survive)
/// - `ans.1`, `ans.2`: older regular roots (must be evicted FIRST)
/// - `ans.3`: newest regular root (must survive ahead of `ans.1`/`ans.2`)
/// - `leased`: root created while another process holds an active lease (must ALWAYS survive)
fn run_priority_scenario(cap_bytes: u64, plant: Plant, root: &Frame) -> (bool, bool, bool, bool, bool, bool, bool, bool) {
    let mut sim = Sim::new(202, Faults::default());
    let mut n_proc = 1u64;

    let mut add = |sim: &mut Sim, name: &str, rec_id: u32, size: usize, life_ns: u64, hold_lease: bool| {
        sim.advance(HOUR);
        let mut s = open_whole(sim, n_proc, 1, cap_bytes, false, Plant::None, root);
        n_proc += 1;
        let k = key(rec_id);
        let v = value(rec_id, size, root);
        must_ok(s.put(k, Namespace::LOCAL, TAG, v), "put");
        must_ok(s.root_for(name, &[k], life_ns), "root");
        if !hold_lease {
            s.release_lease();
        }
        commit_ok(sim, &mut s);
    };

    // 1. Permanent marker root (NEVER).
    add(&mut sim, "perm", 10, 512, u64::MAX, false);
    // 2. Old toolchain root (oldest timestamp, same life as active toolchain so active is strictly newer).
    add(&mut sim, "tool.old", 11, 3200, ROOT_LIFE_NS, false);
    // 3. Active (newer) toolchain root (same ROOT_LIFE_NS as answers, earlier timestamp than ans.*,
    //    so its preservation comes specifically from the ActiveToolchain tier!).
    add(&mut sim, "tool.active", 12, 3200, ROOT_LIFE_NS, false);
    // 4. Regular answers from oldest to newest.
    add(&mut sim, "ans.0", 13, 3200, ROOT_LIFE_NS, false);
    add(&mut sim, "ans.1", 14, 3200, ROOT_LIFE_NS, false);
    add(&mut sim, "ans.2", 15, 3200, ROOT_LIFE_NS, false);
    add(&mut sim, "ans.3", 16, 3200, ROOT_LIFE_NS, false);
    // 5. A process opens, writes a record & root while keeping its lease active!
    add(&mut sim, "leased", 17, 3200, ROOT_LIFE_NS, true);

    // Compacting process touches (renews) `ans.0` (which is Fresh — no flip needed!),
    // then compacts under `plant`.
    let mut gc = open_whole(&mut sim, 99, 1, cap_bytes, false, plant, root);
    let renewed = gc.renew_root("ans.0", ROOT_LIFE_NS, sim.wall_ns());
    assert!(renewed.is_live(), "ans.0 must be live when touched");
    let (_, evicted) = compact_until_clean(&mut sim, &mut gc, 16);
    assert!(evicted > 0, "expected evictions over budget under {plant:?}");

    (
        gc.root_named("perm").is_some(),
        gc.root_named("tool.active").is_some(),
        gc.root_named("tool.old").is_some(),
        gc.root_named("ans.0").is_some(),
        gc.root_named("ans.1").is_some(),
        gc.root_named("ans.2").is_some(),
        gc.root_named("ans.3").is_some(),
        gc.root_named("leased").is_some(),
    )
}

/// (b) Over budget: oldest regular roots evicted first; active/touched/permanent/leased roots
/// survive; older toolchain evicted before active toolchain; active toolchain preserved last.
/// Planted-bug controls prove every single rule!
#[test]
fn over_budget_evicts_oldest_preserves_touched_leased_and_active_toolchain_last() {
    let root = test_root();
    // Budget 24 KiB (high ~20.9 KiB, low ~18.4 KiB): total ~23.7 KiB -> evicts 2 oldest regular roots (ans.1, ans.2), keeping ans.3 + toolchains!
    const CAP_KEEP_NEWEST: u64 = 24 << 10;
    let (perm, tool_active, tool_old, ans0, ans1, ans2, ans3, leased) = run_priority_scenario(CAP_KEEP_NEWEST, Plant::None, &root);
    assert!(perm, "permanent NEVER root must survive");
    assert!(leased, "root under active lease must survive");
    assert!(ans0, "root touched by current command (even Fresh no-op renewal) must survive");
    assert!(tool_active, "active toolchain root must be preserved last");
    assert!(tool_old, "old toolchain survives when evicting 2 regular roots suffices");
    assert!(!ans1, "oldest untouched regular root ans.1 must be evicted first");
    assert!(!ans2, "second oldest untouched regular root ans.2 must be evicted");
    assert!(ans3, "newest regular root ans.3 must survive ahead of older ans.1/ans.2");

    // Tighter budget 16 KiB (low ~12.3 KiB): must evict ALL untouched regular roots AND tool.old,
    // while tool.active (and perm, ans.0, leased) STILL survive!
    const CAP_EVICT_OLD_TOOL: u64 = 16 << 10;
    let (perm2, tool_active2, tool_old2, ans0_2, ans1_2, ans2_2, ans3_2, leased2) = run_priority_scenario(CAP_EVICT_OLD_TOOL, Plant::None, &root);
    assert!(perm2 && leased2 && ans0_2, "protected roots always survive");
    assert!(!ans1_2 && !ans2_2 && !ans3_2, "all untouched regular roots evicted before toolchains");
    assert!(!tool_old2, "old toolchain evicted before active toolchain");
    assert!(tool_active2, "active toolchain root preserved last");

    // Control 1: Plant::LruEvictsNewest evicts ans.3 instead of ans.1 -> caught!
    let (_, _, _, _, p_ans1, _, p_ans3, _) = run_priority_scenario(CAP_KEEP_NEWEST, Plant::LruEvictsNewest, &root);
    assert!(!p_ans3 && p_ans1, "control LruEvictsNewest must evict newest ans.3 and keep oldest ans.1");

    // Control 2: Plant::LruEvictsTouched evicts ans.0 (touched by current command) -> caught!
    let (_, _, _, p_ans0, _, _, _, _) = run_priority_scenario(CAP_KEEP_NEWEST, Plant::LruEvictsTouched, &root);
    assert!(!p_ans0, "control LruEvictsTouched must evict touched root ans.0");

    // Control 3: Plant::LruEvictsToolchainFirst evicts tool.active early -> caught!
    let (_, p_tool_active, _, _, _, _, _, _) = run_priority_scenario(CAP_KEEP_NEWEST, Plant::LruEvictsToolchainFirst, &root);
    assert!(!p_tool_active, "control LruEvictsToolchainFirst must evict active toolchain early");
}

/// Indexed roots sharing common records charge shared bytes to the newest surviving root:
/// evicting the older indexed root drops its exclusive records while keeping every shared
/// record intact for the newer root.
#[test]
fn indexed_roots_charge_shared_records_to_newest_root() {
    let root = test_root();
    let mut sim = Sim::new(303, Faults::default());
    // Budget = 12 KiB -> high watermark ~10.4 KiB, low watermark ~9.2 KiB.
    const CAP: u64 = 12 << 10;
    let mut model: Map<[u8; 32], (u32, usize), BuildKeyHasher, &Frame> = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: &root, capacity: None });

    // Shared records: 2 x 2500 B = 5000 B.
    // Old-only records: 2 x 2500 B = 5000 B.
    // New-only records: 1 x 2500 B = 2500 B.
    // Total live = ~12.5 KiB (> high watermark 10.4 KiB).
    // Evicting old_prog frees 5000 B -> surviving new_prog (shared + new_only) = ~7.5 KiB (<= 9.2 KiB)!
    {
        let mut s = open_whole(&mut sim, 1, 1, CAP, false, Plant::None, &root);
        let mut shared = FixedVec::<Key, 2>::new();
        for id in 0..2u32 {
            let k = key(id);
            model.insert(k.0.0, (id, 2500));
            must_ok(s.put(k, Namespace::LOCAL, TAG, value(id, 2500, &root)), "put shared");
            must_ok(shared.push(k), "fixture key count");
        }
        let mut old_only = FixedVec::<Key, 2>::new();
        for id in 10..12u32 {
            let k = key(id);
            model.insert(k.0.0, (id, 2500));
            must_ok(s.put(k, Namespace::LOCAL, TAG, value(id, 2500, &root)), "put old");
            must_ok(old_only.push(k), "fixture key count");
        }
        let shared_idx = must_ok(s.index(&shared), "shared index");
        let old_idx = must_ok(s.index(&old_only), "old index");
        must_ok(s.root_through("code.old", &[shared_idx, old_idx], ROOT_LIFE_NS), "old root");
        s.release_lease();
        commit_ok(&mut sim, &mut s);
    }

    sim.advance(HOUR);
    {
        let mut s = open_whole(&mut sim, 2, 1, CAP, false, Plant::None, &root);
        let shared = [key(0), key(1)];
        let k_new = key(20);
        model.insert(k_new.0.0, (20, 2500));
        must_ok(s.put(k_new, Namespace::LOCAL, TAG, value(20, 2500, &root)), "put new");
        let shared_idx = must_ok(s.index(&shared), "shared index");
        let new_idx = must_ok(s.index(&[k_new]), "new index");
        must_ok(s.root_through("code.new", &[shared_idx, new_idx], ROOT_LIFE_NS), "new root");
        s.release_lease();
        commit_ok(&mut sim, &mut s);
    }

    let mut gc = open_whole(&mut sim, 3, 1, CAP, false, Plant::None, &root);
    let (_, evicted) = compact_until_clean(&mut sim, &mut gc, 16);
    assert_eq!(evicted, 1, "only code.old should be evicted");
    assert!(gc.root_named("code.old").is_none(), "code.old evicted");
    assert!(gc.root_named("code.new").is_some(), "code.new survived");
    // Shared records and new-only record must all be readable; old-only records must be swept.
    for id in [0u32, 1, 20] {
        let got = gc.get(&key(id)).unwrap_or_else(|| panic!("record {id} must survive"));
        assert_eq!(got.bytes, value(id, 2500, &root));
    }
    for id in [10u32, 11] {
        assert!(gc.get(&key(id)).is_none(), "old-only record {id} must be reclaimed");
    }
}

/// (c) Crash-safety, lock-free concurrent readers, and concurrent writers reusing records from
/// an evicted root:
/// - A lock-free reader opened before eviction keeps reading every record of its generation
///   with zero corruption while GC evicts roots, sweeps segments, and advances past GRACE_NS.
/// - A concurrent writer opened before eviction that sets a new root reusing a record from the
///   evicted root automatically carries that record forward (zero holed roots).
/// - Power cuts (`sim.crash()` + next boot) at every completion step of an evicting slice
///   recover with every surviving root intact byte-for-byte.
#[test]
fn concurrent_readers_writers_and_power_cuts_under_budget_lru() {
    let root = test_root();
    let mut sim = Sim::new(404, Faults::default());
    const CAP: u64 = 16 << 10;
    let mut model: Map<[u8; 32], (u32, usize), BuildKeyHasher, &Frame> = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: &root, capacity: None });

    // Seed 5 roots (4 KiB each = ~20 KiB > 16 KiB cap) durably.
    let names = ["c0", "c1", "c2", "c3", "c4"];
    for (i, name) in names.iter().enumerate() {
        sim.advance(HOUR);
        let id = must_ok(u32::try_from(i), "record index fits u32");
        let mut s = open_whole(&mut sim, u64::from(id) + 1, 1, CAP, true, Plant::None, &root);
        let k = key(id);
        model.insert(k.0.0, (id, 4000));
        must_ok(s.put(k, Namespace::LOCAL, TAG, value(id, 4000, &root)), "put");
        must_ok(s.root_for(name, &[k], ROOT_LIFE_NS), "root");
        s.release_lease();
        commit_ok(&mut sim, &mut s);
    }

    // 1. Open a lock-free concurrent reader AND a concurrent writer on the pre-eviction generation!
    let reader = open_whole(&mut sim, 20, 1, CAP, true, Plant::None, &root);
    let mut writer = open_whole(&mut sim, 21, 1, CAP, true, Plant::None, &root);
    // Writer reuses record 0 (currently held ONLY by the oldest root `c0`!) in a brand-new root `c_reuser`.
    assert!(writer.get(&key(0)).is_some(), "writer sees record 0");
    must_ok(writer.root_for("c_reuser", &[key(0)], ROOT_LIFE_NS), "writer sets c_reuser");

    // 2. Meanwhile, GC runs on another process, evicts `c0` (and `c1`), and sweeps record 0 out!
    let mut gc = open_whole(&mut sim, 22, 1, CAP, true, Plant::None, &root);
    let (_, evicted) = compact_until_clean(&mut sim, &mut gc, 16);
    assert!(evicted >= 2, "GC evicted oldest roots: {evicted}");
    assert!(gc.root_named("c0").is_none(), "c0 evicted by GC");
    assert!(gc.get(&key(0)).is_none(), "record 0 swept by GC");

    // Lock-free reader STILL reads every single pre-eviction record intact with zero locks!
    for id in 0..5u32 {
        let got = reader.get(&key(id)).unwrap_or_else(|| panic!("lock-free reader lost record {id}"));
        assert_eq!(got.bytes, value(id, 4000, &root), "lock-free reader got corrupt bytes for {id}");
    }

    // 3. Now the concurrent writer commits `c_reuser` naming record 0 (which GC already swept!).
    //    Our concurrent-eviction carry guard MUST carry record 0 forward!
    writer.release_lease();
    commit_ok(&mut sim, &mut writer);
    assert!(writer.carried() >= 1, "concurrent writer must carry record 0 forward after LRU eviction + sweep");

    // Fresh reader verifies `c_reuser` and every surviving root are 100% intact with zero holes!
    let check = open_whole(&mut sim, 23, 1, CAP, true, Plant::None, &root);
    assert!(check.root_named("c_reuser").is_some(), "c_reuser committed");
    assert_eq!(must_some(check.get(&key(0)), "carried record 0 readable").bytes, value(0, 4000, &root));
    verify_surviving_roots(&check, sim.wall_ns(), &model, &root);

    // 4. Advance past GRACE_NS so retired segments unlink, and verify lock-free reader STILL reads
    //    its already-mapped generation cleanly, while power cuts at EVERY completion step of an
    //    eviction slice recover cleanly!
    sim.advance(Duration::from_nanos(GRACE_NS) + MINUTE);
    for id in 0..5u32 {
        assert_eq!(must_some(reader.get(&key(id)), "mapped bytes outlive unlink").bytes, value(id, 4000, &root));
    }

    // Power cuts (`sim.crash()` + next boot) at EVERY completion step of a durable eviction slice!
    let mut before_flip = false;
    let mut after_flip = false;
    let mut exhausted = false;
    for cut_at in 0..80u32 {
        let mut branch = Sim::new(4040, Faults::default());
        for (i, name) in names.iter().enumerate() {
            branch.advance(HOUR);
            let id = must_ok(u32::try_from(i), "record index fits u32");
            let mut s = open_whole(&mut branch, u64::from(id) + 1, 1, CAP, true, Plant::None, &root);
            let k = key(id);
            must_ok(s.put(k, Namespace::LOCAL, TAG, value(id, 4000, &root)), "put");
            must_ok(s.root_for(name, &[k], ROOT_LIFE_NS), "root");
            s.release_lease();
            commit_ok(&mut branch, &mut s);
        }
        let mut gc_cut = open_whole(&mut branch, 200 + u64::from(cut_at), 1, CAP, true, Plant::None, &root);
        let mut effects = core::default::Default::default();
        assert!(gc_cut.compact(&mut effects));
        let mut done = core::default::Default::default();
        let mut seen = 0u32;
        let mut hit = false;
        while !gc_cut.ready() && gc_cut.broken().is_none() {
            if !effects.is_empty() {
                branch.submit(&mut effects);
            }
            if branch.in_flight() == 0 {
                break;
            }
            let now = branch.now();
            branch.poll(&mut done, Deadline::after(now, Duration::from_secs(3600)));
            let wall = branch.wall_ns();
            for c in done.drain(..) {
                if seen == cut_at {
                    hit = true;
                    break;
                }
                seen += 1;
                if gc_cut.owns(c.tag) {
                    gc_cut.complete(c, wall, &mut effects);
                }
            }
            if hit {
                break;
            }
        }
        if !hit {
            exhausted = true;
            break;
        }
        drop(gc_cut);
        branch.crash();
        // Next boot opens and checks every surviving root byte-for-byte!
        let recovered = open_whole(&mut branch, 500 + u64::from(cut_at), 2, CAP, true, Plant::None, &root);
        verify_surviving_roots(&recovered, branch.wall_ns(), &model, &root);
        if recovered.root_named("c0").is_some() {
            before_flip = true;
        } else {
            after_flip = true;
        }
    }
    assert!(exhausted && before_flip && after_flip, "expected to cut every eviction completion and recover both manifest generations");
}

/// Control for concurrent-eviction carry: planting `CarrySkipped` while a concurrent writer
/// reuses a record from an LRU-evicted root produces a holed root that our oracle catches.
#[test]
fn carry_skipped_control_catches_concurrent_eviction_hole() {
    let root = test_root();
    let mut sim = Sim::new(505, Faults::default());
    const CAP: u64 = 16 << 10;

    for (i, name) in ["d0", "d1", "d2", "d3", "d4"].iter().enumerate() {
        sim.advance(HOUR);
        let id = must_ok(u32::try_from(i), "record index fits u32");
        let mut s = open_whole(&mut sim, u64::from(id) + 1, 1, CAP, false, Plant::None, &root);
        let k = key(id);
        must_ok(s.put(k, Namespace::LOCAL, TAG, value(id, 4000, &root)), "put");
        must_ok(s.root_for(name, &[k], ROOT_LIFE_NS), "root");
        s.release_lease();
        commit_ok(&mut sim, &mut s);
    }

    let mut writer = open_whole(&mut sim, 30, 1, CAP, false, Plant::CarrySkipped, &root);
    must_ok(writer.root_for("d_reuser", &[key(0)], ROOT_LIFE_NS), "writer sets d_reuser");

    let mut gc = open_whole(&mut sim, 31, 1, CAP, false, Plant::None, &root);
    compact_until_clean(&mut sim, &mut gc, 16);
    assert!(gc.get(&key(0)).is_none(), "record 0 swept");

    writer.release_lease();
    commit_ok(&mut sim, &mut writer);
    let check = open_whole(&mut sim, 32, 1, CAP, false, Plant::None, &root);
    assert!(check.root_named("d_reuser").is_some(), "d_reuser committed without carry");
    assert!(check.get(&key(0)).is_none(), "CarrySkipped control must leave a hole at record 0");
}

/// Regression test for `Driven::run` stall clock:
/// 1. Slow CPU work inside `Plain::complete(Done::Listed)` (exceeding `STALL = 120s`) must NOT
///    cause the next newly submitted I/O's `poll()` to see an already-expired deadline and return
///    a false `StoreError::Stalled { waited_for: "compacting" }`.
/// 2. A genuine I/O stall (no completions arriving for > `STALL`) still returns
///    `StoreError::Stalled { waited_for: "compacting" }`.
#[test]
fn cpu_work_inside_on_done_does_not_trip_false_stall_while_real_io_stall_does() {
    use core::cell::Cell;
    use blaze_core::{Boot, Completion, Done, Effect, NoBoot};
    use blaze_keyed::store::StoreError;
    use super::driven::Driven;

    /// Wraps `Sim` and simulates >120s of CPU work inside `Plain::complete` after `Done::Listed`
    /// is delivered, while rejecting any `poll()` whose deadline is already expired (just like a
    /// real OS poller).
    struct SlowCpuDriver {
        inner: Sim,
        extra_clock: Cell<Duration>,
        arm_cpu_stall: Cell<bool>,
        triggered: Cell<u32>,
    }

    impl Driver for SlowCpuDriver {
        fn submit(&mut self, effects: &mut Vec<Effect>) {
            self.inner.submit(effects);
        }

        fn poll(&mut self, out: &mut Vec<Completion>, until: Deadline) -> usize {
            if until.passed(self.now()) {
                return 0;
            }
            let inner_now = self.inner.now();
            let inner_until = Deadline::after(inner_now, Duration::from_secs(3600));
            let n = self.inner.poll(out, inner_until);
            if out.iter().any(|c| matches!(c.done, Done::Listed(_))) {
                self.arm_cpu_stall.set(true);
            }
            n
        }

        fn in_flight(&self) -> usize {
            self.inner.in_flight()
        }

        fn now(&self) -> Duration {
            self.inner.now() + self.extra_clock.get()
        }

        fn wall_ns(&self) -> u64 {
            // Called right before `for completion in self.done.drain(..) { complete(); }`:
            // advancing the clock by 180s (> STALL = 120s) models slow CPU work inside
            // `listed_compact`. With the old bug (`since` refreshed BEFORE `complete`), the
            // next `poll()` would receive an already-expired deadline and falsely stall.
            if self.arm_cpu_stall.replace(false) {
                self.extra_clock.set(self.extra_clock.get() + Duration::from_secs(180));
                self.triggered.set(self.triggered.get() + 1);
            }
            self.inner.wall_ns()
        }

        fn boot(&self) -> Result<Boot, NoBoot> {
            self.inner.boot()
        }
    }

    /// Driver whose I/O genuinely hangs once `hang` is armed, advancing the clock past `STALL`
    /// while returning 0 completions.
    struct HungDriver {
        inner: Sim,
        extra_clock: Cell<Duration>,
        hang: bool,
    }

    impl Driver for HungDriver {
        fn submit(&mut self, effects: &mut Vec<Effect>) {
            self.inner.submit(effects);
        }

        fn poll(&mut self, out: &mut Vec<Completion>, _until: Deadline) -> usize {
            if self.hang {
                // Genuine I/O hang: clock advances past deadline with 0 completions.
                self.extra_clock.set(self.extra_clock.get() + Duration::from_secs(130));
                return 0;
            }
            let now = self.inner.now();
            self.inner.poll(out, Deadline::after(now, Duration::from_secs(3600)))
        }

        fn in_flight(&self) -> usize {
            self.inner.in_flight()
        }

        fn now(&self) -> Duration {
            self.inner.now() + self.extra_clock.get()
        }

        fn wall_ns(&self) -> u64 {
            self.inner.wall_ns()
        }

        fn boot(&self) -> Result<Boot, NoBoot> {
            self.inner.boot()
        }
    }

    let root = test_root();
    const CAP: u64 = 16 << 10;

    let seed_sim = || {
        let mut sim = Sim::new(606, Faults::default());
        // Seed several segments with dead/evictable data so compaction does real copy + write I/O.
        for i in 0..8u32 {
            sim.advance(HOUR);
            let mut s = open_whole(&mut sim, u64::from(i) + 1, 1, CAP, false, Plant::None, &root);
            let k = key(i);
            must_ok(s.put(k, Namespace::LOCAL, TAG, value(i, 3000, &root)), "put");
            if i >= 4 {
                let name = format!("live-{i}");
                must_ok(s.root_for(&name, &[k], ROOT_LIFE_NS), "root");
            }
            s.release_lease();
            commit_ok(&mut sim, &mut s);
        }
        sim
    };

    // Part 1: >120s CPU work inside `complete(Done::Listed)` must NOT trip false Stalled.
    let slow = SlowCpuDriver {
        inner: seed_sim(),
        extra_clock: Cell::new(Duration::ZERO),
        arm_cpu_stall: Cell::new(false),
        triggered: Cell::new(0),
    };
    let mut driven = must_ok(Driven::with(slow, "/sim".as_ref(), cfg(50, 1, CAP, false, &root), &root), "driven opens");
    let slices = must_ok(driven.compact_foreground(16), "CPU work in on_done must not trip false Stalled");
    assert!(driven.driver().triggered.get() >= 1, "SlowCpuDriver must have injected >120s CPU delay after Done::Listed");
    assert!(!slices.is_empty(), "compaction ran at least one slice");
    // Verify surviving live roots are still readable.
    for i in 4..8u32 {
        let got = must_some(must_ok(driven.get(&key(i)), "get"), "live key present");
        assert_eq!(driven.got(got).bytes, value(i, 3000, &root));
    }

    // Part 2 (control): a genuine I/O hang still trips `StoreError::Stalled { waited_for: "compacting" }`.
    let hung = HungDriver { inner: seed_sim(), extra_clock: Cell::new(Duration::ZERO), hang: false };
    let mut driven_hung = must_ok(Driven::with(hung, "/sim".as_ref(), cfg(51, 1, CAP, false, &root), &root), "driven opens");
    must_ok(driven_hung.map_all_for_maintenance(), "map_all before hang");
    driven_hung.driver().hang = true;
    let err = must_err(driven_hung.compact_foreground(4), "genuine I/O hang must fail with Stalled");
    assert!(
        matches!(err, StoreError::Stalled { waited_for: "compacting" }),
        "expected Stalled {{ waited_for: \"compacting\" }}, got {err:?}"
    );
}

/// Multi-slice foreground compaction on a store with many segments, direct roots, indexed roots,
/// expired roots, a permanent root, an active toolchain root, and dead bytes reclaims dead bytes
/// quickly and soundly, and every surviving root remains readable through both `Driven` and
/// `Snapshot` (exercising lazy sidecar CRC verification and `map_all`).
#[test]
fn multi_slice_compact_foreground_reclaims_many_segments_and_roots_soundly() {
    use super::{driven::Driven, format::NEVER, lent::Lent};

    let root = test_root();
    let mut sim = Sim::new(707, Faults::default());
    // Finite cap so both root-LRU eviction, sweeping, and tiered merges all run across slices.
    const CAP: u64 = 128 << 10;
    let mut model: Map<[u8; 32], (u32, usize), BuildKeyHasher, &Frame> =
        Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: &root, capacity: Some(512) });
    let mut next_id = 1u32;

    // 1. 10 soon-to-expire roots + dead unrooted records (20 segments).
    for r in 0..10u32 {
        sim.advance(MINUTE);
        let mut s = open_whole(&mut sim, u64::from(r) + 1, 1, u64::MAX, false, Plant::None, &root);
        let mut rkeys = FixedVec::<Key, 4>::new();
        for _ in 0..4u32 {
            let id = next_id;
            next_id += 1;
            let k = key(id);
            let sz = 1200 + must_ok(usize::try_from((id * 37) % 600), "payload offset fits usize");
            must_ok(s.put(k, Namespace::LOCAL, TAG, value(id, sz, &root)), "put");
            model.insert(k.0.0, (id, sz));
            must_ok(rkeys.push(k), "fixture key count");
        }
        // Unrooted dead record in the same segment.
        let dead = key(next_id);
        next_id += 1;
        must_ok(s.put(dead, Namespace::LOCAL, TAG, value(99_000 + r, 2500, &root)), "put dead");
        let name = format!("expiring-{r}");
        must_ok(s.root_for(&name, &rkeys, 5 * must_ok(u64::try_from(MINUTE.as_nanos()), "minute fits u64 nanoseconds")), "expiring root");
        s.release_lease();
        commit_ok(&mut sim, &mut s);
    }

    // Advance past the 10 expiring roots' lifetime.
    sim.advance(HOUR);

    // 2. 12 indexed roots (`index` + `root_through`), some sharing keys, plus 20 direct roots,
    //    plus 1 permanent (`NEVER`) root and 1 active `tool.active` root (34 more segments).
    let mut shared_keys = FixedVec::<Key, 8>::new();
    {
        let mut s = open_whole(&mut sim, 40, 1, u64::MAX, false, Plant::None, &root);
        for _ in 0..8u32 {
            let id = next_id;
            next_id += 1;
            let k = key(id);
            let sz = 1500;
            must_ok(s.put(k, Namespace::LOCAL, TAG, value(id, sz, &root)), "put shared");
            model.insert(k.0.0, (id, sz));
            must_ok(shared_keys.push(k), "fixture key count");
        }
        must_ok(s.root_for("perm.keep", &shared_keys, NEVER), "permanent root");
        s.release_lease();
        commit_ok(&mut sim, &mut s);
    }

    for r in 0..12u32 {
        sim.advance(MINUTE);
        let mut s = open_whole(&mut sim, 50 + u64::from(r), 1, u64::MAX, false, Plant::None, &root);
        let mut idx_keys = FixedVec::<Key, 7>::new();
        for &shared in &shared_keys[..2] {
            must_ok(idx_keys.push(shared), "two shared keys");
        }
        for _ in 0..5u32 {
            let id = next_id;
            next_id += 1;
            let k = key(id);
            let sz = 1100 + must_ok(usize::try_from((id * 53) % 500), "payload offset fits usize");
            must_ok(s.put(k, Namespace::LOCAL, TAG, value(id, sz, &root)), "put");
            model.insert(k.0.0, (id, sz));
            must_ok(idx_keys.push(k), "fixture key count");
        }
        let idx = must_ok(s.index(&idx_keys), "index");
        let name = format!("indexed-{r}");
        must_ok(s.root_through(&name, &[idx], ROOT_LIFE_NS), "root_through");
        s.release_lease();
        commit_ok(&mut sim, &mut s);
    }

    for r in 0..20u32 {
        sim.advance(MINUTE);
        let mut s = open_whole(&mut sim, 80 + u64::from(r), 1, u64::MAX, false, Plant::None, &root);
        let mut rkeys = FixedVec::<Key, 3>::new();
        for _ in 0..3u32 {
            let id = next_id;
            next_id += 1;
            let k = key(id);
            let sz = 1400;
            must_ok(s.put(k, Namespace::LOCAL, TAG, value(id, sz, &root)), "put");
            model.insert(k.0.0, (id, sz));
            must_ok(rkeys.push(k), "fixture key count");
        }
        let name = format!("direct-{r}");
        must_ok(s.root_for(&name, &rkeys, ROOT_LIFE_NS), "direct root");
        s.release_lease();
        commit_ok(&mut sim, &mut s);
    }

    // Active toolchain root (newest `tool.*` must survive LRU eviction).
    sim.advance(MINUTE);
    {
        let mut s = open_whole(&mut sim, 120, 1, u64::MAX, false, Plant::None, &root);
        let id = next_id;
        let k = key(id);
        must_ok(s.put(k, Namespace::LOCAL, TAG, value(id, 4096, &root)), "put tool");
        model.insert(k.0.0, (id, 4096));
        must_ok(s.root_for("tool.active", &[k], ROOT_LIFE_NS), "tool root");
        s.release_lease();
        commit_ok(&mut sim, &mut s);
    }

    // Run multi-slice `compact_foreground` under the finite cap.
    let mut gc = must_ok(Driven::with(sim, "/sim".as_ref(), cfg(200, 1, CAP, false, &root), &root), "gc opens");
    let bytes_before = gc.total_bytes();
    let segs_before = gc.core().segments().len();
    assert!(segs_before >= 40, "expected many segments before GC, got {segs_before}");
    assert!(bytes_before > CAP, "expected store over cap before GC ({bytes_before} <= {CAP})");

    let ran = must_ok(gc.compact_foreground(256), "multi-slice compact_foreground succeeds");
    assert!(!ran.is_empty(), "expected at least one compaction slice");
    let total_evicted: u32 = ran.iter().map(|s| s.evicted_roots).sum();
    assert!(total_evicted > 0, "expected over-budget LRU root eviction");

    let bytes_after = gc.total_bytes();
    let segs_after = gc.core().segments().len();
    assert!(bytes_after < bytes_before, "GC must reclaim dead bytes ({bytes_before} -> {bytes_after})");
    assert!(bytes_after <= CAP, "GC must bring store under cap ({bytes_after} <= {CAP})");
    assert!(segs_after < segs_before, "GC must reduce segment count ({segs_before} -> {segs_after})");

    // Permanent root and active toolchain root must survive.
    assert!(gc.core().root_named("perm.keep").is_some(), "permanent root must survive");
    assert!(gc.core().root_named("tool.active").is_some(), "active toolchain root must survive");

    // Advance past GRACE_NS and run one more foreground pass to unlink retired segments.
    gc.driver().advance(Duration::from_nanos(GRACE_NS + 1_000_000));
    let scanned_ns = gc.driver().wall_ns();
    gc.set_external_reader_since(None, scanned_ns);
    let unlink_ran = must_ok(gc.compact_foreground(16), "post-grace unlink compact succeeds");
    let unlinked: u32 = unlink_ran.iter().map(|s| s.removed).sum();
    assert!(unlinked > 0, "post-grace pass must unlink retired segment files");

    must_ok(gc.seal_foreground(), "seal_foreground succeeds");
    let sim = gc.into_driver();

    // Fresh reader opens lazily, verifies every surviving root via both `Plain` and `Snapshot`
    // (exercising `map_all`, `Snapshot::of`, and lazy atomic sidecar CRC verification).
    let lent = Lent::new(
        must_ok(Driven::with(sim, "/sim".as_ref(), cfg(201, 1, CAP, false, &root), &root), "reader opens"),
        &root,
    );
    let snap = must_ok(lent.snapshot_in(&root), "snapshot succeeds");
    let now_ns = lent.wall_ns();
    let mut checked = 0u32;
    for (name, root_key, exp) in lent.roots_expiring() {
        if exp <= now_ns {
            continue;
        }
        let root_got = must_ok(lent.get(&root_key), "lent get root").unwrap_or_else(|| panic!("surviving root '{name}' missing in Lent"));
        let root_snap = must_ok(snap.get(&root_key), "snap get root").unwrap_or_else(|| panic!("surviving root '{name}' missing in Snapshot"));
        assert_eq!(root_got.bytes, root_snap, "root '{name}' bytes differ between Lent and Snapshot");
        let check_leaf = |raw: [u8; 32]| {
            let k = Key(ContentId(raw));
            let Some(&(id, sz)) = model.get(&raw) else {
                return;
            };
            let want = value(id, sz, &root);
            let g1 = must_ok(lent.get(&k), "lent get").unwrap_or_else(|| panic!("key {id} of '{name}' missing in Lent"));
            let g2 = must_ok(snap.get(&k), "snap get").unwrap_or_else(|| panic!("key {id} of '{name}' missing in Snapshot"));
            assert_eq!(g1.bytes, want, "Lent mismatch for key {id}");
            assert_eq!(g2, want, "Snapshot mismatch for key {id}");
        };
        for chunk in root_snap.chunks_exact(32) {
            let raw: [u8; 32] = must_ok(chunk.try_into(), "32 bytes");
            if model.contains_key(&raw) {
                check_leaf(raw);
                checked += 1;
            } else {
                // Indexed root: follow one level to its index record.
                let idx_bytes = must_some(must_ok(snap.get(&Key(ContentId(raw))), "snap get index"), "index record present");
                for key_chunk in idx_bytes.chunks_exact(32) {
                    let key_raw: [u8; 32] = must_ok(key_chunk.try_into(), "32 bytes");
                    check_leaf(key_raw);
                    checked += 1;
                }
            }
        }
    }
    assert!(checked >= 10, "expected >= 10 live records verified across surviving roots, got {checked}");
}

/// Over-budget GC must prioritize 100%-dead segments first (0 bytes written, zero write
/// amplification) instead of copying a partially-dead segment that appears earlier in the scan.
/// Control (`Plant::SweepCappedByPayload`) uses the legacy first-fit scan and copies the
/// partially-dead segment first (`bytes_out > 0`).
#[test]
fn over_budget_gc_prioritizes_all_dead_segments_with_zero_write_amp() {
    let run_one_slice = |plant: Plant| -> super::Sliced {
        let root = test_root();
        let mut sim = Sim::new(808, Faults::default());
        const CAP: u64 = 12 << 10;

        // Seg 0: 90% live (key 1 rooted, 4000 B) + 10% dead (key 2 unrooted, 400 B).
        {
            let mut s = open_whole(&mut sim, 1, 1, CAP, false, Plant::None, &root);
            must_ok(s.put(key(1), Namespace::LOCAL, TAG, value(1, 4000, &root)), "put live");
            must_ok(s.put(key(2), Namespace::LOCAL, TAG, value(2, 400, &root)), "put small dead");
            must_ok(s.root_for("keep.live", &[key(1)], ROOT_LIFE_NS), "root");
            s.release_lease();
            commit_ok(&mut sim, &mut s);
        }
        // Seg 1: 100% live (key 3 rooted, 4000 B).
        sim.advance(MINUTE);
        {
            let mut s = open_whole(&mut sim, 2, 1, CAP, false, Plant::None, &root);
            must_ok(s.put(key(3), Namespace::LOCAL, TAG, value(3, 4000, &root)), "put live 2");
            must_ok(s.root_for("keep.live2", &[key(3)], ROOT_LIFE_NS), "root 2");
            s.release_lease();
            commit_ok(&mut sim, &mut s);
        }
        // Seg 2: 100% dead (key 4 unrooted, 6000 B) -> total > 12 KiB CAP!
        sim.advance(MINUTE);
        {
            let mut s = open_whole(&mut sim, 3, 1, CAP, false, Plant::None, &root);
            must_ok(s.put(key(4), Namespace::LOCAL, TAG, value(4, 6000, &root)), "put all dead");
            s.release_lease();
            commit_ok(&mut sim, &mut s);
        }

        // Advance past lease expiry so all 3 segments are sweepable (generation % 3 == 0 starts at Seg 0).
        sim.advance(Duration::from_nanos(LEASE_NS) + MINUTE);
        let mut gc = open_whole(&mut sim, 4, 1, CAP, false, plant, &root);
        let mut effects = core::default::Default::default();
        assert!(gc.compact(&mut effects), "compact must start");
        settle(&mut sim, &mut gc, &mut effects);
        must_some(gc.take_sliced(), "slice must complete")
    };

    let fixed = run_one_slice(Plant::None);
    assert_eq!(fixed.bytes_out, 0, "over-budget GC must pick 100%-dead segment first with 0 write amp: {fixed:?}");
    assert!(fixed.bytes_in >= 6000, "must drop the 6000-byte 100%-dead segment: {fixed:?}");

    // Planted bug control (rule 43): legacy first-fit scan hits Seg 0 first and copies 4000 B of live data.
    let control = run_one_slice(Plant::SweepCappedByPayload);
    assert!(control.bytes_out >= 4000, "control must copy partially-dead Seg 0 first: {control:?}");
}

/// Retired files past `GRACE_NS` must be unlinked in a fast metadata-only slice BEFORE copying
/// sparse segments, so a concurrent foreground commit cannot keep retired files pinned on disk.
/// Control (`Plant::MixRetiredWithCopy`) bundles retired unlinks with segment copying so the first
/// slice writes copied bytes instead of unlinking retired files cleanly first.
#[test]
fn retired_files_unlink_first_before_copy_and_plant_is_caught() {
    let run_case = |plant: Plant| -> (super::Sliced, u32) {
        let root = test_root();
        let mut sim = Sim::new(909, Faults::default());
        const CAP: u64 = 12 << 10;

        // Seed 2 segments: Seg 0 (partially dead: 3000 B live + 3500 B dead), Seg 1 (100% dead: 6000 B).
        {
            let mut s = open_whole(&mut sim, 1, 1, CAP, false, Plant::None, &root);
            must_ok(s.put(key(10), Namespace::LOCAL, TAG, value(10, 3000, &root)), "put live");
            must_ok(s.put(key(11), Namespace::LOCAL, TAG, value(11, 3500, &root)), "put dead");
            must_ok(s.root_for("r.live", &[key(10)], ROOT_LIFE_NS), "root");
            s.release_lease();
            commit_ok(&mut sim, &mut s);
        }
        sim.advance(MINUTE);
        {
            let mut s = open_whole(&mut sim, 2, 1, CAP, false, Plant::None, &root);
            must_ok(s.put(key(12), Namespace::LOCAL, TAG, value(12, 6000, &root)), "put all dead");
            s.release_lease();
            commit_ok(&mut sim, &mut s);
        }

        // First slice retires Seg 1 (leaving Seg 0 still sparse and Seg 1 in manifest.retired).
        sim.advance(Duration::from_nanos(LEASE_NS) + MINUTE);
        {
            let mut gc1 = open_whole(&mut sim, 3, 1, CAP, false, Plant::None, &root);
            let mut effects = core::default::Default::default();
            assert!(gc1.compact(&mut effects));
            settle(&mut sim, &mut gc1, &mut effects);
            let s1 = must_some(gc1.take_sliced(), "first slice drops all-dead seg");
            assert_eq!(s1.bytes_out, 0);
        }

        // Advance past GRACE_NS: now Seg 1 is ready to unlink AND Seg 0 is sparse (needs copy).
        sim.advance(Duration::from_nanos(GRACE_NS) + MINUTE);
        let mut gc2 = open_whole(&mut sim, 4, 1, CAP, false, plant, &root);
        gc2.set_external_reader_since(None, sim.wall_ns());
        let before_plan = must_ok(gc2.plan_gc(sim.wall_ns()), "plan before");
        assert!(before_plan.retired_ready >= 1, "retired segment must be ready to unlink");
        let mut effects = core::default::Default::default();
        assert!(gc2.compact(&mut effects));
        settle(&mut sim, &mut gc2, &mut effects);
        let s2 = must_some(gc2.take_sliced(), "second slice completes");
        gc2.set_external_reader_since(None, sim.wall_ns());
        let after_plan = must_ok(gc2.plan_gc(sim.wall_ns()), "plan after");
        (s2, after_plan.retired_ready)
    };

    let (fixed, remaining) = run_case(Plant::None);
    assert_eq!(fixed.bytes_out, 0, "first slice with retired files ready must be metadata-only (0 bytes copied): {fixed:?}");
    assert!(fixed.removed >= 1, "metadata-only slice must unlink retired files immediately: {fixed:?}");
    assert_eq!(remaining, 0, "zero retired files left ready after metadata-only slice");

    // Planted bug control (rule 43): mixing retired unlink with segment copy copies >= 3000 B in the same slice.
    let (control, _) = run_case(Plant::MixRetiredWithCopy);
    assert!(control.bytes_out >= 3000, "control must mix retired unlink with copying Seg 0's live bytes: {control:?}");
}

/// What the fate oracle saw ([`run_fate_scenario`]).
#[derive(Debug, Default)]
struct FateSeen {
    /// Groups with a live head and a dead member, or a live member and a dead head.
    split: u32,
    /// Records a live head's own record names that no live root keeps.
    dangling: u32,
    /// Records a live head's own record names that a read no longer finds: dangling and swept
    /// (the CLI's "the stored answer's page is not in the store", run_ids.rs `workspace_of`'s
    /// "a row whose record the store does not hold").
    unreadable: u32,
    /// Groups evicted whole.
    evicted_whole: u32,
    /// Roots evicted.
    evicted_roots: u32,
}

/// The head of group `g` and its member, as blaze-cli spreads one stored answer: the head
/// (the pointer) is rewritten by every save, the member (a reach shard) is set once and then
/// only renewed in place (`Renewed::Fresh`), so it keeps the generation and the expiry of its
/// first set. The head's own record NAMES the member's record in its payload (not through a
/// root's key list: an answer's pointer names its pages by content), so only the group's
/// shared fate keeps what the head names ([`super::core`] `fate_head`).
fn fate_names(g: u32) -> (&'static str, &'static str) {
    match g {
        0 => ("g0", "g0.reach.00"),
        1 => ("g1", "g1.reach.00"),
        2 => ("g2", "g2.reach.00"),
        3 => ("g3", "g3.reach.00"),
        4 => ("g4", "g4.reach.00"),
        5.. => ("g5", "g5.reach.00"),
    }
}

/// The head record of group `g` at its `save`th write: the member's key, then filler.
fn fate_head_value(g: u32, save: u32, root: &Frame) -> [u8; 300] {
    let mut out = [0; 300];
    out[..32].copy_from_slice(&key(1000 + g).0.0);
    out[32..].copy_from_slice(value(2000 + g * 16 + save, 268, root));
    out
}

/// Checks the fate oracle on `store` at `now_ns`: every group is wholly live or wholly gone,
/// and every record a live head names is readable.
fn fate_oracle(store: &Plain<&Frame>, now_ns: u64, groups: u32, seen: &mut FateSeen) {
    let roots = store.roots_expiring();
    let live = |name: &str| roots.iter().any(|(it, _, exp)| it == name && *exp > now_ns);
    // Kept: named by a live root's key list (a swept record or one only a dead root names is
    // not; a dead root's record may still be on disk until its sweep, as in the CLI's failure).
    let kept = |want: &Key| {
        roots.iter().filter(|(_, _, exp)| *exp > now_ns).any(|(_, root_key, _)| {
            store.get(root_key).is_some_and(|got| got.bytes.chunks_exact(32).any(|chunk| chunk == want.0.0.as_slice()))
        })
    };
    for g in 0..groups {
        let (head, member) = fate_names(g);
        let (head_live, member_live) = (live(head), live(member));
        if head_live != member_live {
            seen.split += 1;
        }
        if !head_live && !member_live {
            seen.evicted_whole += 1;
        }
        if head_live {
            // The root's record is its key list ([`Plain::root_for`]); its one key is the head
            // record, whose payload names the member's record by content (reach does not follow
            // it: as an answer's pointer names its pages, kept by the `.reach*` roots alone).
            let first_key = |record: &Key| store.get(record).and_then(|got| got.bytes.first_chunk::<32>().copied()).map(|raw| Key(ContentId(raw)));
            let Some(list) = store.root_named(head) else { continue };
            let Some(head_record) = first_key(&list) else {
                seen.dangling += 1;
                seen.unreadable += 1;
                continue;
            };
            match first_key(&head_record) {
                None => {
                    seen.dangling += 1;
                    seen.unreadable += 1;
                }
                Some(named) => {
                    if !kept(&named) {
                        seen.dangling += 1;
                    }
                    if store.get(&named).is_none() {
                        seen.unreadable += 1;
                    }
                }
            }
        }
    }
}

/// How [`run_fate_lru`] makes `g0` the group the old per-root order splits.
#[derive(Clone, Copy, Debug)]
enum FateCase {
    /// `g0`'s head is saved again last with its member only renewed in place (Fresh): by root
    /// alone `g0.reach.00` keeps its first generation and expiry, the OLDEST root, and `g0` is
    /// the newest (an answer's pointer rewritten by every save over unchanged reach shards).
    Rewritten,
    /// No save again: `g0` and `g0.reach.00` set in one commit, one generation and one expiry,
    /// and the tie broken by name puts `g0.reach.00` after `g0`, so it is evicted FIRST
    /// (`tool-base.X.reach` before `tool-base.X`).
    NameTie,
}

/// Three groups, `g0` set first, each a 6000 B member and a 300 B head: ~19 KiB live over a
/// 20 KiB budget (high 17,408 B, low 15,360 B). One member (6000 B) brings it under the low
/// watermark, so the old per-root order stops INSIDE `g0` (its member taken, its head kept);
/// by fate group one whole group goes. Every process runs `plant` (the expiry a flip shares
/// is part of the fix: a writer of the old code shares none). A gc process (no lease, nothing
/// touched) compacts until clean.
fn run_fate_lru(plant: Plant, case: FateCase, root: &Frame) -> FateSeen {
    let mut sim = Sim::new(4401, Faults::default());
    const CAP: u64 = 20 << 10;
    const GROUPS: u32 = 3;
    const MEMBER: usize = 6000;
    let mut model: Map<[u8; 32], (u32, usize), BuildKeyHasher, &Frame> = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: root, capacity: None });
    for g in 0..GROUPS {
        sim.advance(HOUR);
        let mut s = open_whole(&mut sim, u64::from(g) + 1, 1, CAP, false, plant, root);
        let (head, member) = fate_names(g);
        let (k_member, k_head) = (key(1000 + g), key(3000 + g * 16));
        model.insert(k_member.0.0, (1000 + g, MEMBER));
        must_ok(s.put(k_member, Namespace::LOCAL, TAG, value(1000 + g, MEMBER, root)), "put member");
        must_ok(s.put(k_head, Namespace::LOCAL, TAG, &fate_head_value(g, 0, root)), "put head");
        must_ok(s.root_for(member, &[k_member], ROOT_LIFE_NS), "member root");
        must_ok(s.root_for(head, &[k_head], ROOT_LIFE_NS), "head root");
        s.release_lease();
        commit_ok(&mut sim, &mut s);
    }
    // g0 saved again: a new head, the member unchanged and renewed in place.
    sim.advance(HOUR);
    if let FateCase::Rewritten = case {
        let mut s = open_whole(&mut sim, 20, 1, CAP, false, plant, root);
        let k_head = key(3000 + 1);
        must_ok(s.put(k_head, Namespace::LOCAL, TAG, &fate_head_value(0, 1, root)), "put head again");
        must_ok(s.root_for("g0", &[k_head], ROOT_LIFE_NS), "head root again");
        let renewed = s.renew_root("g0.reach.00", ROOT_LIFE_NS, sim.wall_ns());
        assert!(matches!(renewed, super::core::Renewed::Fresh(_)), "the member renewed in place: {renewed:?}");
        s.release_lease();
        commit_ok(&mut sim, &mut s);
    }
    let mut seen = FateSeen::default();
    let mut gc = open_whole(&mut sim, 30, 1, CAP, false, plant, root);
    assert!(gc.over_budget(), "the scenario must be over budget: {} bytes", gc.bytes());
    let (_, evicted) = compact_until_clean(&mut sim, &mut gc, 32);
    seen.evicted_roots = evicted;
    drop(gc);
    // The sweep: past every lease and the grace, a later cleanup drops what no live root
    // keeps, so a read through a live head that dangles fails (as `workspace_of`'s did).
    sim.advance(Duration::from_nanos(LEASE_NS + GRACE_NS) + MINUTE);
    let mut sweeper = open_whole(&mut sim, 32, 1, CAP, false, plant, root);
    let (_, evicted_later) = compact_until_clean(&mut sim, &mut sweeper, 32);
    seen.evicted_roots += evicted_later;
    drop(sweeper);
    let check = open_whole(&mut sim, 31, 1, CAP, false, Plant::None, root);
    fate_oracle(&check, sim.wall_ns(), GROUPS, &mut seen);
    verify_surviving_roots(&check, sim.wall_ns(), &model, root);
    seen
}

/// One group, its head rewritten 5 h after its member's first set (the member renewed in
/// place, Fresh), then the clock past the member's own expiry and short of the head's, and one
/// commit (a flip) under `plant`; no budget.
fn run_fate_expiry(plant: Plant, root: &Frame) -> FateSeen {
    let mut sim = Sim::new(4402, Faults::default());
    const CAP: u64 = 1 << 30;
    {
        let mut s = open_whole(&mut sim, 1, 1, CAP, false, plant, root);
        must_ok(s.put(key(1000), Namespace::LOCAL, TAG, value(1000, 512, root)), "put member");
        must_ok(s.put(key(3000), Namespace::LOCAL, TAG, &fate_head_value(0, 0, root)), "put head");
        must_ok(s.root_for("g0.reach.00", &[key(1000)], ROOT_LIFE_NS), "member root");
        must_ok(s.root_for("g0", &[key(3000)], ROOT_LIFE_NS), "head root");
        s.release_lease();
        commit_ok(&mut sim, &mut s);
    }
    sim.advance(5 * HOUR);
    {
        let mut s = open_whole(&mut sim, 2, 1, CAP, false, plant, root);
        must_ok(s.put(key(3001), Namespace::LOCAL, TAG, &fate_head_value(0, 1, root)), "put head again");
        must_ok(s.root_for("g0", &[key(3001)], ROOT_LIFE_NS), "head root again");
        let renewed = s.renew_root("g0.reach.00", ROOT_LIFE_NS, sim.wall_ns());
        assert!(matches!(renewed, super::core::Renewed::Fresh(_)), "the member renewed in place: {renewed:?}");
        s.release_lease();
        commit_ok(&mut sim, &mut s);
    }
    // Past the member's first expiry by an hour, 4 h short of the head's.
    sim.advance(Duration::from_nanos(ROOT_LIFE_NS) - 4 * HOUR);
    {
        let mut s = open_whole(&mut sim, 3, 1, CAP, false, plant, root);
        must_ok(s.put(key(9), Namespace::LOCAL, TAG, value(9, 64, root)), "put tick");
        must_ok(s.root_for("tick", &[key(9)], ROOT_LIFE_NS), "tick root");
        s.release_lease();
        commit_ok(&mut sim, &mut s);
    }
    let mut seen = FateSeen::default();
    let check = open_whole(&mut sim, 4, 1, CAP, false, Plant::None, root);
    fate_oracle(&check, sim.wall_ns(), 1, &mut seen);
    seen
}

/// THE FATE GROUPS (rule 43; 2026-11-28, `blaze test` after `blaze check` in a home over its
/// budget: "the stored engine answer's page is not in the store", then a run's row naming a
/// record the store does not hold). A root and the roots named `<it>.<part>` share one fate:
/// root-LRU eviction takes the group whole, ranked by its newest member, and its members expire
/// with it. Controls: [`Plant::FateSplit`] (each root ranked and expired alone, as before) must
/// split a group whose member was only renewed in place, in eviction and in expiry both, and
/// leave the head naming a record no root keeps.
#[test]
fn an_evicted_group_goes_whole_and_its_head_never_dangles() {
    let root = test_root();
    for case in [FateCase::Rewritten, FateCase::NameTie] {
        // One whole group goes: g1 (the oldest by its newest member) when g0 was saved again,
        // else g0 (the oldest).
        let lru = run_fate_lru(Plant::None, case, &root);
        assert_eq!((lru.split, lru.dangling, lru.unreadable), (0, 0, 0), "{case:?}: no group split, no live head naming a record no root keeps or a read misses: {lru:?}");
        assert_eq!((lru.evicted_whole, lru.evicted_roots), (1, 2), "{case:?}: one group evicted whole: {lru:?}");

        // Control: each root alone. Eviction takes g0's member (the oldest root, or the
        // name tie's first) and stops under the low watermark with g0's head kept.
        let control = run_fate_lru(Plant::FateSplit, case, &root);
        assert_eq!((control.split, control.dangling), (1, 1), "{case:?}: control FateSplit must split g0 and leave its head naming a record no root keeps: {control:?}");
        assert_eq!(control.unreadable, 1, "{case:?}: control FateSplit: after the sweep a read through g0's live head must miss its member's record: {control:?}");
        assert_eq!((control.evicted_whole, control.evicted_roots), (0, 1), "{case:?}: control FateSplit evicts g0's member alone: {control:?}");
    }

    let expiry = run_fate_expiry(Plant::None, &root);
    assert_eq!((expiry.split, expiry.dangling, expiry.evicted_whole), (0, 0, 0), "the member lives as long as its head: {expiry:?}");
    let control = run_fate_expiry(Plant::FateSplit, &root);
    assert_eq!((control.split, control.dangling), (1, 1), "control FateSplit must expire the member under a live head: {control:?}");
}

/// A multi-root answer family without a bare `<prefix>` head root (such as legacy
/// `jit.<cert>.{answer,reach.00,reach.01,reach.delta}` roots written before the bare head root
/// existed) still shares one fate group under S3-FIFO/LRU eviction and expiry so GC can never
/// evict `.reach.01` while leaving `.answer` live. Control: [`Plant::FateSplit`] splits the
/// headless family and leaves `.answer` pointing to a swept page.
#[test]
fn headless_answer_family_evicts_and_expires_as_one_fate_group() {
    let run = |plant: Plant, root: &Frame| -> (u32, u32, u32) {
        let mut sim = Sim::new(4419, Faults::default());
        const CAP: u64 = 20 << 10;
        const PAGE: usize = 5500;
        let groups = ["jit.aaaa000011112222", "jit.bbbb000011112222"];
        for (g, prefix) in groups.iter().enumerate() {
            sim.advance(HOUR);
            let mut s = open_whole(&mut sim, must_ok(u64::try_from(g), "group index fits u64") + 1, 1, CAP, false, plant, root);
            let base = must_ok(u32::try_from(g), "group index fits u32") * 100;
            let k_ans = key(5000 + base);
            let k_p0 = key(5001 + base);
            let k_p1 = key(5002 + base);
            must_ok(s.put(k_ans, Namespace::LOCAL, TAG, value(5000 + base, 512, root)), "put answer");
            must_ok(s.put(k_p0, Namespace::LOCAL, TAG, value(5001 + base, PAGE, root)), "put shard 0");
            must_ok(s.put(k_p1, Namespace::LOCAL, TAG, value(5002 + base, PAGE, root)), "put shard 1");
            // Register `.reach.*` shards before `.answer` (matching production write order and
            // `run_fate_lru`): under `Plant::None` the whole headless family shares one fate group
            // and evicts together (4 roots); under `Plant::FateSplit` S3-FIFO evicts `.reach.00`/`.01`
            // first and stops under the low watermark while `.answer` remains live and dangling.
            must_ok(s.root_for(&format!("{prefix}.reach.00"), &[k_p0], ROOT_LIFE_NS), "reach 00");
            must_ok(s.root_for(&format!("{prefix}.reach.01"), &[k_p1], ROOT_LIFE_NS), "reach 01");
            must_ok(s.root_for(&format!("{prefix}.reach.delta"), &[], ROOT_LIFE_NS), "reach delta");
            must_ok(s.root_for(&format!("{prefix}.answer"), &[k_ans], ROOT_LIFE_NS), "answer root");
            s.release_lease();
            commit_ok(&mut sim, &mut s);
        }
        let mut gc = open_whole(&mut sim, 30, 1, CAP, false, plant, root);
        assert!(gc.over_budget(), "scenario must be over budget: {} bytes", gc.bytes());
        let (_, evicted) = compact_until_clean(&mut sim, &mut gc, 32);
        drop(gc);
        sim.advance(Duration::from_nanos(LEASE_NS + GRACE_NS) + MINUTE);
        let mut sweeper = open_whole(&mut sim, 32, 1, CAP, false, plant, root);
        let (_, evicted_later) = compact_until_clean(&mut sim, &mut sweeper, 32);
        drop(sweeper);
        let check = open_whole(&mut sim, 31, 1, CAP, false, Plant::None, root);
        let mut split = 0u32;
        let mut dangling_pages = 0u32;
        for (g, prefix) in groups.iter().enumerate() {
            let live_ans = check.root_named(&format!("{prefix}.answer")).is_some();
            let live_00 = check.root_named(&format!("{prefix}.reach.00")).is_some();
            let live_01 = check.root_named(&format!("{prefix}.reach.01")).is_some();
            let live_delta = check.root_named(&format!("{prefix}.reach.delta")).is_some();
            let count = [live_ans, live_00, live_01, live_delta].into_iter().filter(|&b| b).count();
            if count != 0 && count != 4 {
                split += 1;
            }
            if live_ans {
                let base = must_ok(u32::try_from(g), "group index fits u32") * 100;
                if !live_00
                    || !live_01
                    || check.get(&key(5001 + base)).is_none()
                    || check.get(&key(5002 + base)).is_none()
                {
                    dangling_pages += 1;
                }
            }
        }
        (split, dangling_pages, evicted + evicted_later)
    };
    let root = test_root();
    let (split, dangling, evicted) = run(Plant::None, &root);
    bstd::test::assert_eq!((split, dangling), (0, 0), "headless jit.<cert>.{{answer,reach.*}} family must never split: evicted={evicted}");
    bstd::test::assert_eq!(evicted, 4, "one whole 4-root headless family evicted together, got {evicted}");

    let (ctrl_split, ctrl_dangling, ctrl_evicted) = run(Plant::FateSplit, &root);
    assert!(ctrl_split >= 1 && ctrl_dangling >= 1, "control FateSplit must split headless family and sweep a page: split={ctrl_split} dangling={ctrl_dangling} evicted={ctrl_evicted}");
}

#[test]
fn interleaved_keys_pack_into_one_segment_per_lifetime_stream() {
    use super::{Batch, Temperature};

    let frame = test_root();
    let mut sim = Sim::new(9_104, Faults::default());
    let mut store = open_whole(&mut sim, 1, 1, u64::MAX, true, Plant::None, &frame);
    let temperatures = [Temperature::Cold, Temperature::Warm, Temperature::Hot];
    let mut batches = temperatures.map(|temperature| Batch::new(Namespace::LOCAL).with_temperature(temperature));
    let mut keys = [key(1), key(2), key(3), key(4), key(5), key(6)];
    keys.sort_unstable_by_key(|key| key.0);
    for (i, &key) in keys.iter().enumerate() {
        must_ok(batches[i % temperatures.len()].put(key, TAG, value(must_ok(u32::try_from(i), "key index fits u32"), 64, &frame)), "batch input");
    }
    let mut effects = core::default::Default::default();
    must_ok(store.commit(&[&batches[0], &batches[1], &batches[2]], sim.wall_ns(), &mut effects), "commit starts");
    settle(&mut sim, &mut store, &mut effects);
    must_ok(must_some(store.take_committed(), "commit outcome"), "commit lands");
    let rows = store.named_rows();
    assert_eq!(rows.len(), 3);
    for (i, key) in keys.iter().enumerate() {
        let placed = must_some(store.locate(key), "record committed");
        let row = must_some(rows.iter().find(|row| row.digest == placed.segment), "record's segment");
        assert_eq!(row.temperature, temperatures[i % temperatures.len()]);
        assert_eq!(row.count, 2);
    }
}

#[test]
fn lifetime_streams_drop_dead_edits_without_copying_cold_records() {
    use super::{Batch, Sliced, Temperature};

    fn collect(edit_temperature: Temperature) -> (u64, Sliced) {
        let frame = test_root();
        let mut sim = Sim::new(9_105, Faults::default());
        let mut store = open_whole(&mut sim, 1, 1, u64::MAX, true, Plant::None, &frame);
        store.set_temperature(Temperature::Cold);
        let payload = value(1, 1024, &frame);
        let mut cold = Batch::new(Namespace::LOCAL).with_temperature(Temperature::Cold);
        let mut edits = Batch::new(Namespace::LOCAL).with_temperature(edit_temperature);
        must_ok(cold.put(key(1), TAG, payload), "cold input");
        for n in 2..=9 {
            must_ok(edits.put(key(n), TAG, value(n, 1024, &frame)), "edit input");
        }
        must_ok(store.root("toolchain", &[key(1)]), "pin cold input");
        store.release_lease();
        let mut effects = core::default::Default::default();
        must_ok(store.commit(&[&cold, &edits], sim.wall_ns(), &mut effects), "commit starts");
        settle(&mut sim, &mut store, &mut effects);
        must_ok(must_some(store.take_committed(), "commit outcome"), "commit lands");
        let cold_id = must_some(store.named_rows().iter().find(|seg| seg.temperature == Temperature::Cold), "cold segment").id;
        let initial_segment_bytes = store.named_rows().iter().map(|seg| seg.file_len()).sum();
        assert_eq!(store.named_rows().len(), if edit_temperature == Temperature::Hot { 2 } else { 1 });
        assert!(store.compact(&mut effects));
        settle(&mut sim, &mut store, &mut effects);
        let stats = must_some(store.take_sliced(), "GC outcome");
        assert!(!stats.aborted);
        assert_eq!((stats.segments, stats.dropped), (1, 8), "{stats:?}");
        assert_eq!(store.segment(cold_id).is_some(), edit_temperature == Temperature::Hot);
        assert_eq!(must_some(store.get(&key(1)), "cold record still reachable").bytes, payload);
        (initial_segment_bytes, stats)
    }

    let (segregated_initial, segregated) = collect(Temperature::Hot);
    let (mixed_initial, mixed) = collect(Temperature::Cold);
    assert_eq!((segregated.kept, segregated.bytes_out), (0, 0), "{segregated:?}");
    assert_eq!(mixed.kept, 2, "{mixed:?}");
    assert_eq!(mixed.bytes_out, blaze_int::Cast::<usize, u64>::widen(super::HEADER + 1024 + 32 + 2 * super::ENTRY + super::FOOTER));
    assert_eq!(mixed.merge_passes, 1, "{mixed:?}");
    // Segment write amplification is (initial bytes + copy bytes) / initial bytes.
    let framing = blaze_int::Cast::<usize, u64>::widen(super::HEADER + super::FOOTER);
    let input = blaze_int::Cast::<usize, u64>::widen(9 * 1024 + 32 + 10 * super::ENTRY);
    let segregated_written = (segregated_initial + segregated.bytes_out, segregated_initial);
    let mixed_written = (mixed_initial + mixed.bytes_out, mixed_initial);
    assert_eq!(segregated_written, (input + 2 * framing, input + 2 * framing));
    assert_eq!(mixed_written, (input + framing + 1328, input + framing));
}
