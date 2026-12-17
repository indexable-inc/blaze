//! The expansion records under power cuts and failures (rule 43: proven by a simulation, never
//! by review). Oracle: after any crash every record read is one that was written, whole. The
//! planted bug, a read that takes a file without its seal, must be caught.

use blaze_ids::ContentId;
use blaze_record::{Kind, Store};
use bstd::cx::Cx;
use bstd::io::Io;
use bstd::test::{Given, Seeds, seeded};

use crate::TestValue;
use super::{DirStore, FilesError, OnDir, RecordPlant};

const KEYS: u32 = 24;

#[test]
fn loose_count_requires_space_for_origins_and_tail() {
    let mut bytes = [0u8; 4 + 17 + 8];
    bytes[..4].copy_from_slice(&1u32.to_le_bytes());
    assert_eq!(super::Cursor { bytes: &bytes }.loose_count().required("exact fit"), 1);
    assert!(matches!(
        super::Cursor { bytes: &bytes[..bytes.len() - 1] }.loose_count(),
        Err(super::Corrupt::Shape("the token count"))
    ));
    bytes[..4].copy_from_slice(&u32::MAX.to_le_bytes());
    assert!(super::Cursor { bytes: &bytes }.loose_count().is_err());
    assert!(super::Cursor { bytes: &[0; 11] }.loose_count().is_err());
}

fn key(k: u32) -> ContentId {
    ContentId::of("blaze-proc-macro record test", &k.to_le_bytes())
}

#[test]
fn short_reads_do_not_replace_a_valid_list() {
    let io = Io::sim(17);
    let dir = io.need_fs().required("filesystem").root();
    let store = DirStore::on(OnDir { cx: io.spawner(), boot: None, dir }, RecordPlant::None);
    let id = key(7);
    let original = b"first complete list";
    store.put(Kind::List, id, original).required("first publication");
    let lists = blaze_core::FileName::new("list").required("list directory");
    io.with_sim(|sim| sim.short_reads(lists, 1)).required("simulated world");
    assert_eq!(store.get(Kind::List, &id).required("get").as_deref(), Some(original.as_slice()));
    assert!(matches!(store.put(Kind::List, id, b"other list"), Err(FilesError::OtherBytes { .. })));
    // A second publisher saw a miss before the first one won. Its locked recheck
    // must honor the first writer even with split reads.
    let name = DirStore::name(Kind::List, &id);
    let lock = super::RecordName::from_ascii(b".record-repair.lock");
    let other = b"other list";
    let mut whole = other.to_vec();
    whole.extend_from_slice(&ContentId::of(super::SEAL, other).0);
    let result = with alloc = blaze_own::testing::heap().alloc() {
        store.files.repair_sealed(lock, &name, other, &whole, None, false)
    };
    assert!(matches!(result, Err(FilesError::OtherBytes { .. })));
    assert_eq!(store.get(Kind::List, &id).required("get again").as_deref(), Some(original.as_slice()));
}

/// The longest value: past two sectors, so a cut can tear one.
const LONGEST: usize = 1400;

/// Key `k`'s one value (rule 21), written into `into`: from empty to past two sectors.
fn payload(k: u32, into: &mut [u8; LONGEST]) -> &[u8] {
    let k = usize::try_from(k).required("test key fits usize");
    let len = (k * 131) % LONGEST;
    for (i, byte) in into[..len].iter_mut().enumerate() {
        *byte = (k * 7 + i * 13 + 1).to_le_bytes()[0];
    }
    &into[..len]
}

/// Every key: a miss, or its whole value. A finding panics: it fails the seed (an error is a
/// restart, as a failed command is).
fn oracle(store: &DirStore) -> Result<(), FilesError> {
    let mut want = [0; LONGEST];
    for k in 0..KEYS {
        let want = payload(k, &mut want);
        if let Some(bytes) = store.get(Kind::List, &key(k))? {
            assert!(bytes == want, "record oracle: key {k} read back as other bytes ({} for {})", bytes.len(), want.len());
        }
    }
    Ok(())
}

/// One start: the oracle on what the folder holds, every put, the oracle again.
fn program(io: &Io, plant: RecordPlant) -> Result<(), FilesError> {
    let dir = io.need_fs().map_err(|_| FilesError::NoTree)?.root();
    let store = DirStore::on(OnDir { cx: io.spawner(), boot: io.boot().ok(), dir }, plant);
    oracle(&store)?;
    let mut value = [0; LONGEST];
    for k in 0..KEYS {
        store.put(Kind::List, key(k), payload(k, &mut value))?;
    }
    oracle(&store)
}

fn crashes(count: u32, plant: RecordPlant) -> Result<bstd::test::Passed, bstd::test::Failed> {
    seeded("blaze-proc-macro", module_path!(), "records_crash", Seeds::DEFAULT.from(0, count), Given::NOTHING, |_: &Cx, io: Io| {
        program(&io, plant)
    })
}

/// The invariant: after any crash or I/O failure during proc-macro expansion persistence, every record read back is whole and sealed or absent.
#[test]
fn a_crash_or_failure_anywhere_keeps_each_record_whole_or_absent() {
    match crashes(1000, RecordPlant::None) {
        Ok(passed) => {
            // Proof the faults ran (rule 61).
            std::println!("records under crashes: {:?}", passed.counts);
            assert!(passed.counts.cuts > 500, "too few power cuts: {:?}", passed.counts);
            assert!(passed.counts.failures > 500, "too few failures: {:?}", passed.counts);
        }
        Err(failed) => panic!("{failed}"),
    }
}

#[test]
fn the_oracle_catches_a_read_that_skips_the_seal() {
    match crashes(1000, RecordPlant::SealSkipped) {
        Ok(passed) => panic!("the planted SealSkipped was not caught in {} starts", passed.starts),
        Err(failed) => {
            let said = std::format!("{failed}");
            std::println!("planted SealSkipped caught: {}", said.lines().next().unwrap_or(""));
            assert!(said.contains("record oracle"), "the planted SealSkipped failed otherwise: {said}");
        }
    }
}

/// Durable-state DST for `DirStore::{get_c_probe, put_c_probe}`: verifies crash/failure
/// whole-or-absent invariant, atomic compare-and-publish conflict detection (`OtherBytes`),
/// and oversized-record replacement across seeded fault schedules.
#[cfg(feature = "runtime")]
fn c_probe_program(io: &Io, plant: RecordPlant) -> Result<(), FilesError> {
    let dir = io.need_fs().map_err(|_| FilesError::NoTree)?.root();
    let store = DirStore::on(OnDir { cx: io.spawner(), boot: io.boot().ok(), dir }, plant);
    let alloc = blaze_own::testing::heap().alloc();
    let check_oracle = |store: &DirStore| -> Result<(), FilesError> {
        let mut want = [0u8; LONGEST];
        for k in 0..8u32 {
            let want = payload(k, &mut want);
            if let Some(bytes) = store.get_c_probe(&key(k), alloc)? {
                assert!(
                    bytes.as_slice() == want,
                    "c-probe oracle: key {k} read back as other bytes ({} for {})",
                    bytes.len(),
                    want.len()
                );
            }
        }
        Ok(())
    };
    check_oracle(&store)?;
    let mut value = [0u8; LONGEST];
    for k in 0..8u32 {
        let want = payload(k, &mut value);
        store.put_c_probe(&key(k), want)?;
        // Equal re-put must succeed idempotently.
        store.put_c_probe(&key(k), want)?;
        // Conflicting second writer under the same key MUST fail with OtherBytes and NEVER
        // silently replace the committed record.
        let mut conflict = std::vec::Vec::from(want);
        conflict.push(0xA5);
        match store.put_c_probe(&key(k), &conflict) {
            Err(FilesError::OtherBytes { .. }) => {}
            Ok(()) => assert!(false, "c-probe oracle: conflicting put_c_probe on key {k} silently succeeded"),
            Err(other) => return Err(other),
        }
    }
    check_oracle(&store)
}

#[test]
#[cfg(feature = "runtime")]
fn c_probe_compare_and_publish_survives_crashes_and_rejects_conflicts() {
    match seeded(
        "blaze-proc-macro",
        module_path!(),
        "c_probe_cas_crash",
        Seeds::DEFAULT.from(0, 300),
        Given::NOTHING,
        |_: &Cx, io: Io| c_probe_program(&io, RecordPlant::None),
    ) {
        Ok(passed) => {
            assert!(passed.counts.cuts > 100, "too few power cuts: {:?}", passed.counts);
            assert!(passed.counts.failures > 100, "too few failures: {:?}", passed.counts);
        }
        Err(failed) => panic!("{failed}"),
    }
}

#[test]
#[cfg(feature = "runtime")]
fn c_probe_dst_catches_planted_blind_overwrite() {
    match seeded(
        "blaze-proc-macro",
        module_path!(),
        "c_probe_cas_planted_bug",
        Seeds::DEFAULT.from(0, 32),
        Given::NOTHING,
        |_: &Cx, io: Io| c_probe_program(&io, RecordPlant::BlindOverwrite),
    ) {
        Ok(passed) => panic!("planted BlindOverwrite was not caught in {} starts", passed.starts),
        Err(failed) => {
            let said = std::format!("{failed}");
            assert!(said.contains("c-probe oracle"), "planted BlindOverwrite failed otherwise: {said}");
        }
    }
}

/// Concurrent corrupted-record repair interleaving: places a corrupted file at `c-probe/<k>`,
/// races two workers repairing it with conflicting answers (`want_a` vs `want_b`) on a shared
/// store, and asserts exact-one-winner + `OtherBytes` on the loser + winner intact on disk.
#[cfg(feature = "runtime")]
fn run_concurrent_repair_trial(plant: RecordPlant) -> Result<(), &'static str> {
    let dir_path = std::env::temp_dir().join(std::format!(
        "blaze-cprobe-repair-{}-{:?}",
        std::process::id(),
        plant
    ));
    let _ = std::fs::remove_dir_all(&dir_path);
    std::fs::create_dir_all(&dir_path).map_err(|_| "create repair temp dir")?;
    let (io, root) = super::native_world(&dir_path).map_err(|_| "repair native world")?;
    let alloc = blaze_own::testing::heap().alloc();
    let cx = io.cx(core::time::Duration::from_secs(10), bstd::mem::TASK_FRAME).map_err(|_| "repair cx")?;
    let k = key(99);
    let name = DirStore::named(b"c-probe/", &k);
    let rel = bstd::path::Path::new(name.as_str()).map_err(|_| "rel")?;
    let want_a = b"answer-A-from-worker-1";
    let want_b = b"answer-B-from-worker-2-diff";

    for _ in 0..8u32 {
        // Seed a torn/corrupted record at `c-probe/<k>` so both racing writers lose
        // `publish_if_absent` and enter the repair path.
        root.publish(&cx, &rel, bstd::fs::Content::bytes(b"corrupt-short"), bstd::fs::Durable::No)
            .map_err(|_| "seed corrupt")?;
        let d1 = io.need_fs().map_err(|_| "fs1")?.root();
        let d2 = io.need_fs().map_err(|_| "fs2")?.root();
        let d3 = io.need_fs().map_err(|_| "fs3")?.root();
        let s1 = DirStore::on(OnDir { cx: io.spawner(), boot: io.boot().ok(), dir: d1 }, plant);
        let s2 = DirStore::on(OnDir { cx: io.spawner(), boot: io.boot().ok(), dir: d2 }, plant);
        let (r1, r2) = std::thread::scope(|s| {
            let t1 = s.spawn(|| s1.put_c_probe(&k, want_a));
            let t2 = s.spawn(|| s2.put_c_probe(&k, want_b));
            (t1.join(), t2.join())
        });
        let (Ok(r1), Ok(r2)) = (r1, r2) else {
            let _ = std::fs::remove_dir_all(&dir_path);
            return Err("repair thread panicked");
        };
        let held = DirStore::on(OnDir { cx: io.spawner(), boot: io.boot().ok(), dir: d3 }, RecordPlant::None)
            .get_c_probe(&k, alloc)
            .map_err(|_| "read after repair")?
            .ok_or("record missing after repair")?;
        match (r1, r2) {
            (Ok(()), Err(FilesError::OtherBytes { .. })) => {
                if held.as_slice() != want_a {
                    let _ = std::fs::remove_dir_all(&dir_path);
                    return Err("winner A clobbered");
                }
            }
            (Err(FilesError::OtherBytes { .. }), Ok(())) => {
                if held.as_slice() != want_b {
                    let _ = std::fs::remove_dir_all(&dir_path);
                    return Err("winner B clobbered");
                }
            }
            (Ok(()), Ok(())) => {
                let _ = std::fs::remove_dir_all(&dir_path);
                return Err("silent overwrite: both conflicting repairers succeeded");
            }
            (Err(_), Err(_))
            | (Ok(()), Err(FilesError::World(_) | FilesError::NoTree | FilesError::Effect(_)
                | FilesError::Name { .. } | FilesError::Stopped { .. } | FilesError::RepairAndUnlock { .. }))
            | (Err(FilesError::World(_) | FilesError::NoTree | FilesError::Effect(_)
                | FilesError::Name { .. } | FilesError::Stopped { .. } | FilesError::RepairAndUnlock { .. }), Ok(())) => {
                let _ = std::fs::remove_dir_all(&dir_path);
                return Err("unexpected repair failure");
            }
        }
    }
    // Deterministic interleaving check: Worker 1 commits valid A; Worker 2 (having observed
    // corrupt before Worker 1 committed) enters `repair_c_probe_after_invalid` directly.
    root.publish(&cx, &rel, bstd::fs::Content::bytes(b"corrupt-short"), bstd::fs::Durable::No)
        .map_err(|_| "seed corrupt 2")?;
    let d4 = io.need_fs().map_err(|_| "fs4")?.root();
    let s_clean = DirStore::on(OnDir { cx: io.spawner(), boot: io.boot().ok(), dir: d4 }, plant);
    s_clean.put_c_probe(&k, want_a).map_err(|_| "first repair")?;
    let frame = blaze_mem::Frame::new(blaze_mem::Tag::Other).map_err(|_| "frame")?;
    let erased = blaze_own::Erased::new(&frame);
    let f_alloc = erased.handle();
    let repair_res = with alloc = f_alloc { s_clean.repair_c_probe_after_invalid(&name, want_b) };
    let _ = std::fs::remove_dir_all(&dir_path);
    match repair_res {
        Err(FilesError::OtherBytes { .. }) => Ok(()),
        Ok(()) => Err("silent overwrite on interleaved repair after valid commit"),
        Err(_) => Err("unexpected error on interleaved repair"),
    }
}

#[test]
#[cfg(feature = "runtime")]
fn c_probe_concurrent_repair_serializes_and_rejects_conflicts() {
    run_concurrent_repair_trial(RecordPlant::None).required("serialized repair must reject conflict");
}

#[test]
#[cfg(feature = "runtime")]
fn c_probe_concurrent_repair_catches_unserialized_repair() {
    let err = run_concurrent_repair_trial(RecordPlant::UnserializedRepair)
        .expect_err("planted UnserializedRepair must be caught");
    assert!(err.contains("silent overwrite"), "unexpected error: {err}");
}

/// Simulated crash/failure DST for the corrupted-record repair-locking path: seeds torn/corrupted
/// records under `bstd::test::seeded`, drives `put_c_probe` repair (`Effect::Lock` -> protected
/// bounded re-read -> `publish` -> `Effect::Unlock`) across power cuts and I/O failures, and
/// exercises the interleaved conflicting repairer after a committed repair.
#[cfg(feature = "runtime")]
fn c_probe_repair_sim_program(io: &Io, plant: RecordPlant) -> Result<(), FilesError> {
    let dir = io.need_fs().map_err(|_| FilesError::NoTree)?.root();
    let store = DirStore::on(OnDir { cx: io.spawner(), boot: io.boot().ok(), dir }, plant);
    let alloc = blaze_own::testing::heap().alloc();
    let cx = io.cx(core::time::Duration::from_secs(30), bstd::mem::TASK_FRAME).map_err(|cause| {
        FilesError::Stopped { name: DirStore::named(b"c-probe/", &key(0)), cause: super::RecordStop::Task(cause) }
    })?;
    let fs_root = io.need_fs().map_err(|_| FilesError::NoTree)?.root();
    let mut value = [0u8; LONGEST];

    // Check invariant on any state surviving a prior power cut.
    for k in 0..4u32 {
        let want = payload(k, &mut value);
        if let Some(held) = store.get_c_probe(&key(k), alloc)? {
            assert!(
                held.as_slice() == want,
                "c-probe repair oracle: key {k} survived crash with unexpected bytes ({} for {})",
                held.len(),
                want.len()
            );
        }
    }

    for k in 0..4u32 {
        let want = payload(k, &mut value);
        let name = DirStore::named(b"c-probe/", &key(k));
        let rel = bstd::path::Path::new(name.as_str()).map_err(|cause| FilesError::Name { name, cause })?;
        // If absent, seed a torn/corrupted record so `put_c_probe` enters the repair-lock path
        // (`Effect::Lock` -> bounded re-read -> `publish` -> `Effect::Unlock`) under fault injection.
        if store.get_c_probe(&key(k), alloc)?.is_none() {
            fs_root
                .publish(&cx, &rel, bstd::fs::Content::bytes(b"torn-corrupt"), bstd::fs::Durable::No)
                .map_err(FilesError::Effect)?;
        }
        store.put_c_probe(&key(k), want)?;
        // Interleaved second repairer that observed the corrupted file prior to the first writer's
        // commit MUST be rejected with `OtherBytes` once it enters the locked repair check.
        let mut conflict = std::vec::Vec::from(want);
        conflict.push(0x5A);
        match (with alloc = alloc { store.repair_c_probe_after_invalid(&name, &conflict) }) {
            Err(FilesError::OtherBytes { .. }) => {}
            Ok(()) => assert!(
                false,
                "c-probe repair oracle: conflicting interleaved repair on key {k} silently succeeded"
            ),
            Err(other) => return Err(other),
        }
        if let Some(held) = store.get_c_probe(&key(k), alloc)? {
            assert!(
                held.as_slice() == want,
                "c-probe repair oracle: key {k} corrupted after interleaved conflict"
            );
        }
    }
    Ok(())
}

#[test]
#[cfg(feature = "runtime")]
fn c_probe_repair_lock_survives_crashes_and_failures_in_sim() {
    match seeded(
        "blaze-proc-macro",
        module_path!(),
        "c_probe_repair_lock_crash",
        Seeds::DEFAULT.from(0, 300),
        Given::NOTHING,
        |_: &Cx, io: Io| c_probe_repair_sim_program(&io, RecordPlant::None),
    ) {
        Ok(passed) => {
            assert!(passed.counts.cuts > 100, "too few power cuts: {:?}", passed.counts);
            assert!(passed.counts.failures > 100, "too few failures: {:?}", passed.counts);
        }
        Err(failed) => panic!("{failed}"),
    }
}

#[test]
#[cfg(feature = "runtime")]
fn c_probe_repair_lock_sim_catches_unserialized_repair() {
    match seeded(
        "blaze-proc-macro",
        module_path!(),
        "c_probe_repair_lock_planted_bug",
        Seeds::DEFAULT.from(0, 32),
        Given::NOTHING,
        |_: &Cx, io: Io| c_probe_repair_sim_program(&io, RecordPlant::UnserializedRepair),
    ) {
        Ok(passed) => panic!("planted UnserializedRepair was not caught in {} starts", passed.starts),
        Err(failed) => {
            let said = std::format!("{failed}");
            assert!(said.contains("c-probe repair oracle"), "planted UnserializedRepair failed otherwise: {said}");
        }
    }
}

/// Deterministic short-read simulation for `DirStore::{get_c_probe, put_c_probe}` using
/// `Sim::short_reads`: forces repeated short positional reads (`one_in = 1`) on `c-probe/` and
/// verifies that a valid sealed record is read whole without triggering false corruption repair,
/// while a conflicting `put_c_probe` is rejected with `OtherBytes`.
#[cfg(feature = "runtime")]
fn run_c_probe_short_reads_dst(plant: RecordPlant) -> Result<(), &'static str> {
    let alloc = blaze_own::testing::heap().alloc();
    for seed in 0..32u32 {
        let io = Io::sim(u64::from(seed));
        let dir = io.need_fs().map_err(|_| "no fs")?.root();
        let store = DirStore::on(OnDir { cx: io.spawner(), boot: io.boot().ok(), dir }, plant);
        let k = key(seed + 100);
        let want_a = b"canonical-c-probe-answer-payload-long-enough-to-split-under-short-reads-1234567890";
        let want_b = b"conflicting-c-probe-answer-that-must-never-overwrite-a-valid-sealed-record-0987654";
        store.put_c_probe(&k, want_a).map_err(|_| "initial put")?;
        let c_probe_dir = blaze_core::FileName::new("c-probe").ok_or("c-probe dir")?;
        let installed = io.with_sim(|sim| sim.short_reads(c_probe_dir, 1));
        if installed.is_none() {
            return Err("expected simulated world");
        }
        let got = store.get_c_probe(&k, alloc).map_err(|_| "get under short_reads")?;
        if got.as_deref() != Some(want_a.as_slice()) {
            return Err("c-probe short-read oracle: truncated valid sealed record");
        }
        match store.put_c_probe(&k, want_b) {
            Err(FilesError::OtherBytes { .. }) => {}
            Ok(()) => return Err("c-probe short-read oracle: falsely repaired and overwrote valid record"),
            Err(_) => return Err("unexpected error"),
        }
        let verify = store.get_c_probe(&k, alloc).map_err(|_| "verify")?;
        if verify.as_deref() != Some(want_a.as_slice()) {
            return Err("c-probe short-read oracle: lost original record");
        }
    }
    Ok(())
}

#[test]
#[cfg(feature = "runtime")]
fn c_probe_short_reads_dst_preserves_valid_records_without_repair() {
    run_c_probe_short_reads_dst(RecordPlant::None).required("short-read loop must preserve valid records");
}

#[test]
#[cfg(feature = "runtime")]
fn c_probe_short_reads_dst_catches_planted_single_read() {
    let err = run_c_probe_short_reads_dst(RecordPlant::SingleReadCProbe)
        .expect_err("planted SingleReadCProbe must be caught under Sim::short_reads");
    assert!(err.contains("c-probe short-read oracle"), "unexpected failure: {err}");
}

/// Cross-world (multi-process) concurrency test for `publish_if_absent`: creates two completely
/// independent `native_world` instances (each starting its own `Io::fresh()` sequence at `0`)
/// sharing the same on-disk directory, synchronizes them on a barrier, and races conflicting
/// `put_c_probe` writes on the same missing key across 32 rounds. Proves sibling temporary
/// filenames include a per-world nonce so independent processes never collide on `.<key>.0.bstd-new`
/// or corrupt the winning sealed record.
#[cfg(feature = "runtime")]
fn run_cross_world_publish_race() -> Result<(), &'static str> {
    let dir_path = std::env::temp_dir().join(std::format!("blaze-cprobe-cross-world-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir_path);
    std::fs::create_dir_all(&dir_path).map_err(|_| "create cross-world dir")?;
    let alloc = blaze_own::testing::heap().alloc();
    let want_a = b"cross-process-answer-A-from-independent-world-1-0123456789abcdef";
    let want_b = b"cross-process-answer-B-from-independent-world-2-fedcba9876543210-extra";

    for round in 0..32u32 {
        let k = key(500 + round);
        let (io_a, root_a) = super::native_world(&dir_path).map_err(|_| "native world A")?;
        let (io_b, root_b) = super::native_world(&dir_path).map_err(|_| "native world B")?;
        let s_a = DirStore::on(OnDir { cx: io_a.spawner(), boot: io_a.boot().ok(), dir: root_a }, RecordPlant::None);
        let s_b = DirStore::on(OnDir { cx: io_b.spawner(), boot: io_b.boot().ok(), dir: root_b }, RecordPlant::None);
        let barrier = std::sync::Barrier::new(2);
        let (ra, rb) = std::thread::scope(|scope| {
            let ta = scope.spawn(|| {
                barrier.wait();
                s_a.put_c_probe(&k, want_a)
            });
            let tb = scope.spawn(|| {
                barrier.wait();
                s_b.put_c_probe(&k, want_b)
            });
            (ta.join(), tb.join())
        });
        let (Ok(ra), Ok(rb)) = (ra, rb) else {
            let _ = std::fs::remove_dir_all(&dir_path);
            return Err("cross-world thread panicked");
        };
        let verify_dir = io_a.need_fs().map_err(|_| "verify fs")?.root();
        let held = DirStore::on(OnDir { cx: io_a.spawner(), boot: io_a.boot().ok(), dir: verify_dir }, RecordPlant::None)
            .get_c_probe(&k, alloc)
            .map_err(|_| "read after cross-world race")?
            .ok_or("record missing after cross-world race")?;
        match (ra, rb) {
            (Ok(()), Err(FilesError::OtherBytes { .. })) => {
                if held.as_slice() != want_a {
                    let _ = std::fs::remove_dir_all(&dir_path);
                    return Err("cross-world winner A corrupted by racing world B temp file");
                }
            }
            (Err(FilesError::OtherBytes { .. }), Ok(())) => {
                if held.as_slice() != want_b {
                    let _ = std::fs::remove_dir_all(&dir_path);
                    return Err("cross-world winner B corrupted by racing world A temp file");
                }
            }
            (Ok(()), Ok(())) => {
                let _ = std::fs::remove_dir_all(&dir_path);
                return Err("cross-world race allowed both conflicting puts to succeed");
            }
            (Err(_), Err(_))
            | (Ok(()), Err(FilesError::World(_) | FilesError::NoTree | FilesError::Effect(_)
                | FilesError::Name { .. } | FilesError::Stopped { .. } | FilesError::RepairAndUnlock { .. }))
            | (Err(FilesError::World(_) | FilesError::NoTree | FilesError::Effect(_)
                | FilesError::Name { .. } | FilesError::Stopped { .. } | FilesError::RepairAndUnlock { .. }), Ok(())) => {
                let _ = std::fs::remove_dir_all(&dir_path);
                return Err("unexpected error in cross-world publish race");
            }
        }
    }
    let _ = std::fs::remove_dir_all(&dir_path);
    Ok(())
}

#[test]
#[cfg(feature = "runtime")]
fn c_probe_cross_world_publish_if_absent_isolates_temp_files() {
    run_cross_world_publish_race().required("independent native worlds must never collide on sibling temp files");
}

/// Deterministic simulation (DST) for cross-world `publish_if_absent` under `bstd::test::seeded`:
/// models two independent OS processes (`peer_a`, `peer_b`, both starting `Io::fresh()` at `0`)
/// sharing the same simulated disk, deterministically interleaves their `stage_publish_if_absent`
/// and `finish_publish_if_absent` phases in BOTH orders (`A-then-B` and `B-then-A`) with
/// `Durable::Yes` across seeded power cuts and sync/I/O failures, and verifies the invariant
/// oracle: every committed record is whole (`want_a` or `want_b`), never torn, and whenever a
/// peer's `finish_publish_if_absent` reports `Ok(true)`, the other peer cannot also win and the
/// durable record on disk matches that winner's exact sealed payload.
///
/// With `planted_shared_temp == true`, both peers omit the per-world nonce (`None`), reproducing
/// the pre-fix `.<leaf>.0.bstd-new` collision bug so the oracle must catch it deterministically.
#[cfg(feature = "runtime")]
fn c_probe_cross_world_sim_program(io: &Io, planted_shared_temp: bool) -> Result<(), FilesError> {
    let dir = io.need_fs().map_err(|_| FilesError::NoTree)?.root();
    let store = DirStore::on(OnDir { cx: io.spawner(), boot: io.boot().ok(), dir }, RecordPlant::None);
    let alloc = blaze_own::testing::heap().alloc();

    let mut buf_a = [0u8; LONGEST];
    let mut buf_b = [0u8; LONGEST];
    let check_oracle = |store: &DirStore| -> Result<(), FilesError> {
        let mut a = [0u8; LONGEST];
        let mut b = [0u8; LONGEST];
        for k in 0..8u32 {
            let want_a = payload(k, &mut a);
            let want_b = payload(k + 16, &mut b);
            if let Some(held) = store.get_c_probe(&key(k), alloc)? {
                assert!(
                    held.as_slice() == want_a || held.as_slice() == want_b,
                    "cross-world publish oracle: key {k} corrupted on disk (len {})",
                    held.len()
                );
            }
        }
        Ok(())
    };
    check_oracle(&store)?;

    let seal_payload = |body: &[u8]| {
        let seal = blaze_ids::ContentId::of(super::SEAL, body).0;
        with alloc = alloc {
            let mut out = crate::guarded::Scratch::with_capacity(body.len() + seal.len());
            out.extend_from_slice(body);
            out.extend_from_slice(&seal);
            out
        }
    };

    for k in 0..8u32 {
        let want_a = payload(k, &mut buf_a);
        let want_b = payload(k + 16, &mut buf_b);
        let sealed_a = seal_payload(want_a);
        let sealed_b = seal_payload(want_b);
        let name = DirStore::named(b"c-probe/", &key(k));
        let rel = bstd::path::Path::new(name.as_str()).map_err(|_| FilesError::NoTree)?;

        // Two independent peer worlds sharing the simulated disk, BOTH starting `fresh() == 0`.
        let (nonce_a, nonce_b) = if planted_shared_temp {
            (None, None)
        } else {
            (Some(0xa11c_e000_0000_0000 | u64::from(k)), Some(0xb0b0_f000_0000_0000 | u64::from(k)))
        };
        let peer_a = io.peer_world_for_test(nonce_a).ok_or(FilesError::NoTree)?;
        let peer_b = io.peer_world_for_test(nonce_b).ok_or(FilesError::NoTree)?;
        let cx_a = peer_a
            .cx(core::time::Duration::from_secs(30), bstd::mem::TASK_FRAME)
            .map_err(|cause| FilesError::Stopped { name, cause: super::RecordStop::Task(cause) })?;
        let cx_b = peer_b
            .cx(core::time::Duration::from_secs(30), bstd::mem::TASK_FRAME)
            .map_err(|cause| FilesError::Stopped { name, cause: super::RecordStop::Task(cause) })?;
        let dir_a = peer_a.need_fs().map_err(|_| FilesError::NoTree)?.root();
        let dir_b = peer_b.need_fs().map_err(|_| FilesError::NoTree)?.root();

        // Both peers stage concurrently BEFORE either calls `Effect::Link`.
        let staged_a = dir_a
            .stage_publish_if_absent(&cx_a, &rel, bstd::fs::Content::bytes(sealed_a.as_slice()), bstd::fs::Durable::Yes)
            .map_err(|_| FilesError::NoTree)?;
        let staged_b = dir_b
            .stage_publish_if_absent(&cx_b, &rel, bstd::fs::Content::bytes(sealed_b.as_slice()), bstd::fs::Durable::Yes)
            .map_err(|_| FilesError::NoTree)?;

        // Exercise both finish interleavings across keys.
        let (won_a, won_b) = if k % 2 == 0 {
            let a = dir_a
                .finish_publish_if_absent(&cx_a, staged_a, bstd::fs::Durable::Yes)
                .map_err(|_| FilesError::NoTree)?;
            let b = dir_b
                .finish_publish_if_absent(&cx_b, staged_b, bstd::fs::Durable::Yes)
                .map_err(|_| FilesError::NoTree)?;
            (a, b)
        } else {
            let b = dir_b
                .finish_publish_if_absent(&cx_b, staged_b, bstd::fs::Durable::Yes)
                .map_err(|_| FilesError::NoTree)?;
            let a = dir_a
                .finish_publish_if_absent(&cx_a, staged_a, bstd::fs::Durable::Yes)
                .map_err(|_| FilesError::NoTree)?;
            (a, b)
        };

        assert!(!(won_a && won_b), "cross-world publish oracle: both peers won on key {k}");
        let held = store.get_c_probe(&key(k), alloc)?;
        if won_a {
            assert!(
                held.as_deref() == Some(want_a),
                "cross-world publish oracle: peer A won on key {k} but disk holds another payload"
            );
        }
        if won_b {
            assert!(
                held.as_deref() == Some(want_b),
                "cross-world publish oracle: peer B won on key {k} but disk holds another payload"
            );
        }
    }
    check_oracle(&store)
}

#[test]
#[cfg(feature = "runtime")]
fn c_probe_cross_world_dst_survives_crashes_and_isolates_peers() {
    match seeded(
        "blaze-proc-macro",
        module_path!(),
        "c_probe_cross_world_publish",
        Seeds::DEFAULT.from(0, 300),
        Given::NOTHING,
        |_: &Cx, io: Io| c_probe_cross_world_sim_program(&io, false),
    ) {
        Ok(passed) => {
            assert!(passed.counts.cuts > 100, "too few power cuts: {:?}", passed.counts);
            assert!(passed.counts.failures > 100, "too few failures: {:?}", passed.counts);
        }
        Err(failed) => panic!("{failed}"),
    }
}

#[test]
#[cfg(feature = "runtime")]
fn c_probe_cross_world_dst_catches_planted_shared_temp_collision() {
    match seeded(
        "blaze-proc-macro",
        module_path!(),
        "c_probe_cross_world_planted_collision",
        Seeds::DEFAULT.from(0, 32),
        Given::NOTHING,
        |_: &Cx, io: Io| c_probe_cross_world_sim_program(&io, true),
    ) {
        Ok(passed) => panic!("planted shared-temp collision was not caught in {} starts", passed.starts),
        Err(failed) => {
            let said = std::format!("{failed}");
            assert!(
                said.contains("cross-world publish oracle"),
                "planted shared-temp collision failed otherwise: {said}"
            );
        }
    }
}

#[test]
fn c_probe_repair_preserves_both_op_and_unlock_errors() {
    let name = super::RecordName::from_ascii(b"c-probe/test");
    let lock_name = super::RecordName::from_ascii(b"c-probe/.repair.lock");
    let combined = super::combine_repair_and_unlock(
        Err(FilesError::OtherBytes { name }),
        Err(FilesError::Stopped { name: lock_name, cause: super::RecordStop::Limit }),
    )
    .expect_err("combined repair + unlock error");
    assert!(matches!(combined, FilesError::RepairAndUnlock { .. }));
    let text = std::format!("{combined}");
    assert!(
        text.contains("holds other bytes") && text.contains("releasing repair lock also failed"),
        "combined repair/unlock error must report both causes: {text}"
    );
    assert!(super::combine_repair_and_unlock(Ok(()), Ok(())).is_ok());
    assert!(matches!(
        super::combine_repair_and_unlock(Ok(()), Err(FilesError::Stopped { name: lock_name, cause: super::RecordStop::Limit })),
        Err(FilesError::Stopped { .. })
    ));
}

/// Scans Rust source `text` (outside `#[cfg(test)]` items and comments) and returns the first line
/// number containing a forbidden ambient `native_world` / `Io::native` / `NativeWorld` call.
fn first_prod_native_world_line(text: &str) -> Option<usize> {
    let mut cfg_test_pending = false;
    let mut cfg_test_depth: usize = 0;
    let mut in_block_comment = false;
    for (idx, raw_line) in text.lines().enumerate() {
        let mut line = raw_line.trim();
        if in_block_comment {
            if let Some((_, after)) = line.split_once("*/") {
                in_block_comment = false;
                line = after.trim();
            } else {
                continue;
            }
        }
        if let Some((before, _)) = line.split_once("//") {
            line = before.trim();
        }
        if let Some((before, rest)) = line.split_once("/*") {
            if !rest.contains("*/") {
                in_block_comment = true;
            }
            line = before.trim();
        }
        if line.is_empty() {
            continue;
        }
        if cfg_test_depth > 0 {
            for b in line.bytes() {
                if b == b'{' {
                    cfg_test_depth += 1;
                } else if b == b'}' {
                    cfg_test_depth -= 1;
                }
            }
            continue;
        }
        if line.starts_with("#[cfg(test)]") {
            cfg_test_pending = true;
            continue;
        }
        if cfg_test_pending {
            if line.starts_with("#[") {
                continue;
            }
            if line.contains('{') {
                let opens = line.bytes().filter(|&b| b == b'{').count();
                let closes = line.bytes().filter(|&b| b == b'}').count();
                cfg_test_depth = opens.saturating_sub(closes);
                cfg_test_pending = false;
                continue;
            }
            if line.ends_with(';') {
                cfg_test_pending = false;
                continue;
            }
            continue;
        }
        if line.contains("native_world(") || line.contains("Io::native(") || line.contains("NativeWorld") {
            return Some(idx + 1);
        }
    }
    None
}

/// Causal regression gate (Rule 23 + Rule 75): verifies zero production `native_world(` /
/// `Io::native(` / `NativeWorld` sites remain anywhere under `crates/blaze-proc-macro/src/`, so
/// parallel build scripts can never exhaust Linux `RLIMIT_MEMLOCK` with `io_uring_setup ENOMEM`.
/// Includes a planted-bug control proving the scanner catches a synthetic production call.
#[test]
fn zero_production_native_world_or_io_native_in_proc_macro_src() {
    // Planted-bug controls (Rule 23): scanner must flag production calls and ignore #[cfg(test)].
    bstd::test::assert_eq!(
        first_prod_native_world_line("fn prod() { let _ = native_world(p); }\n"),
        Some(1),
        "scanner must catch production native_world("
    );
    bstd::test::assert_eq!(
        first_prod_native_world_line("fn prod() {\n    let _ = Io::native(w);\n}\n"),
        Some(2),
        "scanner must catch production Io::native("
    );
    bstd::test::assert_eq!(
        first_prod_native_world_line("#[cfg(test)]\nfn helper() {\n    let _ = native_world(p);\n}\n"),
        None,
        "scanner must allow #[cfg(test)] helpers"
    );

    let (src_io, manifest_root) = super::native_world(super::Path::new(env!("CARGO_MANIFEST_DIR"))).required("manifest dir world");
    let src_root = manifest_root.subdir(&bstd::path::Path::new("src").required("src"));
    let cx = src_io.cx(core::time::Duration::from_secs(60), bstd::mem::TASK_FRAME).required("cx");
    let alloc = blaze_own::testing::heap().alloc();
    let mut files = with alloc = alloc { crate::guarded::Scratch::new() };
    let limits = bstd::fs::WalkLimits { folders: 256, entries: 4096, depth: 16 };
    src_root
        .walk(&cx, None, limits, cx.frame(), |entries, enter| {
            for i in 0..entries.len() {
                if entries.kind(i) == bstd::fs::EntryKind::Dir {
                    enter.enter(i);
                    continue;
                }
                let name = entries.name(i);
                if name.ends_with(".rs") && name != "tests.rs" && !name.ends_with("_tests.rs") {
                    let rel = entries.path(i).required("walk rel path");
                    with alloc = alloc { files.push(rel); }
                }
            }
            Ok::<_, bstd::fs::FsError>(())
        })
        .required("walk src");
    let scanned = files.len();
    for bpath in files.as_slice() {
        let mut bytes = bstd::mem::Bytes::new_in(cx.frame(), "proc-macro src scan");
        src_root.read_all(&cx, bpath, &mut bytes).required("read src file");
        let text = core::str::from_utf8(bytes.as_slice()).required("utf8 src file");
        if let Some(line) = first_prod_native_world_line(text) {
            panic!(
                "production native_world/Io::native call forbidden in crates/blaze-proc-macro/src/{}:{line} (exhausts Linux RLIMIT_MEMLOCK)",
                bpath.as_str()
            );
        }
    }
    assert!(scanned >= 15, "expected to scan >= 15 production .rs files, scanned {scanned}");
}

/// Causal capability-reuse test (Rule 23 + Rule 75 + Rule 102): proves `record::open_fs_root`,
/// `record::subdir_for_abs`, `DirStore::expansions`, `native_script::{listed_under, walk_tree,
/// store_out_dir, remove}`, and `native_unit::{fresh_folder, RunWorkGuard}` all reuse a single
/// caller-provided `Sim` `Io` capability with zero real OS/io_uring worlds opened.
#[test]
fn proc_macro_reuses_caller_sim_io_without_opening_native_worlds() {
    use bstd::mem::TASK_FRAME;

    let sim_io = Io::sim(42);
    let fs = sim_io.need_fs().required("sim fs");
    let cx = sim_io.cx(core::time::Duration::from_secs(60), TASK_FRAME).required("sim cx");

    let fs_root = super::open_fs_root(&cx, &fs, "/work/run").required("open_fs_root on Sim");
    assert!(
        fs_root.world().shares_world(&sim_io),
        "open_fs_root must reuse caller's Sim Io world without spawning a second world"
    );

    let store_dir = super::subdir_for_abs(&fs_root, "/store").required("subdir_for_abs /store");
    assert!(store_dir.world().shares_world(&sim_io), "subdir_for_abs must share caller Io");
    let dir_store = DirStore::expansions(sim_io.spawner(), sim_io.boot().ok(), &store_dir);
    let _ = dir_store.replaced();

    #[cfg(feature = "runtime")]
    {
        use blaze_own::Share as _;
        use bstd::{fs::Durable, path::Path as BPath};

        let alloc = blaze_own::testing::heap().alloc();
        let work_dir = super::subdir_for_abs(&fs_root, "/work").required("subdir_for_abs /work");
        assert!(work_dir.world().shares_world(&sim_io));

        // 1. `native_unit::fresh_folder` + `RunWorkGuard` operate purely on caller's Sim Dir.
        let mut guard = crate::native_unit::RunWorkGuard::with_world(&fs_root, work_dir.share(), alloc);
        let out_folder = crate::native_unit::fresh_folder(
            &work_dir,
            "/work",
            "out/k1",
            &[],
            "sim-pkg 0.1.0",
            alloc,
        )
        .required("fresh_folder on Sim");
        bstd::test::assert_eq!(out_folder.as_str(), "/work/out/k1");
        guard.push_dir("out/k1");

        // Write a file under `/work/out/k1/gen.h` through the same Sim Dir.
        let out_dir = super::subdir_for_abs(&fs_root, "/work/out/k1").required("out dir");
        let f = out_dir.create(&cx, &BPath::new("gen.h").required("rel")).required("create gen.h");
        f.write_at(&cx, 0, b"#define SIM_OK 1\n", Durable::No).required("write gen.h");
        f.close(&cx, Durable::No).required("close gen.h");

        // 2. `native_script::listed_under` + `walk_tree` + `store_out_dir` reuse Sim Dir.
        let listed = crate::native_script::listed_under(&out_dir, "/work/out/k1", alloc).required("listed_under on Sim");
        bstd::test::assert_eq!(listed.len(), 1);
        bstd::test::assert_eq!(listed[0].name.as_str(), "gen.h");

        let (_dirs, files) = crate::native_script::walk_tree(&out_dir, alloc).required("walk_tree on Sim");
        bstd::test::assert_eq!(files.len(), 1);
        bstd::test::assert_eq!(files[0].0.as_str(), "gen.h");

        let mut outputs = blaze_build_script::Outputs::new_in("/target/out", alloc);
        let stored = crate::native_script::store_out_dir(
            &fs_root,
            "/work/out/k1",
            "/work/files",
            &listed,
            &mut outputs,
            blaze_build_script::outputs::FileLimits::DEFAULT,
            alloc,
        )
        .required("store_out_dir on Sim");
        bstd::test::assert_eq!(stored.files, 1);
        assert!(outputs.stored_file("gen.h").is_some(), "stored file recorded under Sim");

        // 3. Drop `RunWorkGuard`: cleans up `/work/out/k1` purely through Sim Dir (zero native_world).
        drop(guard);
        let after_drop = crate::native_script::listed_under(&out_dir, "/work/out/k1", alloc).required("listed after drop");
        bstd::test::assert_eq!(after_drop.len(), 0);
    }
}

mod include_reads {
    use crate::TestValue;
    use crate::include_reads::{ReadSet, Scope};

    fn encoded(reads: &ReadSet) -> blaze_build_script::guarded::GuardedVec<'static, u8> {
        let mut wire = blaze_build_script::guarded::GuardedVec::new_in(blaze_own::testing::heap().alloc());
        reads.encode(|part| wire.extend_from_slice(part));
        wire
    }

    #[test]
    fn capture_and_replay_use_the_compilers_bytes_and_propagate_errors() {
        use std::io::{Error, ErrorKind};
        let mut reads = ReadSet::default();
        let empty = reads.digest();
        assert_eq!(empty, blaze_sha256::digest(b"blaze compile-time include reads 1\0BZIR01\0\0\0\0"));
        let data = b"packed bytes".as_slice();
        let captured = reads.capture(Scope::Pack, "lib/data", |scope, path| {
            assert_eq!((scope, path), (Scope::Pack, "lib/data"));
            Ok(Some(data))
        }).required("capture pack slice");
        assert_eq!(captured, Some(data));
        reads.capture(Scope::External, "dep/missing", |_, _| Ok(None::<Vec<u8>>)).required("miss");
        let key = reads.cache_key(&empty);
        assert_ne!(key, reads.digest());
        assert_ne!(key, reads.cache_key(&[0; 32]));
        assert_ne!(key, ReadSet::default().cache_key(&empty));
        let error = reads.capture::<Vec<u8>>(Scope::Package, "denied", |_, _| {
            Err(Error::from(ErrorKind::PermissionDenied))
        }).expect_err("access failure is not absence");
        assert_eq!(error.kind(), ErrorKind::PermissionDenied);
        assert_eq!(key, reads.cache_key(&empty));
        reads.verify_with(|scope, _| Ok((scope == Scope::Pack).then(|| blaze_sha256::digest(data))))
            .required("same pack and external inputs");
        assert!(reads.verify_with(|_, _| Ok(None)).is_err());
        assert!(reads.verify_with(|_, _| Err(Error::from(ErrorKind::PermissionDenied))).is_err());
    }

    #[test]
    fn canonical_observations_preserve_scope_absence_and_contents() {
        let mut reads = ReadSet::default();
        reads.record(Scope::Package, "src/z", Some(b"\xff")).required("binary include");
        reads.record(Scope::Package, "src/a", None).required("missing");
        reads.record(Scope::Workspace, "src/a", Some(b"")).required("empty");
        let mut reversed = ReadSet::default();
        reversed.record(Scope::Workspace, "src/a", Some(b"")).required("empty");
        for _ in 0..2 {
            reversed.record(Scope::Package, "src/a", None).required("same miss");
            reversed.record(Scope::Package, "src/z", Some(b"\xff")).required("same bytes");
        }
        let wire = encoded(&reads);
        assert_eq!(wire, encoded(&reversed));
        assert_eq!(reads.digest(), reversed.digest());
        assert_ne!(reads.digest(), blaze_sha256::digest(&wire));
        assert_eq!(ReadSet::decode(&wire).required("canonical manifest"), reads);
        assert!(reads.record(Scope::Package, "src/z", Some(b"\xfe")).is_err());
        assert!(reads.record(Scope::Package, "src/z", None).is_err());
        assert!(reads.record(Scope::Package, "src/a", Some(b"")).is_err());

        let single = |scope, bytes: Option<&[u8]>| {
            let mut set = ReadSet::default();
            set.record(scope, "same", bytes).required("one read");
            set.digest()
        };
        let empty = single(Scope::Package, Some(b""));
        assert_ne!(empty, single(Scope::Package, None));
        assert_ne!(empty, single(Scope::Package, Some(b"x")));
        for scope in [Scope::Workspace, Scope::Pack, Scope::External] {
            assert_ne!(empty, single(scope, Some(b"")));
        }
    }

    #[test]
    fn decode_refuses_noncanonical_and_unbounded_inputs() {
        let mut reads = ReadSet::default();
        for invalid in ["", "/abs", ".", "a/./b", "a//b", "a/", "../x", "a/../../x", "a\0b", "a\\b"] {
            assert!(reads.record(Scope::Package, invalid, None).is_err(), "{invalid:?}");
        }
        reads.record(Scope::Package, "data", Some(b"bytes")).required("valid path");
        let wire = encoded(&reads);
        assert_eq!(&wire[..6], b"BZIR01");
        for end in 0..wire.len() {
            assert!(ReadSet::decode(&wire[..end]).is_err(), "prefix of length {end}");
        }
        // Magic, count, scope, path length, path, presence and digest.
        for offset in [0, 5, 10, 15, 19] {
            let mut bad = wire.clone();
            bad[offset] = 0xff;
            assert!(ReadSet::decode(&bad).is_err(), "bad byte at {offset}");
        }
        for offset in [6, 11] {
            let mut oversized = wire.clone();
            oversized[offset..offset + 4].copy_from_slice(&u32::MAX.to_le_bytes());
            assert!(ReadSet::decode(&oversized).is_err());
        }
        let mut traversal = wire.clone();
        traversal[15..19].copy_from_slice(b"../x");
        assert!(ReadSet::decode(&traversal).is_err());

        let mut pair = wire.clone();
        pair.extend_from_slice(&wire[10..]);
        assert!(ReadSet::decode(&pair).is_err(), "trailing record");
        pair[6..10].copy_from_slice(&2u32.to_le_bytes());
        assert!(ReadSet::decode(&pair).is_err(), "duplicate record");
        pair[15..19].copy_from_slice(b"zzzz");
        assert!(ReadSet::decode(&pair).is_err(), "out of order");
    }

    #[cfg(unix)]
    #[test]
    fn module_rechecks_optional_sidecar_and_rejects_nonregular_inputs() {
        use std::{fs, os::unix::fs::symlink, os::unix::net::UnixListener};
        use crate::include_reads::{SIDECAR, verify_sidecar};
        use crate::module::{NATIVE_MODULE_FILE, read_module_by_key, sha256_hex};

        let root = std::env::temp_dir().canonicalize().required("temp root")
            .join(format!("bz-ir-{}", std::process::id()));
        fs::create_dir(&root).required("private fixture");
        let dir = root.join("proc-macro/modules/demo");
        fs::create_dir_all(&dir).required("module");
        let input = root.join("data");
        let missing = root.join("optional");
        fs::write(&input, b"abc").required("input");
        fs::write(dir.join(NATIVE_MODULE_FILE), b"library").required("library");
        fs::write(dir.join("module-sha256"), sha256_hex(b"library")).required("digest");
        fs::write(dir.join("macros"), "").required("exports");
        fs::write(dir.join("decls"), "decls").required("declarations");
        let lookup = || read_module_by_key(&root, "demo".to_owned(), "demo", "1");
        let record = lookup().required("legacy record");
        record.module_bytes().required("legacy load");
        let sidecar = dir.join(SIDECAR);
        symlink("missing-manifest", &sidecar).required("dangling sidecar");
        assert!(verify_sidecar(&dir).is_err(), "a dangling link is not a legacy record");
        fs::remove_file(&sidecar).required("unlink sidecar");

        let mut reads = ReadSet::default();
        reads.record(Scope::Package, "data", Some(b"abc")).required("present");
        reads.record(Scope::Package, "optional", None).required("absent");
        reads.verify_at(&root).required("unchanged");
        reads.write_sidecar(&dir, |_| Ok(root.clone())).required("publish");
        verify_sidecar(&dir).required("verify");
        let mut broken = fs::read(dir.join(SIDECAR)).required("read sidecar");
        let last = broken.last_mut().required("seal");
        *last ^= 1;
        fs::write(dir.join(SIDECAR), broken).required("damage seal");
        assert!(verify_sidecar(&dir).is_err());
        reads.write_sidecar(&dir, |_| Ok(root.clone())).required("replace sidecar");
        lookup().required("current record").module_bytes().required("current load");

        fs::write(&input, b"abd").required("same size mutation");
        assert!(lookup().is_err());
        assert!(record.module_bytes().is_err());
        fs::remove_file(&input).required("delete");
        assert!(reads.verify_at(&root).is_err());
        fs::write(&input, b"abc").required("restore");
        fs::write(&missing, b"").required("create empty");
        assert!(verify_sidecar(&dir).is_err());
        fs::remove_file(&missing).required("remove empty");
        symlink("absent", &missing).required("dangling link");
        assert!(reads.verify_at(&root).is_err());
        fs::remove_file(&missing).required("unlink");
        fs::remove_file(&input).required("replace");
        fs::create_dir(&input).required("directory");
        assert!(reads.verify_at(&root).is_err());
        fs::remove_dir(&input).required("remove directory");
        let socket = UnixListener::bind(&input).required("socket");
        assert!(reads.verify_at(&root).is_err());
        drop(socket);
        fs::remove_file(&input).required("remove socket");
        fs::write(&input, b"abc").required("restore");
        verify_sidecar(&dir).required("restored");
        symlink(".", root.join("alias")).required("intermediate link");
        let mut alias = ReadSet::default();
        alias.record(Scope::Package, "alias/data", Some(b"abc")).required("logical path");
        assert!(alias.verify_at(&root).is_err(), "matching bytes through a symlink");
        fs::write(dir.join(SIDECAR), b"truncated").required("corrupt manifest");
        assert!(record.module_bytes().is_err());
        fs::remove_dir_all(&root).required("remove fixture");
    }
}

#[test]
fn token_of_rejects_noncanonical_flags_and_padding() {
    assert_eq!(super::token_of([0, 2, 0, 0, 0, 0, 0, 0]), None);
    assert_eq!(super::token_of([0, 0, 0, 1, 0, 0, 0, 0]), None);
    assert_eq!(super::token_of([1, 0, 1, 0, b'+', 0, 0, 0]), None);
    assert_eq!(super::token_of([2, 0, 4, 1, 0, 0, 0, 0]), None);
    assert_eq!(super::token_of([3, 0, 0, 0, 0, 0, 0, 1]), None);
    assert_eq!(super::token_of([4, 1, 1, 0, 0, 0, 0, 0]), None);
    assert!(super::token_of([0, 1, 0, 0, 0, 0, 0, 0]).is_some());
    assert!(super::token_of([2, 0, 5, 2, 0, 0, 0, 0]).is_some());
}
