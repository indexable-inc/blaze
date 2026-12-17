//! [`Snapshot`]'s promise (snapshot.rs), on blaze-core's simulation (rules 43, 64): histories of
//! puts, phase commits, snapshots held by several readers, compactions, crashes (process death
//! and power cuts, one inside a commit), drawn from one tape.
//!
//! The invariant, checked through every live snapshot after every step:
//!
//! - every key committed before the snapshot was taken reads its exact bytes through it, for as
//!   long as it lives (through later puts, commits, and compactions that replace the segments
//!   it lists);
//! - every other key (never put, put and not committed at the take, or committed after it) is
//!   absent through it;
//! - after every snapshot is dropped and a later commit and compaction ran, a NEW snapshot reads
//!   everything committed, and nothing else.
//!
//! A commit cut by a power failure is all or nothing: after the reopen its records are all there
//! or none (read through the `Lent`, the model's independent source), and the model takes what
//! the store kept.
//!
//! The planted controls, each caught by the oracle as its own [`SnapBroken`] variant (D165): a
//! snapshot that commits the arena first (sees a put not yet committed), a lookup by the key's
//! first eight bytes alone (keys here share their first eight bytes in four groups, so it
//! returns another key's bytes), and a snapshot taken without making the store whole (a lazy
//! reopen's rows not mapped).
//!
//! The model is `value(n)` under `key(n)`, never another store's answer.

use core::fmt;
use std::{collections::BTreeSet, path::Path, time::Instant};

use blaze_core::{
    FileName,
    sim::{Faults, Sim},
    temp::TempDir,
    threads::Threads,
};
use blaze_ids::ContentId;
use blaze_keyed::{
    kind::{Namespace, Tag},
    store::StoreError,
};
use blaze_mem::Frame;
use blaze_sim::{Broken, Config as SimConfig, Tape};

use super::super::{
    Visibility,
    core::{GRACE_NS, Liveness, PlainConfig, Probe, TAGS, TIER_SEGMENTS_MOST},
    driven::{Cut, Driven},
    format::record_crc,
    lent::{Lent, LentError},
    par::Serial,
    test_root,
};
use super::{GraceDeadline, LazyOutcome, ListedBacking, Snapshot, SnapshotError, SnapshotPlant};
use crate::{Key, must_err, must_ok, must_some};

/// Where a read that broke the invariant was made.
#[derive(Clone, Copy, Debug)]
enum Through {
    Snapshot,
    AfterCutCommit,
}

/// What broke a history (D165): one variant per invariant, so a control names the one it must
/// trip as a pattern, and the store's own refusals carried as their typed errors (moved in, so
/// nothing is dropped: errors-must-be-handled.md). `Display` is only what a person reads.
#[derive(Debug)]
enum SnapBroken {
    /// A read gave another key's bytes, or bytes no key was put with.
    OtherBytes { key: u32, through: Through },
    /// A key not committed when the snapshot was taken read through it.
    Uncommitted { key: u32, generation: u64, segments: usize },
    /// A committed key was absent through the snapshot.
    Absent { key: u32, generation: u64, segments: usize },
    /// A cut commit left `kept` of its `of` records: a commit is all or nothing.
    CutPartial { kept: usize, of: usize },
    /// A commit that returned lost its `of` records to a power cut (durable).
    ReturnedLost { of: usize },
    /// The store did not open in process `process`.
    Open { process: u64, why: StoreError },
    /// The `Lent` refused a step of the history (`doing`, of key `key` where it has one).
    Refused { doing: &'static str, key: Option<u32>, why: LentError },
    /// A snapshot could not be taken (`key` `None`), or a read of key `key` through it was refused.
    Snapshot { key: Option<u32>, why: SnapshotError },
}

impl fmt::Display for SnapBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SnapBroken::OtherBytes { key, through } => write!(f, "{through:?}: key {key} read another key's bytes, or bytes no key was put with"),
            SnapBroken::Uncommitted { key, generation, segments } => {
                write!(f, "a key not committed when the snapshot was taken read through it (key {key}, snapshot of generation {generation}, {segments} segments)")
            }
            SnapBroken::Absent { key, generation, segments } => write!(f, "a committed key was absent through the snapshot (key {key}, snapshot of generation {generation}, {segments} segments)"),
            SnapBroken::CutPartial { kept, of } => write!(f, "a cut commit left {kept} of its {of} records: a commit is all or nothing"),
            SnapBroken::ReturnedLost { of } => write!(f, "a commit that returned lost its {of} records to a power cut (durable)"),
            SnapBroken::Open { process, why } => write!(f, "the store did not open in process {process}: {why}"),
            SnapBroken::Refused { doing, key: None, why } => write!(f, "{doing} was refused: {why}"),
            SnapBroken::Refused { doing, key: Some(key), why } => write!(f, "{doing} of key {key} was refused: {why}"),
            SnapBroken::Snapshot { key: None, why } => write!(f, "a snapshot could not be taken: {why}"),
            SnapBroken::Snapshot { key: Some(key), why } => write!(f, "a snapshot read of key {key} was refused: {why}"),
        }
    }
}

/// The oracle's finding.
type Broke = Broken<SnapBroken>;

/// The `Lent`'s refusal of `doing` (of key `key`), as the oracle's finding: the error moved in.
fn refused(doing: &'static str, key: Option<u32>, why: LentError) -> Broke {
    Broken::Oracle(SnapBroken::Refused { doing, key, why })
}

/// A finding of the oracle's own.
fn oracle(broken: SnapBroken) -> Broke {
    Broken::Oracle(broken)
}

blaze_sim::plants! {
    /// The bugs of [`SnapshotPlant`] a history over `Visibility::AfterCommit` can have (the
    /// shared arena's two are arena_tests.rs's: [`blaze_sim::controls`] runs every plant of the
    /// enum it is given, and these histories never read the shared arena).
    enum SnapPlant breaks SnapBroken {
        None,
        /// [`SnapshotPlant::CommitsFirst`].
        CommitsFirst => SnapBroken::Uncommitted { .. },
        /// [`SnapshotPlant::ShortPrefix`].
        ShortPrefix => SnapBroken::OtherBytes { .. },
        /// [`SnapshotPlant::SkipsMapAll`].
        SkipsMapAll => SnapBroken::Absent { .. },
    }
}

impl SnapPlant {
    fn snapshot(self) -> SnapshotPlant {
        match self {
            SnapPlant::None => SnapshotPlant::None,
            SnapPlant::CommitsFirst => SnapshotPlant::CommitsFirst,
            SnapPlant::ShortPrefix => SnapshotPlant::ShortPrefix,
            SnapPlant::SkipsMapAll => SnapshotPlant::SkipsMapAll,
        }
    }
}

/// A process's store, its arena in the run's frame.
type Store<'f> = Lent<Sim, &'f Frame>;

const TAG: Tag = Tag(1);
/// The keys a history draws from: `0..KEYS`.
const KEYS: u32 = 48;
/// A fill commits this many segments of one fresh key each: tiny segments all of tier 0, past
/// its `K` ([`TIER_SEGMENTS_MOST`]), so the next compaction merges.
const FILL: u32 = blaze_int::Cast::<usize, u32>::narrow_or_stop(TIER_SEGMENTS_MOST) + 1;
/// At most this many fills a history; the fills' keys are `KEYS..ALL`.
const FILLS_MOST: u32 = 2;
/// Every key a history may put is below `ALL`; `ALL` itself is never put (an absent key).
const ALL: u32 = KEYS + FILL * FILLS_MOST;
/// Keys share their first eight bytes in this many groups (`n % PREFIXES`).
const PREFIXES: u32 = 4;
/// Readers, each holding at most one snapshot.
const READERS: usize = 4;

/// What a passing run has to have reached at least once.
const REACH: &[&str] = &[
    "a compaction merged segments while a snapshot lived",
    "a key committed after a live snapshot was taken was absent through it",
    "a snapshot was taken right after a reopen",
    "a cut commit was resolved",
];

fn cfg(process: u64, boot: u64, root: &Frame) -> PlainConfig<&Frame> {
    let mut writes = Vec::new_in(root);
    writes.push(Namespace::LOCAL);
    let mut reads = Vec::new_in(root);
    reads.push(Namespace::LOCAL);
    PlainConfig {
        dir: must_some(FileName::new("plain"), "a name"),
        tags: process * TAGS,
        cap_bytes: u64::MAX,
        boot,
        nonce: 1300 + process,
        // A power cut is part of the history, so a commit that returned is durable.
        durable: true,
        machine: PlainConfig::empty_machine(root),
        writes,
        reads,
        liveness: Liveness::Everything,
        lock_step: crate::plain::LockStep::Backoff,
    }
}

/// Key `n`: a digest whose first eight bytes are its group's (`n % PREFIXES`), so the index's
/// interpolation prefix collides between keys of one group.
fn key(n: u32) -> Key {
    let mut bytes = ContentId::of("plain snapshot test key", &n.to_le_bytes()).0;
    let prefix = ContentId::of("plain snapshot test prefix", &(n % PREFIXES).to_le_bytes()).0;
    bytes[..8].copy_from_slice(&prefix[..8]);
    Key(ContentId(bytes))
}

/// Record `n`'s one value (rule 21): its number first, so no two keys hold equal bytes; 4 to
/// 303 bytes, some ending inside a block.
fn value(n: u32) -> Vec<u8> {
    let mut bytes = n.to_le_bytes().to_vec();
    bytes.extend((0..(blaze_int::idx(n) * 37) % 300).map(|i| blaze_int::idx(n).wrapping_mul(29).wrapping_add(i).to_le_bytes()[0]));
    bytes
}

fn open(sim: Sim, process: u64, boot: u64, root: &Frame) -> Result<Store<'_>, Broke> {
    let store = Driven::with(sim, Path::new("/sim"), cfg(process, boot, root), root).map_err(|why| oracle(SnapBroken::Open { process, why }))?;
    Ok(Lent::new(store, root))
}

#[derive(Clone, Debug)]
enum Op {
    /// Puts, then a commit: one phase of the engine.
    Phase(Vec<u32>),
    /// A put left in the arena (committed by a later commit, or lost by a crash).
    Put(u32),
    Commit,
    /// The reader takes a new snapshot (its old one dropped).
    Take(usize),
    /// The reader drops its snapshot.
    Drop(usize),
    /// [`FILL`] phases of one fresh key each (nothing after [`FILLS_MOST`] fills).
    Fill,
    Compact,
    /// The process ends: by its death alone, or by a power cut.
    Crash { power: bool },
    /// A commit cut after this many completions, then a power cut.
    CutCommit(u32),
}

fn draw_key(tape: &Tape) -> u32 {
    must_ok(u32::try_from(tape.below(u64::from(KEYS), "key")), "key fits u32")
}

fn op(tape: &Tape) -> Op {
    match tape.below(16, "op") {
        0..=4 => Op::Phase(tape.vec(1..=3, "phase keys", draw_key)),
        5 | 6 => Op::Put(draw_key(tape)),
        7 => Op::Commit,
        8 | 9 => Op::Take(tape.index(READERS, "reader")),
        10 => Op::Fill,
        11 => Op::Drop(tape.index(READERS, "reader")),
        12 | 13 => Op::Compact,
        14 => Op::Crash { power: tape.coin("power cut") },
        15.. => Op::CutCommit(tape.int_in(0..=40u32, "cut after")),
    }
}

/// A reader's snapshot and the keys committed when it was taken.
struct Reader<'f> {
    snapshot: Snapshot<&'f Frame>,
    committed: BTreeSet<u32>,
}

/// The invariant for one snapshot: `committed` (at its take) read exactly, everything else
/// absent. `now`: what is committed now, to mark a key committed since that it does not see.
fn sweep(tape: &Tape, reader: &Reader<'_>, now: &BTreeSet<u32>) -> Result<(), Broke> {
    for n in 0..=ALL {
        let got = reader.snapshot.get(&key(n)).map_err(|why| oracle(SnapBroken::Snapshot { key: Some(n), why }))?;
        let was = reader.committed.contains(&n);
        let (generation, segments) = (reader.snapshot.generation(), reader.snapshot.segments());
        match got {
            Some(bytes) if bytes != value(n).as_slice() => return Err(oracle(SnapBroken::OtherBytes { key: n, through: Through::Snapshot })),
            Some(_) if !was => return Err(oracle(SnapBroken::Uncommitted { key: n, generation, segments })),
            None if was => return Err(oracle(SnapBroken::Absent { key: n, generation, segments })),
            Some(_) | None => {}
        }
        if got.is_none() && !was && now.contains(&n) {
            tape.reached("a key committed after a live snapshot was taken was absent through it");
        }
    }
    Ok(())
}

/// A snapshot of `lent`, its list in the same frame as the store's arena.
fn take<'f>(lent: &Store<'f>, plant: SnapshotPlant) -> Result<Snapshot<&'f Frame>, Broke> {
    lent.snapshot_planted(*lent.alloc(), plant).map_err(|why| oracle(SnapBroken::Snapshot { key: None, why }))
}

/// The process gone (every snapshot with it), the machine after `power`, the next process.
fn reopen<'f>(lent: Store<'f>, power: bool, process: &mut u64, boot: &mut u64) -> Result<Store<'f>, Broke> {
    let root: &'f Frame = *lent.alloc();
    let mut sim = lent.into_store().into_driver();
    if power {
        sim.crash();
        // A power cut boots the machine again (plain_place_tests.rs `process_in_boot`).
        *boot += 1;
    } else {
        sim.processes_died();
    }
    *process += 1;
    open(sim, *process, *boot, root)
}

/// One history under `plant`: see the module's docs. Each history is a run of its own: its
/// processes' arenas and its snapshots in a frame of that run, given back before the next.
fn history(tape: &Tape, plant: SnapPlant) -> Result<(), Broke> {
    let plant = plant.snapshot();
    let seed = tape.next_u64("sim seed");
    let ops = tape.vec(1..=80, "ops", op);
    let (mut process, mut boot) = (1u64, 1u64);
    let root = test_root();
    let mut lent = open(Sim::new(seed, Faults::default()), process, boot, &root)?;
    let mut committed: BTreeSet<u32> = BTreeSet::new();
    let mut pending: BTreeSet<u32> = BTreeSet::new();
    const { assert!(READERS <= 64); }
    let mut readers: [Option<Reader<'_>>; READERS] = core::array::from_fn(|_| None);
    // No commit, put or compaction since the open: the store may not be whole yet.
    let mut fresh = false;
    let mut fills = 0u32;
    let put = |lent: &Store<'_>, n: u32, committed: &BTreeSet<u32>, pending: &mut BTreeSet<u32>| -> Result<(), Broke> {
        lent.put(&key(n), Namespace::LOCAL, TAG, &value(n)).map_err(|why| refused("a put", Some(n), why))?;
        if !committed.contains(&n) {
            pending.insert(n);
        }
        Ok(())
    };
    for op in ops {
        match op {
            Op::Phase(keys) => {
                for n in keys {
                    put(&lent, n, &committed, &mut pending)?;
                }
                lent.commit().map_err(|why| refused("a phase's commit", None, why))?;
                committed.append(&mut pending);
                fresh = false;
            }
            Op::Put(n) => {
                put(&lent, n, &committed, &mut pending)?;
                fresh = false;
            }
            Op::Commit => {
                lent.commit().map_err(|why| refused("a commit", None, why))?;
                committed.append(&mut pending);
                fresh = false;
            }
            Op::Take(at) => {
                if fresh {
                    tape.reached("a snapshot was taken right after a reopen");
                }
                readers[at] = None;
                readers[at] = Some(Reader { snapshot: take(&lent, plant)?, committed: committed.clone() });
            }
            Op::Drop(at) => readers[at] = None,
            Op::Fill if fills < FILLS_MOST => {
                for i in 0..FILL {
                    put(&lent, KEYS + fills * FILL + i, &committed, &mut pending)?;
                    lent.commit().map_err(|why| refused("a fill's commit", None, why))?;
                    committed.append(&mut pending);
                }
                fills += 1;
                fresh = false;
            }
            Op::Fill => {}
            Op::Compact => {
                let slices = lent.compact(8).map_err(|why| refused("a compaction", None, why))?;
                let merged = slices.iter().any(|it| it.segments > 0 && !it.aborted);
                if merged && readers.iter().any(Option::is_some) {
                    tape.reached("a compaction merged segments while a snapshot lived");
                }
                fresh = false;
            }
            Op::Crash { power } => {
                readers.iter_mut().for_each(|reader| *reader = None);
                pending.clear();
                lent = reopen(lent, power, &mut process, &mut boot)?;
                fresh = true;
            }
            Op::CutCommit(after) => {
                readers.iter_mut().for_each(|reader| *reader = None);
                let cut: BTreeSet<u32> = core::mem::take(&mut pending);
                lent.cut(Some(Cut::After(after)));
                let returned = super::super::lent::reached_or_cut(lent.commit()).map_err(|why| refused("a cut commit (by more than the cut)", None, why))?;
                lent = reopen(lent, true, &mut process, &mut boot)?;
                fresh = true;
                // What the store kept of the cut commit, read through the `Lent` (not a
                // snapshot): all of it, or none, and all of it when the commit returned (durable).
                let mut kept = 0usize;
                for &n in &cut {
                    match lent.get(&key(n)).map_err(|why| refused("a read after a cut commit", Some(n), why))? {
                        Some(got) if got.bytes != value(n).as_slice() => return Err(oracle(SnapBroken::OtherBytes { key: n, through: Through::AfterCutCommit })),
                        Some(_) => kept += 1,
                        None => {}
                    }
                }
                if kept != 0 && kept != cut.len() {
                    return Err(oracle(SnapBroken::CutPartial { kept, of: cut.len() }));
                }
                if returned && kept != cut.len() {
                    return Err(oracle(SnapBroken::ReturnedLost { of: cut.len() }));
                }
                if kept == cut.len() {
                    committed.extend(cut);
                }
                tape.reached("a cut commit was resolved");
            }
        }
        for reader in readers.iter().flatten() {
            sweep(tape, reader, &committed)?;
        }
    }
    // Every snapshot dropped; a later commit and a compaction; a NEW snapshot reads everything.
    readers.iter_mut().for_each(|reader| *reader = None);
    lent.commit().map_err(|why| refused("the last commit", None, why))?;
    committed.append(&mut pending);
    lent.compact(8).map_err(|why| refused("the last compaction", None, why))?;
    let last = Reader { snapshot: take(&lent, plant)?, committed: committed.clone() };
    sweep(tape, &last, &committed)
}

/// The invariant: through commits, compactions that replace the segments a live
/// snapshot lists, process deaths and power cuts (one inside a commit), every key committed
/// before a snapshot reads its exact bytes through it and every other key is absent; a new
/// snapshot after a commit and a compaction reads everything committed.
#[test]
fn a_snapshot_reads_what_was_committed_before_it_through_commits_compactions_and_crashes() {
    blaze_sim::check(SimConfig::DEFAULT.must_reach(REACH), |tape| history(tape, SnapPlant::None));
}

/// Controls: a snapshot that commits the arena first sees a put not committed when it was asked
/// ([`SnapBroken::Uncommitted`]); a lookup by the first eight bytes of the key returns another
/// key's bytes when two keys share them ([`SnapBroken::OtherBytes`]); a snapshot taken without
/// making the store whole (a lazy reopen maps a segment at its first probe) misses committed
/// keys of the rows not mapped yet ([`SnapBroken::Absent`]).
#[test]
fn the_oracle_catches_every_snapshot_plant() {
    blaze_sim::controls(SimConfig::cases(256), history);
}

/// `Snapshot` is read from eight threads at once (std's scoped threads: the `Lent` stays on this
/// one, and only `&Snapshot` crosses), each thread every key in its own order 64 times: each
/// committed key reads its bytes, equal to the `Lent`'s read on this thread; a key put and
/// committed after the take, and a key never put, read absent.
#[test]
fn a_snapshot_is_read_from_eight_threads_at_once() {
    let root = test_root();
    let lent = must_ok(open(Sim::new(7, Faults::default()), 1, 1, &root), "the store opens");
    for phase in 0..4u32 {
        for n in phase * 10..phase * 10 + 10 {
            must_ok(lent.put(&key(n), Namespace::LOCAL, TAG, &value(n)), "a put");
        }
        must_ok(lent.commit(), "a phase's commit");
    }
    // Shared by eight threads, the snapshot's list needs a `Sync` allocator, which a frame is
    // not: blaze-mem's class pools, counted to the store's tag. The one test that names them:
    // the tree has no owned `Sync` allocator yet (the missing piece: `Allocator` for
    // `&blaze_mem::Arena`, or a `Headed + Sync` arena handing out `SharedAlloc`).
    let snapshot = must_ok(
        lent.snapshot_in(blaze_mem::Kept(blaze_mem::Tag::Store)),
        "a snapshot after the commits",
    );
    // After the take: put and committed, absent through the snapshot.
    for n in 40..KEYS {
        must_ok(lent.put(&key(n), Namespace::LOCAL, TAG, &value(n)), "a put after the snapshot");
    }
    must_ok(lent.commit(), "a commit after the snapshot");
    for n in 0..40 {
        let through = must_ok(snapshot.get(&key(n)), "a snapshot read");
        let lent_read = must_ok(lent.get(&key(n)), "a lent read").map(|got| got.bytes);
        assert_eq!(through, lent_read, "key {n}: the snapshot and the Lent disagree");
    }
    let snapshot = &snapshot;
    std::thread::scope(|scope| {
        let readers: Vec<_> = (0..8u32)
            .map(|t| {
                scope.spawn(move || {
                    for round in 0..64u32 {
                        for i in 0..=KEYS {
                            let n = (i + t * 5 + round) % (KEYS + 1);
                            let got = must_ok(snapshot.get(&key(n)), "a snapshot read");
                            if n < 40 {
                                assert_eq!(got, Some(value(n).as_slice()), "thread {t}, key {n}");
                            } else {
                                assert_eq!(got, None, "thread {t}, key {n}: committed after the take, or never put");
                            }
                        }
                    }
                })
            })
            .collect();
        for reader in readers {
            must_ok(reader.join(), "a reader thread");
        }
    });
    println!("snapshot: 8 threads read {} keys 64 times each through one snapshot of {} segments: every committed key's bytes, every later key absent", KEYS + 1, snapshot.segments());
}

fn host_store<'f>(dir: &TempDir, process: u64, boot: u64, root: &'f Frame) -> Driven<Threads, &'f Frame> {
    must_ok(std::fs::create_dir_all(dir.join("plain")), "plain dir");
    let driver = Threads::new(dir.path(), 1);
    must_ok(Driven::with(driver, dir.path(), cfg(process, boot, root), root), "host store opens")
}

/// Each group becomes one segment. The caller can damage the tail after the writer drops.
fn write_segments(dir: &TempDir, root: &Frame, groups: &[&[u32]]) -> std::path::PathBuf {
    let writer = Lent::new(host_store(dir, 1, 1, root), root);
    for group in groups {
        for &n in *group {
            must_ok(writer.put(&key(n), Namespace::LOCAL, TAG, &value(n)), "put");
        }
        must_ok(writer.commit(), "commit");
    }
    writer.store_with(|store| {
        let rows = store.core().named_rows();
        assert_eq!(rows.len(), groups.len());
        let tail = must_some(rows.last(), "a segment");
        assert!(!tail.sealed);
        dir.join(store.core().segment_file(tail.id).as_str())
    })
}

#[test]
fn snapshot_rejects_same_boot_entries_pointing_into_framing() {
    use blaze_keyed::store::{ALIGN, ENTRY, FOOTER};

    for into_index in [false, true] {
        let dir = TempDir::for_test("blaze-cas-snapshot-place");
        let root = test_root();
        let file = write_segments(&dir, &root, &[&[0]]);
        let mut bytes = must_ok(std::fs::read(&file), "read segment");
        let index = bytes.len() - FOOTER - ENTRY;
        let place = if into_index { must_ok(u64::try_from(index), "index fits u64") / ALIGN } else { 0 };
        bytes[index + 32..index + 37].copy_from_slice(&place.to_le_bytes()[..5]);
        must_ok(std::fs::write(file, bytes), "damage just the place");
        let reader = Lent::new(host_store(&dir, 2, 1, &root), &root);
        let snap = must_ok(reader.open_lazy_snapshot_in(&root), "same boot");
        assert!(matches!(snap.get(&key(0)), Err(SnapshotError::LazyMap { why: StoreError::Layout { .. }, .. })));
    }
}

#[test]
fn lazy_snapshot_skips_missing_and_corrupt_earlier_boot_tails() {
    for missing in [false, true] {
        let dir = TempDir::for_test("blaze-cas-snapshot-tail");
        let root = test_root();
        let tail = write_segments(&dir, &root, &[&[0], &[1, 2]]);
        if missing {
            must_ok(std::fs::remove_file(tail), "lose the tail");
        } else {
            let mut bytes = must_ok(std::fs::read(&tail), "read the tail");
            bytes[0] ^= 1;
            must_ok(std::fs::write(tail, bytes), "corrupt without changing length");
        }
        let reader = Lent::new(host_store(&dir, 2, 2, &root), &root);
        let mut snap = must_ok(reader.open_lazy_snapshot_in(&root), "lazy reopen");
        assert_eq!(snap.mapped_segments(), 0);
        assert_eq!(snap.listed[0].seg.count, 2);
        // Force the larger row to be probed even on the older key's Ribbon miss.
        snap.listed[0].sidecar = None;
        for _ in 0..2 {
            assert_eq!(must_ok(snap.get(&key(0)), "probe past the tail"), Some(value(0).as_slice()));
            assert_eq!(must_ok(snap.get(&key(1)), "lost key"), None);
            assert_eq!(snap.mapped_segments(), 1);
        }
        let ListedBacking::Lazy { state, .. } = &snap.listed[0].backing else {
            panic!("expected lazy tail");
        };
        assert!(matches!(state.get(), Some(Ok(LazyOutcome::Dropped))));
    }
}

#[test]
fn lazy_grace_applies_only_to_the_first_unpinned_map() {
    let dir = TempDir::for_test("blaze-cas-snapshot-grace");
    let root = test_root();
    write_segments(&dir, &root, &[&[0]]);
    let mut reader = host_store(&dir, 2, 1, &root);
    let plain = reader.core();
    let opened = plain.opened_ns();
    let late = opened + GRACE_NS + 1;
    let lost = StoreError::Lost {
        segment: plain.named_rows()[0].id,
        generation: plain.generation(),
        what: Probe::LATE_MAP,
    };
    assert!(matches!(
        Snapshot::of_lazy(plain, dir.path(), late, &root),
        Err(SnapshotError::LazyMap { why, .. }) if why == lost
    ));

    // Expire the stored deadline deterministically, before and after first use.
    for map_first in [false, true] {
        let mut snap = must_ok(Snapshot::of_lazy(plain, dir.path(), opened, &root), "within grace");
        if map_first {
            assert_eq!(must_ok(snap.get(&key(0)), "initial map"), Some(value(0).as_slice()));
        }
        let ListedBacking::Lazy { grace_deadline, .. } = &mut snap.listed[0].backing else {
            panic!("expected lazy row");
        };
        assert!(grace_deadline.is_some());
        *grace_deadline = Some(GraceDeadline {
            mono: Instant::now() - core::time::Duration::from_nanos(1),
            wall_ns: opened,
        });
        if map_first {
            assert_eq!(must_ok(snap.get(&key(0)), "mapping survives grace"), Some(value(0).as_slice()));
        } else {
            assert!(matches!(snap.get(&key(0)), Err(SnapshotError::LazyMap { why, .. }) if why == lost));
            assert_eq!(snap.mapped_segments(), 0);
        }
    }
    reader.set_session_pinned(true);
    let pinned = must_ok(Snapshot::of_lazy(reader.core(), dir.path(), late, &root), "pinned");
    assert!(matches!(&pinned.listed[0].backing, ListedBacking::Lazy { grace_deadline: None, .. }));
    assert_eq!(must_ok(pinned.get(&key(0)), "pinned map"), Some(value(0).as_slice()));
    reader.set_session_pinned(false);
    must_ok(reader.map_all_for_maintenance(), "map in the owner");
    let mapped = must_ok(Snapshot::of_lazy(reader.core(), dir.path(), late, &root), "already mapped");
    assert_eq!(mapped.mapped_segments(), 1);
}

#[test]
fn snapshot_refuses_broken_and_busy_owners_before_sealing() {
    for broken in [false, true] {
        let dir = TempDir::for_test("blaze-cas-snapshot-refusal");
        let root = test_root();
        let mut store = if broken {
            let file = write_segments(&dir, &root, &[&[0]]);
            let mut reader = host_store(&dir, 2, 1, &root);
            must_ok(std::fs::remove_file(file), "remove a same-boot segment");
            let snap = must_ok(
                Snapshot::of_lazy(reader.core(), dir.path(), reader.core().opened_ns(), &root),
                "same boot",
            );
            assert!(matches!(snap.get(&key(0)), Err(SnapshotError::LazyMap { why: StoreError::Os { .. }, .. })));
            assert_eq!(snap.mapped_segments(), 0);
            let why = must_err(reader.get(&key(0)), "missing same-boot file must break the owner");
            assert_eq!(reader.core().broken(), Some(&why));
            reader
        } else {
            host_store(&dir, 1, 1, &root)
        };
        let expected = if broken {
            must_some(store.core().broken(), "recorded segment lost").clone()
        } else {
            assert!(store.core_mut().compact(&mut Vec::new()));
            StoreError::Busy { phase: store.core().what() }
        };
        let lent = Lent::with_visibility(store, &root, Visibility::InArena { shared: blaze_mem::Kept(blaze_mem::Tag::Store) });
        // The empty-store batch path can stage in the shared arena during the pending listing.
        let stage = |n| {
            let bytes = value(n);
            let crc = record_crc(&key(n).0, TAG, &bytes);
            must_ok(
                lent.put_batch_with_crc(Namespace::LOCAL, &[(key(n), TAG, &bytes, crc)], &Serial),
                "stage in empty arena",
            );
        };
        if !broken {
            stage(1);
        }
        for result in [
            lent.store_with(|s| Snapshot::of(s.core(), &root, SnapshotPlant::None)),
            lent.store_with(|s| Snapshot::of_lazy(s.core(), dir.path(), s.core().opened_ns(), &root)),
            lent.open_lazy_snapshot_in(&root),
        ] {
            assert!(matches!(result, Err(SnapshotError::Lent { why: LentError::Store { why, .. }, .. }) if why == expected));
        }
        if !broken {
            stage(2);
            let view = must_some(must_ok(lent.seal_run(), "seal"), "shared arena");
            assert_eq!(view.seen().0, 1, "both puts must still belong to a single run");
        }
    }
}

/// Causal proof (Rule 23): on a real filesystem driver (`Threads::direct_mmap_root().is_some()`),
/// `Lent::open_lazy_snapshot_in` maps **0 segments** upfront and maps ONLY the segment(s) whose
/// Ribbon sidecar matches a queried key — never scanning the whole store on boot.
#[test]
fn open_lazy_snapshot_maps_only_hit_segments_not_whole_store() {
    let dir = TempDir::for_test("blaze-cas-lazy-snap");
    let root = test_root();
    {
        let store = host_store(&dir, 1, 7, &root);
        let lent = Lent::new(store, &root);
        // Commit 8 distinct segments so Ribbon sidecars can reject 7/8 segments on single-key lookup.
        for seg in 0..8u32 {
            for k in 0..4u32 {
                let id = seg * 4 + k;
                must_ok(lent.put(&key(id), Namespace::LOCAL, TAG, &value(id)), "put");
            }
            must_ok(lent.commit(), "commit segment");
        }
    }
    // Reopen fresh (lazy open: 0 segments mapped).
    let store = host_store(&dir, 2, 7, &root);
    let lent = Lent::new(store, &root);
    let snap = must_ok(
        lent.open_lazy_snapshot_in(blaze_mem::Kept(blaze_mem::Tag::Store)),
        "lazy snapshot",
    );
    assert!(snap.segments() >= 8, "expected >= 8 segments, got {}", snap.segments());
    assert_eq!(snap.mapped_segments(), 0, "open_lazy_snapshot_in must map 0 segments upfront");

    // Reading one key maps only the segment(s) passing Ribbon filtering (strictly fewer than all 8).
    let got = must_ok(snap.get(&key(0)), "lazy snapshot get");
    assert_eq!(got, Some(value(0).as_slice()));
    let mapped_after_one = snap.mapped_segments();
    assert!(
        mapped_after_one >= 1 && mapped_after_one < snap.segments(),
        "expected lazy snapshot to map only hit segment(s), got {mapped_after_one} of {}",
        snap.segments()
    );
}
