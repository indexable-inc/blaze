//! The shared arena's promise (arena.rs, `Visibility::InArena`), on blaze-core's simulation
//! (rules 43, 64): histories of puts, snapshot takes held by several readers, commits at any
//! point (a checkpoint's or the answer's), process deaths and power cuts (one inside a commit),
//! drawn from one tape. And the seam's equality (rule 78): the two visibilities, given the same
//! puts and the same commit points, write the same segments.
//!
//! The invariant, checked after every step:
//!
//! - through every live snapshot: every key put before its take (committed or not) reads its
//!   exact bytes; every key put after it, and every key never put, is absent (a snapshot taken
//!   at seq N never sees a record of seq N + 1);
//! - through the `Lent`: every key put reads its exact bytes, an uncommitted one in place (the
//!   shared arena's one copy, at a block boundary: `Lend::in_place`);
//! - after a kill (process death or power cut) at any point: the store holds a prefix of whole
//!   commits (every commit that returned, all of a cut commit or none of it, nothing put after
//!   the last), and every record a later process finds by key reads its exact bytes.
//!
//! The planted controls, each caught as its own [`ArenaBroken`] variant (D165): a view that reads
//! what was published by the time of the read, not the take (`SnapshotPlant::SeesLater`,
//! [`ArenaBroken::Later`]), and a take whose block watermark misses the last record's bytes, as
//! an index published before its bytes would leave it (`SnapshotPlant::ShortWatermark`,
//! [`ArenaBroken::Unpublished`]). Chunk reuse while a reader holds the arena has no
//! control here: it cannot be written in safe code (a shared `Arena` has no `&mut`, and a commit
//! starts a new arena), the type is the guard (rule 73).
//!
//! The model is `value(n)` under `key(n)`, never another store's answer.

use core::fmt;
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

use blaze_core::{
    FileName,
    sim::{Faults, Sim},
};
use blaze_ids::ContentId;
use blaze_keyed::{
    kind::{Namespace, Tag},
    store::{Put, StoreError},
};
use blaze_mem::{Frame, Kept};
use blaze_sim::{Broken, Config as SimConfig, Tape};

use super::{
    ArenaMemError, Visibility,
    arena::ArenaCaps,
    core::{Liveness, PlainConfig, Plant, TAGS},
    driven::{Cut, Driven},
    lent::{Lent, LentError, LentPlant, NotInPlace},
    snapshot::{Snapshot, SnapshotError, SnapshotPlant},
    test_root,
};
use crate::{Key, must_ok, must_some};

type Store<'f> = Lent<Sim, &'f Frame>;

const TAG: Tag = Tag(1);
const KEYS: u32 = 40;
const READERS: usize = 3;

/// Where a read that broke the invariant was made.
#[derive(Clone, Copy, Debug)]
enum Through {
    Snapshot,
    Lent,
    AfterKill,
    AfterCutCommit,
}

/// What broke a history (D165): one variant per invariant, so a control names the one it must
/// trip as a pattern, and the store's own refusals carried as their typed errors (moved in, so
/// nothing is dropped: errors-must-be-handled.md). `Display` is only what a person reads.
#[derive(Debug)]
enum ArenaBroken {
    /// A read gave another key's bytes, or bytes no key was put with.
    OtherBytes { key: u32, through: Through },
    /// A snapshot taken at seq N saw a record put after it.
    Later { key: u32, arena_seen: (u32, u32), segments: usize },
    /// A key put before the take was absent through the snapshot.
    Absent { key: u32, arena_seen: (u32, u32), segments: usize },
    /// A record the snapshot's runs name had bytes past its block watermark.
    Unpublished { key: u32, arena_seen: (u32, u32) },
    /// Through the `Lent`, a key read that was never put.
    NeverPut { key: u32 },
    /// Through the `Lent`, a key put and absent.
    PutAbsent { key: u32 },
    /// A key read from the arena after its commit.
    ArenaAfterCommit { key: u32 },
    /// An own put not lent in place under `InArena`.
    NotInPlace { key: u32, why: NotInPlace },
    /// An own put's in-place bytes are not the bytes lent.
    InPlaceElsewhere { key: u32 },
    /// A kill lost a record of a commit that returned.
    Lost { key: u32 },
    /// A cut commit kept part of itself, or one that returned lost any of it.
    CutPartial { kept: usize, of: usize, returned: bool },
    /// Commit retained the wrong slabs or changed a lent address or its contents.
    SlabRetention { kept: usize, freed: u32, held: u64 },
    /// A pointer in the active slab chain did not point at its target.
    WrongPointer { key: u32 },
    /// A kill kept a record put after the last commit.
    KeptUncommitted { key: u32 },
    /// The two visibilities' puts of one key said different things.
    PutsDiffer { key: u32, after: Put, arena: Put },
    /// The two visibilities' commit number `commit` wrote different segments.
    SegmentsDiffer { commit: u32, after: usize, arena: usize },
    /// The two visibilities read different bytes after the last commit.
    VisibilitiesRead { key: u32 },
    /// Checkpoints at drawn points and one commit hold different bytes.
    CheckpointsRead { key: u32, boundaries: u32 },
    /// Checkpoints at drawn points and one commit give different answer pointers.
    PointerDiffers { checkpoints: Option<Key>, once: Option<Key>, boundaries: u32 },
    /// The store names a root this history never set.
    UnknownRoot { name: String },
    /// A root that survived a kill names a record the store does not hold: its own (`key`
    /// `None`) or key `key`.
    Hole { root: String, key: Option<u32> },
    /// A root names key `key`, which read another key's bytes.
    RootOtherBytes { root: String, key: u32 },
    /// The store did not open in process `process`.
    Open { process: u64, why: StoreError },
    /// The `Lent` refused a step of the history (`doing`, of key `key` where it has one).
    Refused { doing: &'static str, key: Option<u32>, why: LentError },
    /// The `Lent` refused a step about root `root` (`doing`, of key `key` where it has one).
    RootRefused { root: String, doing: &'static str, key: Option<u32>, why: LentError },
    /// A snapshot could not be taken (`key` `None`), or a read of key `key` through it was refused.
    Snapshot { key: Option<u32>, why: SnapshotError },
}

impl fmt::Display for ArenaBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ArenaBroken::OtherBytes { key, through } => write!(f, "{through:?}: key {key} read another key's bytes, or bytes no key was put with"),
            ArenaBroken::Later { key, arena_seen, segments } => write!(f, "a snapshot taken at seq N saw a record put after it (key {key}, arena seen {arena_seen:?}, {segments} segments)"),
            ArenaBroken::Absent { key, arena_seen, segments } => write!(f, "a key put before the take was absent through the snapshot (key {key}, arena seen {arena_seen:?}, {segments} segments)"),
            ArenaBroken::Unpublished { key, arena_seen } => write!(f, "a record the snapshot's runs name had bytes past its block watermark (key {key}, arena seen {arena_seen:?})"),
            ArenaBroken::NeverPut { key } => write!(f, "through the Lent, key {key} read but never put"),
            ArenaBroken::PutAbsent { key } => write!(f, "through the Lent, key {key} put and absent"),
            ArenaBroken::ArenaAfterCommit { key } => write!(f, "key {key} was read from the arena after its commit"),
            ArenaBroken::NotInPlace { key, why } => write!(f, "an own put of key {key} was not in place under InArena: {why}"),
            ArenaBroken::InPlaceElsewhere { key } => write!(f, "key {key}: in place is not the bytes lent"),
            ArenaBroken::Lost { key } => write!(f, "a kill lost a record of a commit that returned (key {key})"),
            ArenaBroken::CutPartial { kept, of, returned } => write!(f, "a cut commit kept {kept} of {of} (returned: {returned}): a commit is all or nothing, and all when it returned"),
            ArenaBroken::SlabRetention { kept, freed, held } => write!(f, "incorrect slab retention after commit: {kept} kept, {freed} freed, {held} bytes held"),
            ArenaBroken::WrongPointer { key } => write!(f, "the pointer for key {key} read another target"),
            ArenaBroken::KeptUncommitted { key } => write!(f, "a kill kept a record put after the last commit (key {key})"),
            ArenaBroken::PutsDiffer { key, after, arena } => write!(f, "key {key}: AfterCommit's put said {after:?}, InArena's {arena:?}"),
            ArenaBroken::SegmentsDiffer { commit, after, arena } => write!(f, "commit {commit}: AfterCommit wrote {after} segments, InArena {arena}, or other ones"),
            ArenaBroken::VisibilitiesRead { key } => write!(f, "key {key}: the two visibilities read different bytes after the last commit"),
            ArenaBroken::CheckpointsRead { key, boundaries } => write!(f, "key {key}: {boundaries} checkpoints and one commit hold different bytes"),
            ArenaBroken::PointerDiffers { checkpoints, once, boundaries } => write!(f, "the answer pointer differs: {checkpoints:?} after {boundaries} checkpoints, {once:?} after one commit"),
            ArenaBroken::UnknownRoot { name } => write!(f, "the store names a root `{name}` this history never set"),
            ArenaBroken::Hole { root, key: None } => write!(f, "a root that survived a kill names a record the store does not hold: root `{root}`'s own record"),
            ArenaBroken::Hole { root, key: Some(key) } => write!(f, "a root that survived a kill names a record the store does not hold: root `{root}` names key {key}"),
            ArenaBroken::RootOtherBytes { root, key } => write!(f, "root `{root}` names key {key}, which read another key's bytes"),
            ArenaBroken::Open { process, why } => write!(f, "the store did not open in process {process}: {why}"),
            ArenaBroken::Refused { doing, key: None, why } => write!(f, "{doing} was refused: {why}"),
            ArenaBroken::Refused { doing, key: Some(key), why } => write!(f, "{doing} of key {key} was refused: {why}"),
            ArenaBroken::RootRefused { root, doing, key: None, why } => write!(f, "root `{root}`: {doing} was refused: {why}"),
            ArenaBroken::RootRefused { root, doing, key: Some(key), why } => write!(f, "root `{root}`: {doing} (key {key}) was refused: {why}"),
            ArenaBroken::Snapshot { key: None, why } => write!(f, "a snapshot could not be taken: {why}"),
            ArenaBroken::Snapshot { key: Some(key), why } => write!(f, "a snapshot read of key {key} was refused: {why}"),
        }
    }
}

/// The oracle's finding.
type Broke = Broken<ArenaBroken>;

/// The `Lent`'s refusal of `doing` (of key `key`), as the oracle's finding: the error moved in.
fn refused(doing: &'static str, key: Option<u32>, why: LentError) -> Broke {
    Broken::Oracle(ArenaBroken::Refused { doing, key, why })
}

/// The `Lent`'s refusal of `doing` about root `root` (of key `key`): the error moved in.
fn root_refused(root: &str, doing: &'static str, key: Option<u32>, why: LentError) -> Broke {
    Broken::Oracle(ArenaBroken::RootRefused { root: String::from(root), doing, key, why })
}

/// A finding of the oracle's own.
fn oracle(broken: ArenaBroken) -> Broke {
    Broken::Oracle(broken)
}

blaze_sim::plants! {
    /// The bugs of [`SnapshotPlant`] an `InArena` view can have (the others are
    /// snapshot_tests.rs's: an arena history does not trip them, and [`blaze_sim::controls`]
    /// runs every plant of the enum it is given).
    enum ArenaPlant breaks ArenaBroken {
        None,
        /// [`SnapshotPlant::SeesLater`].
        SeesLater => ArenaBroken::Later { .. },
        /// [`SnapshotPlant::ShortWatermark`].
        ShortWatermark => ArenaBroken::Unpublished { .. },
    }
}

impl ArenaPlant {
    fn snapshot(self) -> SnapshotPlant {
        match self {
            ArenaPlant::None => SnapshotPlant::None,
            ArenaPlant::SeesLater => SnapshotPlant::SeesLater,
            ArenaPlant::ShortWatermark => SnapshotPlant::ShortWatermark,
        }
    }
}

const REACH: &[&str] = &[
    "a key put and not committed was read through a snapshot",
    "a key put after a live snapshot was taken was absent through it",
    "an own put was read in place from the shared arena",
    "a kill lost the puts after the last commit",
    "a cut commit was resolved",
];

const IN_ARENA: Visibility = Visibility::InArena { shared: Kept(blaze_mem::Tag::Store) };

fn cfg(process: u64, boot: u64, root: &Frame, durable: bool) -> PlainConfig<&Frame> {
    let mut writes = Vec::new_in(root);
    writes.push(Namespace::LOCAL);
    let mut reads = Vec::new_in(root);
    reads.push(Namespace::LOCAL);
    PlainConfig {
        dir: must_some(FileName::new("plain"), "valid store directory"),
        tags: process * TAGS,
        cap_bytes: u64::MAX,
        boot,
        nonce: 1700 + process,
        durable,
        machine: PlainConfig::empty_machine(root),
        writes,
        reads,
        liveness: Liveness::Everything,
        lock_step: crate::plain::LockStep::Backoff,
    }
}

fn key(n: u32) -> Key {
    Key(ContentId::of("plain arena test key", &n.to_le_bytes()))
}

/// Record `n`'s one value: its number first; 4 to 403 bytes, some ending inside a block, some
/// past a block exactly.
fn value(n: u32) -> Vec<u8> {
    let mut bytes = n.to_le_bytes().to_vec();
    bytes.extend((0..(blaze_int::idx(n) * 53) % 400).map(|i| blaze_int::idx(n).wrapping_mul(31).wrapping_add(i).to_le_bytes()[0]));
    bytes
}

fn open(sim: Sim, process: u64, boot: u64, root: &Frame, visibility: Visibility) -> Result<Store<'_>, Broke> {
    open_durable(sim, process, boot, root, visibility, true)
}

fn open_durable(sim: Sim, process: u64, boot: u64, root: &Frame, visibility: Visibility, durable: bool) -> Result<Store<'_>, Broke> {
    let store = match Driven::with(sim, Path::new("/sim"), cfg(process, boot, root, durable), root) {
        Ok(store) => store,
        Err(why) => return Err(oracle(ArenaBroken::Open { process, why })),
    };
    Ok(Lent::with_visibility(store, root, visibility))
}

fn open_chained(sim: Sim, process: u64, boot: u64, root: &Frame, caps: ArenaCaps, plant: LentPlant) -> Result<Store<'_>, Broke> {
    let store = match Driven::with(sim, Path::new("/sim"), cfg(process, boot, root, true), root) {
        Ok(store) => store,
        Err(why) => return Err(oracle(ArenaBroken::Open { process, why })),
    };
    Ok(Lent::planted_in(store, root, plant, IN_ARENA).with_arena_caps(caps))
}

#[derive(Clone, Debug)]
enum Op {
    Put(u32),
    Point(u32),
    /// A commit: a checkpoint's (by bytes or age) or the answer's; where it falls is drawn.
    Commit,
    Take(usize),
    Drop(usize),
    Crash { power: bool },
    CutCommit(u32),
}

fn op(tape: &Tape) -> Op {
    match tape.below(15, "op") {
        0..=5 => Op::Put(must_ok(u32::try_from(tape.below(u64::from(KEYS), "key")), "key fits u32")),
        6 | 7 => Op::Commit,
        8..=10 => Op::Take(tape.index(READERS, "reader")),
        11 => Op::Drop(tape.index(READERS, "reader")),
        12 => Op::Crash { power: tape.coin("power cut") },
        13 => Op::Point(must_ok(u32::try_from(tape.below(u64::from(KEYS), "target")), "target fits u32")),
        14.. => Op::CutCommit(tape.int_in(0..=40u32, "cut after")),
    }
}

struct Reader<'f> {
    snapshot: Snapshot<&'f Frame>,
    /// Every key put (committed or not) when it was taken.
    seen: BTreeSet<u32>,
}

fn sweep(tape: &Tape, reader: &Reader<'_>, put: &BTreeSet<u32>, committed: &BTreeSet<u32>) -> Result<(), Broke> {
    for n in 0..=KEYS {
        let arena_seen = reader.snapshot.arena_seen();
        let got = match reader.snapshot.get(&key(n)) {
            Ok(got) => got,
            Err(SnapshotError::Unpublished { .. }) => return Err(oracle(ArenaBroken::Unpublished { key: n, arena_seen })),
            Err(why) => return Err(oracle(ArenaBroken::Snapshot { key: Some(n), why })),
        };
        let was = reader.seen.contains(&n);
        let segments = reader.snapshot.segments();
        match got {
            Some(bytes) if bytes != value(n).as_slice() => return Err(oracle(ArenaBroken::OtherBytes { key: n, through: Through::Snapshot })),
            Some(_) if !was => return Err(oracle(ArenaBroken::Later { key: n, arena_seen, segments })),
            None if was => return Err(oracle(ArenaBroken::Absent { key: n, arena_seen, segments })),
            Some(_) | None => {}
        }
        if got.is_some() && !committed.contains(&n) {
            tape.reached("a key put and not committed was read through a snapshot");
        }
        if got.is_none() && put.contains(&n) {
            tape.reached("a key put after a live snapshot was taken was absent through it");
        }
    }
    Ok(())
}

/// Through the `Lent`: every key put reads its bytes (an uncommitted one in place, from the
/// shared arena), every other key is absent.
fn through_lent(tape: &Tape, lent: &Store<'_>, put: &BTreeSet<u32>, committed: &BTreeSet<u32>) -> Result<(), Broke> {
    for n in 0..=KEYS {
        let got = lent.get(&key(n)).map_err(|why| refused("a read", Some(n), why))?;
        match got {
            Some(got) if got.bytes != value(n).as_slice() => return Err(oracle(ArenaBroken::OtherBytes { key: n, through: Through::Lent })),
            Some(got) => {
                if !put.contains(&n) {
                    return Err(oracle(ArenaBroken::NeverPut { key: n }));
                }
                if got.own {
                    if committed.contains(&n) {
                        return Err(oracle(ArenaBroken::ArenaAfterCommit { key: n }));
                    }
                    let in_place = got.in_place().map_err(|why| oracle(ArenaBroken::NotInPlace { key: n, why }))?;
                    if in_place.bytes().as_ptr() != got.bytes.as_ptr() {
                        return Err(oracle(ArenaBroken::InPlaceElsewhere { key: n }));
                    }
                    tape.reached("an own put was read in place from the shared arena");
                }
            }
            None if put.contains(&n) => return Err(oracle(ArenaBroken::PutAbsent { key: n })),
            None => {}
        }
    }
    Ok(())
}

fn take<'f>(lent: &Store<'f>, plant: SnapshotPlant) -> Result<Snapshot<&'f Frame>, Broke> {
    match lent.snapshot_planted(*lent.alloc(), plant) {
        Ok(snapshot) => Ok(snapshot),
        Err(why) => Err(oracle(ArenaBroken::Snapshot { key: None, why })),
    }
}

fn reopen<'f>(lent: Store<'f>, power: bool, process: &mut u64, boot: &mut u64, caps: ArenaCaps) -> Result<Store<'f>, Broke> {
    let root: &'f Frame = *lent.alloc();
    let mut sim = lent.into_store().into_driver();
    if power {
        sim.crash();
        *boot += 1;
    } else {
        sim.processes_died();
    }
    *process += 1;
    open_chained(sim, *process, *boot, root, caps, LentPlant::None)
}

/// After a kill: the store holds exactly `committed` (a prefix of whole commits) and nothing
/// of `lost` (put after the last commit), and what it finds reads exact bytes.
fn after_kill(lent: &Store<'_>, committed: &BTreeSet<u32>, lost: &BTreeSet<u32>) -> Result<(), Broke> {
    for n in 0..=KEYS {
        let got = lent.get(&key(n)).map_err(|why| refused("a read after a kill", Some(n), why))?;
        match got {
            Some(got) if got.bytes != value(n).as_slice() => return Err(oracle(ArenaBroken::OtherBytes { key: n, through: Through::AfterKill })),
            Some(_) if lost.contains(&n) && !committed.contains(&n) => return Err(oracle(ArenaBroken::KeptUncommitted { key: n })),
            None if committed.contains(&n) => return Err(oracle(ArenaBroken::Lost { key: n })),
            Some(_) | None => {}
        }
    }
    Ok(())
}

fn history(tape: &Tape, plant: ArenaPlant) -> Result<(), Broke> {
    history_with_caps(tape, plant, ArenaCaps::DEFAULT)
}

fn history_with_caps(tape: &Tape, plant: ArenaPlant, caps: ArenaCaps) -> Result<(), Broke> {
    let plant = plant.snapshot();
    let seed = tape.next_u64("sim seed");
    let ops = tape.vec(1..=60, "ops", op);
    let (mut process, mut boot) = (1u64, 1u64);
    let root = test_root();
    let mut lent = open_chained(Sim::new(seed, Faults::default()), process, boot, &root, caps, LentPlant::None)?;
    let mut committed: BTreeSet<u32> = BTreeSet::new();
    let mut pending: BTreeSet<u32> = BTreeSet::new();
    let mut readers: Vec<Option<Reader<'_>>> = (0..READERS).map(|_| None).collect();
    for op in ops {
        match op {
            Op::Put(n) => {
                lent.put(&key(n), Namespace::LOCAL, TAG, &value(n)).map_err(|why| refused("a put", Some(n), why))?;
                if !committed.contains(&n) {
                    pending.insert(n);
                }
            }
            Op::Point(n) => {
                if committed.contains(&n) || pending.contains(&n) {
                    point_at(&lent, n)?;
                }
            }
            Op::Commit => {
                lent.commit().map_err(|why| refused("a commit", None, why))?;
                committed.append(&mut pending);
            }
            Op::Take(at) => {
                readers[at] = None;
                let seen: BTreeSet<u32> = committed.union(&pending).copied().collect();
                let snapshot = take(&lent, plant)?;
                if lent.shared_slabs() > 1 && snapshot.arena_slabs() > 1 {
                    tape.reached("a snapshot captured multiple arena slabs");
                }
                readers[at] = Some(Reader { snapshot, seen });
            }
            Op::Drop(at) => readers[at] = None,
            Op::Crash { power } => {
                readers.iter_mut().for_each(|reader| *reader = None);
                let lost = core::mem::take(&mut pending);
                lent = reopen(lent, power, &mut process, &mut boot, caps)?;
                after_kill(&lent, &committed, &lost)?;
                if !lost.is_empty() {
                    tape.reached("a kill lost the puts after the last commit");
                }
            }
            Op::CutCommit(after) => {
                readers.iter_mut().for_each(|reader| *reader = None);
                let cut: BTreeSet<u32> = core::mem::take(&mut pending);
                lent.cut(Some(Cut::After(after)));
                let returned = super::lent::reached_or_cut(lent.commit()).map_err(|why| refused("a cut commit (by more than the cut)", None, why))?;
                lent = reopen(lent, true, &mut process, &mut boot, caps)?;
                // All of the cut commit or none of it (all when it returned: durable).
                let mut kept = 0usize;
                for &n in &cut {
                    match lent.get(&key(n)).map_err(|why| refused("a read after a cut commit", Some(n), why))? {
                        Some(got) if got.bytes != value(n).as_slice() => return Err(oracle(ArenaBroken::OtherBytes { key: n, through: Through::AfterCutCommit })),
                        Some(_) => kept += 1,
                        None => {}
                    }
                }
                if (kept != 0 && kept != cut.len()) || (returned && kept != cut.len()) {
                    return Err(oracle(ArenaBroken::CutPartial { kept, of: cut.len(), returned }));
                }
                if kept == cut.len() {
                    committed.extend(cut);
                }
                after_kill(&lent, &committed, &BTreeSet::new())?;
                tape.reached("a cut commit was resolved");
            }
        }
        let put: BTreeSet<u32> = committed.union(&pending).copied().collect();
        for reader in readers.iter().flatten() {
            sweep(tape, reader, &put, &committed)?;
        }
        through_lent(tape, &lent, &put, &committed)?;
    }
    Ok(())
}

/// The invariant: under `Visibility::InArena`, every snapshot reads exactly what was put before
/// its take, the `Lent` reads every put (an own one in place), and a kill at any point leaves a
/// prefix of whole commits whose every record reads its exact bytes.
#[test]
fn the_shared_arena_reads_every_put_before_the_take_and_a_kill_keeps_whole_commits() {
    blaze_sim::check(SimConfig::DEFAULT.must_reach(REACH), |tape| history(tape, ArenaPlant::None));
}

/// Controls: a view bounded by nothing it took sees a record put (and sealed) after its take
/// ([`ArenaBroken::Later`]); a block watermark short of the last record's bytes, its run
/// published first ([`ArenaBroken::Unpublished`]).
#[test]
fn the_oracle_catches_every_arena_plant() {
    blaze_sim::controls(SimConfig::cases(256), history);
}

fn hostile_caps(tape: &Tape) -> ArenaCaps {
    ArenaCaps {
        blocks: blaze_int::idx(tape.tiny_cap(16u32, 48, "slab blocks")),
        records: blaze_int::idx(tape.tiny_cap(4u32, 10, "slab records")),
        runs: blaze_int::idx(tape.tiny_cap(2u32, 4, "slab runs")),
    }
}

fn point_at(lent: &Store<'_>, target: u32) -> Result<(), Broke> {
    let name = key(KEYS + 1 + target);
    lent.point(TAG, &name, &key(target)).map_err(|why| refused("a point", Some(target), why))?;
    check_pointer(lent, target)
}

fn check_pointer(lent: &Store<'_>, target: u32) -> Result<(), Broke> {
    let name = key(KEYS + 1 + target);
    if lent.pointed(TAG, &name).map_err(|why| refused("a pointer read", Some(target), why))? != Some(key(target)) {
        return Err(oracle(ArenaBroken::WrongPointer { key: target }));
    }
    Ok(())
}

fn mixed_slab_lends(tape: &Tape, caps: ArenaCaps, plant: LentPlant) -> Result<(), Broke> {
    let root = test_root();
    let lent = open_chained(Sim::new(tape.next_u64("slab seed"), Faults::default()), 1, 1, &root, caps, plant)?;
    // Both records occupy 25 blocks. Even the largest hostile cap must rotate before the second put.
    let first = 15;
    let second = 30;
    lent.put(&key(first), Namespace::LOCAL, TAG, &value(first)).map_err(|why| refused("a put", Some(first), why))?;
    let held = lent.get(&key(first)).map_err(|why| refused("a lend", Some(first), why))?
        .ok_or_else(|| oracle(ArenaBroken::PutAbsent { key: first }))?;
    let address = held.bytes.as_ptr();
    let early = Reader { snapshot: take(&lent, SnapshotPlant::None)?, seen: BTreeSet::from([first]) };
    lent.put(&key(second), Namespace::LOCAL, TAG, &value(second)).map_err(|why| refused("a put", Some(second), why))?;
    let target = if tape.coin("point to the early slab") { first } else { second };
    point_at(&lent, target)?;
    let put = BTreeSet::from([first, second]);
    let late = Reader { snapshot: take(&lent, SnapshotPlant::None)?, seen: put.clone() };
    let slabs = lent.shared_slabs();
    if slabs > 1 && late.snapshot.arena_slabs() == slabs {
        tape.reached("a snapshot captured multiple arena slabs");
    }
    sweep(tape, &early, &put, &BTreeSet::new())?;
    sweep(tape, &late, &put, &BTreeSet::new())?;
    drop((early, late));
    lent.commit().map_err(|why| refused("a commit", None, why))?;
    let counts = lent.counts();
    let kept = lent.kept_arenas();
    if lent.shared_slabs() != 0 || kept != 1 || must_ok(usize::try_from(counts.freed_chunks), "freed chunks fit usize") + kept != slabs
        || counts.held_bytes != must_ok(u64::try_from(crate::ceil_ratio(value(first).len(), 16)), "held block count fits u64") * 16
        || held.bytes.as_ptr() != address || held.bytes != value(first).as_slice()
    {
        return Err(oracle(ArenaBroken::SlabRetention { kept, freed: counts.freed_chunks, held: counts.held_bytes }));
    }
    tape.reached("commit released unlent slabs and retained a live lend");
    check_pointer(&lent, target)
}

#[test]
fn tiny_slab_chains_preserve_watermarks_across_commits_and_crashes() {
    const REACH: &[&str] = &[
        "a snapshot captured multiple arena slabs",
        "commit released unlent slabs and retained a live lend",
        "a kill lost the puts after the last commit",
        "a cut commit was resolved",
    ];
    blaze_sim::check(SimConfig::DEFAULT.must_reach(REACH), |tape| {
        let caps = hostile_caps(tape);
        mixed_slab_lends(tape, caps, LentPlant::None)?;
        history_with_caps(tape, ArenaPlant::None, caps)
    });
}

blaze_sim::plants! {
    enum SlabPlant breaks ArenaBroken {
        None,
        SingleSlab => ArenaBroken::Refused { why: LentError::ArenaReserve { .. }, .. },
    }
}

#[test]
fn the_slab_oracle_catches_refusal_to_rotate() {
    blaze_sim::controls(SimConfig::cases(16), |tape, plant: SlabPlant| {
        let plant = match plant {
            SlabPlant::None => LentPlant::None,
            SlabPlant::SingleSlab => LentPlant::SingleSlab,
        };
        mixed_slab_lends(tape, hostile_caps(tape), plant)
    });
}

#[test]
fn repointing_an_uncommitted_pointer_across_slabs_commits_the_latest_target() {
    let root = test_root();
    let caps = ArenaCaps { blocks: 3, records: 2, runs: 1 };
    let lent = must_ok(open_chained(Sim::new(73, Faults::default()), 1, 1, &root, caps, LentPlant::None), "open with tiny slabs");
    let (first, second, name) = (key(1), key(2), key(KEYS + 1));
    must_ok(lent.put(&first, Namespace::LOCAL, TAG, b"a"), "put first target");
    must_ok(lent.point(TAG, &name, &first), "point in the first slab");
    must_ok(lent.put(&second, Namespace::LOCAL, TAG, b"b"), "put second target");
    must_ok(lent.point(TAG, &name, &second), "repoint in the second slab");
    assert_eq!(lent.shared_slabs(), 2);

    let snapshot = must_ok(lent.snapshot_in(&root), "seal both slabs");
    assert_eq!(snapshot.arena_slabs(), 2);
    assert_eq!(must_ok(snapshot.get(&first), "read first target"), Some(&b"a"[..]));
    assert_eq!(must_ok(snapshot.get(&second), "read second target"), Some(&b"b"[..]));
    must_ok(lent.commit(), "commit both slabs");
    assert_eq!(must_ok(lent.pointed(TAG, &name), "read committed pointer"), Some(second));
}

#[test]
fn arena_reserve_preserves_the_memory_error_and_os_source() {
    use core::error::Error;
    use blaze_mem::{MemError, OsError};

    let os = OsError::Kept { code: 12 };
    let memory = MemError::Commit { tag: blaze_mem::Tag::Store, bytes: 4096, os };
    let expected = memory.to_string();
    let why = ArenaMemError::from(memory);
    assert_eq!(why.to_string(), expected);
    let err = LentError::ArenaReserve { what: "arena blocks", wanted: 4096, why: Some(why) };
    match err {
        err @ LentError::ArenaReserve { why: Some(_), .. } => {
            assert!(err.to_string().contains(expected.as_str()));
            let cause = must_some(err.source(), "arena memory cause");
            assert_eq!(cause.downcast_ref::<ArenaMemError>(), Some(&why));
            let os_cause = must_some(cause.source(), "underlying OS refusal");
            assert_eq!(os_cause.downcast_ref::<OsError>(), Some(&os));
        }
        other => panic!("missing arena memory cause: {other}"),
    }
}

/// Under `InArena`, a snapshot of puts NOT committed is read from eight threads at once (only
/// `&Snapshot` crosses; the `Lent` stays here): 20 keys committed, 20 put after into the shared
/// arena, the take, then 9 more put and sealed by a second take. Through the first snapshot,
/// every key of the 40 reads its bytes (the arena's in place, at a block boundary) and the 9
/// later ones, and a key never put, read absent, on every thread, 64 rounds each.
#[test]
fn an_arena_snapshot_is_read_from_eight_threads_at_once() {
    let root = test_root();
    let lent = must_ok(open(Sim::new(11, Faults::default()), 1, 1, &root, IN_ARENA), "the store opens");
    for n in 0..20 {
        must_ok(lent.put(&key(n), Namespace::LOCAL, TAG, &value(n)), "a put");
    }
    must_ok(lent.commit(), "a commit");
    for n in 20..40 {
        must_ok(lent.put(&key(n), Namespace::LOCAL, TAG, &value(n)), "a put to the shared arena");
    }
    let snapshot = must_ok(lent.snapshot_in(Kept(blaze_mem::Tag::Store)), "a snapshot of an arena");
    assert_ne!(snapshot.arena_seen(), (0, 0), "the take saw the shared arena");
    for n in 40..KEYS {
        must_ok(lent.put(&key(n), Namespace::LOCAL, TAG, &value(n)), "a put after the take");
    }
    let later = must_ok(lent.snapshot_in(Kept(blaze_mem::Tag::Store)), "a second take seals the later puts");
    assert_eq!(must_ok(later.get(&key(KEYS - 1)), "a read"), Some(value(KEYS - 1).as_slice()), "the second take sees the later puts");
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
                                if n >= 20 {
                                    assert_eq!(must_some(got, "arena record present").as_ptr().addr() % 16, 0, "thread {t}, key {n}: an arena record at a block boundary");
                                }
                            } else {
                                assert_eq!(got, None, "thread {t}, key {n}: put after the take, or never put");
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
    println!("arena snapshot: 8 threads read {} keys 64 times each; seen (runs, blocks) {:?}", KEYS + 1, snapshot.arena_seen());
}

/// The seam's equality (rule 78): the same puts and the same commit points through
/// `AfterCommit` and through `InArena` write the same segments (each named by the digest of its
/// bytes, so equal names are equal bytes) and read the same bytes after.
#[test]
fn the_two_visibilities_write_the_same_segments() {
    blaze_sim::check(SimConfig::cases(128), |tape| {
        let seed = tape.next_u64("sim seed");
        let ops = tape.vec(1..=60, "ops", |tape| {
            if tape.below(5, "commit or put") == 0 {
                None
            } else {
                Some(must_ok(u32::try_from(tape.below(u64::from(KEYS), "key")), "key fits u32"))
            }
        });
        let root = test_root();
        let after = open(Sim::new(seed, Faults::default()), 1, 1, &root, Visibility::AfterCommit)?;
        let arena = open(Sim::new(seed, Faults::default()), 1, 1, &root, IN_ARENA)?;
        let mut commits = 0u32;
        for op in ops.iter().copied().chain([None]) {
            match op {
                Some(n) => {
                    let a = after.put(&key(n), Namespace::LOCAL, TAG, &value(n)).map_err(|why| refused("AfterCommit's put", Some(n), why))?;
                    let b = arena.put(&key(n), Namespace::LOCAL, TAG, &value(n)).map_err(|why| refused("InArena's put", Some(n), why))?;
                    if a != b {
                        return Err(oracle(ArenaBroken::PutsDiffer { key: n, after: a, arena: b }));
                    }
                }
                None => {
                    let a = after.commit().map_err(|why| refused("AfterCommit's commit", None, why))?;
                    let b = arena.commit().map_err(|why| refused("InArena's commit", None, why))?;
                    if a.segments[..] != b.segments[..] {
                        return Err(oracle(ArenaBroken::SegmentsDiffer { commit: commits, after: a.segments.len(), arena: b.segments.len() }));
                    }
                    commits += 1;
                }
            }
        }
        assert_eq!(after.put_tally().batch_bytes, 0, "private chunks should be lent directly to layout");
        for n in 0..=KEYS {
            let a = after.get(&key(n)).map_err(|why| refused("AfterCommit's get", Some(n), why))?.map(|got| got.bytes.to_vec());
            let b = arena.get(&key(n)).map_err(|why| refused("InArena's get", Some(n), why))?.map(|got| got.bytes.to_vec());
            if a != b {
                return Err(oracle(ArenaBroken::VisibilitiesRead { key: n }));
            }
        }
        Ok(())
    });
}

/// The checkpoint rule changes only where a segment boundary falls (blaze-cli
/// store/plain_place.rs `checkpoint_due`): the same puts, committed at drawn points (any
/// checkpoints) or once at the end, give the same set of (key, bytes) and the same answer
/// pointer, written last.
#[test]
fn checkpoints_at_any_points_give_the_same_records_and_answer_pointer() {
    const ANSWER: u32 = 1000;
    blaze_sim::check(SimConfig::cases(128), |tape| {
        let seed = tape.next_u64("sim seed");
        let puts = tape.vec(1..=50, "puts", |tape| {
            let n = must_ok(u32::try_from(tape.below(u64::from(KEYS), "key")), "key fits u32");
            (n, tape.coin("a checkpoint after it"))
        });
        let root = test_root();
        let checkpoints = open(Sim::new(seed, Faults::default()), 1, 1, &root, IN_ARENA)?;
        let once = open(Sim::new(seed ^ 1, Faults::default()), 1, 1, &root, IN_ARENA)?;
        let mut boundaries = 0u32;
        for &(n, checkpoint) in &puts {
            for lent in [&checkpoints, &once] {
                lent.put(&key(n), Namespace::LOCAL, TAG, &value(n)).map_err(|why| refused("a put", Some(n), why))?;
            }
            if checkpoint {
                checkpoints.commit().map_err(|why| refused("a checkpoint", None, why))?;
                boundaries += 1;
            }
        }
        // The answer's pointer: to the last record put, written by the commit after the answer.
        let target = key(must_some(puts.last(), "one put at least").0);
        for lent in [&checkpoints, &once] {
            lent.point(TAG, &key(ANSWER), &target).map_err(|why| refused("the answer's pointer", None, why))?;
            lent.commit().map_err(|why| refused("the commit after the answer", None, why))?;
        }
        for n in 0..=KEYS {
            let a = checkpoints.get(&key(n)).map_err(|why| refused("a get", Some(n), why))?.map(|got| got.bytes.to_vec());
            let b = once.get(&key(n)).map_err(|why| refused("a get", Some(n), why))?.map(|got| got.bytes.to_vec());
            if a != b || a.as_ref().is_some_and(|bytes| bytes[..] != value(n)[..]) {
                return Err(oracle(ArenaBroken::CheckpointsRead { key: n, boundaries }));
            }
        }
        let a = checkpoints.pointed(TAG, &key(ANSWER)).map_err(|why| refused("the answer's pointed", None, why))?;
        let b = once.pointed(TAG, &key(ANSWER)).map_err(|why| refused("the answer's pointed", None, why))?;
        if a != b || a != Some(target) {
            return Err(oracle(ArenaBroken::PointerDiffers { checkpoints: a, once: b, boundaries }));
        }
        Ok(())
    });
}

// ---- a root never names what a kill lost ----
//
// The promise a reader of roots relies on (blaze-cli store/take.rs, roots.rs): after any kill
// and the open that follows, EVERY root the store still names has its own record and every key
// it names held, each reading its exact bytes. A root may be lost with its commit; a surviving
// root with a hole is the breach. Histories of puts and commits, each commit setting a root
// (in the same commit as records it names, or in the commit after them), process deaths and
// power cuts at any step (one inside a commit), under both visibilities, durable or not.

#[derive(Clone, Debug)]
enum RootOp {
    Put(u32),
    /// A commit, then a root naming every key held: set before the commit (the same commit as
    /// its newest records) or after it (a commit of its own).
    Commit { same: bool },
    Crash { power: bool },
    CutCommit(u32),
}

fn root_op(tape: &Tape) -> RootOp {
    match tape.below(10, "op") {
        0..=4 => RootOp::Put(must_ok(u32::try_from(tape.below(u64::from(KEYS), "key")), "key fits u32")),
        5..=7 => RootOp::Commit { same: tape.coin("the root in the same commit") },
        8 => RootOp::Crash { power: tape.coin("power cut") },
        9.. => RootOp::CutCommit(tape.int_in(0..=40u32, "cut after")),
    }
}

/// The keys `lent` holds now, each read whole (a record read with other bytes is the oracle's).
fn held_now(lent: &Store<'_>) -> Result<BTreeSet<u32>, Broke> {
    let mut held = BTreeSet::new();
    for n in 0..KEYS {
        match lent.get(&key(n)).map_err(|why| refused("a read after a kill", Some(n), why))? {
            Some(got) if got.bytes != value(n).as_slice() => return Err(oracle(ArenaBroken::OtherBytes { key: n, through: Through::AfterKill })),
            Some(_) => {
                held.insert(n);
            }
            None => {}
        }
    }
    Ok(held)
}

/// The oracle after a kill: every root the store names is one this history set, its record
/// is held, and every key it named reads its exact bytes.
fn roots_whole(tape: &Tape, lent: &Store<'_>, set: &BTreeMap<String, BTreeSet<u32>>) -> Result<(), Broke> {
    for (name, record) in lent.roots().iter() {
        let Some(names) = set.get(name.as_str()) else {
            return Err(oracle(ArenaBroken::UnknownRoot { name: name.clone() }));
        };
        if lent.get(record).map_err(|why| root_refused(name, "a read of its own record", None, why))?.is_none() {
            return Err(oracle(ArenaBroken::Hole { root: name.clone(), key: None }));
        }
        for &n in names {
            match lent.get(&key(n)).map_err(|why| root_refused(name, "a read of a key it names", Some(n), why))? {
                Some(got) if got.bytes == value(n).as_slice() => {}
                Some(_) => return Err(oracle(ArenaBroken::RootOtherBytes { root: name.clone(), key: n })),
                None => return Err(oracle(ArenaBroken::Hole { root: name.clone(), key: Some(n) })),
            }
        }
        tape.reached("a root that survived a kill was walked whole");
    }
    Ok(())
}

/// The process gone (by its death, or by a power cut that boots the machine again), the next
/// one opened on the same simulated disk.
fn killed<'f>(lent: Store<'f>, power: bool, process: &mut u64, boot: &mut u64, how: Rooted) -> Result<Store<'f>, Broke> {
    let root: &'f Frame = *lent.alloc();
    let mut sim = lent.into_store().into_driver();
    if power {
        sim.crash();
        *boot += 1;
    } else {
        sim.processes_died();
    }
    *process += 1;
    open_rooted(sim, *process, *boot, root, how)
}

blaze_sim::plants! {
    /// The bug of the store's [`Plant`] a rooted history is the control of.
    enum RootPlant breaks ArenaBroken {
        None,
        /// [`Plant::KeepsHoledRoot`]: the open skips D200's unrooting.
        KeepsHoledRoot => ArenaBroken::Hole { .. },
    }
}

/// How a rooted history's store is made: its visibility, whether it syncs, and whether its
/// open skips D200's unrooting (the control, [`RootPlant::KeepsHoledRoot`]).
#[derive(Clone, Copy, Debug)]
struct Rooted {
    visibility: Visibility,
    durable: bool,
    plant: RootPlant,
}

fn open_rooted(sim: Sim, process: u64, boot: u64, root: &Frame, how: Rooted) -> Result<Store<'_>, Broke> {
    let plant = match how.plant {
        RootPlant::None => Plant::None,
        RootPlant::KeepsHoledRoot => Plant::KeepsHoledRoot,
    };
    let store = match Driven::planted(sim, Path::new("/sim"), cfg(process, boot, root, how.durable), root, plant) {
        Ok(store) => store,
        Err(why) => return Err(oracle(ArenaBroken::Open { process, why })),
    };
    Ok(Lent::with_visibility(store, root, how.visibility))
}

fn rooted_history(tape: &Tape, how: Rooted) -> Result<(), Broke> {
    let seed = tape.next_u64("sim seed");
    let ops = tape.vec(1..=50, "ops", root_op);
    let (mut process, mut boot) = (1u64, 1u64);
    let root = test_root();
    let mut lent = open_rooted(Sim::new(seed, Faults::default()), process, boot, &root, how)?;
    // What the store holds as far as this process knows: read back after each kill.
    let mut held: BTreeSet<u32> = BTreeSet::new();
    let mut pending: BTreeSet<u32> = BTreeSet::new();
    // Every root set, by its one name, and the keys it names.
    let mut set: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
    let mut roots = 0u32;
    let mut name_root = |names: &BTreeSet<u32>, set: &mut BTreeMap<String, BTreeSet<u32>>| {
        roots += 1;
        let name = format!("r{roots}");
        set.insert(name.clone(), names.clone());
        name
    };
    let kill = |lent, power, process: &mut u64, boot: &mut u64| killed(lent, power, process, boot, how);
    for op in ops {
        match op {
            RootOp::Put(n) => {
                lent.put(&key(n), Namespace::LOCAL, TAG, &value(n)).map_err(|why| refused("a put", Some(n), why))?;
                if !held.contains(&n) {
                    pending.insert(n);
                }
            }
            RootOp::Commit { same } => {
                let all: BTreeSet<u32> = held.union(&pending).copied().collect();
                if same {
                    let keys: Vec<Key> = all.iter().map(|&n| key(n)).collect();
                    let name = name_root(&all, &mut set);
                    lent.root(&name, &keys).map_err(|why| root_refused(&name, "its set", None, why))?;
                    lent.commit().map_err(|why| root_refused(&name, "the commit it is set in", None, why))?;
                } else {
                    lent.commit().map_err(|why| refused("a commit", None, why))?;
                    let keys: Vec<Key> = all.iter().map(|&n| key(n)).collect();
                    let name = name_root(&all, &mut set);
                    lent.root(&name, &keys).map_err(|why| root_refused(&name, "its set", None, why))?;
                    lent.commit().map_err(|why| root_refused(&name, "its own commit", None, why))?;
                }
                held = all;
                pending.clear();
            }
            RootOp::Crash { power } => {
                lent = kill(lent, power, &mut process, &mut boot)?;
                roots_whole(tape, &lent, &set)?;
                held = held_now(&lent)?;
                pending.clear();
            }
            RootOp::CutCommit(after) => {
                let all: BTreeSet<u32> = held.union(&pending).copied().collect();
                let keys: Vec<Key> = all.iter().map(|&n| key(n)).collect();
                let name = name_root(&all, &mut set);
                lent.root(&name, &keys).map_err(|why| root_refused(&name, "its set", None, why))?;
                lent.cut(Some(Cut::After(after)));
                // Reached or cut, the kill below decides what survives; any other refusal is a finding.
                super::lent::reached_or_cut(lent.commit()).map_err(|why| root_refused(&name, "a cut commit it is set in (by more than the cut)", None, why))?;
                lent = kill(lent, true, &mut process, &mut boot)?;
                roots_whole(tape, &lent, &set)?;
                held = held_now(&lent)?;
                pending.clear();
            }
        }
    }
    Ok(())
}

const ROOT_REACH: &[&str] = &["a root that survived a kill was walked whole"];

/// Durable: every segment, log and head synced before its flip completes, so a root's records
/// reach the disk before it: every surviving root is whole, under both visibilities.
#[test]
fn a_durable_store_never_keeps_a_root_with_a_hole_under_either_visibility() {
    blaze_sim::check(SimConfig::DEFAULT.must_reach(ROOT_REACH), |tape| {
        rooted_history(tape, Rooted { visibility: Visibility::AfterCommit, durable: true, plant: RootPlant::None })?;
        rooted_history(tape, Rooted { visibility: IN_ARENA, durable: true, plant: RootPlant::None })
    });
}

/// Not durable (the production default, `Settings::default`): the same oracle. A non-durable
/// flip is not ordered after its records' bytes (core.rs `Synced::not_durable`, `LOG_WRITE`,
/// `SLOT_WRITE`: no sync or barrier before the head; barriers only in `Plain::seal`, after
/// the answer), so a power cut may keep a head naming a root and tear a segment it reaches;
/// D200 keeps the promise at the open instead: the next boot's open checks the tail and drops
/// every root that reaches a lost record before any reader sees it (driven.rs `unroot_holed`).
#[test]
fn a_store_that_is_not_durable_never_keeps_a_root_with_a_hole_under_either_visibility() {
    blaze_sim::check(SimConfig::DEFAULT.must_reach(ROOT_REACH), |tape| {
        rooted_history(tape, Rooted { visibility: Visibility::AfterCommit, durable: false, plant: RootPlant::None })?;
        rooted_history(tape, Rooted { visibility: IN_ARENA, durable: false, plant: RootPlant::None })
    });
}

/// Control: the open's unrooting skipped (`Plant::KeepsHoledRoot`), a power cut that tears a
/// segment a root reaches leaves that root for a reader: the oracle names the hole
/// ([`ArenaBroken::Hole`]).
#[test]
fn the_oracle_catches_an_open_that_keeps_a_root_with_a_hole() {
    blaze_sim::controls(SimConfig::cases(256), |tape, plant: RootPlant| {
        rooted_history(tape, Rooted { visibility: Visibility::AfterCommit, durable: false, plant })
    });
}

/// D200's set-time guard (driven.rs `root_names_held`), with no crash: a planted writer naming
/// a key no one put is refused when its root is set, by the root's name and that key, under
/// both visibilities; its twin, naming a key put in the same commit (still in the arena, not
/// yet the store's), is set; and a key committed before is found in the rows.
#[test]
fn a_root_naming_a_key_never_put_is_refused_when_set_and_its_twin_is_set() {
    for visibility in [Visibility::AfterCommit, IN_ARENA] {
        let root = test_root();
        let Ok(lent) = open_durable(Sim::new(71, Faults::default()), 1, 1, &root, visibility, false) else {
            panic!("{visibility:?}: the store did not open");
        };
        must_ok(lent.put(&key(1), Namespace::LOCAL, TAG, &value(1)), "put root target");
        // Each refusal matched by variant and panicked on: `unwrap_or_else` drops the `Err` by
        // its kind (the checker cannot see that the closure only panics).
        match lent.root("twin", &[key(1)]) {
            Ok(_) => {}
            Err(why) => panic!("{visibility:?}: a root naming this commit's own put was refused: {why}"),
        }
        match lent.root("planted", &[key(1), key(2)]) {
            Err(LentError::Store { why: StoreError::RootNamesUnheld { root: name, key: at }, .. }) => {
                assert_eq!((name.as_str(), at), ("planted", key(2).0), "{visibility:?}: the refusal names another root or key");
            }
            other => panic!("{visibility:?}: a root naming a key never put was not refused when set: {other:?}"),
        }
        match lent.commit() {
            Ok(_) => {}
            Err(why) => panic!("{visibility:?}: the commit failed: {why}"),
        }
        let named: Vec<String> = lent.roots().into_iter().map(|(name, _)| name).collect();
        assert_eq!(named, vec!["twin".to_owned()], "{visibility:?}: the refused root was set anyway");
        match lent.root("after", &[key(1)]) {
            Ok(_) => {}
            Err(why) => panic!("{visibility:?}: a root naming a committed key was refused: {why}"),
        }
        assert!(lent.put_tally().disk.root_probes >= 4, "{visibility:?}: the root names looked for are not counted");
    }
    println!("set-time guard: a never-put name refused by root and key under both visibilities; the twin set");
}

/// Non-lending probes (`tag_of`, `with_bytes`, `get_committed`, `point`, `pointed`) and
/// dropped snapshots never set `shared_lent`, so `commit()` frees the shared arena immediately
/// (`kept_arenas() == 0`, `held_bytes == 0`), whereas a direct `Lent::get` of an uncommitted
/// put pins it (control).
#[test]
fn non_lending_reads_and_pointers_free_shared_arena_on_commit() {
    let root = test_root();
    let lent = must_ok(open(Sim::new(77, Faults::default()), 1, 1, &root, IN_ARENA), "open");
    let ptr_name = key(90);
    must_ok(lent.put(&key(1), Namespace::LOCAL, TAG, &value(1)), "put 1");
    assert_eq!(must_ok(lent.tag_of(&key(1)), "tag_of"), Some(TAG));
    let matched = must_ok(lent.with_bytes(&key(1), |tag, ns, bytes| tag == TAG && ns == Namespace::LOCAL && bytes == value(1).as_slice()), "with_bytes");
    assert_eq!(matched, Some(true));
    assert!(matches!(must_ok(lent.get_committed(&key(1)), "get_committed"), super::CommittedLend::InArena));
    must_ok(lent.point(TAG, &ptr_name, &key(1)), "point");
    assert_eq!(must_ok(lent.pointed(TAG, &ptr_name), "pointed"), Some(key(1)));
    let snap = must_ok(lent.snapshot_in(Kept(blaze_mem::Tag::Store)), "snapshot");
    assert_eq!(must_ok(snap.get(&key(1)), "snap get"), Some(value(1).as_slice()));
    drop(snap);
    must_ok(lent.commit(), "commit");
    assert_eq!(lent.kept_arenas(), 0, "no shared arena pinned by non-lending reads or pointers");
    assert_eq!(lent.counts().held_bytes, 0, "all shared arena bytes freed after commit");
    assert!(matches!(must_ok(lent.get_committed(&key(1)), "committed after commit"), super::CommittedLend::Found(_)));

    // Control: `Lent::get` on an uncommitted put DOES pin the shared arena across commit.
    must_ok(lent.put(&key(2), Namespace::LOCAL, TAG, &value(2)), "put 2");
    let held = must_some(must_ok(lent.get(&key(2)), "lent get"), "present");
    assert_eq!(held.bytes, value(2).as_slice());
    must_ok(lent.commit(), "commit 2");
    assert_eq!(lent.kept_arenas(), 1, "control: Lent::get pins its shared arena");
    assert_eq!(held.bytes, value(2).as_slice());
}
