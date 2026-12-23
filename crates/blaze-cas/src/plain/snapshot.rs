//! [`Snapshot`]: a `Send + Sync`, read-only view of one generation and the command's staged segments,
//! for the engine's pool workers to read records by key themselves (runtime.md, end state 5:
//! nothing shared and mutable on the path of an item; a stage's tables are immutable while it
//! runs). [`Lent`] is the command's owner of every byte and is not `Sync` (a `RefCell` over the
//! store, with an arena of puts not yet committed), so it cannot be read from a pool; a snapshot
//! taken from it can.
//!
//! WHAT IT HOLDS. Each namespace in [`Plain::reads`]' order starts with its staged segments
//! (newest first), followed by the generation's mapped, proved local segments (largest first,
//! ties newest first). The snapshot holds a clone of each [`Mapping`] and a row number used to
//! compare pointer versions. Staged row numbers follow the manifest's last row. A `Mapping`
//! shares ownership of the bytes, so a commit, a compaction or another put may run while the
//! snapshot lives. With `Visibility::InArena`, it also holds a view of the arena at the take.
//!
//! WHAT MAKES IT SOUND, each a stated assumption with its test (no `unsafe` here: every byte is
//! borrowed from a `Mapping` the snapshot owns, through safe slicing):
//!
//! - (a) The bytes outlive every borrow of them. A record's bytes are borrowed from the
//!   snapshot (`&self`), and the snapshot holds a clone of each mapping it lists. blaze-core
//!   lib.rs, [`Mapping`]: "its bytes, which stay as they are for as long as any clone of it
//!   lives". A compaction that replaces a listed segment retires its file and unlinks it
//!   [`super::GRACE_NS`] later; a mapping outlives an unlink (plain.rs, "Compaction"), and the
//!   store itself never unmaps a segment while it is open (core.rs `Plain::maps`). Evidence:
//!   [`tests::a_snapshot_reads_what_was_committed_before_it_through_commits_compactions_and_crashes`]
//!   (compactions merge the segments a live snapshot lists, and its reads stay exact).
//! - (b) A sealed segment's bytes never change: plain.rs, "On disk": `seg-<id>`, "written once,
//!   never changed"; blaze-core lib.rs, `Mapping::map_file`: "the bytes below the length it had
//!   when mapped are never written again and it is never truncated". The snapshot lists only
//!   segments proved once ([`super::verified::Verified`], decision 18), so a read never rechecks
//!   segment bytes. A mapped accelerator frame is verified before its first use.
//! - (c) A key put after the snapshot was taken is ABSENT through it, by design: the list is
//!   fixed at the take. Under `Visibility::AfterCommit` (arena.rs), a key put before it and not
//!   yet committed is absent too: a private arena put is in no segment. Evidence: the same test
//!   (its oracle), and its controls
//!   [`tests::the_oracle_catches_every_snapshot_plant`] (`CommitsFirst`). Under
//!   `Visibility::InArena`, a key put before the take reads its exact bytes through it from the
//!   shared arena (the take seals the puts since the last into a run; the view holds the arena
//!   and its runs' and blocks' watermarks at the take, so a later put is absent): evidence in
//!   arena_tests.rs, its controls `SnapshotPlant::SeesLater` and `ShortWatermark`.
//!
//! [`Lent::snapshot_in`] maps every segment first. [`Lent::open_lazy_snapshot_in`] instead
//! lists unmapped local rows and proves them on first use. An unpinned snapshot must open each
//! such mapping within the store's unlink grace period. Once mapped, the bytes stay readable.
//!
//! THE ENGINE'S USE. The phase loop checkpoints its puts (`CommandStore::commit_puts_par`),
//! takes a snapshot, hands `&Snapshot` to the stage's workers, and drops it at the stage's end.
//! That stage's new puts become visible in the next snapshot, from its arena view or its
//! staged segments.
//!
//! COST OF ONE `get` (as read here, not measured): for each listed segment, in order, until one
//! holds the key: the `Mapping`'s bytes (one pointer through its `Arc` to the mapped extent,
//! the same line every get), then `format::find` over the sorted 48-byte entries: up to three
//! interpolation steps on the key's first eight bytes, then bisection (at most
//! `3 + log2 n` probes, each one 32-byte key compare, one or two cache lines; typically two or
//! three probes on uniform keys). A hit then reads the entry's place and slices the payload: no
//! copy, no checksum, no allocation, no syscall. A NEGATIVE lookup probes every listed segment:
//! there is no filter for absent keys yet (store-next.md, "Left, and why": "A per-segment fuse
//! filter ... Planned, not written here"), so its cost is the segment count (compaction keeps
//! it under [`super::SEGMENTS_MOST`], 276 for a namespace under 256 GiB, about 45 at 100 GB,
//! once its cleanup has run) times one
//! index search.

use core::fmt;
use core::alloc::Allocator;

use blaze_core::{Driver, FileName, Mapping};
use blaze_hash::{BuildKeyHasher, Map, MapOpts};
use blaze_own::{DropWith, Erased, Share, cap::Vec, replace_linear};
use blaze_ids::ContentId;
use blaze_int::Int;
use blaze_keyed::kind::{Namespace, ReservedTag, Tag};
use blaze_keyed::store::{ENTRY, Generation, HEADER, SegmentProof, StoreError};

use super::arena::ArenaView;
use super::core::{GRACE_NS, Plain, Probe};
use super::extent::{EXTENT_TAG, ExtentError, ExtentLend, ExtentLoc};
use super::format::{self, Entry, Segment};
use super::lent::{Lent, LentError};
use super::sidecar::{SIDECAR_ALLOC, SidecarMapped, SnapshotSidecar};
use super::verified::{Boot, Checks, Proof, ProofKind, Unverified, Verified};
use crate::Key;

/// At most this many segments in one snapshot (rule 18): a table cap with a typed refusal, as
/// a multiple of the one bound ([`super::SEGMENTS_MOST`], 276 a namespace under 256 GiB after
/// a cleanup). A
/// snapshot is taken mid-command too, after the command's own commits (one each phase and each
/// 256 MiB) and before its cleanup merges them, and after a crashed command whose commits no
/// cleanup merged: so this is not the at-rest bound (a store at it would refuse every command
/// before the cleanup that restores it), but 21 times it (5796), room for a command's commits
/// past a namespace at its bound and for every namespace a home holds.
pub const SNAPSHOT_SEGMENTS_MOST: usize = 21 * super::SEGMENTS_MOST;

const _: () = assert!(SNAPSHOT_SEGMENTS_MOST >= 1024, "no store the old cap admitted is refused");

/// Why a snapshot could not be taken or read, by name (rule 19).
#[derive(Clone, Debug)]
// An error of this type is propagated, matched by variant, or given to bstd::error::ignored (errors-must-be-handled.md).
#[blaze::must_handle]
pub enum SnapshotError {
    /// The store's owner refused while making the store whole for the snapshot (`doing`).
    Lent { doing: &'static str, why: LentError },
    /// The store is not whole (a row not mapped): a snapshot over it would miss committed keys.
    NotWhole { generation: u64 },
    /// The generation names more mapped segments than a snapshot holds.
    TooManySegments { generation: u64, segments: usize, most: usize },
    /// The allocator refused the list of this many segments.
    Alloc { segments: usize },
    /// A pointer met where a plain record was asked. Use [`Snapshot::get_pointed`] to read it.
    PointerTag { key: Key },
    /// A record of the shared arena's runs this snapshot sees, whose bytes are not below its
    /// block watermark: its index was published before its bytes (arena.rs: never, by
    /// construction; a planted control's word).
    Unpublished { key: Key },
    /// On-demand lazy mapping or verification of a segment failed on first Ribbon hit (Rule 3).
    LazyMap { segment: u64, generation: u64, why: StoreError },
}

impl SnapshotError {
    // The CLI matches Alloc by its exact fields. Trace the underlying allocator error here.
    fn allocation(segments: usize, why: impl fmt::Display) -> Self {
        blaze_trace::warn!(target: "blaze_cas::plain", "snapshot allocation for {segments} segments failed: {why}");
        Self::Alloc { segments }
    }
}

impl fmt::Display for SnapshotError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SnapshotError::Lent { doing, why } => write!(f, "a store snapshot: the store's owner refused while {doing}: {why}"),
            SnapshotError::NotWhole { generation } => {
                write!(f, "a store snapshot of generation {generation}: the store is not whole (a segment not mapped yet), so the snapshot would miss committed records; Lent::map_all_for_maintenance first")
            }
            SnapshotError::TooManySegments { generation, segments, most } => {
                write!(f, "a store snapshot of generation {generation}: {segments} segments mapped, past the {most} a snapshot holds: compaction is behind")
            }
            SnapshotError::Alloc { segments } => write!(f, "a store snapshot: the allocator refused its list of {segments} segments"),
            SnapshotError::PointerTag { key } => write!(f, "a store snapshot read of {:?}: a pointer met as a record (read it through Snapshot::get_pointed)", key.0),
            SnapshotError::Unpublished { key } => write!(f, "a store snapshot read of {:?}: the shared arena's run names it, but its bytes were not published at the take (an index published before its bytes)", key.0),
            SnapshotError::LazyMap { segment, generation, why } => {
                write!(f, "a lazy store snapshot of generation {generation}: segment {segment} failed on-demand map/verify: {why}")
            }
        }
    }
}

/// The planted bugs of `snapshot_tests`; outside tests, none.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum SnapshotPlant {
    None,
    /// Taking a snapshot commits the arena first, "so it is complete": a key put and not yet
    /// committed when the snapshot was asked is read through it.
    #[cfg(test)]
    CommitsFirst,
    /// The lookup compares only the key's first eight bytes (the interpolation's prefix): on a
    /// collision of the prefix it returns another key's bytes.
    #[cfg(test)]
    ShortPrefix,
    /// Taken without making the store whole: a row not mapped yet (a lazy open's) is not listed,
    /// and its committed keys read as absent.
    #[cfg(test)]
    SkipsMapAll,
    /// `Visibility::InArena`: the view reads every run and block of the shared arena published
    /// by the time of the READ, not of the take: a record put (and sealed by a later take) after
    /// this snapshot was taken is seen through it (seq N sees N + 1).
    #[cfg(test)]
    SeesLater,
    /// `Visibility::InArena`: the take's block watermark one block short, as a take that
    /// published a run before its last record's bytes would leave it.
    #[cfg(test)]
    ShortWatermark,
}

impl SnapshotPlant {
    fn skips_map_all(self) -> bool {
        match self {
            #[cfg(test)]
            Self::SkipsMapAll => true,
            #[cfg(test)]
            Self::CommitsFirst | Self::ShortPrefix | Self::SeesLater | Self::ShortWatermark => false,
            Self::None => false,
        }
    }
}

fn snapshot_ready<P: Allocator + Clone>(plain: &Plain<P>) -> Result<(), SnapshotError> {
    let doing = "taking a snapshot";
    let why = if let Some(why) = plain.broken() {
        why.clone()
    } else if !plain.ready() {
        StoreError::Busy { phase: plain.what() }
    } else {
        return Ok(());
    };
    Err(SnapshotError::Lent { doing, why: LentError::Store { doing, why } })
}

fn late_map(segment: u64, generation: u64) -> SnapshotError {
    SnapshotError::LazyMap {
        segment,
        generation,
        why: StoreError::Lost { segment, generation, what: Probe::LATE_MAP },
    }
}

#[derive(Clone, Copy)]
struct GraceDeadline {
    mono: std::time::Instant,
    wall_ns: u64,
}

impl GraceDeadline {
    fn from_age(opened_ns: u64, age_ns: u64) -> Self {
        Self {
            mono: std::time::Instant::now() + core::time::Duration::from_nanos(GRACE_NS.saturating_sub(age_ns)),
            wall_ns: opened_ns.saturating_add(GRACE_NS),
        }
    }

    fn expired(self) -> bool {
        if std::time::Instant::now() > self.mono {
            return true;
        }
        match std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH) {
            Ok(dur) => u64::try_from(dur.as_nanos()).unwrap_or(u64::MAX) > self.wall_ns,
            Err(_) => false,
        }
    }
}

enum LazyOutcome {
    Mapped { map: Mapping, proof: Proof },
    /// A file from an earlier boot did not survive the crash whole.
    Dropped,
}

impl LazyOutcome {
    fn open(
        path: &std::path::Path,
        file: &FileName,
        seg: &Segment,
        boot: Boot,
        generation: Generation,
        grace_deadline: Option<GraceDeadline>,
    ) -> Result<Self, StoreError> {
        let kind = boot.proof(seg);
        let map = match Mapping::map_file(path) {
            Ok(map) => map,
            Err(err) if kind != ProofKind::Recorded && err.kind() == std::io::ErrorKind::NotFound => {
                if grace_deadline.is_some_and(GraceDeadline::expired) {
                    return Err(StoreError::Lost {
                        segment: seg.id,
                        generation: generation.0,
                        what: Probe::LATE_MAP,
                    });
                }
                return Ok(Self::Dropped);
            }
            Err(err) => return Err(StoreError::Os {
                call: "mmap",
                what: "lazy snapshot segment",
                errno: err.raw_os_error().unwrap_or(0),
            }),
        };
        let verified = match Verified::from_row(Unverified::new(*seg, file.share(), map), boot)? {
            Ok(verified) => verified,
            Err(it) => match kind {
                ProofKind::Recorded => return Err(StoreError::Changed {
                    segment: seg.id,
                    generation: generation.0,
                    len: it.len(),
                    named: seg.file_len(),
                }),
                ProofKind::Sealed => return Ok(Self::Dropped),
                ProofKind::Check => match Verified::check(it, boot, &mut Checks::default()) {
                    Ok(verified) => verified,
                    Err(_) => return Ok(Self::Dropped),
                },
            },
        };
        Ok(Self::Mapped { map: verified.mapping().share(), proof: verified.proof(generation) })
    }
}

/// Backing mapping of one listed segment in a [`Snapshot`].
enum ListedBacking {
    /// Already mapped and proved when the snapshot was taken.
    Mapped { map: Mapping, proof: Proof },
    /// Lazy on-demand segment mapped via `Mapping::map_file` and verified AT MOST ONCE on first
    /// Ribbon sidecar hit (`OnceLock` keeps `Snapshot` 100% `Send + Sync` with zero `unsafe`).
    Lazy {
        path: std::path::PathBuf,
        file: FileName,
        boot: Boot,
        generation: Generation,
        grace_deadline: Option<GraceDeadline>,
        state: std::sync::OnceLock<Result<LazyOutcome, StoreError>>,
    },
}

impl ListedBacking {
    fn is_mapped(&self) -> bool {
        match self {
            Self::Mapped { .. } => true,
            Self::Lazy { state, .. } => matches!(state.get(), Some(Ok(LazyOutcome::Mapped { .. }))),
        }
    }

    fn get_or_map(&self, seg: &Segment) -> Result<Option<(&Mapping, Proof)>, SnapshotError> {
        match self {
            Self::Mapped { map, proof } => Ok(Some((map, *proof))),
            Self::Lazy { path, file, boot, generation, grace_deadline, state } => {
                // Only the first open races unlink. A retained mapping outlives its path.
                let res = if let Some(res) = state.get() {
                    res
                } else {
                    if grace_deadline.is_some_and(GraceDeadline::expired) {
                        return Err(late_map(seg.id, generation.0));
                    }
                    state.get_or_init(|| {
                        LazyOutcome::open(path, file, seg, *boot, *generation, *grace_deadline)
                    })
                };
                match res {
                    Ok(LazyOutcome::Mapped { map, proof }) => Ok(Some((map, *proof))),
                    Ok(LazyOutcome::Dropped) => Ok(None),
                    Err(why) => Err(SnapshotError::LazyMap {
                        segment: seg.id,
                        generation: generation.0,
                        why: why.clone(),
                    }),
                }
            }
        }
    }
}

/// One listed segment: its manifest row (where its index lies), its mapping (eager or lazy
/// on-demand), its proof, and its optional verified per-segment Ribbon filter and lookup
/// accelerator.
struct Listed {
    manifest_row: usize,
    seg: Segment,
    backing: ListedBacking,
    sidecar: Option<SnapshotSidecar>,
}

impl Listed {
    fn mapped<P: Allocator + Clone>(plain: &Plain<P>, manifest_row: usize, at: usize, generation: Generation) -> Result<Self, SnapshotError> {
        let verified = plain.try_mapped_at(at).ok_or(SnapshotError::NotWhole { generation: generation.0 })?;
        let seg = *verified.seg();
        Ok(Self {
            manifest_row,
            seg,
            backing: ListedBacking::Mapped {
                map: verified.mapping().share(),
                proof: verified.proof(generation),
            },
            sidecar: plain.sidecar_ref_for(&seg),
        })
    }

    fn probe(
        &self,
        key: &Key,
        sidecars: Option<&SidecarMapped>,
        plant: SnapshotPlant,
    ) -> Result<Option<(Tag, Proved<'_>)>, SnapshotError> {
        Ok(self.probe_entry(key, sidecars, plant)?.map(|(entry, proved)| (entry.tag, proved)))
    }

    fn probe_entry(
        &self,
        key: &Key,
        sidecars: Option<&SidecarMapped>,
        plant: SnapshotPlant,
    ) -> Result<Option<(Entry, Proved<'_>)>, SnapshotError> {
        // Reject misses before opening or mapping the segment. Reuse the
        // checked accelerator below so hits only evaluate Ribbon once.
        let accel = self.sidecar.as_ref().and_then(|sidecar| sidecar.accel(sidecars));
        if accel.as_ref().is_some_and(|index| !index.may_contain(&key.0.0)) {
            return Ok(None);
        }
        let Some((map, proof)) = self.backing.get_or_map(&self.seg)? else { return Ok(None) };
        let file = map.bytes();
        let run = self.seg.run(file);
        let row = match (plant, accel) {
            #[cfg(test)]
            (SnapshotPlant::ShortPrefix, _) => find_by_prefix(run, &key.0),
            (_, Some(accel)) => accel.probe_segment_checked(run, key).row(),
            (_, None) => format::find(run, &key.0),
        };
        let Some(row) = row else {
            return Ok(None);
        };
        let invalid = |what, at| SnapshotError::LazyMap {
            segment: self.seg.id,
            generation: proof.generation().0,
            why: StoreError::Layout { segment: proof.segment(), what, at },
        };
        let offset = row.checked_mul(ENTRY).ok_or_else(|| invalid("snapshot row offset overflow", self.seg.index_at))?;
        let at = self.seg.index_at.checked_add(offset.widen_to::<u64>())
            .ok_or_else(|| invalid("snapshot entry offset overflow", self.seg.index_at))?;
        let bytes = run.get(offset..).ok_or_else(|| invalid("snapshot row outside index", at))?;
        let entry = Entry::decode(bytes).map_err(|what| invalid(what, at))?;
        // A damaged place may still fit the mapping while naming framing or index bytes.
        let outside = || invalid("snapshot record outside its payload area", entry.at);
        let Ok(start) = usize::try_from(entry.at) else {
            return Err(invalid("snapshot record offset exceeds address space", entry.at));
        };
        let end = start.checked_add(entry.len.widen_to::<usize>()).ok_or_else(outside)?;
        if start < HEADER || end.widen_to::<u64>() > self.seg.index_at {
            return Err(outside());
        }
        let bytes = file.get(start..end).ok_or_else(outside)?;
        Ok(Some((entry, Proved { bytes, proof })))
    }

    fn extent_location(&self, key: &Key, sidecars: Option<&SidecarMapped>) -> Result<Option<ExtentLoc>, ExtentError> {
        let Some((entry, proved)) = self.probe_entry(key, sidecars, SnapshotPlant::None)? else {
            return Ok(None);
        };
        if entry.tag != EXTENT_TAG {
            return Ok(None);
        }
        Ok(Some(ExtentLoc::from_record(&self.seg, entry, proved.bytes)?))
    }

    fn lend_extent(&self, loc: ExtentLoc) -> Result<Option<ExtentLend<'_>>, ExtentError> {
        let Some((map, proof)) = self.backing.get_or_map(&self.seg)? else { return Ok(None) };
        loc.lend(map.bytes(), proof).map(Some)
    }
}

/// A record read through a snapshot with the store's proof beside its bytes: the bytes lie in a
/// segment proved once this boot (its manifest row, its seal, or its one full check;
/// verified.rs), so they are the bytes put under the key, whole, and no byte is hashed for it
/// (rule 74). `proof` is a [`Proof`], which only a `Verified` makes (`Verified::proof`; its
/// fields are private to verified.rs): a `Proved` cannot be built over bytes nothing proved
/// (rule 76). It proves the bytes, not the form of the record they hold.
#[derive(Clone, Copy, Debug)]
pub struct Proved<'s> {
    pub bytes: &'s [u8],
    pub proof: Proof,
}

/// A read-only snapshot of one committed generation, this command's staged segments and,
/// with `Visibility::InArena`, its visible arena puts.
///
/// `Send + Sync` by construction (plain data and [`Mapping`]s, which blaze-core makes `Send +
/// Sync`; checked below at compile time), so `&Snapshot` is handed to every worker of a pool.
/// Ordinary reads take `&self` and allocate nothing. The first sidecar probe verifies its record.
/// An extent read takes `&mut self` to cache a checked location, including one
/// recovered from the canonical index when the directory was unavailable.
///
/// # Guarantees
///
/// - A mapped segment remains readable for the snapshot's lifetime. Lazy snapshots can
///   refuse a first map after the unlink grace period and skip incomplete earlier-boot files.
///   Evidence:
///   [`tests::a_snapshot_reads_what_was_committed_before_it_through_commits_compactions_and_crashes`].
/// - Read from many threads at once, it answers as from one. Evidence:
///   [`tests::a_snapshot_is_read_from_eight_threads_at_once`].
pub struct Snapshot<A: Allocator> {
    /// In probe order: the namespaces read, in order; within one, the generation's probe order.
    listed: Vec<Listed>,
    alloc: A,
    /// Only committed manifest rows can supply a proved extent.
    committed_rows: usize,
    extents: SnapshotExtents,
    /// Shared mapped `ribbon` sidecar and lazy per-slot atomic verification states (one handle per
    /// snapshot, zero per-segment `Mapping` clones).
    sidecar_mapped: Option<SidecarMapped>,
    generation: u64,
    plant: SnapshotPlant,
    /// `Visibility::InArena`: what the take saw of the shared arena of puts not yet committed
    /// (arena.rs); read before the segments. `None` under `AfterCommit`, or with no such put.
    arena: Option<ArenaView>,
}

impl<A: Allocator> Drop for Snapshot<A> {
    fn drop(&mut self) {
        replace_linear(&mut self.listed, Vec::new()).drop_with(Erased::new(&self.alloc).handle());
    }
}

struct SnapshotExtent {
    at: usize,
    loc: ExtentLoc,
    checked: bool,
}

type SnapshotExtents = Map<[u8; 32], SnapshotExtent, BuildKeyHasher, blaze_mem::Kept>;

/// Translate generation-bound locations to this snapshot's namespace-filtered order.
/// The temporary join uses full digests, never the file name's 64-bit prefix.
fn snapshot_extents<P: Allocator + Clone>(plain: &Plain<P>, listed: &[Listed]) -> Result<SnapshotExtents, SnapshotError> {
    let mut extents = SnapshotExtents::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: SIDECAR_ALLOC, capacity: None });
    let mut locations = plain.extent_locations().peekable();
    if locations.peek().is_none() {
        return Ok(extents);
    }
    let segments = listed.len();
    let mut rows = Map::try_new(MapOpts { hasher: BuildKeyHasher::default(), alloc: SIDECAR_ALLOC, capacity: Some(segments) })
        .map_err(|why| SnapshotError::allocation(segments, why))?;
    for (at, row) in listed.iter().enumerate() {
        if row.manifest_row < plain.named_rows().len() {
            rows.insert(row.seg.digest.0, at);
        }
    }
    for (key, loc) in locations {
        if let Some(&at) = rows.get(&loc.segment_digest.0) {
            extents.try_reserve(1).map_err(|why| SnapshotError::allocation(segments, why))?;
            extents.insert(key.0.0, SnapshotExtent { at, loc, checked: false });
        }
    }
    Ok(extents)
}

// `Snapshot` is `Send + Sync` (the pool's workers share `&Snapshot`): a field that is not breaks
// the build here, not a caller. Checked over blaze-mem's `Kept`, a `Send + Sync` allocator of
// the kind a pool's caller hands it.
const _: fn() = || {
    fn send_sync<T: Send + Sync>() {}
    send_sync::<Snapshot<blaze_mem::Kept>>();
};

impl<A: Allocator> Snapshot<A> {
    /// The snapshot of `plain`'s generation as it stands: every mapped, proved local segment of
    /// each namespace it reads, in probe order, each mapping cloned (no byte copied). `plain`
    /// must be whole ([`Plain::whole`]); the plant [`SnapshotPlant::SkipsMapAll`] takes it anyway.
    pub(crate) fn of<P: Allocator + Clone>(plain: &Plain<P>, alloc: A, plant: SnapshotPlant) -> Result<Snapshot<A>, SnapshotError> {
        snapshot_ready(plain)?;
        let generation = plain.generation();
        if !plain.whole() && !plant.skips_map_all() {
            return Err(SnapshotError::NotWhole { generation });
        }
        let reads = plain.reads();
        let segments = reads.iter().fold(0usize, |n, &space| n.saturating_add(in_space(plain, space).count()));
        if segments > SNAPSHOT_SEGMENTS_MOST {
            return Err(SnapshotError::TooManySegments { generation, segments, most: SNAPSHOT_SEGMENTS_MOST });
        }
        let branded = Generation(generation);
        let sidecar_mapped = plain.sidecar_shared_mapped();
        let owner = Erased::new(&alloc);
        let (listed, extents) = with alloc = owner.handle() {
            let mut listed = Vec::new();
            listed.try_reserve_exact(segments).map_err(|why| SnapshotError::allocation(segments, why))?;
            for &space in reads {
                for (manifest_row, at) in in_space(plain, space) {
                    let Some(at) = at else {
                        if plant.skips_map_all() {
                            continue;
                        }
                        return Err(SnapshotError::NotWhole { generation });
                    };
                    let entry = Listed::mapped(plain, manifest_row, at, branded)?;
                    listed.try_push(entry)
                        .map_err(|err| SnapshotError::allocation(segments, err.why))?;
                }
            }
            let extents = snapshot_extents(plain, &listed)?;
            (listed, extents)
        };
        Ok(Snapshot {
            extents,
            committed_rows: plain.named_rows().len(),
            listed,
            alloc,
            sidecar_mapped,
            generation,
            plant,
            arena: None,
        })
    }

    /// Lazy on-demand snapshot of `plain`'s generation over host filesystem `root_dir`: does NOT
    /// require `plain.whole()` (`map_all_for_maintenance`). Already-mapped segments reuse their
    /// `Mapping`; unmapped local segments carry their already-mapped Ribbon sidecar and map
    /// on demand at the first possible hit (verifying at most once per snapshot via `OnceLock`).
    pub(crate) fn of_lazy<P: Allocator + Clone>(
        plain: &Plain<P>,
        root_dir: &std::path::Path,
        now_ns: u64,
        alloc: A,
    ) -> Result<Snapshot<A>, SnapshotError> {
        snapshot_ready(plain)?;
        let opened_ns = plain.opened_ns();
        let elapsed = (!plain.session_pinned()).then(|| now_ns.saturating_sub(opened_ns));
        let grace_deadline = elapsed.map(|age| GraceDeadline::from_age(opened_ns, age));
        let generation = plain.generation();
        let reads = plain.reads();
        let local_rows = move |space: Namespace| {
            plain.view.iter().filter_map(move |&row| {
                let seg = plain.row_segment(row)?;
                (seg.namespace == space && seg.local && !plain.is_row_dropped(seg.id)).then_some((row, seg))
            })
        };
        let mut segments: usize = 0;
        for &space in reads {
            segments = segments.saturating_add(plain.staged_rows_in(space).count());
            for (row, seg) in local_rows(space) {
                if elapsed.is_some_and(|age| age > GRACE_NS) && plain.mapped_row(row).is_none() {
                    return Err(late_map(seg.id, generation));
                }
                segments = segments.saturating_add(1);
            }
        }
        if segments > SNAPSHOT_SEGMENTS_MOST {
            return Err(SnapshotError::TooManySegments {
                generation,
                segments,
                most: SNAPSHOT_SEGMENTS_MOST,
            });
        }
        let branded = Generation(generation);
        let boot = plain.current_boot();
        let sidecar_mapped = plain.sidecar_shared_mapped();
        let owner = Erased::new(&alloc);
        let (listed, extents) = with alloc = owner.handle() {
            let mut listed = Vec::new();
            listed.try_reserve_exact(segments).map_err(|why| SnapshotError::allocation(segments, why))?;
            for &space in reads {
                for (manifest_row, at) in plain.staged_rows_in(space) {
                    let entry = Listed::mapped(plain, manifest_row, at, branded)?;
                    listed.try_push(entry)
                        .map_err(|err| SnapshotError::allocation(segments, err.why))?;
                }
                for (row, seg) in local_rows(space) {
                    let entry = if let Some(at) = plain.mapped_row(row) {
                        Listed::mapped(plain, row, at, branded)?
                    } else {
                        let file = plain.segment_file(seg.id);
                        let path = root_dir.join(file.as_str());
                        let sidecar = plain.sidecar_ref_for(&seg);
                        Listed {
                            manifest_row: row,
                            seg,
                            backing: ListedBacking::Lazy {
                                path,
                                file,
                                boot,
                                generation: branded,
                                grace_deadline,
                                state: std::sync::OnceLock::new(),
                            },
                            sidecar,
                        }
                    };
                    listed.try_push(entry).map_err(|err| SnapshotError::allocation(segments, err.why))?;
                }
            }
            let extents = snapshot_extents(plain, &listed)?;
            (listed, extents)
        };
        Ok(Snapshot {
            extents,
            committed_rows: plain.named_rows().len(),
            listed,
            alloc,
            sidecar_mapped,
            generation,
            plant: SnapshotPlant::None,
            arena: None,
        })
    }

    /// This snapshot with `view` of the shared arena beside its segments.
    fn with_arena(mut self, view: Option<ArenaView>) -> Snapshot<A> {
        self.arena = view;
        self
    }

    /// `(runs, blocks)` of the shared arena this snapshot sees: `(0, 0)` with none.
    pub fn arena_seen(&self) -> (u32, u32) {
        self.arena.as_ref().map_or((0, 0), ArenaView::seen)
    }

    #[cfg(test)]
    pub(crate) fn arena_slabs(&self) -> usize {
        self.arena.as_ref().map_or(0, ArenaView::slabs)
    }

    /// The bytes committed under `key` in the first listed segment that holds it, in place from
    /// its mapping, for the life of this borrow of the snapshot. `None`: absent from every
    /// surviving segment (a key committed after the take included). Reads of mapped
    /// segments need no lock, allocation, or syscall.
    ///
    /// The bytes start where the segment's payload does, at a multiple of `ALIGN` (16) in a
    /// mapping that begins on a page (or, for a copied mapping, a sixteen-byte boundary): where
    /// the `Aligned16` of lent.rs lands, it wraps this return (`Aligned16::new(bytes)`).
    ///
    /// The bytes alone: [`Snapshot::get_proved`]'s bytes, its proof dropped. A caller that hashes
    /// every byte itself (the `--verify` path: blaze-engine pages.rs `Sealed::hashed`) reads
    /// through this; one that takes the store's proof reads through `get_proved`.
    #[blaze::max_complexity(O(N))]
    pub fn get(&self, key: &Key) -> Result<Option<&[u8]>, SnapshotError> {
        Ok(self.get_proved(key)?.map(|proved| proved.bytes))
    }

    /// Check a directory hint against this generation's proved BLPS index and
    /// envelope once. Later reads borrow the same mapping at the checked range.
    pub fn get_extent(&mut self, key: Key) -> Result<Option<ExtentLend<'_>>, ExtentError> {
        let sidecars = self.sidecar_mapped.as_ref();
        if let Some(hit) = self.extents.get_mut(&key.0.0) {
            if let Some(row) = self.listed.get(hit.at) {
                if row.seg.id == hit.loc.segment && row.seg.digest == hit.loc.segment_digest
                    && (hit.checked || row.extent_location(&key, sidecars)? == Some(hit.loc))
                {
                    if let Some(found) = row.lend_extent(hit.loc)? {
                        hit.checked = true;
                        return Ok(Some(found));
                    }
                }
            }
        }
        // A missing or stale directory carries no admission proof. Verify the
        // payload once before installing a location reconstructed from the index.
        for (at, row) in self.listed.iter().enumerate() {
            if row.manifest_row >= self.committed_rows || row.seg.count == 0 {
                continue;
            }
            let Some(loc) = row.extent_location(&key, sidecars)? else { continue };
            let Some(found) = row.lend_extent(loc)? else { continue };
            if !found.verify_bytes() {
                return Err(ExtentError::DigestMismatch);
            }
            self.extents.try_reserve(1).map_err(|why| SnapshotError::allocation(self.listed.len(), why))?;
            self.extents.insert(key.0.0, SnapshotExtent { at, loc, checked: true });
            return Ok(Some(found));
        }
        Ok(None)
    }

    /// [`Snapshot::get`] with the store's proof beside the bytes: the [`Proof`] of the listed
    /// segment that holds the key, made from its `Verified` at the take or first lazy map.
    #[blaze::max_complexity(O(N))]
    pub fn get_proved(&self, key: &Key) -> Result<Option<Proved<'_>>, SnapshotError> {
        match self.get_tagged(key)? {
            Some((tag, _)) if ReservedTag::Pointer.is(tag) => Err(SnapshotError::PointerTag { key: *key }),
            found => Ok(found.map(|(_, proved)| proved)),
        }
    }

    fn arena_record(&self, key: &Key, namespace: Option<Namespace>) -> Result<Option<(Tag, Proved<'_>)>, SnapshotError> {
        if let Some(view) = &self.arena {
            // Probe the arena's runs newest first. A repointed name can be present in several
            // runs, each of which keeps the bytes visible when it was sealed.
            #[cfg(test)]
            let unbounded = self.plant == SnapshotPlant::SeesLater;
            #[cfg(not(test))]
            let unbounded = false;
            if let Some((slab, entry)) = view.find(&key.0.0, unbounded) {
                if namespace.is_some_and(|want| want != entry.namespace) {
                    return Ok(None);
                }
                let Some(bytes) = view.bytes(slab, &entry, unbounded) else { return Err(SnapshotError::Unpublished { key: *key }) };
                // This process's own put, copied by this tool (blaze-cli plain_place.rs
                // `Checked`, way 2): the proof of a record not yet in any segment.
                return Ok(Some((entry.tag, Proved { bytes, proof: Proof::own(Generation(self.generation)) })));
            }
        }
        Ok(None)
    }

    #[blaze::max_complexity(O(N))]
    fn get_tagged(&self, key: &Key) -> Result<Option<(Tag, Proved<'_>)>, SnapshotError> {
        if let Some(record) = self.arena_record(key, None)? {
            return Ok(Some(record));
        }
        for row in self.listed.iter().filter(|row| row.seg.count != 0) {
            if let Some(hit) = row.probe(key, self.sidecar_mapped.as_ref(), self.plant)? {
                return Ok(Some(hit));
            }
        }
        Ok(None)
    }

    /// Reads the target key and proved bytes of the newest local pointer visible to this
    /// snapshot. A swept target is a miss. The target's tag must match the requested tag.
    pub fn get_pointed(&self, want: Tag, name: &Key) -> Result<Option<(Key, Proved<'_>)>, SnapshotError> {
        let pointer = match self.arena_record(name, Some(Namespace::LOCAL))? {
            Some(record) => Some(record),
            None => {
                let mut newest = None;
                for row in self.listed.iter().filter(|row| row.seg.namespace == Namespace::LOCAL && row.seg.count != 0) {
                    if newest.as_ref().map_or(true, |(at, _)| row.manifest_row > *at) {
                        if let Some(record) = row.probe(name, self.sidecar_mapped.as_ref(), self.plant)? {
                            newest = Some((row.manifest_row, record));
                        }
                    }
                }
                newest.map(|(_, record)| record)
            }
        };
        let Some((tag, pointer)) = pointer else { return Ok(None) };
        if !ReservedTag::Pointer.is(tag) {
            return Ok(None);
        }
        let refused = |why| SnapshotError::Lent { doing: "reading a snapshot pointer", why };
        let Ok(bytes) = <[u8; 32]>::try_from(pointer.bytes) else {
            return Err(refused(LentError::PointerForm { name: *name, len: pointer.bytes.len() }));
        };
        let target = Key(ContentId(bytes));
        match self.get_tagged(&target)? {
            Some((found, proved)) if found == want => Ok(Some((target, proved))),
            Some((found, _)) => Err(refused(LentError::TargetTag { name: *name, target, want, found })),
            None => Ok(None),
        }
    }

    /// The generation the snapshot lists.
    pub fn generation(&self) -> u64 {
        self.generation
    }

    /// How many segments it lists: what a negative lookup probes.
    pub fn segments(&self) -> usize {
        self.listed.len()
    }

    /// How many listed segments are actually `mmap`ed in memory (causal counter for lazy
    /// on-demand snapshots: `< segments()` when Ribbon sidecars reject untouched segments).
    pub fn mapped_segments(&self) -> usize {
        self.listed.iter().filter(|row| row.backing.is_mapped()).count()
    }

}

/// The indexes (in `plain`'s maps) of the staged and committed segments of `space`, in the
/// order `Plain::find_in` probes them. Keep missing mappings visible so a stale
/// file ID cannot silently omit a live row from an eager snapshot.
fn in_space<P: Allocator + Clone>(plain: &Plain<P>, space: Namespace) -> impl Iterator<Item = (usize, Option<usize>)> + '_ {
    let committed = plain
        .view
        .iter()
        .filter(move |&&row| plain.row_namespace(row) == Some(space))
        .map(move |&row| (row, plain.mapped_row(row)));
    plain.staged_rows_in(space).map(|(row, map)| (row, Some(map))).chain(committed)
}

/// The planted bug [`SnapshotPlant::ShortPrefix`]: a bisection that compares the first eight
/// bytes of each key alone and takes the first entry whose prefix equals the key's.
#[cfg(test)]
fn find_by_prefix(run: &[u8], key: &ContentId) -> Option<usize> {
    let want = &key.0[..8];
    let (mut low, mut high) = (0usize, run.len() / ENTRY);
    while low < high {
        let mid = low + (high - low) / 2;
        match run[mid * ENTRY..mid * ENTRY + 8].cmp(want) {
            core::cmp::Ordering::Less => low = mid + 1,
            core::cmp::Ordering::Greater => high = mid,
            core::cmp::Ordering::Equal => return Some(mid),
        }
    }
    None
}

impl<D: Driver, A: Allocator + Clone> Lent<D, A> {
    /// A [`Snapshot`] of what is committed now, its list in `alloc`: the store made whole first
    /// ([`Lent::map_all_for_maintenance`]; nothing when it is whole already), then every mapped
    /// segment of the generation listed. Prefer [`Lent::open_lazy_snapshot_in`] on CLI/JIT boot
    /// paths so unrelated segments of a multi-GiB store are never mapped upfront.
    pub fn snapshot_in<B: Allocator>(&self, alloc: B) -> Result<Snapshot<B>, SnapshotError> {
        self.snapshot_planted(alloc, SnapshotPlant::None)
    }

    /// Lazy on-demand [`Snapshot`] for CLI/JIT startup paths (Rule 16, Rule 54): on real OS
    /// drivers (`Driver::direct_mmap_root().is_some()`), maps **ZERO** additional segments upfront
    /// and maps individual segments only on Ribbon sidecar hit. On virtual/simulated drivers
    /// (`Sim`), maps through the driver's `Effect::Map` so fault-injection tests remain exact.
    pub fn open_lazy_snapshot_in<B: Allocator>(&self, alloc: B) -> Result<Snapshot<B>, SnapshotError> {
        let root_dir = self.store_with(|store| snapshot_ready(store.core()).map(|()| store.direct_mmap_root()))?;
        let Some(root_dir) = root_dir else {
            return self.snapshot_in(alloc);
        };
        let root_path = std::path::Path::new(root_dir.as_str());
        let now_ns = self.wall_ns();
        let snapshot = self.store_with(|store| Snapshot::of_lazy(store.core(), root_path, now_ns, alloc))?;
        match self.seal_run() {
            Ok(view) => Ok(snapshot.with_arena(view)),
            Err(why) => Err(SnapshotError::Lent { doing: "sealing the shared arena's run", why }),
        }
    }

    pub(crate) fn snapshot_planted<B: Allocator>(&self, alloc: B, plant: SnapshotPlant) -> Result<Snapshot<B>, SnapshotError> {
        self.store_with(|store| snapshot_ready(store.core()))?;
        #[cfg(test)]
        if plant == SnapshotPlant::CommitsFirst {
            self.commit().map_err(|why| SnapshotError::Lent { doing: "committing the arena before the snapshot (planted)", why })?;
        }
        if !plant.skips_map_all() {
            self.map_all_for_maintenance().map_err(|why| SnapshotError::Lent { doing: "mapping every segment named", why })?;
        }
        // `Visibility::InArena`: the puts since the last take sealed, and what is published now
        // seen (nothing under `AfterCommit`, which has no shared arena).
        let view = self.seal_run().map_err(|why| SnapshotError::Lent { doing: "sealing the shared arena's run", why })?;
        #[cfg(test)]
        let view = if plant == SnapshotPlant::ShortWatermark { view.map(ArenaView::short) } else { view };
        Ok(self.store_with(|store| Snapshot::of(store.core(), alloc, plant))?.with_arena(view))
    }
}

#[cfg(test)]
#[path = "snapshot_tests.rs"]
mod tests;
