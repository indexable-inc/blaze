//! The plain store's state machine ([`super`] has the layout and the costs): opening (the
//! head and the manifest; a segment mapped at its first probe, an unsealed segment of another
//! boot checked whole at its first hit: `probe.rs`),
//! reads in place with no lock and no shared write, puts into per-worker [`Batch`]es, the
//! commit (one segment written without a lock, then the flip under the one lock), and
//! compaction: pruning and sweeping in bounded slices, and the size-tiered merge whose one
//! invariant ([`Tiers`]: no tier over `K` segments after a cleanup, so a namespace of `S` bytes
//! names at most [`segments_most`]`(S)`) the simulation checks after every cleanup. Beside it
//! the byte windows of the copy ([`merge_holds_most`]): at most [`MERGE_BUFFER`] of payload
//! bytes and one [`INDEX_CHUNK`] of index bytes in flight. One k-way merge selects survivors
//! in key order, saving an eight-byte input location for each survivor plus the
//! directory edits for surviving extents. The copy streams
//! payloads and index in order into a temporary file, hashing as it goes, then appends the
//! EOF footer. The sync and rename give the flip the canonical segment. It
//! owns no IO: it hands back [`Effect`]s and takes their
//! [`Completion`]s, so the simulation runs this very code (`super::tests`), and
//! [`super::Driven`] carries the effects out on a real driver.

#![blaze::sans_io]
#![deny(blaze::discarded_error)]
#![deny(blaze::sans_io_core)]

// The process heap only where bytes cross into blaze-core's effects, which own process-heap
// vectors (`Effect::Append { bytes: Vec<u8> }`): a batch's payloads, a segment's pieces, a
// manifest's encoding. Everything else the store keeps is in the caller's `A` (rule 75).
use core::{alloc::Allocator, time::Duration};
use std::{
    alloc::Global,
    collections::{BTreeMap, BTreeSet},
};

use blaze_core::{Completion, Done, DoneKind, Effect, Extent, FileName, LockMode, Tag as EffectTag};
/// Effect queue passed into `Plain` state transitions.
pub(super) type EffectList = Vec<Effect>;
type EffectBuf<E> = Vec<Effect, E>;
type LaidVec<A> = Vec<Laid<A>, A>;
type PieceVec<A> = Vec<(u64, Vec<u8>), A>;
type SegDoneVec<A> = Vec<ReadySegment, A>;
type RootEditVec<A> = Vec<RootEdit, A>;
type RootName = String;
use blaze_hash::{BuildKeyHasher, FixedState, Map, MapOpts, hash_map::Entry as HashEntry};
use blaze_ids::{ContentId, crc32c};
use blaze_ids::extent::STORE_EXTENT_ALIGNMENT;
use blaze_int::Int;
use blaze_mem::Kept;
use blaze_own::{DropWith, Erased, LenIdx, Share, cap::Vec as CapVec, replace_linear};
use blaze_keyed::{
    kind::{Namespace, ReservedTag, Tag, TagReach, reach_of},
    store::{ALIGN, CarryStop, ENTRY, FOOTER, Generation, HEADER, Holder, Put, RowRefused, SEGMENT_MOST, StoreError, StoreFile, TwoValues},
};

use super::extent::{EXTENT_ENVELOPE_HEAD_LEN, EXTENT_TAG, ExtentLoc, checked_record, record_len};
use super::extent_directory::ExtentDirectory;
use super::format::{
    self, Chain, DELTA_CHAIN_MAX, Entry, FORMAT, HEAD_LEN, HeadRead, Lease, LostKind, LostMark,
    Manifest, ManifestDelta, NEVER, OFFSET_MOST, Retired,
    Root, RootFifo, SLOT_AT, Segment, Slot, aligned, record_crc,
};
use super::par::{Par, Serial};
use super::sidecar::{
    SIDECAR_OWNER, SidecarRecord,
    Coverage, PAR_MIN_KEYS as PAR_SIDECAR_MIN_KEYS, PendingRoots, SIDECAR_ALLOC, SidecarBuilder, SidecarDelta,
    SidecarIndex, SidecarMapped, SnapshotSidecar,
};
use super::verified::{Boot, Checks, ProofKind, Unverified, Verified};
use super::lent::two_values;
use crate::{Corrupt, Key};
use crate::ribbon::Width;

mod extent_write;
/// The lazy open's reads and probe order.
mod probe;
const EXTENT_FILE: &str = "extents";
pub use probe::{Found, Probe, Probes};
pub(super) use probe::ExtentProbe;

/// Minimum unique candidate entries in one commit namespace before parallelizing `TwoValues`
/// verification probes against prior committed segments via [`Par::for_each_mut_chunks`].
const PAR_TWO_VALUES_MIN_KEYS: usize = 32;

/// Outcome of checking one unique candidate commit entry against prior committed segments.
#[derive(Clone, Copy)]
enum CommittedCheck {
    Missing,
    /// Not yet committed (or a replaceable pointer); lay out into the new segment.
    Keep,
    /// Already committed at `map_idx` with identical tag and bytes; omit from the new segment.
    SkipSame(usize),
    /// Clashes with a committed record at `(map_idx, kept_entry)`.
    Conflict(usize, Entry),
}

/// Outcome of one parallel read-namespace probe in [`Plain::probe_reads_batch_par`].
#[derive(Clone, Copy)]
pub(super) enum ReadProbeHit {
    /// Matched an uncommitted record in `Plain::held`/`Plain::sealed` of this namespace.
    Held(Namespace),
    /// Matched a committed record in `Plain::maps[map_idx]`.
    Mapped(usize, Entry),
}

/// Builds a framed segment Ribbon filter from a sorted run of `ENTRY`-byte records.
fn sidecar_from_run_par<P: Par>(
    run: &[u8],
    digest: &ContentId,
    par: &P,
) -> SidecarRecord {
    SidecarBuilder::build_par_from(
        run.len() / ENTRY,
        |i| format::key_at(run, i).0,
        Width::Eight,
        digest,
        par,
    )
}

// The store's own tags are blaze-keyed's reservations ([`ReservedTag`], the one registry):
// - a root's record ([`ReservedTag::Root`]): a root's sorted keys, always under
//   [`Namespace::LOCAL`];
// - a POINTER ([`ReservedTag::Pointer`]): a record whose key is a name and whose payload is the
//   32-byte key of another record, its target ([`super::Lent::point`]). The one record a newer
//   commit may REPLACE: two values under one name are the old and the new, never refused, and
//   the value in the newest row of the manifest holding the name is the pointer's
//   ([`Plain::find_newest`]). Every other tag keeps the two-values refusal (rule 21). A pointer
//   lives in [`Namespace::LOCAL`] only; compaction keeps only its newest value;
// - an INDEX ([`ReservedTag::Index`], [`Plain::index`]): sorted 32-byte keys under
//   [`Namespace::LOCAL`], keyed by its bytes. It keeps nothing by itself; reached through an
//   indexed root, it and every key it holds are live. One level: an index naming an index
//   keeps the inner index's record, not what that holds;
// - an indexed root's record ([`ReservedTag::IndexedRoot`], [`Plain::root_through`]): sorted
//   keys, each an index. A slice reads a root's record anyway; what its tag is to reach
//   ([`reach_of`]) says whether to follow it, and a record followed must be an index by tag.

/// A pointer's payload: its target's key.
pub const POINTER_LEN: usize = 32;

/// The most keys one index holds (128 MiB of keys): a program reaching more is refused by
/// name ([`StoreError::IndexOver`]), never cut.
pub const INDEX_KEYS_MOST: usize = 1 << 22;

/// The most indexes one indexed root names.
pub const ROOT_INDEXES_MOST: usize = 1 << 16;

/// The most records one plain root names directly (as many as an indexed root names indexes):
/// each is looked for when the root is set (super::driven `Driven::root_names_held`, D200), so
/// a set past it goes through an index ([`Plain::root_through`]). Over it is refused by name
/// ([`StoreError::IndexOver`]), never cut.
pub const ROOT_KEYS_MOST: usize = ROOT_INDEXES_MOST;

/// The tags a store asks with: `tags .. tags + TAGS`.
pub const TAGS: u64 = 1 << 40;

/// A file no generation names is unlinked this long after it left the last manifest that
/// named it (or was found named by none): the bound on how long a process may take from
/// reading the head to mapping what it names, and on a commit from starting its segment to
/// its flip (half of it: [`Plain::commit`]). Mappings outlive an unlink, so a process that
/// mapped a file keeps reading it whatever happens after.
pub const GRACE_NS: u64 = 60 * 1_000_000_000;

/// Records no root names are kept for this many generations after the one that put them
/// (under both [`Liveness::Everything`] and under-budget [`Liveness::Reached`], protecting
/// brand-new segments from being pruned out from under concurrent writers).
pub const WINDOW: u64 = 16;

/// Maximum rounds an atomic indexed-root union commit (`Plain::root_through_union`) refreshes and
/// re-unions against concurrent writers updating the same root before failing loudly (rule 18).
pub const UNION_ROUNDS: u32 = 4;

/// How long a checkout's root keeps what it names after it was last set
/// ([`Plain::root_for`]): a checkout not built for this long lets go of its records, and the
/// slices after reclaim them.
pub const ROOT_LIFE_NS: u64 = 14 * DAY_NS;

/// A root set again with the same key is written again (one flip) only when less than its
/// life less this is left: a checkout built a hundred times a day touches its root once.
pub const TOUCH_NS: u64 = DAY_NS;

const DAY_NS: u64 = 24 * 60 * 60 * 1_000_000_000;

/// Default maximum byte budget for a developer's global store (12 GiB).
pub const DEFAULT_MAX_STORE_BYTES: u64 = 12 << 30;

/// Minimum segment file length (64 MiB) above which under-budget compaction sweeps once >25%
/// dead (`live * 4 < file_len * 3`), so multi-GiB segments with hundreds of MiB of dead records
/// compact instead of waiting for >50% dead.
const LARGE_SEGMENT_SWEEP_MIN_BYTES: u64 = 64 << 20;

/// Under-budget dead-segment sweep threshold: large segments (`>= 64 MiB`) sweep once >25% dead
/// (`live * 4 < file_len * 3`), while smaller segments sweep once >50% dead (`live * 2 < file_len`).
#[inline]
fn should_sweep_under_budget(live_bytes: u64, file_len: u64) -> bool {
    if file_len >= LARGE_SEGMENT_SWEEP_MIN_BYTES {
        live_bytes.saturating_mul(4) < file_len.saturating_mul(3)
    } else {
        live_bytes.saturating_mul(2) < file_len
    }
}

/// Maximum number of newest `tool-base.<pinned>.<triple>.*` roots retained per
/// `(pinned, triple)` prefix; older unprotected roots under the same prefix are pruned
/// proactively during compaction.
pub const TOOL_BASE_KEEP_MOST: usize = 2;

/// Extracts the `tool-base.<pinned>.<triple>` group prefix from a toolchain-only base root name
/// (`tool-base.<16-hex-pinned>.<triple>.<16-hex-tools>`). Returns `None` for any other root name.
fn tool_base_prefix(name: &str) -> Option<&str> {
    let (prefix, tools) = name.rsplit_once('.')?;
    if tools.is_empty() {
        return None;
    }
    let after = prefix.strip_prefix("tool-base.")?;
    let (pinned, triple) = after.split_once('.')?;
    if pinned.is_empty() || triple.is_empty() || triple.contains('.') {
        return None;
    }
    Some(prefix)
}

/// THE FATE GROUPS: the head of `name`'s group among the live roots (`live` says whether a
/// name is one): the SHORTEST proper dot-prefix of `name` that is a live root, else `name`
/// itself. A caller spreads one value over several roots by naming them `<head>` and
/// `<head>.<part>` (blaze-cli's answer: the pointer `engine.<checkout>`, then
/// `engine.<checkout>.answer`, `.reach`, `.reach.00`.., `.journal`, `.members`, its scoped
/// answers `engine.<checkout>.s.<scope>`; the bases `engine.bases`, `engine.bases.kept`,
/// `engine.bases.slot.*`; a toolchain base `tool-base.<..>` with its `.reach` and `.answer`).
/// The roots of one group share one fate: eviction takes a group whole or not at all,
/// ranked by its newest member, and a flip gives every member the group's latest expiry
/// ([`share_fate_expiry`]). Without it, an unchanged member renewed in place (no flip within
/// [`TOUCH_NS`]) ranks older than its head rewritten by every save, is evicted first, and the
/// head names records no root keeps (2026-11-28: `blaze test` after `blaze check` in a home
/// over its budget found the stored answer's pages, and a row's record, gone).
/// Extracts the shared answer-group prefix of a multi-root answer family member
/// (`<prefix>.answer`, `<prefix>.reach`, `<prefix>.reach.<shard|delta>`) so sibling answer roots
/// always share one fate group even when no bare `<prefix>` head root is live (such as legacy
/// `jit.<cert>.{answer,reach.*}` roots written before the bare head root was pinned).
fn answer_family_prefix(name: &str) -> Option<&str> {
    if let Some(prefix) = name.strip_suffix(".answer").filter(|s| !s.is_empty()) {
        return Some(prefix);
    }
    if let Some(prefix) = name.strip_suffix(".reach").filter(|s| !s.is_empty()) {
        return Some(prefix);
    }
    if let Some(at) = name.find(".reach.").filter(|&at| at > 0) {
        return name.get(..at);
    }
    None
}

fn fate_head<'n>(name: &'n str, live: impl Fn(&str) -> bool) -> &'n str {
    let base = answer_family_prefix(name).unwrap_or(name);
    for (at, byte) in base.bytes().enumerate() {
        if byte != b'.' {
            continue;
        }
        // `at` is a `.`: a char boundary.
        if let Some(prefix) = base.get(..at).filter(|s| !s.is_empty() && live(s)) {
            return prefix;
        }
    }
    base
}

/// Whether a root named `name` (not itself in an eviction plan) belongs to a group the plan
/// evicts: some proper dot-prefix of it is planned, or its [`answer_family_prefix`] (or bare head
/// name) matches a planned root's family ([`fate_head`]: a plan holds a group whole, head included).
fn joins_planned(name: &str, planned: impl Fn(&str) -> bool, planned_family: impl Fn(&str) -> bool) -> bool {
    let base = answer_family_prefix(name).unwrap_or(name);
    if planned_family(base) {
        return true;
    }
    base.bytes().enumerate().any(|(at, byte)| byte == b'.' && base.get(..at).is_some_and(|prefix| !prefix.is_empty() && planned(prefix)))
}

/// Gives every root of one fate group ([`fate_head`]) the group's latest expiry, so no member
/// expires while another lives: a member renewed in place keeps its first expiry (no flip
/// within [`TOUCH_NS`]), up to a day before the head's. Monotone: only lengthens.
fn share_fate_expiry<A: Allocator>(roots: &mut [Root], alloc: &A) {
    let storage = Erased::new(alloc);
    with (alloc = storage.handle()) {
        let mut updates = CapVec::with_capacity(roots.len());
        {
            let mut names = CapVec::with_capacity(roots.len());
            for (at, root) in roots.iter().enumerate() {
                names.push((root.name.as_str(), at));
            }
            names.sort_unstable();
            let mut grouped = CapVec::with_capacity(names.len());
            for &(name, at) in names.iter() {
                let group = fate_head(name, |prefix| names.binary_search_by(|(it, _)| (*it).cmp(prefix)).is_ok());
                grouped.push((group, at));
            }
            grouped.sort_unstable();
            let mut from = 0usize;
            while from < grouped.len() {
                let group = grouped.get(from).map_or("", |it| it.0);
                let to = grouped.get(from..).map_or(grouped.len(), |rest| from + rest.iter().take_while(|it| it.0 == group).count());
                let run = grouped.get(from..to).unwrap_or(&[]);
                let latest = run.iter().filter_map(|&(_, at)| roots.get(at)).map(|root| root.expires_ns).max().unwrap_or(0);
                for &(_, at) in run {
                    updates.push((at, latest));
                }
                from = to.max(from + 1);
            }
        }
        for &(at, latest) in updates.iter() {
            if let Some(root) = roots.get_mut(at) {
                root.expires_ns = root.expires_ns.max(latest);
            }
        }
    }
}

/// Minimum sensible non-zero store byte budget enforced at the CLI/env edge (1 GiB).
pub const MIN_MAX_STORE_BYTES: u64 = 1 << 30;

/// Soft/high watermark percentage of the byte budget (85%): root eviction begins once
/// committed segment bytes and reachable live bytes exceed this watermark.
pub const WATERMARK_HIGH_PCT: u64 = 85;

/// Low watermark percentage of the byte budget (75%): S3-FIFO evicts roots
/// down toward this watermark for hysteresis, preventing thrashing on every command.
pub const WATERMARK_LOW_PCT: u64 = 75;

/// Computes `pct`% of `cap_bytes` using exact integer arithmetic with zero narrowing casts.
/// `u64::MAX` (unlimited) remains `u64::MAX`; tiny test caps under 100 bytes return `cap_bytes`.
pub const fn watermark_bytes(cap_bytes: u64, pct: u64) -> u64 {
    if cap_bytes == u64::MAX || cap_bytes < 100 {
        return cap_bytes;
    }
    (cap_bytes / 100).saturating_mul(pct).saturating_add((cap_bytes % 100).saturating_mul(pct) / 100)
}

/// How long a running command's lease ([`format::Lease`]) lasts past its last commit: a
/// process that dies holding one is let go of this long after, by the clock the flips pass in.
pub const LEASE_NS: u64 = 30 * 60 * 1_000_000_000;

/// The bytes of segments one [`Liveness::Reached`] slice looks at for their live share, from
/// a place that moves with each generation: what bounds a slice's reading of indexes.
pub const SWEEP_BYTES: u64 = 2 * SLICE_BYTES;

/// How many times one commit carries forward records its roots name whose segment a slice
/// replaced since the command read it ([`Plain::carried`]), before
/// [`StoreError::SweptUnder`] stops it (rule 18: a retry has a count). Why 3: a round is owed
/// only when another process's slice flipped between this commit's read and its flip, and a
/// carried record lies in a segment of this commit's, which no slice can have planned on;
/// what can still go is a record of ANOTHER segment this commit reuses, swept by a second
/// slice landing in the next few milliseconds (each command folds at most one slice, after
/// its answer, from a place that moves with the generation). One round is the expected case,
/// two is two commands' slices meeting one commit, and a third means cleanup lands faster
/// than one commit can flip: that is a store being swept by many processes at once, named
/// by the refusal rather than chased. The rounds cost at most 3 x the carried bytes.
pub const CARRY_ROUNDS: u32 = 3;

/// The tiers' floor `B`: tier 0 holds segments under `B * G` (4 MiB), tier `t >= 1` those of
/// `[B * G^t, B * G^(t+1))`. Why 1 MiB: the small commits of an edit loop (a cleanup commit's
/// records and roots) share tier 0 and are merged at most 4 MiB at a time (the amortisation's
/// `B` a commit, [`Tiers`]); a smaller floor adds a tier (`K` more segments a miss probes) for
/// each factor `G` it goes down, a larger one more bytes merged a commit. Not measured: a
/// choice to revisit with the profile of a real edit loop.
pub const TIER_FLOOR_BYTES: u64 = 1 << 20;

/// The tiers' growth `G`: each tier's segments are `G` times the size of the one below. Why 4:
/// with `K = G` the bound `K * log_G(S / B)` is near its least over `G` (`G / ln G` is least at
/// `e`; 4 is within 6% of it), and a merge of `K + 1` rows of one tier always lands above it.
pub const TIER_GROWTH: u64 = 4;

/// The most segments one tier of a namespace holds after a cleanup (`K`): a tier at `K + 1`
/// is merged.
pub const TIER_SEGMENTS_MOST: usize = 4;

/// What one namespace's offsets reach: 16 TiB (`format::OFFSET_MOST`), the tiers the
/// amortisation counts ([`Tiers::merged_most`]).
pub const NAMESPACE_BYTES_MOST: u64 = OFFSET_MOST;

const _: () = assert!(NAMESPACE_BYTES_MOST == TIER_FLOOR_BYTES << 24, "16 TiB is B * G^12: twelve tiers, 0 to 11");

/// The namespace size [`SEGMENTS_MOST`] is stated for: 256 GiB, past the stores of 25 to
/// 100 GB a home is sized for. A larger namespace keeps the invariant as stated, with
/// [`segments_most`] of its size (a closed row more for each GiB: [`Tiers`], THE CAP).
pub const NAMESPACE_BYTES_STATED: u64 = 256 << 30;

/// THE BOUND (the invariant's, [`Tiers`]): the most segments one namespace of `bytes` names
/// after a cleanup completes: `K` a tier for each OPEN tier a segment of at most `bytes` can
/// be in, one CLOSED row (at least 1 GiB) for each GiB of `bytes`, and the one segment the
/// flip that names the cleanup commits.
pub const fn segments_most(bytes: u64) -> usize {
    Tiers::STORE.segments_most(bytes)
}

/// [`segments_most`] of a namespace under [`NAMESPACE_BYTES_STATED`]: 276 (five open tiers of
/// four, 255 closed rows, and the commit's own). The one cap of a namespace's segments
/// (blaze-cli's "compaction is behind" line counts against it, through [`Plain::named_most`],
/// and the snapshot's table cap is a multiple of it); a miss probes at most this many segments
/// a namespace of that size once cleanup has run (about 27 at 25 GB and 45 at 100 GB in
/// practice: at most 20 open rows, and a split lands near the 4 GiB cap).
pub const SEGMENTS_MOST: usize = segments_most(NAMESPACE_BYTES_STATED - 1);

const _: () = assert!(SEGMENTS_MOST == 276);

/// The most rows one tiered merge of a namespace that kept the invariant takes: `K + 1` in
/// each open tier (five at 4 GiB) and the flip's commit. Closed rows are never an input.
pub const MERGE_INPUTS_MOST: usize = (TIER_SEGMENTS_MOST + 1) * (Tiers::STORE.tier(SEGMENT_MOST) - 1) + 1;

const _: () = assert!(MERGE_INPUTS_MOST == 26);

/// What one pruning or sweeping slice reads and writes at most, unless one segment alone is
/// larger (then that segment is the slice). A tiered merge (`Tiers`) is not cut by it: the
/// invariant needs every row of a tier, and the amortisation bounds its bytes instead.
pub const SLICE_BYTES: u64 = 64 << 20;

/// THE MERGE'S MEMORY BOUND: the most bytes of copied records a compaction's copy (a tiered
/// merge's, a pruning or sweeping slice's) holds at once, whatever its tier or size. The copy
/// is streamed from the inputs' mappings into its file in chunks of half this
/// ([`MERGE_CHUNKS_IN_FLIGHT`] in flight, so the next chunk is copied while the last is
/// written); its index and footer are written after the last chunk, then the sync, then the
/// flip. Why 8 MiB: a cleanup runs after the command's answer and must never be its peak
/// (memory is the goal's second term), and a command's own working set is hundreds of MiB, so
/// 8 MiB is noise beside it; and a chunk of 4 MiB is a write whose fixed cost (one effect's
/// round trip, tens of microseconds) is under 2% of its copy into the page cache at a few
/// GB/s, so the stream runs within 10% of one whole write's speed (the floor: the bytes
/// copied once, at memory bandwidth, and synced once). The simulation's driver checks it
/// (`super::tests`, the merge meter). The whole bound, the index's part included, is
/// [`merge_holds_most`].
pub const MERGE_BUFFER: u64 = 8 << 20;

/// The most bytes of a streamed copy's index alive at once: the one chunk of entries the core
/// builds, hashes and hands to its write, the next built only once that write completed. Why
/// 1 MiB: 21 845 entries a write, so a merge of ten million records writes its 460 MiB index in
/// 440 writes, each a round trip of tens of microseconds against a copy into the page cache of
/// a few hundred, under 10% over one whole write (the floor) as for [`MERGE_BUFFER`]'s chunks;
/// and an eighth of that buffer, so the index is never the copy's peak.
pub const INDEX_CHUNK: u64 = 1 << 20;

/// What one input of a streamed copy costs while it runs: its cursor over its mapped sorted
/// run and its place in the merge's heap.
pub const CURSOR_BYTES: u64 = blaze_int::Cast::<usize, u64>::widen(size_of::<Cursor>() + size_of::<u32>());

/// Bytes for the payload and index write windows plus the merge cursors. The survivor
/// location vector and pruning reachability tables are accounted for separately.
pub const fn merge_holds_most(inputs: usize) -> u64 {
    (MERGE_BUFFER + INDEX_CHUNK).saturating_add((blaze_int::Cast::<usize, u64>::widen(inputs)).saturating_mul(CURSOR_BYTES))
}

const _: () = assert!(CURSOR_BYTES <= 24 && merge_holds_most(MERGE_INPUTS_MOST) <= MERGE_BUFFER + INDEX_CHUNK + 1200, "the module doc says 1.2 KiB of cursors");

/// The chunks of a streamed copy in flight at once, each at most `MERGE_BUFFER / 2` bytes:
/// two, so the core copies one while the driver writes the other.
pub const MERGE_CHUNKS_IN_FLIGHT: u32 = 2;

const _: () = assert!(MERGE_BUFFER % (blaze_int::Cast::<u32, u64>::widen(MERGE_CHUNKS_IN_FLIGHT) * ALIGN) == 0, "a chunk is whole multiples of ALIGN");

/// The tiers a length is sorted into, at most: `G^64` is past `u64`.
const TIERS_MOST: usize = 64;

/// One row of a namespace as the tier policy sees it: its file's length, and whether a merge
/// may take it (held here, mapped, not published, kept whole by no lease).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct TierRow {
    pub len: u64,
    pub mergeable: bool,
}

/// What the tier policy merges: the rows (indices into the list it was given, in its order),
/// the output's length if nothing is dropped, and whether a tier would still be over `K` after
/// it (another slice has work: [`Sliced::more`]). The store reads the rows; the simulation all.
pub(crate) struct TierMerge<A: Allocator> {
    alloc: A,
    pub rows: CapVec<usize>,
    pub out_len: u64,
    pub more: bool,
}

impl<A: Allocator> Drop for TierMerge<A> {
    fn drop(&mut self) {
        let owner = Erased::new(&self.alloc);
        replace_linear(&mut self.rows, CapVec::new()).drop_with(owner.handle());
    }
}

/// The planted bug of the tier policy's control (`super::tests`): outside tests, none.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum TierPlant {
    None,
    /// Today's (before D159) refusal: a merge whose second segment would carry it past
    /// [`SLICE_BYTES`] is thrown away, so once a namespace's oldest pair passes 64 MiB nothing
    /// is merged again.
    RefusedPastSlice,
    /// The policy as it was until 2026-11-20 (the cold tempo check's store): blind to the
    /// segment cap, so a namespace behind by many large rows is planned as ONE merge whose
    /// output passes [`Tiers::segment_most`], and a row at the cap is merged again (tests,
    /// `the_cap_oracle_catches_a_merge_past_the_cap`).
    PastCap,
    /// Pre-fix policy that only split tiered merges at `self.cap` (4 GiB) rather than per-tier
    /// `slice_cap(hi) = min(cap, 2 * tier_top(hi))`, causing a Tier-2 backlog of ~110 segments
    /// (~33 MiB each) to plan one giant 3.64 GiB merge slice.
    UnboundedSlice,
}

/// THE MERGE POLICY: size-tiered, with one invariant (rule 53).
///
/// THE INVARIANT. Tier `t` of a namespace holds its segments of length in
/// `[B * G^t, B * G^(t+1))` (tier 0 from 0): `B` = [`TIER_FLOOR_BYTES`] (1 MiB), `G` =
/// [`TIER_GROWTH`] (4). After a cleanup completes (the flip that names its slice has landed,
/// the slice not refused), no tier of the namespace it merged (of every namespace, when it
/// merged none) holds more than `K` =
/// [`TIER_SEGMENTS_MOST`] (4) mergeable segments, apart from the segment that same flip
/// commits there; a cleanup that stopped with a slice still to run (on its work budget or
/// slice count, or after a pruning slice, which ends a cleanup: [`Plain::cleanup_goes_on`])
/// leaves what is over to the next. A [`Liveness::Reached`] store plans the merge before any
/// sweep, and goes on to it after a sweep that left a namespace over, and after a first slice
/// that replaced nothing because the command's own lease kept its rows (the answer's commit
/// lets the lease go), so neither leaves a remainder. A store that writes one namespace (every machine but a trusted writer:
/// `Settings::writes`) so keeps it for every namespace after every cleanup. So a namespace of
/// `S` bytes names at most `K * (tier(S) + 1) + 1` segments ([`segments_most`]; 49 under the
/// 16 TiB of [`NAMESPACE_BYTES_MOST`], 33 at 20 GiB), what a miss probes. Rows a merge may not
/// take (published, not held here, kept whole by a live lease) are outside the count: a lease
/// ends with its command, and the next cleanup counts them.
///
/// THE MERGE. When a tier is over `K`, every tier from the lowest that holds `K` (`lo`: a copy
/// that drops much may land under the tier over, and must find room) to the highest over `K`
/// (`hi`) is merged whole, all its mergeable rows, into ONE segment; when it may land in a
/// tier above `hi` that already holds `K` (any tier up to its estimate's: a copy only drops),
/// that tier joins the merge (and those between), until every tier it may land in has room.
/// One slice so restores the invariant for its namespace however far behind it was (a crashed
/// command's commits, a cold check's hundred), and one slice a command (blaze-cli
/// `AFTER_ANSWER_SLICES`) keeps it. A slice writes one namespace's segment: with
/// several namespaces over, the one whose merge starts at the oldest row is planned first, so
/// each is restored within one cleanup for each namespace over before it.
///
/// THE AMORTISATION (bytes merged against bytes committed, `W`, over `C` commits). Let a byte's
/// potential be `11 - its tier` (twelve tiers). A merge's input is at least `5 * B * G^hi`, a
/// fourth past `B * G^(hi + 1)`: `K + 1` rows of tier `hi`, or, when the cascade made `hi` the
/// tier it joined, that tier's `K` rows and a lower part whose estimate reached it. So
/// unless it drops more than a fifth of its input (a pointer's older values, a duplicate), its
/// output lands above `hi` and every byte it keeps climbs a tier, so its kept bytes cost at
/// most the potential they spend (`11 W` over all merges). Its dropped bytes, and every byte of
/// a merge that drops over a fifth (at most five times what that merge dropped), cost at most
/// `5 W` together: a byte is dropped once. Tier 0 starts at 0: five rows there can total under
/// `B * G`, so a merge of tier 0 alone may stay in it dropping under a fifth; its input is then
/// under `5/4 B G`, and it removes `K` of the rows commits add one at a time, so such merges
/// cost under `5/4 B G / K` = `5/4 B` a commit. So bytes merged <= 16 W + 1.25 MiB * C
/// ([`Tiers::merged_most`]), all in the cleanup after the answer (`Plain::fold_slice`): no
/// answer waits on a merge.
///
/// THE CAP (2026-11-20; the cold tempo check's store, whose one merge of ~88 commit segments
/// of 256 MiB wrote a 22 GiB segment that every later open refused). A segment is at most `C`
/// = [`Tiers::segment_most`] bytes ([`SEGMENT_MOST`], 4 GiB; the format's, checked by
/// `format::Row::new` at every commit and open). So:
/// - A row of tier `tier(C) - 1` or above (at least `C / G`, 1 GiB: [`Tiers::closed`]) is
///   CLOSED: never merged again and outside every tier's count, as a published row is. Five
///   rows of that tier could not fit one segment.
/// - NO MERGE IS PLANNED WHOSE OUTPUT CAN PASS `C`: its output's estimate (the most it can be:
///   a copy only drops) is computed from its inputs before it starts; over `C`, the merge is
///   SPLIT: its rows taken oldest first while the estimate stays at most `C` (first fit), the
///   rest left for the next slice ([`TierMerge::more`]). Two open rows always fit (each under
///   `C / G`), and a split's output with nothing dropped is past `C - C / G`, so it lands in a
///   closed tier: every byte it keeps climbs, and the amortisation above holds.
/// - THE BOUND becomes `K * (open tiers used) + S / closed_from + 1` ([`Tiers::segments_most`]):
///   the open tiers, `tier(C) - 1` of them (five at 4 GiB: 0 to 4, under 1 GiB), keep `K`
///   each, and the closed rows are each at least `closed_from` (1 GiB). At 4 GiB: 25 GiB names
///   at most 20 + 25 + 1 = 46 (a split lands near `C`, so about 7 closed rows in practice),
///   100 GiB at most 121 (about 25 closed), 256 GiB at most 276 ([`SEGMENTS_MOST`]).
/// - [`merge_holds_most`] is unchanged in form: a split takes fewer rows, never more.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Tiers {
    floor: u64,
    growth: u64,
    most: usize,
    /// `C`: the most bytes one segment may be.
    cap: u64,
    plant: TierPlant,
}

impl Tiers {
    /// The store's geometry: `B`, `G`, `K` as above, `C` the format's [`SEGMENT_MOST`].
    pub(crate) const STORE: Tiers = Tiers { floor: TIER_FLOOR_BYTES, growth: TIER_GROWTH, most: TIER_SEGMENTS_MOST, cap: SEGMENT_MOST, plant: TierPlant::None };

    /// A test's geometry: the store's `G` and `K` over another floor (a simulation of real
    /// bytes reaches several tiers in KiBs), the format's cap, with `plant`.
    #[cfg(test)]
    pub(crate) const fn planted(floor: u64, plant: TierPlant) -> Tiers {
        Tiers::capped(floor, SEGMENT_MOST, plant)
    }

    /// A test's geometry with its own segment cap `cap` (a simulation drives merges into a
    /// 64 KiB cap within a few hundred commits). At least one open tier: `cap >= B * G^2`.
    #[cfg(test)]
    pub(crate) const fn capped(floor: u64, cap: u64, plant: TierPlant) -> Tiers {
        assert!(cap >= floor * TIER_GROWTH * TIER_GROWTH, "a cap leaves one open tier at least");
        Tiers { floor, growth: TIER_GROWTH, most: TIER_SEGMENTS_MOST, cap, plant }
    }

    /// `C`: the most bytes one segment of this store may be, what `format::Row::new` checks.
    pub(crate) const fn segment_most(self) -> u64 {
        self.cap
    }

    /// The least length of a CLOSED row: `B * G^(tier(C) - 1)`, at most `C / G`.
    pub(crate) const fn closed_from(self) -> u64 {
        let mut at = self.floor;
        let mut tier = 1;
        while tier < self.tier(self.cap) {
            at = at.saturating_mul(self.growth);
            tier += 1;
        }
        at
    }

    /// A row of `len` bytes is closed: never merged again, outside the tiers' counts.
    pub(crate) const fn closed(self, len: u64) -> bool {
        len >= self.closed_from()
    }

    /// The most a copy of `n` rows of `bytes` bytes in all can be, nothing dropped: the
    /// payloads (each padded alone) and entries carry over, one header and footer replace each
    /// input's, and the index's padding is at most one `ALIGN`.
    const fn estimate(bytes: u64, n: u64) -> u64 {
        bytes.saturating_sub(n.saturating_sub(1) * blaze_int::Cast::<usize, u64>::widen(HEADER + FOOTER)).saturating_add(ALIGN)
    }

    /// `K`.
    pub(crate) const fn most(self) -> usize {
        self.most
    }

    /// The tier of a segment of `len` bytes.
    pub(crate) const fn tier(self, len: u64) -> usize {
        let mut tier = 0;
        let mut top = self.floor.saturating_mul(self.growth);
        while tier + 1 < TIERS_MOST && len >= top {
            tier += 1;
            top = top.saturating_mul(self.growth);
        }
        tier
    }

    /// The invariant's bound for a namespace of `bytes`: `K` a tier for each OPEN tier up to
    /// that of `bytes`, a closed row for each [`Tiers::closed_from`] of `bytes`, and the flip's
    /// own commit.
    pub(crate) const fn segments_most(self, bytes: u64) -> usize {
        let open = self.tier(self.cap) - 1;
        let used = if self.tier(bytes) + 1 < open { self.tier(bytes) + 1 } else { open };
        let closed = blaze_int::Cast::<u64, usize>::saturate(bytes / self.closed_from());
        (self.most * used).saturating_add(closed).saturating_add(1)
    }

    /// The amortisation's bound: the most bytes merges may have taken after commits of
    /// `written` bytes in `commits` commits (`(tiers - 1 + 5) W + 5/4 B G / K C`).
    pub(crate) const fn merged_most(self, written: u64, commits: u64) -> u64 {
        let tiers = blaze_int::Cast::<usize, u64>::widen(self.tier(NAMESPACE_BYTES_MOST - 1)) + 1;
        let tier_zero = self.floor * self.growth * 5 / (4 * blaze_int::Cast::<usize, u64>::widen(self.most)) + 1;
        (tiers - 1 + 5).saturating_mul(written).saturating_add(tier_zero.saturating_mul(commits))
    }

    /// The exclusive upper bound of `tier`: `B * G^(tier + 1)` (the floor of `tier + 1`).
    /// For the highest open tier (`tier(cap) - 2`), this equals [`Tiers::closed_from`].
    pub(crate) const fn tier_top(self, tier: usize) -> u64 {
        let mut top = self.floor.saturating_mul(self.growth);
        let mut i = 0;
        while i < tier {
            top = top.saturating_mul(self.growth);
            i += 1;
        }
        top
    }

    /// Maximum output estimate for one tiered merge slice whose highest input tier is `hi`:
    /// `min(cap, 2 * tier_top(hi))`. Because every open row in `0..=hi` has `len < tier_top(hi)`,
    /// any two rows always fit (`n >= 2`), and any split rejecting the next row strictly exceeds
    /// `tier_top(hi)` so every kept byte climbs at least one tier (preserving the `16 W`
    /// amortization bound) while capping Tier-0..4 slices to `8M / 32M / 128M / 512M / 2G`
    /// instead of merging multi-GB backlogs in one slice.
    pub(crate) const fn slice_cap(self, hi: usize) -> u64 {
        match self.plant {
            TierPlant::PastCap => return u64::MAX,
            TierPlant::UnboundedSlice => return self.cap,
            TierPlant::None | TierPlant::RefusedPastSlice => {}
        }
        let two_top = self.tier_top(hi).saturating_mul(2);
        if self.cap < two_top { self.cap } else { two_top }
    }

    /// The merge that restores the invariant over `rows` (one namespace's, in the manifest's
    /// order), none when it holds: see [`Tiers`]. The list in `alloc`, the caller's.
    pub(crate) fn merge<A: Allocator>(self, rows: &[TierRow], alloc: A) -> TierMerge<A> {
        let none = |alloc: A| TierMerge { alloc, rows: CapVec::new(), out_len: 0, more: false };
        // A closed row is outside the merge and the counts ([`Tiers`], THE CAP); the planted
        // policy of before is blind to the cap.
        let blind = self.plant == TierPlant::PastCap;
        let unbounded_slice = self.plant == TierPlant::UnboundedSlice;
        let open = move |it: &TierRow| it.mergeable && (blind || !self.closed(it.len));
        let mut count = [0usize; TIERS_MOST];
        for row in rows.iter().filter(|it| open(it)) {
            let Some(slot) = count.get_mut(self.tier(row.len)) else { return none(alloc) };
            *slot += 1;
        }
        let Some(over) = count.iter().position(|&n| n > self.most) else { return none(alloc) };
        // From the lowest FULL tier: a copy that drops much may land under `over`, in a tier
        // that must then have room. Start `hi` at the lowest overfull tier `over` so a backlog
        // in a lower tier drains in small bounded slices without pulling larger higher tiers
        // into a single multi-GB merge.
        let lo = count.iter().position(|&n| n >= self.most).unwrap_or(over);
        let mut hi = if blind || unbounded_slice {
            count.iter().rposition(|&n| n > self.most).unwrap_or(over)
        } else {
            over
        };
        let taken = |lo: usize, hi: usize| rows.iter().filter(move |it| open(it) && (lo..=hi).contains(&self.tier(it.len)));
        // The output, nothing dropped ([`Tiers::estimate`]).
        let out_of = |lo: usize, hi: usize| {
            let (bytes, n) = taken(lo, hi).fold((0u64, 0u64), |(bytes, n), it| (bytes.saturating_add(it.len), n + 1));
            Tiers::estimate(bytes, n)
        };
        // Cascade upward into higher full tiers only when the enlarged selection still fits
        // within that higher tier's `slice_cap`; otherwise finish `lo..=hi` cleanly in this
        // bounded slice and let the next slice handle the higher tier (`more = true`).
        let mut out_len = out_of(lo, hi);
        let mut slice_cap = self.slice_cap(hi);
        while out_len <= slice_cap {
            let Some(full) = (hi + 1..=self.tier(out_len)).rev().find(|&t| count.get(t).is_some_and(|&n| n >= self.most)) else {
                break;
            };
            let next_out = out_of(lo, full);
            let next_cap = self.slice_cap(full);
            if !blind && !unbounded_slice && next_out > next_cap {
                break;
            }
            hi = full;
            out_len = next_out;
            slice_cap = next_cap;
        }
        let mut merge = none(alloc);
        let owner = Erased::new(&merge.alloc);
        let picked = &mut merge.rows;
        with (alloc = owner.handle()) {
            picked.extend_from_iter(rows.iter().enumerate().filter(|(_, it)| open(it) && (lo..=hi).contains(&self.tier(it.len))).map(|(i, _)| i));
        }
        if self.plant == TierPlant::RefusedPastSlice
            && picked.len() >= 2
            && picked.iter().take(2).filter_map(|&i| rows.get(i)).fold(0u64, |sum, row| sum.saturating_add(row.len)) > SLICE_BYTES
        {
            picked.clear();
            return merge;
        }
        if !blind && out_len > slice_cap {
            // Bounded split: restrict to rows of the overfull tier `hi` (already >= K + 1 rows
            // when `!unbounded_slice`, or `lo..=hi` for the planted `UnboundedSlice` control) and
            // take them oldest first while the estimate stays within `slice_cap = min(cap, 2 *
            // tier_top(hi))`. Every row in tier `hi` is strictly under `tier_top(hi)` so at least
            // two fit (`n >= 2`), `max_in_tier` of picked rows is guaranteed to equal `hi`, and
            // either all `>= K + 1` rows of tier `hi` fit (output >= 5/4 * tier_top(hi)) or the
            // first rejected row guarantees `split_out > tier_top(hi)` (every kept byte climbs).
            let (mut bytes, mut n) = (0u64, 0u64);
            picked.retain_mut(|i| {
                let Some(row) = rows.get(*i) else { return false };
                if !unbounded_slice && self.tier(row.len) != hi {
                    return false;
                }
                let with = bytes.saturating_add(row.len);
                if Tiers::estimate(with, n + 1) > slice_cap {
                    return false;
                }
                bytes = with;
                n += 1;
                true
            });
            if n < 2 {
                picked.clear();
                return merge;
            }
            merge.out_len = Tiers::estimate(bytes, n);
            merge.more = true;
            return merge;
        }
        let mut after = count;
        for slot in after.iter_mut().take(hi + 1).skip(lo) {
            *slot = 0;
        }
        if blind || !self.closed(out_len) {
            if let Some(slot) = after.get_mut(self.tier(out_len)) {
                *slot += 1;
            }
        }
        merge.out_len = out_len;
        merge.more = after.iter().any(|&c| c > self.most) || (hi + 1..=self.tier(out_len)).any(|t| count.get(t).is_some_and(|&n| n >= self.most));
        merge
    }
}

/// A manifest log takes no more manifests past this; the next flip starts another.
const LOG_MOST: u64 = 4 << 20;

/// A rotation may need a checkpoint larger than the append limit. Bound a
/// single read before a driver can allocate from the slot's on-disk length.
const MANIFEST_RECORD_MOST: u32 = 64 << 20;

/// The flip lock's wait (thoughts2 5.3): [`Effect::Lock`] never waits in the kernel, so a
/// contended ask is asked again after a timer on the driver's wheel, which is the driver's
/// deadline wait (blaze-core `wait`, rule 44); the core only says how long. Until 2026-11-21
/// every step was a fixed 2 ms: a flip holds the lock for tens of microseconds, so a waiter
/// lost up to 2 ms to a lock let go after 50 us, and waiters that met one hold re-asked in
/// step with each other. The schedule now ([`lock_step`]): the `k`th contended ask of one flip
/// waits a jittered `min(FIRST << k, MOST)`: 50 to 100 us first, doubling to the cap after five
/// asks. The cap is today's 2 ms, so a long hold (a durable flip's syncs) is never asked of
/// later than it was; the jitter (half the step, drawn from the process's `nonce` and `k`: no
/// randomness of the core's own, rule 75, and equal under one seed in the simulation) parts
/// waiters that met one hold. The wait ends by its sum, not its count: past
/// [`LOCK_WAIT_MOST_NS`] summed over one flip's steps it stops the store, naming the lock.
const LOCK_STEP_FIRST_NS: u64 = 100_000;
/// The longest step ([`LOCK_STEP_FIRST_NS`]'s doc): the old fixed step.
const LOCK_STEP_MOST_NS: u64 = 2_000_000;
/// How long one flip's lock wait may sum to before it stops the store, naming the lock: 60 s.
const LOCK_WAIT_MOST_NS: u64 = 60_000_000_000;

/// How a flip waits between asks of a contended flip lock ([`PlainConfig::lock_step`]): one
/// seam, both strategies under the same tests (rule 78). Either one's wait ends at the same
/// summed bound, [`LOCK_WAIT_MOST_NS`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LockStep {
    /// The jittered doubling from 100 us to 2 ms ([`lock_step`]): the default.
    Backoff,
    /// The old fixed 2 ms step (30,000 asks to the bound): the control a test compares the
    /// backoff against.
    Fixed,
}

impl LockStep {
    /// The `k`th (from 0) contended ask's wait of a flip in the process whose nonce is `nonce`.
    pub fn step_ns(self, nonce: u64, k: u32) -> u64 {
        match self {
            LockStep::Backoff => lock_step(nonce, k),
            LockStep::Fixed => LOCK_STEP_MOST_NS,
        }
    }
}

/// The `k`th (from 0) contended ask's wait of a flip in the process whose nonce is `nonce`: a
/// pure function (sans-IO), in `[base / 2, base]` with `base = min(FIRST << k, MOST)`.
pub(super) fn lock_step(nonce: u64, k: u32) -> u64 {
    let base = LOCK_STEP_FIRST_NS.checked_shl(k.min(32)).unwrap_or(u64::MAX).min(LOCK_STEP_MOST_NS);
    // splitmix64 of the pair: a fixed mix, no hasher's seed (rule 75).
    let mut z = nonce ^ u64::from(k).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^= z >> 31;
    base / 2 + z % (base / 2 + 1)
}

/// The sum of a flip's first `asks` waits ([`lock_step`]): the tests' oracle for the running
/// sum a flip keeps (`Flip::waited_ns`), which the bound is checked against.
#[cfg(test)]
pub(super) fn lock_waited_ns(nonce: u64, asks: u32) -> u64 {
    (0..asks).map(|k| lock_step(nonce, k)).fold(0u64, u64::saturating_add)
}

/// What this process's flips waited on the flip lock ([`Plain::lock_waited`]): the contended
/// asks and the steps' summed time, for the command's profile line.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct LockWaited {
    pub asks: u32,
    pub ns: u64,
}

/// What a root's record key is derived under.
const ROOT_DOMAIN: &str = "blaze plain store root 1";
const LOG_DOMAIN: &str = "blaze plain store log 1";
const SIDECAR_DOMAIN: &str = "blaze plain store sidecar tmp 1";
/// What an index's record key is derived under ([`Plain::index`]).
const INDEX_DOMAIN: &str = "blaze plain store index 1";
/// What an indexed root's record key is derived under: never a plain root's key for the same
/// bytes ([`Plain::root_through`]).
const INDEXED_ROOT_DOMAIN: &str = "blaze plain store indexed root 1";
/// The domain of the key an index beside a record is filed under ([`Plain::index_beside`]).
const BESIDE_DOMAIN: &str = "blaze plain store index beside 1";

/// The key of the index filed beside `owner` ([`Plain::index_beside`]).
pub fn beside_key(owner: Key) -> Key {
    Key(ContentId::of(BESIDE_DOMAIN, &owner.0.0))
}

const HEAD: &str = "head";
const FLIP: &str = "flip";
/// Optional rebuildable per-segment Ribbon filter sidecar beside `head` and `flip`.
const SIDECAR: &str = "ribbon";
const SIDECAR_TEMP_PREFIX: &str = "/ribbon-tmp-";
const STAGED_SEGMENT_PREFIX: &str = "/stage-";
const PULL_STAGED_PREFIX: &str = "/seg-stage-";
/// The cache directory tag's file in the store's directory: also how `blaze clean --store`
/// tells a directory is blaze's store (blaze-cli clean.rs).
pub const CACHEDIR_TAG: &str = "CACHEDIR.TAG";

/// What [`StoreError::Io`] says a failed map was doing.
const MAPPING: &str = "mapping a segment its generation names";

/// The cache directory tag (bford.info/cachedir): backup and indexing tools that honour it
/// skip the store. Its first two lines (the standard signature, and "created by blaze") are
/// what `blaze clean --store` requires before it removes a directory.
pub const CACHEDIR_SIGNATURE: &[u8] = b"Signature: 8a477f597d28d172789f06886806bc55\n# This file is a cache directory tag created by blaze: its plain store.\n# For information about cache directory tags see https://bford.info/cachedir/\n";

/// How strongly a commit orders and flushes segment, manifest log, and head writes to storage.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CommitDurability {
    /// No barriers or syncs on foreground commits (rebuildable local cache; segments sealed
    /// asynchronously by background GC or [`Plain::seal`]).
    Unsynced,
    /// Ordered barriers ([`Effect::Barrier`]: `F_BARRIERFSYNC` on macOS, `fdatasync` on Linux) on
    /// each written segment and manifest log before the head slot write, with zero `F_FULLFSYNC`.
    /// Guarantees a landed head slot never points at torn segment or manifest bytes.
    Barrier,
    /// Full power-cut durability after `commit()` returns: [`Effect::Barrier`] on each segment
    /// and manifest log, one [`Effect::SyncDir`] (flushing directory entries and all prior
    /// barriers in one hardware flush), then [`Effect::Sync`] on the head slot.
    Full,
}

impl CommitDurability {
    const fn orders_before_flip(self) -> bool {
        !matches!(self, CommitDurability::Unsynced)
    }

    const fn flushes_flip(self) -> bool {
        matches!(self, CommitDurability::Full)
    }
}

/// Process liveness state reported by [`PidCheck`] for same-boot dead-PID lease reclamation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PidLiveness {
    /// Process is known alive; lease MUST be kept until [`LEASE_NS`].
    Alive,
    /// Process is provably dead on this boot; lease may be reclaimed immediately.
    Dead,
    /// Liveness could not be determined; conservatively treated as alive until [`LEASE_NS`].
    Unknown,
}

/// Injected process-liveness seam (rules 14, 75): no ambient `libc::kill` inside sans-IO core.
pub trait PidCheck {
    fn check_pid(&self, pid: u32) -> PidLiveness;
}

/// Conservative [`PidCheck`] that never reclaims leases early (always returns [`PidLiveness::Unknown`]).
#[derive(Clone, Copy, Default, Debug)]
pub struct NoPidCheck;

impl PidCheck for NoPidCheck {
    fn check_pid(&self, _pid: u32) -> PidLiveness {
        PidLiveness::Unknown
    }
}

/// Machine paths in insertion order, packed into one byte buffer with exclusive end offsets.
pub struct MachineNeedles<A: Allocator> {
    alloc: A,
    bytes: CapVec<u8>,
    ends: CapVec<usize>,
}

impl<A: Allocator> Drop for MachineNeedles<A> {
    fn drop(&mut self) {
        let storage = Erased::new(&self.alloc);
        replace_linear(&mut self.bytes, CapVec::new()).drop_with(storage.handle());
        replace_linear(&mut self.ends, CapVec::new()).drop_with(storage.handle());
    }
}

impl<A: Allocator + Clone> MachineNeedles<A> {
    fn new_in(alloc: A) -> Self {
        Self { alloc, bytes: CapVec::new(), ends: CapVec::new() }
    }

    /// Registers a nonempty spelling once, keeping the first registration's position.
    pub fn insert(&mut self, needle: &[u8]) {
        if needle.is_empty() || self.iter().any(|it| it == needle) {
            return;
        }
        let storage = Erased::new(&self.alloc);
        with (alloc = storage.handle()) {
            self.ends.reserve(1);
            self.bytes.extend_from_slice(needle);
            self.ends.push(self.bytes.len());
        }
    }
}

impl<A: Allocator> MachineNeedles<A> {
    fn iter(&self) -> impl Iterator<Item = &[u8]> {
        self.ends.iter().scan(0, |start, &end| {
            let needle = self.bytes.get(*start..end)?;
            *start = end;
            Some(needle)
        })
    }

    /// Removes every machine path while retaining the buffers for reuse.
    pub fn clear(&mut self) {
        self.bytes.clear();
        self.ends.clear();
    }
}

impl<A: Allocator + Clone> Clone for MachineNeedles<A> {
    fn clone(&self) -> Self {
        let mut copy = Self::new_in(self.alloc.clone());
        let storage = Erased::new(&copy.alloc);
        with (alloc = storage.handle()) {
            copy.bytes.extend_from_slice(&self.bytes);
            copy.ends.extend_from_slice(&self.ends);
        }
        copy
    }
}

impl<A: Allocator> PartialEq for MachineNeedles<A> {
    fn eq(&self, other: &Self) -> bool {
        self.bytes == other.bytes && self.ends == other.ends
    }
}

impl<A: Allocator> Eq for MachineNeedles<A> {}

/// What a store is opened on, its lists in the caller's allocator `A` (the store's own).
pub struct PlainConfig<A: Allocator + Clone> {
    /// Its directory, under the driver's root.
    pub dir: FileName,
    /// Its tags are `tags .. tags + TAGS`.
    pub tags: u64,
    /// Compaction lets go of records no root names, older than [`WINDOW`] generations, while
    /// the segments hold more than this. `u64::MAX` prunes nothing.
    pub cap_bytes: u64,
    /// The machine's boot, as the driver read it (a hash of Linux's `boot_id`, macOS's
    /// `kern.bootsessionuuid`): a segment of another boot is checked whole once.
    pub boot: u64,
    /// This process's, drawn at random: two processes never name a segment alike.
    pub nonce: u64,
    /// Sync each segment, log and head before a commit completes. Off on the edit path: the
    /// store is a cache rebuilt from what made it; a caller that needs a commit to survive a
    /// power cut (none today) turns it on.
    pub durable: bool,
    /// What names this machine, as bytes a record could hold (the checkout's, the home's and
    /// the store's paths, in each spelling the caller gives): a put into any namespace but
    /// [`Namespace::LOCAL`] whose bytes hold one is refused, naming the key and the offset
    /// (rule 25, sealed sharing: nothing of the machine leaves it). Empty: nothing is scanned.
    pub machine: MachineNeedles<A>,
    /// The namespaces a put may name, [`Namespace::LOCAL`] always among them (the store's roots
    /// live there): only `LOCAL` on a machine that is not a trusted writer (every developer's);
    /// a trusted builder (CI) adds [`Namespace::PUBLIC`] and its organisation's. A commit writes
    /// one segment for each that has records.
    pub writes: Vec<Namespace, A>,
    /// The namespaces [`Plain::get`] answers from, in the order it asks them; no other is
    /// searched.
    pub reads: Vec<Namespace, A>,
    /// What a compaction slice keeps.
    pub liveness: Liveness,
    /// How a flip waits on a contended flip lock: [`LockStep::Backoff`] everywhere but a test's
    /// control.
    pub lock_step: LockStep,
}

impl<A: Allocator + Clone> PlainConfig<A> {
    /// An empty list of machine paths in the store's allocator.
    pub fn empty_machine(alloc: A) -> MachineNeedles<A> { MachineNeedles::new_in(alloc) }

    /// Keep the path for files without a dedicated store role, including sidecars.
    fn io(&self, doing: &'static str, file: &FileName, done: &Done) -> Option<StoreError> {
        let error = failed(done)?;
        let (file, error) = match store_file_in(&self.dir, file) {
            Some(role) => (role, error),
            None => (StoreFile::Directory, format!("{file}: {error}")),
        };
        Some(StoreError::Io { doing, file, error })
    }
}

// By hand: a derive would ask the allocator for `PartialEq` and `Debug`, which a handle lacks.
impl<A: Allocator + Clone> Clone for PlainConfig<A> {
    fn clone(&self) -> PlainConfig<A> {
        PlainConfig {
            dir: self.dir.share(),
            tags: self.tags,
            cap_bytes: self.cap_bytes,
            boot: self.boot,
            nonce: self.nonce,
            durable: self.durable,
            machine: self.machine.clone(),
            writes: self.writes.clone(),
            reads: self.reads.clone(),
            liveness: self.liveness,
            lock_step: self.lock_step,
        }
    }
}

impl<A: Allocator + Clone> PartialEq for PlainConfig<A> {
    fn eq(&self, other: &PlainConfig<A>) -> bool {
        self.dir == other.dir
            && self.tags == other.tags
            && self.cap_bytes == other.cap_bytes
            && self.boot == other.boot
            && self.nonce == other.nonce
            && self.durable == other.durable
            && self.machine == other.machine
            && self.writes == other.writes
            && self.reads == other.reads
            && self.liveness == other.liveness
            && self.lock_step == other.lock_step
    }
}

impl<A: Allocator + Clone> Eq for PlainConfig<A> {}

impl<A: Allocator + Clone> core::fmt::Debug for PlainConfig<A> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("PlainConfig")
            .field("dir", &self.dir)
            .field("tags", &self.tags)
            .field("cap_bytes", &self.cap_bytes)
            .field("boot", &self.boot)
            .field("nonce", &self.nonce)
            .field("durable", &self.durable)
            .field("machine_path_count", &self.machine.ends.len())
            .field("writes", &self.writes)
            .field("reads", &self.reads)
            .field("liveness", &self.liveness)
            .field("lock_step", &self.lock_step)
            .finish()
    }
}

/// What a compaction slice counts as live.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Liveness {
    /// Everything, but what pruning over [`PlainConfig::cap_bytes`] lets go of: records no root
    /// names, older than [`WINDOW`] generations. Merges copy dead records forward: a store whose
    /// callers root nothing (the keyed handle's, the tests').
    Everything,
    /// Only what reaches from the store's roots: each key an unexpired root names, the roots'
    /// own records, and every segment a live lease keeps (a running command's, not yet rooted).
    /// A slice rewrites a run of segments from one under half live, so the store holds at most
    /// twice its live bytes and a slice; over the cap, from one with any dead record. A
    /// pointer row is live at its newest value only, and only when a root reaches it. For a
    /// store whose callers root everything a later process reads by key (the command's, once
    /// its code store roots its entries: blaze-cli plain_place.rs).
    Reached,
}

/// A record read in place.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Got<'a> {
    pub tag: Tag,
    pub namespace: Namespace,
    pub bytes: &'a [u8],
}

/// Where a committed record lies in a proved segment, for a read into the caller's buffer:
/// the bytes read there are the record, with nothing to check.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Placed {
    pub key: Key,
    pub tag: Tag,
    pub namespace: Namespace,
    /// Its segment's digest.
    pub segment: ContentId,
    pub file: FileName,
    pub at: u64,
    pub len: u32,
}

/// Why a put was refused. A commit's, a compaction's and the store's own stops are
/// [`StoreError`]s (blaze-keyed's, the one home: rule 30); a put keeps its own type only
/// because a mismatch is an answer there ([`Put::Other`]), not a failure.
#[derive(Clone, PartialEq, Eq, Debug)]
// An error of this type is propagated, matched by variant, or given to bstd::error::ignored (errors-must-be-handled.md).
#[blaze::must_handle]
pub enum PutError {
    /// The key holds other bytes: both sides and where they first differ.
    Mismatch(TwoValues),
    /// A value of 4 GiB or more, or a batch past what an entry's offset holds.
    TooLong { key: Key, len: u64 },
    /// A put names a namespace this store does not write ([`PlainConfig::writes`]): a machine
    /// that is not a trusted writer writes only [`Namespace::LOCAL`].
    NotWritable { namespace: Namespace },
    /// A record for a shared namespace holds a path of this machine
    /// ([`PlainConfig::machine`]): its bytes at `at` begin needle `needle` of the list.
    Machine { key: Key, namespace: Namespace, at: u64, needle: u32 },
}

/// Where the first of `needles` occurs in `bytes`, and which one: the scan of a record before
/// it may go to a shared namespace (rule 25). Each needle is looked for from each place its
/// first byte occurs; none empty is ever found.
pub(crate) fn machine_in<B: Allocator>(needles: &MachineNeedles<B>, bytes: &[u8]) -> Option<(u64, u32)> {
    let mut first: Option<(u64, u32)> = None;
    for (i, needle) in needles.iter().enumerate() {
        let Some(&lead) = needle.first() else { continue };
        let found = bytes.iter().enumerate().filter(|(_, b)| **b == lead).map(|(at, _)| at).find(|&at| bytes.get(at..).is_some_and(|tail| tail.starts_with(needle)));
        if let Some(at) = found.filter(|&at| first.map_or(true, |(was, _)| at.widen_to::<u64>() < was)) {
            first = Some((at.widen_to::<u64>(), i.saturate::<u32>()));
        }
    }
    first
}

impl PutError {
    /// The refusal of a put of `tag`, as the store's error: a mismatch outside a put (a commit
    /// laying out two batches, a root) is two values under one key (rule 21).
    pub fn into_store(self, tag: Tag) -> StoreError {
        match self {
            PutError::Mismatch(two) => StoreError::TwoValues(two),
            PutError::TooLong { key, len } => StoreError::TooLong { tag, key: key.0, len },
            PutError::NotWritable { namespace } => StoreError::NotWritable { namespace },
            // blaze-keyed's vocabulary has no row for it yet (store-next.md lists it): the
            // put's own error names the key and offset; the store's says the rule.
            PutError::Machine { .. } => StoreError::Other { what: "a record for a shared namespace holds a path of this machine (rule 25): it stays local" },
        }
    }
}

impl core::fmt::Display for PutError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            PutError::NotWritable { namespace } => write!(f, "a put names namespace {:x}, which this store does not write: a machine that is not a trusted writer writes only the local namespace", namespace.0),
            PutError::Mismatch(two) => write!(f, "{two}"),
            PutError::TooLong { key, len } => write!(f, "the value of {:x} is {len} bytes: a plain store's record is shorter than 4 GiB and a segment shorter than 16 TiB", key.0),
            PutError::Machine { key, namespace, at, needle } => write!(
                f,
                "the value of {:x}, put under namespace {:x}, holds this machine's path {needle} of the store's list at byte {at}: a record that names the machine stays local (rule 25)",
                key.0, namespace.0
            ),
        }
    }
}

/// What a power cut lost, found at an open: never read as empty without a word.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Lost {
    /// The file it was in: a segment, or the manifest log of a generation that did not survive.
    pub file: FileName,
    /// The segment's id, when it is one.
    pub segment: Option<u64>,
    /// How many records it held, when that can be read (a segment's manifest row or footer).
    pub records: Option<u64>,
    pub why: String,
}

/// What an open found.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Report {
    pub lost: Vec<Lost>,
    /// Segments of another boot checked whole.
    pub checked: u32,
    /// Segments of another boot proved by their sealed rows, with no byte read
    /// ([`Plain::proved_by_seal`]).
    pub sealed: u32,
    /// The generation whose manifest the open read whole: everything committed at or before
    /// it reads back or is in `lost` by name. None when no generation survived. What was
    /// committed after it, with no sync, a power cut may have taken with no trace to name
    /// (durable mode syncs so nothing is).
    pub whole: Option<u64>,
    /// Flips whose `ribbon` sidecar could not be staged before the lock (an IO error, ENOSPC):
    /// each went on without it, as the sidecar is a rebuildable acceleration (the flip's
    /// `SIDECAR_STAGE` step). A later writer can backfill the missing records.
    pub sidecar_stage_failed: u32,
    /// Flips whose extent directory or `ribbon` sidecar write failed (including
    /// barriers). The generation flipped without it, as for `sidecar_stage_failed`.
    pub sidecar_write_failed: u32,
    // A `ribbon` record whose CRC fails at its first probe is not counted here: that probe runs
    // on a reader's shared handle (any snapshot thread), which cannot reach this
    // report. Its record's verification state is the once-only mark; [`Plain::sidecar_corrupt`]
    // counts the marks.
}

/// A completed commit, its list in the store's allocator.
pub struct Committed<A: Allocator + Clone> {
    pub generation: u64,
    /// The segments it wrote, one for each namespace that held a record, in the order of
    /// [`PlainConfig::writes`]; none when it held no record.
    pub segments: Vec<u64, A>,
}

// By hand, as [`PlainConfig`]'s: no bound on the allocator but `Clone`.
impl<A: Allocator + Clone> Clone for Committed<A> {
    fn clone(&self) -> Committed<A> {
        Committed { generation: self.generation, segments: self.segments.clone() }
    }
}

impl<A: Allocator + Clone> PartialEq for Committed<A> {
    fn eq(&self, other: &Committed<A>) -> bool {
        self.generation == other.generation && self.segments == other.segments
    }
}

impl<A: Allocator + Clone> Eq for Committed<A> {}

impl<A: Allocator + Clone> core::fmt::Debug for Committed<A> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Committed").field("generation", &self.generation).field("segments", &self.segments).finish()
    }
}

/// What one compaction slice did.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Sliced {
    /// Segments it replaced.
    pub segments: u32,
    pub kept: u64,
    pub dropped: u64,
    pub bytes_in: u64,
    pub bytes_out: u64,
    /// Full walks of the candidate segments' k-way merge.
    pub merge_passes: u32,
    /// Files found named by no generation, retired (unlinked a grace period later).
    pub orphans: u32,
    /// Files unlinked, a grace period after they were retired.
    pub removed: u32,
    /// Roots evicted by the byte budget in this slice.
    pub evicted_roots: u32,
    /// Another process changed the candidates first: nothing flipped.
    pub aborted: bool,
    /// There is more to do: another slice would do it.
    pub more: bool,
    /// It was a tiered merge (`Tiers`), not a pruning or sweeping run: only a merge carries a
    /// cleanup past its first slice ([`Plain::cleanup_goes_on`]).
    pub merged: bool,
}

impl Sliced {
    /// One command's slices as one: their counts summed, `next`'s abort, `more` and `merged`.
    pub fn and(self, next: Sliced) -> Sliced {
        Sliced {
            segments: self.segments.saturating_add(next.segments),
            kept: self.kept.saturating_add(next.kept),
            dropped: self.dropped.saturating_add(next.dropped),
            bytes_in: self.bytes_in.saturating_add(next.bytes_in),
            bytes_out: self.bytes_out.saturating_add(next.bytes_out),
            merge_passes: self.merge_passes.saturating_add(next.merge_passes),
            orphans: self.orphans.saturating_add(next.orphans),
            removed: self.removed.saturating_add(next.removed),
            evicted_roots: self.evicted_roots.saturating_add(next.evicted_roots),
            aborted: next.aborted,
            more: next.more,
            merged: next.merged,
        }
    }
}

/// Read-only inspection of what a GC pass would reclaim at a point in time ([`Plain::plan_gc`]).
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct GcPlan {
    pub total_bytes: u64,
    pub cap_bytes: u64,
    pub high_watermark_bytes: u64,
    pub low_watermark_bytes: u64,
    pub live_bytes: u64,
    pub reclaimable_bytes: u64,
    pub total_roots: u32,
    pub expired_roots: u32,
    pub evict_roots: u32,
    pub segments: u32,
    pub retired_ready: u32,
}

/// The most slices one command's cleanup runs ([`Plain::cleanup_goes_on`]; rule 18, a loop has
/// a count). Why 8: one tiered merge restores a namespace's invariant whole, and a store writes
/// a handful of namespaces (this machine's, the public one, an organisation's), so a cleanup
/// needs one slice a namespace over its bound; the rest is room, which the byte budget bounds
/// first. Only merges go on: a pruning slice ends the cleanup it runs in, and so does a sweep
/// unless a merge is due next.
pub const CLEANUP_SLICES_MOST: u32 = 8;

/// A bug planted for the oracle's controls (`super::tests`): each removes one safeguard.
/// Outside tests a store is always [`Plant::None`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Plant {
    None,
    /// Durable: the segment is not synced before the flip.
    SkipDataSync,
    /// Durable: the flip is written before the segment's sync, which comes after.
    FlipBeforeSync,
    /// Each new entry's offset is one unit past its payload.
    IndexOffByOne,
    /// A commit's layout lays each payload right after the last, not at the next multiple of
    /// [`ALIGN`]: a record no longer starts aligned (aligned_tests).
    Unpadded,
    /// The flip builds on the generation this process saw last, not the head it holds the
    /// lock over: a lost update when another process flipped in between.
    StaleBase,
    /// A segment of another boot is read unchecked.
    TrustBoot,
    /// A full check is made and not recorded in the manifest: the next open of the boot checks
    /// the segment again.
    ForgetCheck,
    /// A lookup searches every namespace, not only those it names.
    IgnoresNamespace,
    /// The flip that retires a loss clears its "lost, not yet reported" mark at once: a
    /// report that dies with its process is never made again.
    ClearMarkAtOnce,
    /// [`Plain::seal`] flips without its barriers: a generation names a segment sealed whose
    /// bytes a power cut may still tear.
    SealBeforeBarrier,
    /// [`Plain::scrub_next`] records a segment scrubbed this boot when its first slice is
    /// walked, before the rest is: what the slices after would have found is never looked at.
    ScrubMarkedEarly,
    /// Durable: the flip writes its slot without syncing the store's directory first: the
    /// names of the segments and the log it made may not survive a power cut the slot does.
    SkipDirSync,
    /// A flip after an open that found no generation's manifest appends to the log the newest
    /// slot names, which a power cut may have taken.
    AppendToLostLog,
    /// A hit in an earlier boot's unsealed segment, parked by a probe, is served without its
    /// full check: a torn record served.
    TrustsUnchecked,
    /// The lazy open maps (and checks) every segment its generation names, as the old open did.
    MapsAllAtOpen,
    /// A pointer's read walks the rows OLDEST first: the first value ever committed of a name
    /// answers, not the last (pointer_tests).
    PointerOldest,
    /// Reach skips the generation's first root: what only it names is dropped (cleanup_tests).
    ReachSkipsRoot,
    /// A folded slice unlinks the segments it replaces before its flip's slot lands, while
    /// the generation on disk still names them (cleanup_tests).
    UnlinkEarly,
    /// A lease is never let go of by the clock: a process that died holding one keeps every
    /// segment since its open for good (cleanup_tests).
    LeaseNeverExpires,
    /// [`Plain::fold_slice`] flips its slice on its own, under the flip lock, as the old
    /// compaction did, instead of in the command's commit: another command's commit waits on
    /// cleanup (cleanup_tests).
    SliceFlipsAlone,
    /// A commit whose roots name a record a slice swept since flips anyway without carrying
    /// it forward: the generation's root names a record no live segment holds (cleanup_tests).
    CarrySkipped,
    /// Reach takes an indexed root's record as a plain root's: the indexes it names are live,
    /// the keys they hold are not (index_tests).
    IndexNotFollowed,
    /// Omit a single index-to-leaf edge when tracing the manifest for GC.
    #[cfg(test)]
    ReachSkipsIndexLeaf(ContentId),
    /// Reproduce the old recheck accepting a missing leaf when no segment was dropped.
    #[cfg(test)]
    RecheckAllowsMissingLeaf,
    /// Durable: a MERGE's segment is handed to the flip before its sync, which comes after the
    /// flip (a commit's segments are synced first, as they should be): a power cut between them
    /// leaves a generation naming a torn merge whose inputs it retired (tests,
    /// `the_crash_oracle_catches_a_merge_flipped_before_its_sync`).
    MergeFlipsBeforeSync,
    /// A compaction's copy is held whole, as the old copy into one `Batch` did: its payloads
    /// written as one chunk, every record of the merge in memory at once, whatever its size
    /// (tests, `the_merge_meter_catches_a_whole_batch_copy`).
    MergeWholeBatch,
    /// A compaction's index is held whole, as the stream before the k-way merge did (every
    /// entry built and sorted in memory, then written at once): its index written as one
    /// chunk, O(records) of index alive (tests, `the_merge_meter_catches_a_whole_index`).
    MergeWholeIndex,
    /// A [`Liveness::Reached`] slice plans a sparse row's sweep BEFORE the tiered merge, and a
    /// cleanup never goes on after a sweep (it still goes on after a first slice its lease
    /// emptied), as before 2026-11-20: a sparse row always present
    /// takes every cleanup's one slice and the merge starves (tests,
    /// `the_tier_oracle_catches_a_sweep_that_starves_the_merge`).
    SweepBeforeMerge,
    /// [`Plain::cleanup_goes_on`] stops after the first slice, as a cleanup of one namespace
    /// a command did: a namespace still behind with budget left (tests,
    /// `the_tier_oracle_catches_a_cleanup_of_one_namespace`).
    CleanupOneSlice,
    /// The open after a boot change keeps a root that reaches a lost record (D200's unrooting
    /// skipped): a reader finds a root with a hole (tests, arena_tests.rs
    /// `the_oracle_catches_an_open_that_keeps_a_root_with_a_hole`).
    KeepsHoledRoot,
    /// Root-LRU eviction evicts newest roots first instead of oldest (DST control).
    LruEvictsNewest,
    /// Old recency-only root eviction, for the S3-FIFO scan-resistance control.
    RootLru,
    /// Budget eviction ignores roots touched by the current command (DST control).
    LruEvictsTouched,
    /// Budget eviction treats the active toolchain root as a regular root instead of
    /// preserving it last (DST control).
    LruEvictsToolchainFirst,
    /// Budget eviction and expiry take each root alone, as before 2026-11-28: a group's
    /// unchanged members (an answer's reach shards, renewed in place and so keeping the
    /// generation of their first set) rank older than its rewritten head (the answer's
    /// pointer) and are evicted while the head stays, which then names records no root keeps
    /// ([`fate_head`]; budget_tests `an_evicted_group_goes_whole_and_its_head_never_dangles`).
    FateSplit,
    /// Skips CRC verification on mapped `ribbon` records so corrupt/torn filters can cause
    /// false negatives (sidecar_tests DST control).
    TrustsCorruptSidecar,
    /// Emits all commit payload chunks at once instead of respecting [`COMMIT_PIECES_IN_FLIGHT`]
    /// (tests, `the_commit_meter_catches_an_unbounded_window`).
    CommitWholeWindow,
    /// Planted bug: caps `plan_reached` segment inspection by `SWEEP_BYTES` of payload bytes
    /// (reproducing the wedge where one large live closed segment hides dead segments behind it).
    SweepCappedByPayload,
    /// Planted bug: mixes expired retired-file unlinks into segment-copy slices instead of
    /// unlinking them in a zero-conflict slice first (so a concurrent foreground conflict aborts
    /// unlinking ready retired files).
    MixRetiredWithCopy,
    /// Planted bug: triggers synchronous foreground `fold_tiered_slice` at the soft background
    /// housekeeping threshold ([`Plain::AUTO_TIER_MERGE_BG`] = 24) instead of deferring until
    /// the emergency safety ceiling ([`Plain::AUTO_TIER_MERGE_FG`] = 128).
    ForegroundFoldsAtBgThreshold,
    /// Planted bug: foreground commits map and full-check every segment (`map_all`) instead of
    /// only segments whose Ribbon filter matches a key in the committing batch (phase_commit_tests
    /// DST control, rule 43).
    CommitMapsAll,
    /// Planted bug: ignores dead-PID liveness checks during `reclaim_dead_leases`, reproducing
    /// 30-minute lease pinning of retired segments by crashed processes (phase_commit_tests DST).
    IgnoreDeadPid,
    /// Planted bug: treats `PidLiveness::Alive` as `Dead`, proving the DST oracle catches live
    /// process lease reaping (phase_commit_tests DST).
    ReapLivePid,
    /// Planted bug: ignores the same-boot check before probing a lease's PID, proving the DST
    /// oracle catches cross-boot lease reaping (phase_commit_tests DST).
    ReapOtherBootPid,
    /// Planted bug: blindly refuses commits whenever wall-clock elapsed exceeds `GRACE_NS / 2`,
    /// ignoring empty segment sets, unchanged generation, still-retired segments, and live lease
    /// protection (pre-fix false-positive `CommitTooSlow` control in phase_commit_tests DST).
    CommitTooSlowBlind,
    /// Planted bug: skips the `CommitTooSlow` unlink-safety guard completely even when a slow
    /// unleased commit's segment was retired and unlinked by concurrent compaction (unsoundness
    /// control in phase_commit_tests DST).
    CommitSkipsUnlinkGuard,
    /// Planted bug: `apply_slice` under `Compact` / folded slices skips checking whether `m.roots`
    /// changed since the slice computed reachability (reproducing the `f929ac3c` concurrent-GC
    /// root-re-reference corruption).
    CompactSkipsRootsCheck,
    /// Planted bug: commit flip trusts stale open-time `prior_roots` from `reused_par` and only
    /// checks removed root names, blind to a concurrent same-name root key update dropping records.
    StalePriorRootsInReused,
    /// Planted bug: `Liveness::Reached` forces `prune = true` on `plan_tiered` merges and ignores
    /// `young` (`WINDOW = 16`) protection on brand-new 1-2 gen segments.
    ReachedIgnoresYoung,
    /// Planted bug: pre-fix livelock where `Liveness::Reached` tiered merges run as
    /// `SliceMode::Pruned` and `apply_slice` aborts lossless merges on concurrent `.touched` bumps,
    /// preventing background GC from draining segment backlogs under concurrent foreground commits.
    TieredMergePrunesAndAbortsOnTouch,
    /// Planted bug: allows `already_named` commits (and `named_copy` matches) to skip writing
    /// bytes and blindly push `seg.id` into `m.segments` under the flip lock even after
    /// concurrent compaction retired and unlinked `seg-<id>` from disk (`segment_resurrect_tests`
    /// DST control).
    AlreadyNamedResurrects,
    /// Planted bug: writes large (`> SMALL_SEGMENT_COALESCE_BYTES`) segments directly to the
    /// canonical `seg-<id>` path via `Truncate` + `WriteAt` instead of staging to a unique
    /// temporary segment and atomically renaming after all pieces complete
    /// (`segment_resurrect_tests` DST control).
    DirectCanonicalWrite,
    /// Planted bug: allows `CommitDurability::Unsynced` staged renames (`rename_to.is_some()`,
    /// e.g. `named_copy` / `start_materialize` / large `start_write_par`) to skip `Effect::Barrier`
    /// on `temp` before `RenameUnsynced` onto canonical `seg-<id>`, letting a power cut corrupt a
    /// segment still named by a prior durable manifest (`segment_resurrect_tests` DST control).
    UnsyncedRenameSkipsBarrier,
    /// Planted bug: `renew_root` (`Renewed::Fresh` / `renew_only: true`) and `set_root` (`fresh`)
    /// silently drop relied roots when concurrent GC evicted them from the on-disk manifest while
    /// still committing sibling roots in the same flip (`enospc_gc_tests` DST control).
    RenewDropsEvictedRoot,
    /// Planted bug: compaction ignores live manifest roots whose record carries an unknown/foreign
    /// tag (treating them as `TagReach::Opaque` reaching nothing and pruning their segments)
    /// (`enospc_gc_tests` DST control).
    GcIgnoresForeignRoot,
    /// Planted bug: `holed_roots()` drops only the directly holed root instead of its entire fate
    /// group, leaving sibling heads pointing to missing reach shards after power-cut recovery
    /// (`enospc_gc_tests` DST control).
    HoledRootsSplitFate,
    /// Planted bug: pure lease renewals (`renew_root`, `must_match_key = false`) behave as
    /// `must_match_key = true`, clobbering a concurrent writer's newer live root back to this
    /// process's stale open-time key (`enospc_gc_tests` DST control).
    RenewClobbersNewerRoot,
    /// Planted bug: commit flip skips probing newly landed merged segments in `m.segments` for
    /// missing touched keys before entering `carry()`, reproducing spurious `SweptUnder` when a
    /// concurrent tier merge moves a live `ReservedTag::Pointer` record (`enospc_gc_tests` DST).
    SkipCarryProbe,
    /// Planted bug: disables multi-segment splitting in `lay_out_plan_par` /
    /// `laid_of_split`, refusing any commit or carry exceeding `segment_most()` with
    /// `RowRefused::TooLong` instead of rotating across segments (`segment_cap_recovery_tests`).
    CommitNoSplit,
    /// Planted bug: poisons GC, reachability, and commits with `RootGone` / `IndexGone` whenever
    /// an existing manifest root names a missing root or index record, and skips pruning dangling
    /// roots on segment drop (`segment_cap_recovery_tests`).
    PoisonOnDanglingRoot,
    /// Planted bug: `recheck_roots_against_manifest` ignores keys being committed through external
    /// `batches`/`records` (`LentRecord`) and checks only held, sealed or staged keys, reproducing spurious
    /// `StoreError::SweptUnder { why: CarryStop::Missing, .. }` on concurrent root edits (`segment_cap_recovery_tests`).
    RecheckIgnoresCommitKeys,
    /// Planted bug: mid-command phase commits do not track or carry forward immutable `LOCAL`
    /// records relied on via `get`/`holds`/`Put::Same` from pre-existing segments swept by
    /// concurrent GC, dropping them from `self.view` mid-command (`segment_cap_recovery_tests`).
    PhaseCommitDropsReliedReads,
    /// Planted bug: `Driven::pull` ignores `Done::Broken` on `Effect::WriteUnsynced` when writing
    /// a fetched segment and silently adopts the torn file into the manifest (`segment_cap_recovery_tests`).
    #[cfg(test)]
    PullIgnoresBroken,
}

/// What one slice of the background pass did ([`Plain::scrub_next`]).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Scrubbed {
    /// The segment walked.
    pub segment: u64,
    /// The bytes of it walked in this slice (payloads and entries).
    pub bytes: u64,
    /// The segment's walk ended in this slice: whole (recorded for this boot by a flip), or rotted.
    pub done: bool,
    /// The first record whose bytes fail their check: the segment is lost by name, as the
    /// open's whole check loses one, and retired by the flip that follows.
    pub rot: Option<Corrupt>,
}

/// Where the background pass stands in this process: the segment and the next entry.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct ScrubAt {
    id: u64,
    generation: u64,
    next: usize,
}

/// Puts one worker holds for one namespace, laid out as they will lie in a segment: each
/// payload at a multiple of [`ALIGN`] of `bytes`. A worker fills its own and hands it to
/// [`Plain::commit`]: no lock and no shared word between workers.
#[derive(Debug)]
pub struct Batch {
    namespace: Namespace,
    temperature: Option<format::Temperature>,
    /// The global heap: the batch outlives the worker's task, and the commit hands it to the
    /// segment's write whole.
    bytes: Vec<u8>,
    entries: Vec<Entry>,
}

impl Batch {
    pub fn new(namespace: Namespace) -> Batch {
        Batch { namespace, temperature: None, bytes: Vec::new_in(Global), entries: Vec::new_in(Global) }
    }

    /// Assigns this batch's records to a lifetime stream.
    pub fn with_temperature(mut self, temperature: format::Temperature) -> Self {
        self.temperature = Some(temperature);
        self
    }

    pub fn namespace(&self) -> Namespace {
        self.namespace
    }

    /// Keeps `value` under `key`. Two puts of one key with other bytes are refused at the
    /// commit, naming the key.
    pub fn put(&mut self, key: Key, tag: Tag, value: &[u8]) -> Result<(), PutError> {
        let crc = record_crc(&key.0, tag, value);
        self.put_crc(key, tag, value, crc)
    }

    /// A record copied from a proved segment, with the CRC its entry recorded.
    fn put_known(&mut self, entry: &Entry, value: &[u8]) -> Result<(), PutError> {
        self.put_crc(Key(entry.key), entry.tag, value, entry.crc)
    }

    fn put_crc(&mut self, key: Key, tag: Tag, value: &[u8], crc: u32) -> Result<(), PutError> {
        let at = self.bytes.len().widen_to::<u64>();
        let len = value.len().widen_to::<u64>();
        let end = at.saturating_add(len);
        if len > u64::from(u32::MAX) || end > OFFSET_MOST || aligned(end) > (usize::MAX >> 1).widen_to::<u64>() {
            return Err(PutError::TooLong { key, len });
        }
        // Both bounds were checked above, including the slice byte limit.
        let padded = aligned(end).saturate::<usize>();
        let len = len.saturate::<u32>();
        self.bytes.extend_from_slice(value);
        self.bytes.resize(padded, 0);
        self.entries.push(Entry { key: key.0, tag, at, len, crc });
        Ok(())
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn records(&self) -> usize {
        self.entries.len()
    }

    /// The bytes its payloads take, padding included.
    pub fn bytes(&self) -> u64 {
        self.bytes.len().widen_to::<u64>()
    }

    fn payload(&self, entry: &Entry) -> &[u8] {
        // Batch entries are private and created only after appending the complete value.
        self.payload_at(entry.at, entry.len).unwrap_or_default()
    }

    fn payload_at(&self, at: u64, len: u32) -> Option<&[u8]> {
        let Ok(start) = usize::try_from(at) else { return None };
        self.bytes.get(start..)?.get(..len.widen_to::<usize>())
    }
}

/// A record borrowed directly from a private chunk or shared arena slab. Private chunks
/// supply the CRC at commit, shared slabs at put. The segment write needs no intermediate
/// [`Batch`]. A streaming driver lends the same records until all writes complete.
#[derive(Clone, Copy, Debug)]
pub struct LentRecord<'b> {
    pub key: Key,
    pub tag: Tag,
    pub namespace: Namespace,
    pub crc: u32,
    pub bytes: &'b [u8],
    /// Publish this put under the current commit's lease even if an older segment has the bytes.
    pub refresh: bool,
}

impl LentRecord<'_> {
    /// Its entry as a batch's would be, `at` 0 (the layout places it).
    fn entry(&self) -> Result<Entry, StoreError> {
        let len = Self::checked_len(self.tag, self.key, self.bytes.len())?;
        if self.crc != record_crc(&self.key.0, self.tag, self.bytes) {
            return Err(StoreError::Other { what: "a lent record has the wrong record CRC" });
        }
        Ok(Entry { key: self.key.0, tag: self.tag, at: 0, len, crc: self.crc })
    }

    fn checked_len(tag: Tag, key: Key, len: usize) -> Result<u32, StoreError> {
        u32::from_usize(len).ok_or(StoreError::TooLong { tag, key: key.0, len: len.widen_to::<u64>() })
    }
}

// What each effect is for: the tag's bits 32..40 (the low 32 an index).
pub(super) const HEAD_READ: u8 = 1;
const MANIFEST_READ: u8 = 2;
const LIST: u8 = 3;
// One open can issue several listings. Reserve a distinct index for each role and log slot.
const LIST_ORPHANS: u32 = 1;
const LIST_CHECK_MAPS: u32 = 2;
const LIST_CHECK_LOG: u32 = 3;
// Cover both log slots and all four manifest read indices before the next attempt.
const FLIP_MIN_WIDTH: u32 = LIST_CHECK_LOG + 2;
pub(super) const FOOTER_READ: u8 = 4;
const MAP: u8 = 5;
const SEG_TRUNCATE: u8 = 6;
const SEG_PIECE: u8 = 7;
const SEG_SYNC: u8 = 8;
const LOCK: u8 = 9;
const LOCK_WAIT: u8 = 10;
const LOG_TRUNCATE: u8 = 11;
const LOG_WRITE: u8 = 12;
const LOG_SYNC: u8 = 13;
pub(super) const SLOT_WRITE: u8 = 14;
pub(super) const HEAD_SYNC: u8 = 15;
pub(super) const UNLOCK: u8 = 16;
const REMOVE: u8 = 17;
const LATE_SYNC: u8 = 18;
pub(super) const HEAD_MAKE: u8 = 19;
const BARRIER: u8 = 20;
/// The store's directory synced: the names of the files made before it (the head at the first
/// open; durable: a commit's segments and its log, before the slot that names them) survive a
/// power cut, as a file's own sync does not make its name do.
const DIR_SYNC: u8 = 21;
/// A streamed copy's temporary file renamed to its digest's name, before its sync.
const SEG_RENAME: u8 = 22;
/// A streamed copy's temporary file removed: its bytes are a segment named already.
const SEG_UNWRITE: u8 = 23;
/// Optional map of the `ribbon` sidecar file at open.
const SIDECAR_MAP: u8 = 24;
/// Optional append or atomic rename of the `ribbon` sidecar under the flip lock.
const SIDECAR_WRITE: u8 = 25;
/// Compact `ribbon` sidecar staged to a unique temp file OUTSIDE the exclusive flip lock.
const SIDECAR_STAGE: u8 = 26;
/// Best-effort removal of an unconsumed staged `ribbon` temp file after unlock or failure.
pub(super) const SIDECAR_CLEANUP: u8 = 27;
const INSTALL_SEGMENT: u8 = 28;
pub(super) const RETIRE_FILE: u8 = 29;
/// Orders successful seal-time sidecar writes before the slot names the sealed segments.
const SIDECAR_BARRIER: u8 = 30;
const STAGE_MAP: u8 = 31;
const STAGE_BARRIER: u8 = 32;
const EXTENT_WRITE: u8 = 33;
const SEAL_MAP: u8 = 34;
const SEAL_SYNC: u8 = 35;
/// A streamed copy's writes, by their logical [`SEG_PIECE`] index: 0 its header, then a payload chunk
/// each from 1, an index chunk each from this, and its footer at [`FOOTER_PIECE`].
pub(super) const INDEX_PIECE: u32 = 1 << 30;
pub(super) const FOOTER_PIECE: u32 = u32::MAX;


/// Outcome of [`Plain::renew_root`]: O(1) lease check or refresh on an already-live root.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Renewed {
    /// The root is not live (absent, expired, or pending unset).
    Missing,
    /// The root is already live with enough remaining life (within [`TOUCH_NS`] of `life_ns`):
    /// nothing queued and no flip owed.
    Fresh(Key),
    /// The root is live and queued to extend its lease at the next commit without rewriting its
    /// record.
    Extended(Key),
}

impl Renewed {
    /// The root's record key when live (`Fresh` or `Extended`).
    pub const fn key(self) -> Option<Key> {
        match self {
            Renewed::Missing => None,
            Renewed::Fresh(key) | Renewed::Extended(key) => Some(key),
        }
    }

    /// Whether the root was live (already fresh or queued for renewal).
    pub const fn is_live(self) -> bool {
        self.key().is_some()
    }
}

/// Arguments for [`Plain::root_through_union`]: monotonically adds `added` index keys onto an
/// indexed root (with candidate pre-merged `indexes` built against `expected_base`) without
/// dropping indexes added by concurrent writers under the flip lock.
pub struct IndexedRootUnion<'a> {
    /// Pre-merged candidate index list (existing + `added`, optionally folded) written on the
    /// uncontended fast path when the on-disk root still holds `expected_base`.
    pub indexes: &'a [Key],
    /// Monotonic delta of index keys that MUST be present in the root even if another process
    /// updated the root concurrently before this commit acquires the flip lock.
    pub added: &'a [Key],
    /// Prior unexpired root record key observed in this process's manifest before this edit
    /// (`None` when the root was absent or expired).
    pub expected_base: Option<Key>,
}

/// Pending monotonic union metadata attached to an indexed-root [`RootEdit::Set`].
struct PendingUnion {
    added: CapVec<Key>,
    expected_base: Option<Key>,
    /// A fresh dependency rides another flip without replacing its live lease.
    fresh: bool,
}

impl Drop for PendingUnion {
    fn drop(&mut self) {
        replace_linear(&mut self.added, CapVec::new()).drop_with_fn(SIDECAR_ALLOC, drop);
    }
}

/// Whether a compaction slice dropped records based on a root reachability snapshot, and if so the
/// wall clock `plan_now_ns` at which `ReachCache` evaluated root expiry.
#[derive(Clone, Copy, PartialEq, Eq)]
enum SliceMode {
    /// Lossless copy (`Keep::All` or empty candidate set): no live record was omitted.
    Lossless,
    /// Pruning / sweeping copy computed against `self.manifest.roots` at `plan_now_ns`.
    Pruned { plan_now_ns: u64 },
}

/// What a commit changes of what keeps records: roots, and this process's lease.
enum RootEdit {
    /// `name` names `key`, for `life_ns` from the flip ([`NEVER`]: until unset). When
    /// `renew_only` is true, extends an already-live root still naming `key` at the flip without
    /// rewriting its record or scanning its held keys (and restores+carries it atomically if
    /// concurrent GC evicted it while this commit publishes dependent roots; when
    /// `must_match_key` is also true, restores `key` even if a concurrent writer replaced `name`
    /// with another key, because this commit's `Set` roots depend on `key`). When `union` is
    /// `Some`, a concurrent flip that updated `name` triggers a bounded refresh + union-merge
    /// before flipping so no index is silently dropped.
    Set { name: RootName, key: Key, life_ns: u64, renew_only: bool, must_match_key: bool, union: Option<PendingUnion> },
    /// A root that `renew_root`/`rely_root` (`Renewed::Fresh`) or `set_root`/`root_through_union`
    /// (`fresh`) observed as already live and fresh in this process's open-time manifest: does NOT
    /// trigger a commit on its own, but rides along on any commit flip so if concurrent GC evicted
    /// it (or — when `must_match_key` is true — a concurrent writer replaced it with another key),
    /// the commit restores+carries it instead of publishing a half-rooted fate group.
    EnsureFresh { name: RootName, key: Key, life_ns: u64, must_match_key: bool },
    Access { name: RootName, key: Key, hits: u8 },
    Unset(RootName),
    /// This process's lease set or renewed: segments of generation `since` on are kept whole
    /// until [`LEASE_NS`] from the flip.
    Lease { since: u64, opened_ns: u64 },
    /// This process's lease let go of: its records are rooted by now.
    Release,
}

type LiveRoots<'a, A> = Map<&'a str, Key, FixedState, A>;

fn live_root_keys<A: Allocator>(m: &Manifest, now_ns: u64, alloc: A) -> LiveRoots<'_, A> {
    let mut live = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(m.roots.len()) });
    for root in &m.roots {
        if root.live_at(now_ns) {
            live.entry(root.name.as_str()).or_insert(Key(root.key));
        }
    }
    live
}

/// Whether a relied/renewed root edit (`renew_only: true` or `EnsureFresh`) needs restoration
/// against the current on-disk manifest `m` at `now_ns`:
/// - `must_match_key == true` (`rely_root` / `set_root` fresh shortcut): restore on any mismatch
///   (GC eviction OR concurrent writer replacing `name` with another key) so this commit's
///   dependent roots remain self-consistent.
/// - `must_match_key == false` (pure lease renewal via `renew_root`): restore ONLY when `name` is
///   absent/expired (GC eviction); NEVER roll back a concurrent writer's newer live key.
fn relied_needs_restore(current: Option<Key>, key: Key, must_match_key: bool) -> bool {
    current.is_none() || (must_match_key && current != Some(key))
}

/// One root scheduled for budget eviction, with observed metadata so the flip aborts if a
/// concurrent command renewed, reused, or updated it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct EvictRow {
    start: usize,
    len: usize,
    generation: u64,
    expires_ns: u64,
    fifo: RootFifo,
    ghost: bool,
}

/// A speculative queue move becomes durable only when the flip applies the eviction that
/// followed it. `before` is the number of root rows already selected when the move happened.
struct FifoMove {
    before: usize,
    root: usize,
    hits: u8,
}

struct FifoEdit {
    name: String,
    generation: u64,
    old: RootFifo,
    new: RootFifo,
}

/// Roots selected for budget eviction during one compaction slice.
struct EvictPlan<A: Allocator> {
    /// The names one after another: a string, so a row's range of it is a `str` by
    /// construction (each row is one whole name pushed), with no UTF-8 check to fail.
    names: blaze_own::String<A>,
    rows: CapVec<EvictRow>,
    fifo: CapVec<FifoEdit>,
}

impl<A: Allocator> Drop for EvictPlan<A> {
    fn drop(&mut self) {
        replace_linear(&mut self.rows, CapVec::new()).drop_with_fn(self.names.allocator(), drop);
        replace_linear(&mut self.fifo, CapVec::new()).drop_with_fn(self.names.allocator(), drop);
    }
}

impl<A: Allocator> EvictPlan<A> {
    fn new(alloc: A, name_bytes: usize, rows: usize, fifo: usize) -> EvictPlan<A> {
        let names = blaze_own::String::with_capacity_in(name_bytes, alloc);
        let mut plan = EvictPlan { names, rows: CapVec::new(), fifo: CapVec::new() };
        let storage = Erased::new(plan.names.allocator());
        with (alloc = storage.handle()) {
            plan.rows.reserve_exact(rows);
            plan.fifo.reserve_exact(fifo);
        }
        plan
    }

    fn push_fifo(&mut self, edit: FifoEdit) {
        let storage = Erased::new(self.names.allocator());
        with (alloc = storage.handle()) { self.fifo.push(edit); }
    }

    fn push(&mut self, root: &Root, ghost: bool) {
        let start = self.names.len();
        self.names.push_str(&root.name);
        let storage = Erased::new(self.names.allocator());
        with (alloc = storage.handle()) {
            self.rows.push(EvictRow { start, len: root.name.len(), generation: root.generation, expires_ns: root.expires_ns, fifo: root.fifo, ghost });
        }
    }

    fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    fn len(&self) -> usize {
        self.rows.len()
    }

    fn name_of(&self, row: &EvictRow) -> &str {
        self.names.as_str().get(row.start..row.start.saturating_add(row.len)).unwrap_or("")
    }

    fn iter(&self) -> impl Iterator<Item = (&str, &EvictRow)> {
        self.rows.iter().map(|row| (self.name_of(row), row))
    }
}

#[cfg(test)]
mod retire_publish_tests {
    use core::time::Duration;
    use std::alloc::Global;

    use blaze_core::{Completion, Driver, Effect, sim::{Faults, Sim}, wait::Deadline};
    use blaze_keyed::exec::RecordRef;
    use blaze_mem::Frame;

    use super::{ContentId, EffectList, GRACE_NS, Key, Namespace, Plain, SliceMode, Sliced, Tag, Why, format};
    use crate::plain::{lazy_tests::cfg, test_root};
    use crate::{must_ok, must_some};

    // Pause only between submissions, so the other actor can use the same disk
    // without consuming a completion belonging to the paused process.
    fn drive(
        sim: &mut Sim,
        store: &mut Plain<&Frame>,
        effects: &mut EffectList,
        pause: impl Fn(&Effect) -> bool,
    ) {
        let mut done: Vec<Completion> = Vec::new_in(Global);
        for _ in 0..10_000 {
            assert!(store.broken().is_none(), "{:?}", store.broken());
            if sim.in_flight() == 0 && (effects.iter().any(&pause) || (store.ready() && effects.is_empty())) {
                return;
            }
            sim.submit(effects);
            let now = sim.now();
            sim.poll(&mut done, Deadline::after(now, Duration::from_secs(1)));
            for completion in done.drain(..) {
                assert!(store.owns(completion.tag));
                store.complete(completion, sim.wall_ns(), effects);
            }
        }
        panic!("stalled in {}", store.what());
    }

    fn open<'f>(sim: &mut Sim, n: u64, boot: u64, root: &'f Frame) -> Plain<&'f Frame> {
        let mut config = cfg(n, boot, root);
        config.durable = true;
        let mut store = Plain::new(config, root);
        let mut effects = Vec::new_in(Global);
        store.open_whole(&mut effects);
        drive(sim, &mut store, &mut effects, |_| false);
        store.handed();
        store
    }

    #[test]
    fn a_death_observation_does_not_reclaim_a_replacement_lease() {
        struct Dead;
        impl super::PidCheck for Dead {
            fn check_pid(&self, _pid: u32) -> super::PidLiveness {
                super::PidLiveness::Dead
            }
        }
        let root = test_root();
        let mut store = Plain::new(cfg(1, 2, &root), &root);
        let lease = format::Lease { holder: 3, since: 4, opened_ns: 5, expires_ns: 100, boot: 2, pid: 7 };
        store.manifest.leases.push(lease);
        assert_eq!(store.reclaim_dead_leases(&Dead), 1);
        assert_eq!(store.reclaim_dead_leases(&Dead), 0);
        assert!(!store.lease_live(&lease, 10));
        let replacement = format::Lease { pid: 8, ..lease };
        assert!(store.lease_live(&replacement, 10));
        store.manifest.leases[0] = replacement;
        store.retain_reclaimed_leases();
        assert!(store.reclaimed_leases.is_empty());
    }

    #[test]
    fn a_lent_record_must_match_its_crc_before_layout() {
        let key = Key(ContentId([7; 32]));
        let bytes = b"lent";
        let tag = Tag(1);
        let crc = format::record_crc(&key.0, tag, bytes);
        let mut record = super::LentRecord { key, tag, bytes, crc, namespace: Namespace::LOCAL, refresh: false };
        assert!(record.entry().is_ok());
        record.crc ^= 1;
        assert!(matches!(record.entry(), Err(super::StoreError::Other { .. })));
    }

    #[test]
    fn a_fresh_union_preserves_the_original_lease_across_a_retry() {
        let root = test_root();
        let mut sim = Sim::new(912, Faults::default());
        let mut store = open(&mut sim, 1, 1, &root);
        let mut effects = Vec::new_in(Global);
        let key = must_ok(store.root_through("union", &[], super::ROOT_LIFE_NS), "initial root");
        must_ok(store.commit(&[], sim.wall_ns(), &mut effects), "publish");
        drive(&mut sim, &mut store, &mut effects, |_| false);
        must_ok(must_some(store.take_committed(), "outcome"), "published");
        let expiry = store.manifest.roots[0].expires_ns;
        let union = super::IndexedRootUnion { indexes: &[], added: &[], expected_base: Some(key) };
        must_ok(store.root_through_union("union", union, super::ROOT_LIFE_NS / 2), "fresh");
        assert_eq!(store.roots_relied.len(), 1);
        let edit = must_some(store.roots_relied.pop(), "fresh union");
        store.restore_root_edits([edit]);
        assert!(store.roots_pending.is_empty());
        assert_eq!(store.roots_relied.len(), 1);
        must_ok(store.root("other", &[]), "unrelated root");
        must_ok(store.commit(&[], sim.wall_ns(), &mut effects), "commit");
        drive(&mut sim, &mut store, &mut effects, |_| false);
        must_ok(must_some(store.take_committed(), "outcome"), "committed");
        let restored = must_some(store.manifest.roots.iter().find(|r| r.name == "union"), "union");
        assert_eq!(restored.expires_ns, expiry);
    }

    #[test]
    fn retiring_the_same_digest_cannot_unlink_a_commit_or_compaction_copy() {
        for compact in [false, true] {
            let root = test_root();
            let mut sim = Sim::new(911, Faults::default());
            let records: [(RecordRef, &[u8]); 2] = [
                (RecordRef { key: ContentId([1; 32]), tag: Tag(1) }, b"first"),
                (RecordRef { key: ContentId([2; 32]), tag: Tag(1) }, b"second"),
            ];
            let mut bytes = Vec::new_in(Global);
            let desc = must_ok(format::seal_segment(Namespace::LOCAL, &records, &mut bytes), "seal orphan");
            let id = format::segment_id(&desc.digest);
            let mut gc = open(&mut sim, 1, 1, &root);
            let mut retire = Vec::new_in(Global);
            if compact {
                // Two real inputs whose lossless merge has the orphan's digest.
                gc.release_lease();
                for (record, value) in records {
                    must_ok(gc.put(Key(record.key), Namespace::LOCAL, record.tag, value), "put input");
                    must_ok(gc.commit(&[], sim.wall_ns(), &mut retire), "commit input");
                    drive(&mut sim, &mut gc, &mut retire, |_| false);
                    must_ok(must_some(gc.take_committed(), "input outcome"), "input committed");
                }
            }
            let mut writer = open(&mut sim, 2, 1, &root);
            let canonical = gc.segment_file(id);
            let mut publish = Vec::new_in(Global);
            if compact {
                // Pause after the last write. GC lists the private copy, retires
                // the canonical orphan and unlinks it after a full grace period.
                let mut stats = Sliced::default();
                let (copy, candidates) = with (alloc = blaze_own::Alloc::of(&root)) {
                    let inputs = blaze_own::cap::Vec::from_slice(&writer.manifest.segments);
                    must_ok(writer.copy_live(&inputs, false, false, sim.wall_ns(), &mut stats), "merge")
                };
                let why = Why::Compact { candidates, mode: SliceMode::Lossless, stats };
                writer.stream_segment(copy, why, &mut publish);
                drive(&mut sim, &mut writer, &mut publish, |op| matches!(op, Effect::Barrier { .. }));
                assert!(matches!(publish.as_slice(), [Effect::Barrier { .. }]));
            }
            sim.change(&canonical, &bytes);
            assert!(gc.compact(&mut retire));
            drive(&mut sim, &mut gc, &mut retire, |_| false);
            assert!(must_some(gc.take_sliced(), "retire orphan").orphans > 0);
            sim.advance(Duration::from_nanos(GRACE_NS + 1));
            gc.set_external_reader_since(None, sim.wall_ns());
            assert!(gc.compact(&mut retire));
            drive(&mut sim, &mut gc, &mut retire, |op| matches!(op, Effect::Remove { file, .. } if file == &canonical));
            assert!(gc.holds_flip_lock());
            assert!(retire.iter().any(|op| matches!(op, Effect::Remove { file, .. } if file == &canonical)));

            if !compact {
                for (record, value) in records {
                    must_ok(writer.put(Key(record.key), Namespace::LOCAL, record.tag, value), "put");
                }
                must_ok(writer.commit(&[], sim.wall_ns(), &mut publish), "start commit");
                drive(&mut sim, &mut writer, &mut publish, |op| matches!(op, Effect::Lock { .. }));
                assert!(publish.iter().any(|op| matches!(op, Effect::Lock { .. })));
            }
            drive(&mut sim, &mut gc, &mut retire, |_| false);
            assert!(!sim.exists(&canonical));
            if let [Effect::Barrier { file, .. }] = publish.as_slice() {
                assert_eq!(sim.contents(file), bytes, "GC removed a live copy before its barrier");
            }
            drive(&mut sim, &mut writer, &mut publish, |_| false);
            if compact {
                assert!(!must_some(writer.take_sliced(), "merge outcome").aborted);
            } else {
                must_ok(must_some(writer.take_committed(), "commit outcome"), "commit published");
            }
            drop(writer);
            drop(gc);
            sim.crash();
            assert_eq!(sim.contents(&canonical), bytes);
            let reader = open(&mut sim, 3, 2, &root);
            assert!(reader.named_rows().iter().any(|row| row.local && row.digest == desc.digest));
            for (record, value) in records {
                assert_eq!(must_some(reader.get(&Key(record.key)), "record after power cut").bytes, value);
            }
        }
    }
}

/// A compaction slice written with no lock and flipped by the command's next commit
/// ([`Plain::fold_slice`]): its copy (none when the slice only drops), the segments it
/// replaces, the orphans it retires, and any roots evicted under the byte budget.
struct Folded<A: Allocator + Clone> {
    seg: Option<Segment>,
    staged: Option<FileName>,
    candidates: Vec<u64, A>,
    orphans: Vec<(u64, bool), A>,
    evict: Option<EvictPlan<A>>,
    mode: SliceMode,
    stats: Sliced,
}

/// Why a head is being read: at the open, or under the lock for a flip.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Ctx {
    Open,
    Flip,
}

/// Hard cap on one streamed commit payload piece (`4 MiB`).
pub const COMMIT_PIECE_BYTES: usize = 4 << 20;
/// Hard cap on streamed commit payload pieces in flight at once (`4 * 4 MiB = 16 MiB` ceiling).
pub const COMMIT_PIECES_IN_FLIGHT: u32 = 4;
/// Segments at or below this total length (and no larger than `commit_piece_bytes`) are assembled
/// into a single contiguous `[HEADER | Payloads | Index | FOOTER]` buffer and written via one
/// [`Effect::WriteUnsynced`] instead of `Truncate` + 4 separate `WriteAt` round-trips.
pub const SMALL_SEGMENT_COALESCE_BYTES: u64 = 2 << 20;

/// Outcome of one targeted root-commit mapping step ([`Plain::map_for_commit_roots`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CommitRootMap {
    /// Every segment needed by `Plain::reused` for pending root edits is mapped and verified.
    Ready,
    /// Targeted `Effect::Map` effects were pushed; drive them to completion and call again.
    Mapped,
    /// Pending root edits touch committed keys needing `other_roots` probes across unmapped
    /// segments: caller should run `Plain::map_all` (rare dead-key resurrection / cross-checkout).
    NeedAll,
}

/// A segment ready to be named in a commit's flip, carrying whether this operation wrote its
/// bytes to disk (`written == true`) or skipped writing via [`Synced::already_named`] because
/// `self.by_id` already mapped the identical content-addressed segment (`written == false`).
struct ReadySegment {
    seg: Segment,
    file: FileName,
    written: bool,
    /// Ordered bytes under a private name, to install under the flip lock.
    staged: Option<FileName>,
}

/// A proved command-private segment awaiting the transaction that will publish it.
struct StagedSegment {
    seg: Segment,
    temp_file: FileName,
    canonical_file: FileName,
    map_idx: usize,
}

/// What a write of a segment is for.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum CommitScope {
    All,
    PayloadsOnly,
    StagePayloads,
}

enum Why<A: Allocator + Clone> {
    /// A commit's segments are written in order and flipped together.
    /// Pop the next write from the tail of `rest`, append its result to `done`.
    Commit { scope: CommitScope, started_ns: u64, roots: Vec<RootEdit, A>, rest: Vec<NextCommit<A>, A>, done: Vec<ReadySegment, A>, materializing: Option<usize> },
    Compact { candidates: Vec<u64, A>, mode: SliceMode, stats: Sliced },
}

/// Who keeps a large commit's payloads alive until the last write.
enum LayoutSink {
    /// The driver or the store retains the source records.
    Borrowed,
    /// The caller can drop the source batches as soon as commit returns.
    Owned,
}

/// Next segment queued behind the current commit write: either a coalesced or streamed plan
/// (`Planned`, used by `Driven::commit_records` and self-contained `Plain::commit`), a
/// materialized batch (`Laid`, used by carry-forward and external-batch `Plain::commit`), or
/// a re-materialization of an `already_named` segment from its open mapping (`Materialize`).
enum NextCommit<A: Allocator + Clone> {
    Laid(Laid<A>),
    Planned(PlannedSegment<A>),
    Materialize { seg: Segment, file: FileName, map: usize, slot: usize },
}

enum WriteBody<A: Allocator + Clone> {
    Whole(Vec<u8>),
    Run { pieces: PieceVec<A>, run: Vec<u8> },
    Stream(CommitStream<A>),
}

/// Locate a payload in the planner's input slices. Streamed writes retain these locators
/// across completions and borrow the payload again in `commit_stream_on_par`.
#[derive(Clone, Copy)]
enum RecordFrom {
    Sealed { batch: usize, at: u64, len: u32 },
    Batch { batch: usize, at: u64, len: u32 },
    Lent { index: usize },
}

/// The plan and the writer move these columns together. A rejected plan or an
/// interrupted write releases both through the same allocator as normal completion.
struct CommitRows<A: Allocator> {
    alloc: A,
    kept: CapVec<(RecordFrom, u8)>,
    entries: CapVec<Entry>,
}

impl<A: Allocator> CommitRows<A> {
    fn new(alloc: A, capacity: usize) -> Self {
        let mut rows = Self { alloc, kept: CapVec::new(), entries: CapVec::new() };
        let storage = Erased::new(&rows.alloc);
        with (alloc = storage.handle()) {
            rows.kept.reserve_exact(capacity);
            rows.entries.reserve_exact(capacity);
        }
        rows
    }
}

impl<A: Allocator> Drop for CommitRows<A> {
    fn drop(&mut self) {
        let storage = Erased::new(&self.alloc);
        replace_linear(&mut self.kept, CapVec::new()).drop_with(storage.handle());
        replace_linear(&mut self.entries, CapVec::new()).drop_with(storage.handle());
    }
}

/// Small segments already own their final write buffer. Larger ones retain only locators.
enum PlannedPayload<A: Allocator + Clone> {
    Whole(Vec<u8>),
    Stream(CommitRows<A>),
}

struct PlannedSegment<A: Allocator + Clone> {
    sealed: format::Sealed,
    sidecar: SidecarRecord,
    payload: PlannedPayload<A>,
}

/// Which leg a bounded-window [`CommitStream`] is emitting.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum CommitLeg {
    Payloads,
    Index,
    Done,
}

/// Bounded-window commit streamer: emits at most [`COMMIT_PIECES_IN_FLIGHT`] payload chunks of
/// `piece_bytes` at a time (splitting oversized single records across chunks), then 1 MiB index
/// chunks one at a time, then the 48-byte footer.
struct CommitStream<A: Allocator + Clone> {
    rows: CommitRows<A>,
    footer: [u8; FOOTER],
    leg: CommitLeg,
    rec: usize,
    within: usize,
    at: u64,
    index_at: u64,
    indexed: usize,
    piece_bytes: usize,
    index_entries: usize,
    asked: u32,
    flying: u32,
    index_asked: u32,
    index_flying: bool,
}

fn resolve_record<'b>(src: RecordFrom, sealed: &'b [Held], batches: &[&'b Batch], records: &[LentRecord<'b>]) -> Option<&'b [u8]> {
    match src {
        RecordFrom::Sealed { batch, at, len } => sealed.get(batch)?.batch.payload_at(at, len),
        RecordFrom::Batch { batch, at, len } => batches.get(batch)?.payload_at(at, len),
        RecordFrom::Lent { index } => Some(records.get(index)?.bytes),
    }
}

/// Allocates a buffer for a `blaze_core::Effect::WriteAt` payload (`Global`).
fn effect_bytes(capacity: usize) -> Vec<u8> {
    Vec::with_capacity_in(capacity, Global)
}

/// One segment laid out and not yet written: the payloads at their offsets, from [`HEADER`]
/// to `index_at`, and the sorted run. The list is the store's; each piece's bytes and the run
/// are the process heap, moved whole into their writes (blaze-core's effects own them).
struct Laid<A: Allocator + Clone> {
    pieces: Vec<(u64, Vec<u8>), A>,
    index_at: u64,
    run: Vec<u8>,
    namespace: Namespace,
    temperature: format::Temperature,
}

/// A compaction's payloads, in the order selected by its single k-way merge. The locations
/// point back into proved input mappings and hold no record bytes. An ordinary copy has
/// no extent edits. An extent copy has one per location, sealed in `named_copy`.
struct Copied<A: Allocator + Clone> {
    alloc: A,
    locations: CapVec<Location>,
    extents: CapVec<(Key, ExtentLoc)>,
    namespace: Namespace,
    temperature: format::Temperature,
    count: u32,
    index_at: u64,
}

impl<A: Allocator + Clone> Drop for Copied<A> {
    fn drop(&mut self) {
        let storage = Erased::new(&self.alloc);
        replace_linear(&mut self.locations, CapVec::new()).drop_with(storage.handle());
        replace_linear(&mut self.extents, CapVec::new()).drop_with(storage.handle());
    }
}

/// In a multi-extent segment the tail belongs to the BLPS record (and its CRC).
/// The remote packer can therefore keep using its ordinary 16-byte alignment.
fn copied_len(extents: &[(Key, ExtentLoc)], row: usize, entry: Entry) -> Result<u32, StoreError> {
    if extents.is_empty() {
        return Ok(entry.len);
    }
    extents.get(row).and_then(|(_, loc)| record_len(loc.payload_len, extents.len() > 1))
        .ok_or(StoreError::Other { what: "invalid copied extent length" })
}

fn extent_entry(mapped: &Verified, entry: Entry) -> bool {
    if entry.tag != EXTENT_TAG || entry.len.widen_to::<usize>() < blaze_ids::extent::MANIFEST_MAGIC.len() {
        return false;
    }
    let Ok(at) = usize::try_from(entry.at) else { return false };
    mapped.bytes().get(at..).is_some_and(|tail| tail.starts_with(&blaze_ids::extent::MANIFEST_MAGIC))
}

#[derive(Clone, Copy)]
struct Location {
    map: u32,
    row: u32,
}

const _: () = assert!(core::mem::size_of::<Location>() == 8);

impl Location {
    /// Read the entry and its run bound from the same verified mapping.
    fn entry_and_count(self, maps: &[Verified]) -> Result<(Entry, u32), StoreError> {
        let mapped = maps.get(self.map.widen_to::<usize>()).ok_or(StoreError::Other { what: "missing merge mapping" })?;
        let run = mapped.run();
        let entry = self.row.widen_to::<usize>().checked_mul(ENTRY)
            .and_then(|at| run.get(at..)).and_then(|tail| tail.get(..ENTRY))
            .ok_or(StoreError::Other { what: "missing merge entry" })?;
        Ok((Entry::read(entry), mapped.seg().count))
    }
}
/// One input of a streamed copy: a cursor over its proved, mapped sorted run, read in place.
#[derive(Clone, Copy)]
struct Cursor {
    /// The index into `Plain::maps`, which only grows (a mapping is never dropped while the
    /// store lives), so it names the same proved file for the whole copy.
    map: u32,
    /// The next entry. The verified mapping owns the run count.
    next: u32,
    /// Younger than [`WINDOW`]: a pruning slice keeps all of it.
    young: bool,
    /// Covered by a live lease under [`Liveness::Reached`]: a tiered merge keeps every record
    /// from this segment intact so active leases never block tier compaction.
    leased: bool,
}

const _: () = assert!(core::mem::size_of::<Cursor>() == 12);

/// Keep-priority tiers for root eviction (lower value = kept longer).
const KEEP_TIER_PROTECTED: u8 = 0;
const KEEP_TIER_ACTIVE_TOOLCHAIN: u8 = 1;
const KEEP_TIER_OLD_TOOLCHAIN: u8 = 2;
const KEEP_TIER_REGULAR: u8 = 3;
/// Superseded `tool-base.<pinned>.<triple>.*` roots past [`TOOL_BASE_KEEP_MOST`] per prefix:
/// sorted last so surviving roots claim shared records first, then pruned proactively even
/// when under the store byte budget.
const KEEP_TIER_SUPERSEDED_TOOL_BASE: u8 = 4;
/// Existing manifest roots (and their entire fate group) whose root record or listed index record
/// is missing from all surviving segments: evicted first even when under budget so a lost/missing
/// index segment never poisons GC or unrelated builds.
const KEEP_TIER_DANGLING: u8 = 5;

/// High bit on a `ReachCache::owner` slot value marking that the key's byte length has already
/// been added to its owning root's marginal bytes and `total_live`.
const SIZED_BIT: u32 = 1u32 << 31;

/// Shared reachability map type (store-tagged [`Kept`] allocator so `Arc::share()` works across
/// any store allocator `A` with zero `Global` heap).
type ReachOwner = blaze_own::Arc<Map<[u8; 32], u32, BuildKeyHasher, Kept>, Kept>;

/// Cached root reachability and marginal live-byte accounting for one `(roots, leases, touched)`
/// state and wall-clock interval `[valid_from_ns, valid_until_ns)`. Reused across
/// `live_and_evictions`, `plan_reached`, `copy_live`, and consecutive compaction slices whenever
/// the manifest's roots and leases have not changed.
struct ReachCache {
    epoch: u64,
    roots_hash: ContentId,
    leases_hash: ContentId,
    valid_from_ns: u64,
    valid_until_ns: u64,
    sized: bool,
    /// Unexpired roots sorted from highest keep priority to lowest:
    /// `(manifest_root_idx, keep_tier, marginal_bytes)`.
    order: CapVec<(usize, u8, u64)>,
    /// Row for row with `order`: the manifest index of the row's fate group's head
    /// ([`fate_head`]). A group's rows are contiguous in `order`, all at the group's tier.
    fates: CapVec<usize>,
    fifo_moves: CapVec<FifoMove>,
    /// Eviction from probation puts the group head in the bounded ghost queue.
    fifo_ghosts: CapVec<usize>,
    total_live: u64,
    /// Maps every reachable key to its first claiming index in `order` (OR'd with [`SIZED_BIT`]
    /// once sized). Shared zero-copy via `Arc` with [`Keep`] during streamed compaction copies.
    owner: ReachOwner,
    /// Whether any unexpired manifest root names a record with a tag outside `{RootKeys, Indexes}`
    /// (e.g. a future/foreign blaze version's root format): disables pruning/sweeping so GC never
    /// deletes records reachable from a root whose format this binary cannot decode.
    has_foreign_roots: bool,
}

impl Drop for ReachCache {
    fn drop(&mut self) {
        let alloc = SIDECAR_OWNER.handle();
        replace_linear(&mut self.order, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.fates, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.fifo_moves, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.fifo_ghosts, CapVec::new()).drop_with(alloc);
    }
}

/// What a slice's copy keeps. Owned (it borrows nothing of the store), so a streamed copy
/// carries it across its writes.
enum Keep {
    /// Everything (a merge of a [`Liveness::Everything`] store).
    All,
    /// What roots name, or younger than [`WINDOW`] (its pruning over the cap): O(1) lookup in
    /// the shared reachability map.
    Rooted(ReachOwner),
    /// What reaches from an unexpired surviving root ([`Liveness::Reached`]): O(1) lookup in
    /// the shared reachability map.
    Reached(ReachOwner),
}

impl Keep {
    #[inline]
    fn keeps(&self, key: &ContentId, young: bool, leased: bool) -> bool {
        match self {
            Keep::All => true,
            Keep::Rooted(owner) => young || owner.contains_key(&key.0),
            Keep::Reached(owner) => leased || young || owner.contains_key(&key.0),
        }
    }
}

/// A compaction's copy as a K-WAY MERGE of its inputs' sorted runs, read in place where they
/// are mapped: each step takes the least key at any cursor (a tie to the input first in the
/// slice's order, the manifest's), decides its liveness as it is met, and keeps the first live
/// value of a key (a later input's is the same record: one key names one value, rule 21; a
/// pointer's only at its newest row). Its records so come in key order, which is the copy's
/// index order: its payloads are laid out in that order too, so payloads and index are one
/// order and both are streamed. It holds its cursors and a heap of them ([`CURSOR_BYTES`] an
/// input) and what it keeps by ([`Keep`]); the retained input locations drive both writes.
struct Merge {
    keep: Keep,
    namespace: Namespace,
    cursors: CapVec<Cursor>,
    /// The cursors with entries left, a binary min-heap by (the key at the cursor, its index).
    heap: CapVec<u32>,
    /// The key last kept: a later input's value of it is a duplicate.
    last: Option<ContentId>,
    /// The entries this walk let go of (dead, or a pointer's older value).
    dropped: u64,
}

impl<'a> DropWith<blaze_own::Alloc<'a>> for Merge {
    #[blaze::consumes]
    fn drop_with(self, alloc: blaze_own::Alloc<'a>) {
        self.cursors.drop_with(alloc);
        self.heap.drop_with(alloc);
    }
}

impl Merge {
    fn key_at<'m>(&self, maps: &'m [Verified], cursor: u32) -> Result<&'m [u8], StoreError> {
        let cursor = self.cursors.get(cursor.widen_to::<usize>()).ok_or(StoreError::Other { what: "missing merge cursor" })?;
        let run = maps.get(cursor.map.widen_to::<usize>()).ok_or(StoreError::Other { what: "missing merge mapping" })?.run();
        cursor.next.widen_to::<usize>().checked_mul(ENTRY)
            .and_then(|at| run.get(at..)).and_then(|tail| tail.get(..32))
            .ok_or(StoreError::Other { what: "missing merge key" })
    }

    fn before(&self, maps: &[Verified], a: u32, b: u32) -> Result<bool, StoreError> {
        Ok((self.key_at(maps, a)?, a) < (self.key_at(maps, b)?, b))
    }

    fn sift_down(&mut self, maps: &[Verified], mut at: usize) -> Result<(), StoreError> {
        loop {
            let mut least = at;
            for child in [2 * at + 1, 2 * at + 2] {
                if let Some(&candidate) = self.heap.get(child) {
                    let &current = self.heap.get(least).ok_or(StoreError::Other { what: "invalid merge heap" })?;
                    if self.before(maps, candidate, current)? {
                        least = child;
                    }
                }
            }
            if least == at {
                return Ok(());
            }
            self.heap.swap(at, least);
            at = least;
        }
    }

    /// Start the one walk of the input runs.
    fn start(&mut self, maps: &[Verified]) -> Result<(), StoreError> using alloc: blaze_own::Alloc<'_> {
        for (i, cursor) in self.cursors.iter().enumerate() {
            let mapped = maps.get(cursor.map.widen_to::<usize>()).ok_or(StoreError::Other { what: "missing merge mapping" })?;
            if mapped.seg().count > 0 {
                self.heap.push(u32::from_usize(i).ok_or(StoreError::Other { what: "too many merge cursors" })?);
            }
        }
        for at in (0..self.heap.len() / 2).rev() {
            self.sift_down(maps, at)?;
        }
        Ok(())
    }

    /// The next record the copy keeps, in key order: its input's mapping and its entry there;
    /// `None` once every input is walked. O(log k) a record, nothing allocated.
    fn next<A: Allocator + Clone>(&mut self, store: &Plain<A>) -> Result<Option<(Location, Entry)>, StoreError> {
        let maps = &store.maps;
        while let Some(&top) = self.heap.first() {
            let slot = self.cursors.get_mut(top.widen_to::<usize>()).ok_or(StoreError::Other { what: "invalid merge heap cursor" })?;
            let cursor = *slot;
            let location = Location { map: cursor.map, row: cursor.next };
            // A proved segment's entry: read, not checked (decision 18).
            let (entry, count) = location.entry_and_count(maps)?;
            slot.next = cursor.next.checked_add(1).ok_or(StoreError::Other { what: "merge row overflow" })?;
            if slot.next == count {
                self.heap.remove_swap(0);
            }
            self.sift_down(maps, 0)?;
            if !self.keep.keeps(&entry.key, cursor.young, cursor.leased) {
                self.dropped += 1;
                continue;
            }
            // A pointer keeps only its newest value: the one in the newest row holding its
            // name (in this slice or after it); an older value is let go.
            let newest = !ReservedTag::Pointer.is(entry.tag) || store.newest_mapped(self.namespace, &Key(entry.key)).is_some_and(|(at, _)| at == cursor.map.widen_to::<usize>());
            if !newest {
                self.dropped += 1;
                continue;
            }
            if self.last == Some(entry.key) {
                continue;
            }
            self.last = Some(entry.key);
            return Ok(Some((location, entry)));
        }
        Ok(None)
    }
}

/// The BLAKE3 domain of a streamed copy's temporary file's id.
const MERGE_TEMP_DOMAIN: &str = "blaze plain store merge temporary 1";

/// Bounded-window streamer that re-materializes an unlinked `already_named` segment directly
/// from its still-valid open mapping `self.maps[map]` into a temporary segment file.
struct MapCopyStream {
    map: usize,
    at: u64,
    len: u64,
    piece_bytes: usize,
    asked: u32,
    flying: u32,
}

/// A segment being written, before its flip.
struct Writing<A: Allocator + Clone> {
    /// Its row. A streamed copy's, while it streams, has no digest (zero) and so no id yet:
    /// [`Plain::named_copy`] makes its row once the stream sealed it.
    seg: Segment,
    /// The temporary file being written, or the canonical file for an already named segment.
    file: FileName,
    /// Canonical destination for the flip to install after the barrier, under its lock.
    rename_to: Option<FileName>,
    /// The writes at offsets, laid out by [`Plain::commit`] (a streamed copy's: its header),
    /// each moved into its effect.
    pieces: Vec<(u64, Vec<u8>), A>,
    /// The writes in flight.
    left: u32,
    /// A compaction's copy, streamed from the inputs' mappings after `pieces`: `None` for a
    /// commit's segment, whose payloads are its own batches'.
    stream: Option<Stream<A>>,
    /// A commit's segment streamed through a bounded [`COMMIT_PIECES_IN_FLIGHT`] window from
    /// `(Plain::sealed, batches, records)` without copying all payloads upfront.
    commit: Option<CommitStream<A>>,
    /// An `already_named` segment re-materialized through a bounded [`COMMIT_PIECES_IN_FLIGHT`]
    /// window from its open mapping in `Plain::maps` after concurrent compaction unlinked it.
    map_copy: Option<MapCopyStream>,
}

/// One record of a streamed copy: where its payload lies in a mapping of this process.
#[derive(Clone, Copy)]
struct Pick {
    /// The index into `Plain::maps` (its [`Cursor::map`]).
    map: u32,
    len: u32,
    /// Destination length, including any new envelope tail.
    out: u32,
    /// The payload's offset in that file.
    from: u64,
}

/// Which part of a streamed copy its next writes are.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Leg {
    /// Its payloads, from [`HEADER`] to `index_at`, a chunk at a time, as the merge walks.
    Payloads,
    /// Its index, from `index_at`, a chunk at a time, as the merge walks again.
    Index,
    /// Its footer asked: its digest, and so its name, known.
    Sealed,
}

/// Fixed power-of-two BLAKE3 Merkle stripe width for streamed compaction segments (`64 KiB`).
/// Each `2 MiB` payload chunk or `1 MiB` index chunk splits into 32 / 16 aligned subtrees hashed
/// in parallel across [`Par`], yielding the exact bit-for-bit same BLAKE3 digest as serial hashing.
const STREAM_STRIPE_CHUNKS: u64 = 64;
const STREAM_STRIPE_BYTES: usize = 64 * blaze_ids::b3::CHUNK_LEN;

/// Streaming parallel BLAKE3 hasher for [`Stream`] using aligned power-of-two subtrees
/// ([`blaze_ids::b3::SubtreeHasher`] + [`blaze_ids::b3::finalize_subtrees_from_context_key`]).
///
/// Invariant: once at least one byte has been fed, `active` is `Some(h)` with
/// `1 <= active_bytes <= STREAM_STRIPE_BYTES`. A full stripe in `active` is flushed to `full_cvs`
/// only when at least one subsequent byte arrives, so inputs `<= 64 KiB` finalize via
/// `SubtreeHasher::finalize_root` and inputs `> 64 KiB` always have `full_cvs.len() >= 1` plus a
/// non-empty `tail_cv` (`>= 2` subtrees), satisfying `finalize_subtrees_from_context_key` for every
/// byte length.
struct StreamHasher<A: Allocator + Clone> {
    key: blaze_ids::b3::ContextKey,
    alloc: A,
    full_cvs: CapVec<[u32; 8]>,
    active: Option<blaze_ids::b3::SubtreeHasher>,
    active_bytes: usize,
}

impl<A: Allocator + Clone> Drop for StreamHasher<A> {
    fn drop(&mut self) {
        let owner = Erased::new(&self.alloc);
        replace_linear(&mut self.full_cvs, CapVec::new()).drop_with(owner.handle());
    }
}

impl<A: Allocator + Clone> StreamHasher<A> {
    fn new_in(domain: &'static str, alloc: A) -> StreamHasher<A> {
        StreamHasher {
            key: blaze_ids::b3::context_key(domain),
            alloc,
            full_cvs: CapVec::new(),
            active: None,
            active_bytes: 0,
        }
    }

    fn update_par<P: Par>(&mut self, mut bytes: &[u8], par: &P, alloc: &A) {
        if bytes.is_empty() {
            return;
        }
        let owner = Erased::new(&self.alloc);
        if let Some(active) = self.active.as_mut() {
            if self.active_bytes < STREAM_STRIPE_BYTES {
                let space = STREAM_STRIPE_BYTES - self.active_bytes;
                let take = bytes.len().min(space);
                if let Some(head) = bytes.get(..take) {
                    active.update(head);
                }
                self.active_bytes = self.active_bytes.saturating_add(take);
                bytes = bytes.get(take..).unwrap_or(&[]);
            }
            if bytes.is_empty() {
                return;
            }
            // The remaining input proves the active stripe was filled above.
            if let Some(done) = self.active.take() {
                with (alloc = owner.handle()) { self.full_cvs.push(done.finalize_non_root()); }
            }
            self.active_bytes = 0;
        }
        let full_stripes = (bytes.len() - 1) / STREAM_STRIPE_BYTES;
        if full_stripes > 0 {
            let base_chunk = self.full_cvs.len().widen_to::<u64>().saturating_mul(STREAM_STRIPE_CHUNKS);
            let key = self.key;
            if par.workers() > 1 && full_stripes >= 2 {
                let cvs = par.map_range(full_stripes, 1, alloc, |stripe, _hi| {
                    let off = stripe.saturating_mul(STREAM_STRIPE_BYTES);
                    let start_chunk = base_chunk.saturating_add(stripe.widen_to::<u64>().saturating_mul(STREAM_STRIPE_CHUNKS));
                    let mut hasher = blaze_ids::b3::SubtreeHasher::new_from_context_key(&key, start_chunk);
                    if let Some(slice) = bytes.get(off..off.saturating_add(STREAM_STRIPE_BYTES)) {
                        hasher.update(slice);
                    }
                    hasher.finalize_non_root()
                });
                with (alloc = owner.handle()) { self.full_cvs.extend_from_slice(cvs.as_slice()); }
            } else {
                with (alloc = owner.handle()) { self.full_cvs.reserve(full_stripes); }
                for stripe in 0..full_stripes {
                    let off = stripe.saturating_mul(STREAM_STRIPE_BYTES);
                    let start_chunk = base_chunk.saturating_add(stripe.widen_to::<u64>().saturating_mul(STREAM_STRIPE_CHUNKS));
                    let mut hasher = blaze_ids::b3::SubtreeHasher::new_from_context_key(&key, start_chunk);
                    if let Some(slice) = bytes.get(off..off.saturating_add(STREAM_STRIPE_BYTES)) {
                        hasher.update(slice);
                    }
                    with (alloc = owner.handle()) { self.full_cvs.push(hasher.finalize_non_root()); }
                }
            }
            bytes = bytes.get(full_stripes.saturating_mul(STREAM_STRIPE_BYTES)..).unwrap_or(&[]);
        }
        // (len - 1) / STREAM_STRIPE_BYTES always leaves a nonempty final stripe.
        let start_chunk = self.full_cvs.len().widen_to::<u64>().saturating_mul(STREAM_STRIPE_CHUNKS);
        let mut hasher = blaze_ids::b3::SubtreeHasher::new_from_context_key(&self.key, start_chunk);
        hasher.update(bytes);
        self.active_bytes = bytes.len();
        self.active = Some(hasher);
    }

    fn finish(&mut self) -> ContentId {
        let out = match (self.full_cvs.is_empty(), self.active.take()) {
            (true, None) => ContentId(blaze_ids::b3::finalize_subtrees_from_context_key(
                &self.key,
                STREAM_STRIPE_CHUNKS,
                &[],
                None,
            )),
            (true, Some(active)) => ContentId(active.finalize_root()),
            (false, active) => {
                let tail = active.map(|h| h.finalize_non_root());
                ContentId(blaze_ids::b3::finalize_subtrees_from_context_key(
                    &self.key,
                    STREAM_STRIPE_CHUNKS,
                    self.full_cvs.as_slice(),
                    tail,
                ))
            }
        };
        self.full_cvs.clear();
        self.active_bytes = 0;
        out
    }
}

#[cfg(test)]
pub(crate) fn stream_hasher_digest_par<P: Par, A: Allocator + Clone>(
    domain: &'static str,
    chunks: &[&[u8]],
    par: &P,
    alloc: A,
) -> ContentId {
    let mut hasher = StreamHasher::new_in(domain, alloc.clone());
    for chunk in chunks {
        hasher.update_par(chunk, par, &alloc);
    }
    hasher.finish()
}

/// A compaction's copy being streamed into its temporary file ([`Plain::stream_segment`]).
/// What it holds at once is one eight-byte input location per survivor and the chunks in flight, at most
/// [`MERGE_BUFFER`] of records and one [`INDEX_CHUNK`] of index: [`merge_holds_most`]; and its
/// fixed state, the parallel subtree digest hasher among it.
struct Stream<A: Allocator + Clone> {
    copied: Copied<A>,
    /// Locations whose payloads have been started.
    picked: usize,
    /// The digest of every byte asked so far, in the file's order ([`format::seal_parts`]'s:
    /// the header, the payloads, the index, the footer's head), hashed in parallel stripes.
    hasher: StreamHasher<A>,
    leg: Leg,
    /// The record the next payload chunk goes on with, and how far into its padded span.
    current: Option<(Pick, u64)>,
    /// Where the next write starts.
    at: u64,
    /// The index leg: where the next entry's payload lies in the copy.
    placed: u64,
    /// The index leg's entries asked.
    indexed: u32,
    /// The most bytes one payload chunk takes: `MERGE_BUFFER / MERGE_CHUNKS_IN_FLIGHT`.
    chunk: u64,
    /// The most entries one index chunk takes: `INDEX_CHUNK / ENTRY`.
    index_entries: u32,
    /// Payload chunks asked (each its effect's tag index past the header's), and in flight.
    asked: u32,
    flying: u32,
    /// Index chunks asked, and whether one is in flight (the next is built only once it
    /// completed: one chunk of index alive).
    index_asked: u32,
    index_flying: bool,
    /// Per-segment Ribbon filter populated while streaming the index leg.
    sidecar: Option<SidecarBuilder>,
    /// What its footer says, once sealed.
    sealed: Option<format::Described>,
}

impl<A: Allocator + Clone> Stream<A> {
    /// The next payload chunk: its offset and its bytes (the process heap: the effect owns
    /// them), copied in place from the proved mappings of `store` as the merge meets each
    /// record, each padded to [`ALIGN`], and hashed across `par`; `None` once every payload byte
    /// was asked.
    fn next_chunk<P: Par>(&mut self, store: &Plain<A>, par: &P) -> Result<Option<(u64, Vec<u8>)>, StoreError> {
        if self.at == self.copied.index_at {
            return Ok(None);
        }
        let invalid = || StoreError::Other { what: "invalid merge chunk range" };
        let take = self.copied.index_at.checked_sub(self.at).ok_or_else(invalid)?.min(self.chunk);
        if take == 0 || take > (usize::MAX >> 1).widen_to::<u64>() {
            return Err(StoreError::Other { what: "merge chunk length is zero or exceeds address space" });
        }
        let capacity = take.saturate::<usize>();
        let mut bytes = Vec::with_capacity_in(capacity, Global);
        while bytes.len().widen_to::<u64>() < take {
            let (pick, within) = match self.current.take() {
                Some(it) => it,
                None => {
                    let location = *self.copied.locations.get(self.picked).ok_or(StoreError::Other { what: "missing merge location" })?;
                    self.picked += 1;
                    let (entry, _) = location.entry_and_count(&store.maps)?;
                    let out = copied_len(&self.copied.extents, self.picked - 1, entry)?;
                    (Pick { map: location.map, len: entry.len.min(out), out, from: entry.at }, 0)
                }
            };
            let span = aligned(u64::from(pick.out));
            let step = (span - within).min(take - bytes.len().widen_to::<u64>());
            let real = u64::from(pick.len).min(within + step).saturating_sub(within);
            if real > 0 {
                let Ok(from) = usize::try_from(pick.from.checked_add(within).ok_or_else(invalid)?) else {
                    return Err(StoreError::Other { what: "merge payload offset exceeds address space" });
                };
                // real <= step <= take, checked against the addressable slice limit above.
                let real_len = real.saturate::<usize>();
                let payload = store.maps.get(pick.map.widen_to::<usize>())
                    .and_then(|map| map.bytes().get(from..)).and_then(|tail| tail.get(..real_len))
                    .ok_or(StoreError::Other { what: "missing merge payload" })?;
                bytes.extend_from_slice(payload);
            }
            bytes.resize(bytes.len() + (step - real).saturate::<usize>(), 0);
            if within + step < span {
                self.current = Some((pick, within + step));
            }
        }
        self.hasher.update_par(&bytes, par, &store.alloc);
        let at = self.at;
        self.at += take;
        self.asked += 1;
        Ok(Some((at, bytes)))
    }

    /// The next index chunk: its offset and at most `index_entries` entries (every one left,
    /// `whole`, under [`Plant::MergeWholeIndex`]), each placing its payload where the payload
    /// leg laid it, retaining its CRC unless the envelope tail changed, hashed across
    /// `par`; `None` once every entry was asked.
    fn next_index<P: Par>(&mut self, store: &Plain<A>, whole: bool, par: &P) -> Result<Option<(u64, Vec<u8>)>, StoreError> {
        let left = self.copied.count - self.indexed;
        if left == 0 {
            return Ok(None);
        }
        let fit = if whole { left } else { left.min(self.index_entries) };
        let capacity = fit.widen_to::<usize>().checked_mul(ENTRY)
            .filter(|&len| len <= (usize::MAX >> 1))
            .ok_or(StoreError::Other { what: "merge index chunk too large" })?;
        let mut bytes = Vec::with_capacity_in(capacity, Global);
        for row in self.indexed..self.indexed + fit {
            let location = *self.copied.locations.get(row.widen_to::<usize>()).ok_or(StoreError::Other { what: "missing merge index location" })?;
            let (entry, _) = location.entry_and_count(&store.maps)?;
            let len = copied_len(&self.copied.extents, row.widen_to::<usize>(), entry)?;
            let crc = if len > entry.len {
                const ZEROS: [u8; EXTENT_ENVELOPE_HEAD_LEN + HEADER] = [0; EXTENT_ENVELOPE_HEAD_LEN + HEADER];
                crc32c::extend(entry.crc, ZEROS.get(..(len - entry.len).widen_to::<usize>()).ok_or(StoreError::Other { what: "invalid extent padding" })?)
            } else if len < entry.len {
                let record = store.maps.get(location.map.widen_to::<usize>()).ok_or(StoreError::Other { what: "missing merge mapping" })?.payload(&entry);
                record_crc(&entry.key, entry.tag, record.get(..len.widen_to::<usize>()).ok_or(StoreError::Other { what: "truncated merge payload" })?)
            } else {
                entry.crc
            };
            if let Some(sidecar) = &mut self.sidecar {
                sidecar.insert(&entry.key.0);
            }
            Entry { at: self.placed, len, crc, ..entry }.encode_into(&mut bytes);
            self.placed = aligned(self.placed + u64::from(len));
        }
        self.hasher.update_par(&bytes, par, &store.alloc);
        let at = self.at;
        self.at += bytes.len().widen_to::<u64>();
        self.indexed += fit;
        self.index_asked += 1;
        Ok(Some((at, bytes)))
    }

    /// The footer, its digest of every byte before it: the copy sealed, its row known.
    fn seal(&mut self, alloc: &A) -> Result<(u64, Vec<u8>), StoreError> {
        let Copied { namespace, temperature, count, index_at, .. } = self.copied;
        if index_at.checked_add(u64::from(count) * ENTRY.widen_to::<u64>()) != Some(self.at) || self.placed != index_at {
            return Err(StoreError::Other { what: "merge index does not follow its payloads" });
        }
        let foot = format::footer_head(temperature, count, index_at);
        self.hasher.update_par(&foot, &Serial, alloc);
        let digest: ContentId = self.hasher.finish();
        let mut footer = Vec::with_capacity_in(FOOTER, Global);
        footer.extend_from_slice(&format::footer(foot, digest));
        self.sealed = Some(format::Described { namespace, count, index_at, digest });
        self.leg = Leg::Sealed;
        Ok((self.at, footer))
    }
}

/// The proof a written segment reaches its flip with (states.md item 21).
mod proof {
    use core::alloc::Allocator;

    use super::Writing;

    /// A segment every piece of which was written, and, in a durable store, whose sync
    /// completed: what [`super::Plain::segment_written`] takes, so no path hands a flip a
    /// durable store's segment before its sync. Made by [`Synced::by_sync`] at the sync's
    /// completion, by [`Synced::not_durable`] at the last write's when the store syncs nothing,
    /// by [`Synced::already_named`] for bytes a row names already (with `written == false`, so
    /// the flip lock verifies the file still exists on disk before naming it), and by
    /// [`Synced::for_a_plant`] for a planted control alone.
    pub(super) struct Synced<A: Allocator + Clone> {
        writing: Writing<A>,
        written: bool,
    }

    impl<A: Allocator + Clone> Synced<A> {
        /// The segment's sync completed (its failure was taken first).
        pub(super) fn by_sync(writing: Writing<A>) -> Synced<A> {
            Synced { writing, written: true }
        }

        /// Bytes a row of this generation names already, under this name, so nothing is
        /// written: the row's own write was synced before the flip that named it. Marked
        /// `written == false` so the flip lock checks `m.segments`/`m.retired` and materializes
        /// from `Plain::maps` if concurrent compaction already unlinked the file.
        pub(super) fn already_named(writing: Writing<A>) -> Result<Synced<A>, super::StoreError> {
            if !writing.pieces.is_empty() || writing.left != 0 || writing.stream.is_some()
                || writing.commit.is_some() || writing.map_copy.is_some() || writing.rename_to.is_some()
            {
                return Err(super::StoreError::Unfinished { what: "named segment still has pending writes" });
            }
            Ok(Synced { writing, written: false })
        }

        /// Every piece is written and the store is not durable: no sync is owed unless `writing`
        /// stages a rename onto a canonical `seg-<id>` (`rename_to.is_some()`), which MUST always
        /// barrier its temporary file before renaming so a power cut cannot persist the replacement
        /// name without its data and corrupt a segment still named by a prior durable manifest.
        pub(super) fn not_durable(writing: Writing<A>, durable: bool) -> Result<Synced<A>, Writing<A>> {
            if durable || writing.rename_to.is_some() { Err(writing) } else { Ok(Synced { writing, written: true }) }
        }

        /// A planted control's segment, handed on before (or without) its sync: reached only
        /// when [`super::Plain::plant`] names one, which is never outside tests.
        pub(super) fn for_a_plant(writing: Writing<A>) -> Synced<A> {
            Synced { writing, written: true }
        }

        pub(super) fn writing(&self) -> &Writing<A> {
            &self.writing
        }

        pub(super) fn writing_mut(&mut self) -> &mut Writing<A> {
            &mut self.writing
        }

        pub(super) fn into_ready(self) -> (Writing<A>, bool) {
            (self.writing, self.written)
        }
    }
}
use proof::Synced;

/// What a flip adds to the generation it builds on.
enum Change<A: Allocator + Clone> {
    Commit { scope: CommitScope, segs: Vec<ReadySegment, A>, started_ns: u64, roots: Vec<RootEdit, A> },
    /// Only what an open found (segments checked or lost): [`Plain::pending_stamps`].
    Stamp,
    Compact { seg: Option<Segment>, staged: Option<FileName>, candidates: Vec<u64, A>, orphans: Vec<(u64, bool), A>, evict: Option<EvictPlan<A>>, mode: SliceMode, stats: Sliced },
    /// Segments fetched from a source, written here: named here and published.
    Adopt { segs: Vec<(Segment, Option<FileName>), A> },
    /// Segments pushed to a shared bucket.
    Publish { ids: Vec<u64, A> },
    /// The exit tail sealed (store-next.md): each `(id, generation added)` had a barrier
    /// complete on its file before this flip was asked. A row is sealed only while it is still
    /// that one (named here, with that generation): a file removed and written again since
    /// is another's bytes, and stays for the next seal.
    Seal { ids: Vec<(u64, u64), A> },
}

impl<A: Allocator + Clone> Change<A> {
    /// Only terminal outcomes relinquish the files carried across a flip retry.
    fn discard_staged(&mut self, unused: &mut CapVec<FileName>) using alloc: blaze_own::Alloc<'_> {
        match self {
            Change::Commit { segs, .. } => unused.extend_from_iter(segs.iter_mut().filter_map(|item| item.staged.take())),
            Change::Adopt { segs } => unused.extend_from_iter(segs.iter_mut().filter_map(|(_, staged)| staged.take())),
            Change::Compact { staged, seg, .. } => {
                if let Some(temp) = staged.take() {
                    unused.push(temp);
                    // No canonical copy was installed, hence no orphan to retire.
                    *seg = None;
                }
            }
            Change::Stamp | Change::Publish { .. } | Change::Seal { .. } => {}
        }
    }
}

/// The generation a flip builds on, read under the lock.
struct Base {
    /// The slot the new generation's number and log follow, `None` when nothing was ever
    /// committed.
    slot: Option<Slot>,
    chain: Option<Chain>,
    manifest: Manifest,
}

/// A delta remains private until the slot lands. A rebase also needs the newer
/// disk view when conflict checks must still see the writer's original snapshot.
enum PendingManifest {
    Full(Manifest),
    Delta(ManifestDelta),
}

/// Compact `ribbon` sidecar written to a unique temp file OUTSIDE the exclusive `flip` lock
/// (`Phase::StagingSidecar`), ready for an O(1) atomic `Effect::RenameUnsynced` inside the lock
/// when `base.manifest.generation` still equals `base_gen`.
struct StagedSidecar {
    file: FileName,
    base_gen: u64,
    len: u64,
}

/// These queues survive lock and IO completions. Keep their allocator separate
/// from the change and manifest, which move out of the flip independently.
struct FlipFiles<A: Allocator> {
    alloc: A,
    removals: CapVec<FileName>,
    installing: CapVec<(FileName, FileName)>,
    /// Ordered copies superseded by a sealed inode, or discarded by an aborted slice.
    unused_staged: CapVec<FileName>,
}

impl<A: Allocator> Drop for FlipFiles<A> {
    fn drop(&mut self) {
        let storage = Erased::new(&self.alloc);
        replace_linear(&mut self.removals, CapVec::new()).drop_with(storage.handle());
        replace_linear(&mut self.installing, CapVec::new()).drop_with(storage.handle());
        replace_linear(&mut self.unused_staged, CapVec::new()).drop_with(storage.handle());
    }
}

const MAP_SERIAL_LIMIT: u64 = 1u64 << 32;
const MAP_TAGS_EXHAUSTED: StoreError = StoreError::Other { what: "map tag space exhausted" };

/// A delayed completion can outlive its row. Never reuse a MAP serial,
/// even after retirement. The extra counter bit represents exhaustion.
struct MapRequests<A: Allocator + Clone> {
    next: u64,
    live: Map<u32, usize, BuildKeyHasher, A>,
}

impl<A: Allocator + Clone> MapRequests<A> {
    fn remaining(&self) -> u64 {
        MAP_SERIAL_LIMIT.saturating_sub(self.next)
    }

    fn reserve(&self, count: usize) -> Result<(), StoreError> {
        if count.widen_to::<u64>() > self.remaining() {
            return Err(MAP_TAGS_EXHAUSTED);
        }
        Ok(())
    }

    fn issue_map(&mut self, tags: u64, row: usize) -> Result<EffectTag, StoreError> {
        let serial = u32::try_from(self.next).map_err(|_| MAP_TAGS_EXHAUSTED)?;
        self.next += 1;
        self.live.insert(serial, row);
        Ok(tag_of(tags, MAP, serial))
    }

    fn consume_map(&mut self, raw: u32, done: &Done) -> Option<usize> {
        if done.kind() != DoneKind::Mapped && !matches!(done, Done::Failed(..)) {
            return None;
        }
        self.live.remove(&raw)
    }
}

/// Never reuse a segment tag, even when compaction replaces a manifest row. The low word
/// carries an issue serial and a piece class for write-window accounting.
/// Keep the logical index only while the request is in flight.
struct SegmentRequests<A: Allocator + Clone> {
    next: u32,
    live: Map<u64, (u32, DoneKind), BuildKeyHasher, A>,
}

impl<A: Allocator + Clone> SegmentRequests<A> {
    fn issue(&mut self, tags: u64, op: u8, index: u32) -> Result<EffectTag, StoreError> {
        if self.next >= INDEX_PIECE {
            return Err(StoreError::Other { what: "segment tag space exhausted" });
        }
        let class = if op != SEG_PIECE {
            0
        } else if index == 0 || index == FOOTER_PIECE {
            2 * INDEX_PIECE
        } else if index >= INDEX_PIECE {
            INDEX_PIECE
        } else {
            0
        };
        let raw = class | self.next;
        self.next += 1;
        let success = match op {
            SEG_TRUNCATE => DoneKind::Truncated,
            SEG_PIECE => DoneKind::Written,
            SEG_RENAME => DoneKind::Renamed,
            SEG_UNWRITE => DoneKind::Removed,
            SEG_SYNC | STAGE_BARRIER | BARRIER => DoneKind::Ordered,
            FOOTER_READ => DoneKind::Read,
            STAGE_MAP | SEAL_MAP => DoneKind::Mapped,
            SEAL_SYNC => DoneKind::Synced,
            _unknown_op => return Err(StoreError::Other { what: "unknown segment request" }),
        };
        self.live.insert(tag_of(0, op, raw).0, (index, success));
        Ok(tag_of(tags, op, raw))
    }

    fn consume(&mut self, op: u8, raw: u32, done: &Done) -> Option<u32> {
        let key = tag_of(0, op, raw).0;
        let &(_, success) = self.live.get(&key)?;
        if done.kind() != success && !matches!(done, Done::Failed(..)) {
            return None;
        }
        self.live.remove(&key).map(|(index, _)| index)
    }
}

/// Only the owner of a live bit may discharge its removal.
struct Outstanding<A: Allocator> {
    live: Vec<bool, A>,
    left: usize,
}

impl<A: Allocator> Outstanding<A> {
    fn new(count: usize, alloc: A) -> Self {
        let mut live = Vec::with_capacity_in(count, alloc);
        live.resize(count, true);
        Self { live, left: count }
    }

    fn consume(&mut self, index: u32) -> bool {
        let Some(bit) = self.live.get_mut(index.widen_to::<usize>()) else { return false };
        if !core::mem::take(bit) {
            return false;
        }
        self.left -= 1;
        true
    }
}

enum SlotStep {
    CacheTag,
    Blank,
    Publish,
}

enum FlipStage<A: Allocator> {
    Staging,
    Locking,
    Waiting,
    Early(Outstanding<A>),
    Installing,
    Truncating,
    WritingLog,
    OrderingLog,
    WritingExtent { append: bool },
    OrderingExtent,
    SyncingDirectory,
    WritingSidecar,
    OrderingSidecar,
    WritingSlot(SlotStep),
    AwaitingHeadSync,
    Retiring(Outstanding<A>),
    AwaitingUnlock,
}

/// The two legal ways past the publication fence.
#[derive(Clone, Copy)]
enum Publication {
    HeadSynced,
    NonDurable,
}

struct Flip<A: Allocator + Clone> {
    durability: CommitDurability,
    change: Change<A>,
    waits: u32,
    /// The sum of this flip's lock-wait steps so far ([`lock_step`]), kept as it goes so the
    /// bound's check is one comparison, not a sum over every earlier ask.
    waited_ns: u64,
    next: Option<(Slot, Chain, PendingManifest)>,
    /// The head file did not exist: the first flip writes it whole.
    fresh: bool,
    new_log: bool,
    log: FileName,
    /// The process heap: moved whole into the log's append (blaze-core's effect owns it).
    manifest_bytes: Vec<u8>,
    files: FlipFiles<A>,
    /// The commit was refused under the lock, or the compaction aborted: unlock and stop.
    refused: Option<StoreError>,
    aborted: bool,
    /// The commit found a record its roots reuse swept since: not flipped; unlock, write
    /// what `carrying` lists into a segment of the commit's own, and flip again.
    carry: bool,
    /// A touched segment was replaced in `m.segments` (e.g. by a concurrent tier merge) and `m`
    /// names local segments this process has not mapped yet: unlock, map those newly landed
    /// segments without touching `self.manifest`, and retry the flip before entering `carry()`
    /// so live merged records (including `ReservedTag::Pointer`) never spuriously `SweptUnder`.
    carry_probe_retry: bool,
    /// A concurrent budget eviction removed a segment this lazy commit had not yet mapped:
    /// unlock, map all remaining segments of `self.manifest`, and retry the flip so
    /// [`Plain::recheck_roots_against_manifest`] sees and carries every swept record.
    map_all_retry: bool,
    /// A concurrent writer updated an indexed root that this commit edits via
    /// [`Plain::root_through_union`]: unlock, refresh to `refreshed`, map any delta segments,
    /// union the concurrent root's indexes with our delta, and retry the flip.
    union_retry: bool,
    /// An `already_named` segment in this commit was retired and unlinked on disk since this
    /// process opened: unlock, materialize its bytes from `Plain::maps` via temp+rename, and
    /// retry the flip.
    materialize: bool,
    stage: FlipStage<A>,
    deferred: Option<Effect>,
    retire_error: Option<StoreError>,
    /// Staged compact `ribbon` temp file written OUTSIDE the exclusive `flip` lock. Consumed by
    /// `Effect::RenameUnsynced` under the lock when `base.manifest.generation == base_gen`, or
    /// unlinked via `SIDECAR_CLEANUP` after unlock on conflict, abort, refusal, carry, or error.
    sidecar_staged: Option<StagedSidecar>,
    /// Optional directory and Ribbon writes under the flip lock before `SLOT_WRITE`.
    /// Neither acceleration is required to publish the manifest.
    extent_effect: Option<Effect>,
    sidecar_effect: Option<Effect>,
    sidecar_delta: SidecarDelta,
    live_pending: usize,
    single_append: Option<Vec<u8>>,
    /// `(replaced, written_bytes)` for `sidecar_effect`, cleared if `SIDECAR_WRITE` fails and applied
    /// to `SidecarIndex::mapped_bytes` when the flip commits.
    sidecar_written: Option<(bool, u64)>,
    /// Latest committed `(slot, manifest)` read under the flip lock when a compaction slice aborts
    /// due to a concurrent commit, so [`Plain::flipped`] refreshes in-place while preserving all
    /// existing `mmap`s and `ReachCache`.
    refreshed: Option<Base>,
}

impl<A: Allocator + Clone> Flip<A> {
    /// Even an I/O failure must name an active request. Its handler decides whether
    /// the failure is fatal or only invalidates optional acceleration data.
    fn accepts(&self, op: u8, index: u32, done: &Done) -> bool {
        let failure = matches!(done, Done::Failed(..));
        let ordered = matches!(done, Done::Ordered);
        let written = matches!(done, Done::Written);
        let (asked, success) = match &self.stage {
            FlipStage::Staging => ((SIDECAR_STAGE, 0), written),
            FlipStage::Locking => ((LOCK, self.waits), matches!(done, Done::Locked | Done::Contended)),
            FlipStage::Waiting => ((LOCK_WAIT, self.waits), matches!(done, Done::Fired)),
            FlipStage::Early(pending) | FlipStage::Retiring(pending) => {
                let expected = if matches!(self.stage, FlipStage::Early(..)) { REMOVE } else { RETIRE_FILE };
                return op == expected && (failure || matches!(done, Done::Removed))
                    && pending.live.get(index.widen_to::<usize>()) == Some(&true);
            }
            FlipStage::Installing => {
                let left = self.files.installing.len();
                ((INSTALL_SEGMENT, left.saturating_sub(1).saturate::<u32>()), matches!(done, Done::Renamed))
            }
            FlipStage::Truncating => ((LOG_TRUNCATE, 0), matches!(done, Done::Truncated)),
            FlipStage::WritingLog => ((LOG_WRITE, 0), written),
            FlipStage::OrderingLog => ((LOG_SYNC, 0), ordered),
            FlipStage::WritingExtent { append } => ((EXTENT_WRITE, 0), if *append { matches!(done, Done::Appended) } else { written }),
            FlipStage::OrderingExtent => ((EXTENT_WRITE, 1), ordered),
            FlipStage::SyncingDirectory => ((DIR_SYNC, 0), matches!(done, Done::Synced)),
            FlipStage::WritingSidecar => ((SIDECAR_WRITE, 0), self.sidecar_written.is_some_and(|(replaced, _)| {
                if replaced { matches!(done, Done::Renamed) } else { matches!(done, Done::Appended) }
            })),
            FlipStage::OrderingSidecar => ((SIDECAR_BARRIER, 0), ordered),
            FlipStage::WritingSlot(step) => ((SLOT_WRITE, match step {
                SlotStep::CacheTag => 1,
                SlotStep::Blank => 2,
                SlotStep::Publish => 0,
            }), written),
            FlipStage::AwaitingHeadSync => ((HEAD_SYNC, 0), matches!(done, Done::Synced)),
            FlipStage::AwaitingUnlock => ((UNLOCK, 0), matches!(done, Done::Unlocked)),
        };
        asked == (op, index) && (success || failure)
    }
}

/// Parked `Ctx::Open` resolution waiting for the parallel `SIDECAR_MAP` effect to settle.
struct OpenParked {
    base: Base,
    fell_back: bool,
}

struct CompactWork<A: Allocator + Clone> {
    orphans: Vec<(u64, bool), A>,
    now_ns: u64,
}

#[derive(Clone, Copy)]
enum MakeHeadStep {
    CacheTag,
    Truncate,
    Barrier,
    SyncDir,
}

enum Phase<A: Allocator + Clone> {
    New,
    /// A head read, at the open or for a flip.
    ReadHead(Ctx),
    /// A slot's manifest read: `slots[at]`, the other the fallback.
    ReadManifest { ctx: Ctx, slots: [Option<Slot>; 2], at: usize, fell_back: bool, replay: Option<Chain> },
    /// A manifest's read failed: the directory is listed to tell a log a power cut took (not
    /// there: the same as torn) from a read that failed (there: the error, by name). A failed
    /// read is never taken for a lost generation.
    CheckLog { ctx: Ctx, slots: [Option<Slot>; 2], at: usize, why: StoreError },
    /// The open has resolved its manifest and is waiting for the optional sidecar map.
    LoadingSidecar,
    /// The head was short of its length (never made, or made and not synced before a power
    /// cut): it is cut to [`HEAD_LEN`] and synced, then read again.
    MakeHead(MakeHeadStep),
    /// The open fell back: which files no generation names, and what their footers hold.
    Orphans,
    ReadingFooters,
    /// The raw tag index reserved for this compaction's directory listing.
    Listing(u32),
    /// Cross-check the batch count supplied by probes against the live request table.
    Mapping { left: u32, then: Then },
    /// The maps are in and some of an earlier boot failed: the directory is listed to tell a
    /// file a power cut took from one that failed to map.
    CheckMaps { then: Then },
    Ready,
    Writing(Box<Writing<A>>, Box<Why<A>>),
    /// The destination is in `synced`. Keep the source for cleanup until rename succeeds.
    Renaming { synced: Box<Synced<A>>, why: Box<Why<A>>, temp: FileName },
    /// A streamed copy's temporary file (`temp`) removed: its bytes are named already.
    Unwriting { writing: Box<Writing<A>>, why: Box<Why<A>>, temp: FileName },
    /// The segment's sync, before the flip.
    SyncingSegment(Box<Writing<A>>, Box<Why<A>>),
    MappingStaged(Box<Writing<A>>, Box<Why<A>>),
    OrderingStaged { change: Box<Change<A>, A> },
    Flipping(Box<Flip<A>>),
    /// [`Plain::seal`]'s maps and fences drain through `segment_requests` before the flip.
    Sealing { ids: Vec<(u64, u64), A> },
    Broken,
}

/// What comes after the maps of a new generation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Then {
    Open,
    /// The segments it wrote are [`Plain::committing`].
    Commit,
    Stamp,
    Compact(Sliced),
    /// An aborted compaction slice refreshed to the newest manifest in place: maps only delta
    /// segments added by the concurrent commit while keeping `stats.aborted == true`.
    CompactAborted(Sliced),
    /// One row a probe asked ([`Plain::find`]).
    Probe,
    /// Sidecar-matched rows for a foreground commit ([`Plain::map_for_commit`]): verified without
    /// setting `eager = true`.
    Targeted,
    /// Every row ([`Plain::map_all`]): whole after it.
    All,
    /// Whole map triggered after a lazy commit saw concurrent eviction under the flip lock:
    /// sets `eager = true` and immediately retries [`Plain::retry_commit`].
    RetryCommit,
    /// Delta map of newly landed segments from `m.segments` triggered when a commit's touched
    /// segment was retired (e.g. concurrent tier merge): probes whether the keys already live in
    /// the new segments before falling back to `carry()`.
    RetryCarryProbe,
    /// Refresh + map triggered after an indexed-root union commit saw a concurrent root update
    /// under the flip lock: reads the newer on-disk root, unions indexes, and retries the flip.
    RetryUnion,
}

/// Stable FIFO slots. Fenwick node i counts live slots in [i & (i + 1), i].
/// The next slot is live.len(). Replacements keep their slot and its weight.
struct RootPositions<A: Allocator> {
    live: Vec<usize, A>,
    retired_total: usize,
    names: Map<blaze_own::String<A>, usize, FixedState, A>,
    filters: Map<[u8; 32], (usize, blaze_own::BTreeSet<usize, A>), BuildKeyHasher, A>,
    dotted: blaze_own::BTreeMap<blaze_own::String<A>, usize, A>,
    expiries: blaze_own::BTreeSet<(u64, usize), A>,
    earliest: u64,
}

impl<A: Allocator + Clone> RootPositions<A> {
    fn new(alloc: A) -> Self {
        Self {
            live: Vec::new_in(alloc.clone()),
            retired_total: 0,
            names: Map::new(MapOpts { hasher: FixedState, alloc: alloc.clone(), capacity: None }),
            filters: Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: alloc.clone(), capacity: None }),
            dotted: blaze_own::BTreeMap::new_in(alloc.clone()),
            expiries: blaze_own::BTreeSet::new_in(alloc),
            earliest: NEVER,
        }
    }

    fn insert(&mut self, at: usize, root: &Root, sidecar: &SidecarIndex) {
        let alloc = self.expiries.allocator().clone();
        self.names.insert(blaze_own::String::from_str_in(&root.name, alloc.clone()), at);
        if root.name.contains('.') {
            self.dotted.insert(blaze_own::String::from_str_in(&root.name, alloc.clone()), at);
        }
        let filter = sidecar.root_digest(&root.key);
        let (first, aliases) = self.filters.entry(filter.0).or_insert_with(|| (at, blaze_own::BTreeSet::new_in(alloc)));
        if *first != at {
            aliases.insert(at);
        }
        if root.expires_ns != NEVER {
            self.expiries.insert((root.expires_ns, at));
            self.earliest = self.earliest.min(root.expires_ns);
        }
    }

    fn remove(&mut self, at: usize, root: &Root, sidecar: &SidecarIndex) {
        self.names.remove(root.name.as_str());
        if root.name.contains('.') {
            self.dotted.remove(root.name.as_str());
        }
        let filter = sidecar.root_digest(&root.key);
        if let Some((first, aliases)) = self.filters.get_mut(&filter.0) {
            if *first != at {
                aliases.remove(&at);
            } else if let Some(next) = aliases.pop_first() {
                *first = next;
            } else {
                self.filters.remove(&filter.0);
            }
        }
        if root.expires_ns != NEVER {
            self.expiries.remove(&(root.expires_ns, at));
            self.earliest = self.expiries.first().map_or(NEVER, |row| row.0);
        }
    }
}

/// The plain store's state machine: one per process (or per test actor). What it keeps is in
/// `alloc`, its caller's, handed to [`Plain::new`] (rule 75).
pub struct Plain<A: Allocator + Clone> {
    temperature: Option<format::Temperature>,
    alloc: A,
    cfg: PlainConfig<A>,
    #[cfg(test)]
    plant: Plant,
    /// A test's merge geometry ([`Tiers::planted`]); outside tests, [`Tiers::STORE`].
    #[cfg(test)]
    tiers: Tiers,
    /// A test's merge buffer; outside tests, [`MERGE_BUFFER`].
    #[cfg(test)]
    merge_buffer: u64,
    /// A test's index chunk; outside tests, [`INDEX_CHUNK`].
    #[cfg(test)]
    index_chunk: u64,
    /// A test's streamed commit piece cap; outside tests, [`COMMIT_PIECE_BYTES`].
    #[cfg(test)]
    commit_piece_bytes: usize,
    /// When true (set by `Driven`), `commit_records` uses bounded-window zero-copy streaming.
    stream_commits: bool,
    /// The most bytes a streamed copy built at once, its index chunk and its cursors: what the
    /// merge meter checks beside the writes in flight (tests).
    #[cfg(test)]
    merge_held_most: u64,
    head: FileName,
    flip: FileName,
    extents: ExtentDirectory<A>,
    pending_extents: CapVec<(Key, ExtentLoc)>,
    /// A producer's conflict check must survive a rebase and any carry retries.
    direct_extent: Option<(Key, ExtentLoc)>,
    /// Concurrent same-key candidates checked outside the flip lock for this
    /// admission. A changed segment digest always needs its own proof.
    direct_checks: Map<[u8; 32], bool, BuildKeyHasher, A>,
    pub(super) extent_reload: Option<usize>,
    sidecar_file: FileName,
    sidecar: SidecarIndex,
    pending_root_digests: PendingRoots,
    sidecar_loading: bool,
    open_parked: Option<OpenParked>,
    /// Framed Sidecar records built for segments and large indexed roots written by this process,
    /// awaiting flip.
    pending_sidecar: CapVec<(ContentId, SidecarRecord)>,
    /// Slots follow the ordered records through live-prefix partitioning and retention.
    pending_sidecar_slots: Map<[u8; 32], usize, BuildKeyHasher, Kept>,
    /// Optional probe-order hints for [`Plain::reused`]: old index keys replaced by this commit's
    /// root edits. Verified against live unexpired roots before probing, so hints can only speed
    /// up `reused` and never affect soundness.
    replaced_index_hints: CapVec<Key>,
    /// Most recently hit segment row index in `manifest.segments` (for zero-mmap locality).
    pub(super) last_hit: Option<usize>,
    /// Optional creation-generation locality hint for the current `Plain::find` call.
    pub(super) hint_gen: Option<u64>,
    phase: Phase<A>,
    /// The newest generation this process saw, and its manifest.
    slot: Option<Slot>,
    chain: Option<Chain>,
    #[cfg(test)]
    log_limit: u64,
    manifest: Manifest,
    root_positions: RootPositions<A>,
    /// Every segment this process mapped, each through its proof: kept mapped for the life of
    /// the process, never unmapped during a run (an unmap is a TLB shootdown on every core).
    maps: CapVec<Verified>,
    staged_segments: CapVec<StagedSegment>,
    /// The boot every proof here holds for.
    boot: Boot,
    /// Full checks made by this process, and reads (the per-read count stays zero).
    checks: core::cell::Cell<Checks>,
    #[cfg(test)]
    reverse_work: core::cell::Cell<usize>,
    #[cfg(test)]
    reverse_probes: core::cell::Cell<(usize, usize)>,
    sealed_index_probes: core::cell::Cell<SealedIndexProbes>,
    /// Each segment this process checked in full, in order: for the oracle, which fails on a
    /// segment checked twice in one boot.
    checked_ids: CapVec<u64>,
    /// Each segment of another boot this process proved by its sealed row, in order.
    sealed_ids: CapVec<u64>,
    /// The background pass's place ([`Plain::scrub_next`]); lost with the process, so a
    /// crash re-walks only the segment it was in.
    scrubbing: Option<ScrubAt>,
    by_id: Map<u64, usize, BuildKeyHasher, A>,
    /// File names already constructed for in-flight `Effect::Map` requests, indexed by manifest
    /// row so `on_map` reuses the `FileName` without re-formatting per segment.
    pending_map_files: CapVec<Option<FileName>>,
    /// Monotonic epoch bumped whenever non-compaction state changes may affect reachability.
    reach_epoch: u64,
    /// Cached root reachability & marginal byte accounting reused across compaction slices.
    reach_cache: Option<ReachCache>,
    /// This generation's local rows not lost, as indices into `manifest.segments`, in probe
    /// order (largest first, ties newest first: [`Plain::order_view`]). A row may be unmapped.
    pub(super) view: CapVec<usize>,
    /// Earlier-boot unsealed segments a probe mapped, length checked, not yet proved: each is
    /// checked whole at its first hit, or by [`Plain::map_all`] (probe.rs).
    unchecked: BTreeMap<u64, Unverified>,
    /// Whole: every row is mapped (and none parked) from now on, every later generation mapped
    /// as it is adopted: after [`Plain::map_all`] or [`Plain::open_whole`].
    eager: bool,
    /// The wall clock when the open read its generation: a map is asked within [`GRACE_NS`]
    /// of it (probe.rs, "THE GRACE").
    opened_ns: u64,
    /// What this process's gets probed, for `--stats`.
    probes: Probes,
    /// The store's own batches, one for each namespace of [`PlainConfig::writes`] in its order,
    /// behind [`Plain::put`]: read back by [`Plain::get`] until the commit that writes them
    /// completes.
    held: CapVec<Held>,
    /// Held batches being committed, still read by [`Plain::get`].
    sealed: CapVec<Held>,
    /// The segments the commit in flight wrote, for its [`Committed`].
    committing: Vec<u64, A>,
    roots_pending: Vec<RootEdit, A>,
    /// Fresh-shortcut roots (`RootEdit::EnsureFresh`) relied on by this process: do not trigger a
    /// commit on their own (`needs_commit`), but ride along on any commit flip so concurrent GC
    /// eviction cannot leave a half-rooted fate group.
    roots_relied: CapVec<RootEdit>,
    /// Wall clock captured when `map_for_commit_roots_par` ran on a lazy store, so any root
    /// expiring between root mapping and `commit_records_par` triggers `roots_changed_under`.
    root_map_now_ns: Option<u64>,
    /// Found at the open, written at the next flip: segments of another boot checked whole,
    /// segments lost, files named by no generation.
    checked: BTreeSet<u64>,
    /// Without a boot ID a successful scrub is only reusable in this process.
    scrubbed_here: BTreeSet<ContentId>,
    dropped: BTreeSet<u64>,
    orphans: CapVec<(u64, bool)>,
    /// The segments this open found lost, with why: the next flip marks the rows that retire
    /// them "lost, not yet reported" in the same manifest ([`Retired::lost`]).
    marks: CapVec<(u64, LostMark)>,
    /// Marked rows this process's report names, its report not yet handed to its caller.
    unreported: CapVec<u64>,
    /// Marked rows whose report was handed to the caller ([`Plain::handed`]): the next flip
    /// this process makes clears them.
    clearable: CapVec<u64>,
    report: Report,
    committed: Option<Result<Committed<A>, StoreError>>,
    sliced: Option<Sliced>,
    /// The first stop, typed: each reason is a [`StoreError`] variant naming the file, the
    /// step and what was found, never text.
    broken: Option<StoreError>,
    seq: u64,
    /// High word identifies the driver, low word counts private files on this open.
    stage_ticket: u64,
    /// Lists and footers of the open's fallback, by tag index.
    listed: CapVec<(FileName, u64)>,
    /// Parked during head reads, or in Broken until the issued flip effects settle.
    flip_parked: Option<Box<Flip<A>>>,
    /// What a compaction's directory look found, for its flip.
    orphans_for_compact: Vec<(u64, bool), A>,
    planning_compact: Option<CompactWork<A>>,
    /// Names of roots set or renewed by this process,
    /// including fresh no-op renewals: never evicted by this process's budget pass.
    touched_roots: blaze_own::BTreeSet<blaze_own::String<A>, A>,
    /// The planted [`Plant::FlipBeforeSync`]'s segments, synced after the flip.
    late_sync: CapVec<FileName>,
    /// Segments of an earlier boot whose map failed, with why: lost only if the directory no
    /// longer holds them (a power cut took the file); a failed map of one it holds is an error.
    unopened: CapVec<(Segment, FileName, StoreError)>,
    /// This open made the head at its length already (it is made once, never twice).
    head_made: bool,
    /// The flip lock is held (taken, and its unlock not yet asked): a step that fails under it
    /// lets it go as it stops, so a broken store never holds every other process's commit.
    holds_lock: bool,
    map_requests: MapRequests<A>,
    segment_requests: SegmentRequests<A>,
    draining_segment: Option<Box<Phase<A>, A>>,
    /// Disjoint low-word ranges for successive attempts, including retries of one manifest.
    flip_base: u32,
    flip_end: u32,
    lock_index: u32,
    /// What this process's flips waited on the flip lock ([`Plain::lock_waited`]).
    lock_waited: LockWaited,
    /// The torn slot a short head showed before this open made it whole length.
    head_torn: Option<usize>,
    /// A torn slot, or a slot whose manifest is not whole, was reported at this open: the next
    /// flip writes past it (over the torn slot, which the newest does not hold; a generation
    /// whose manifest is whole beside the other), so it is reported once, not at every open.
    torn_stamp: bool,
    /// The generation the open read: this process's lease keeps every segment newer.
    opened_generation: u64,
    /// The wall clock of the last completion taken, as the driver passed it: what a root set
    /// again is measured against ([`Plain::root_for`]) and a mapped generation's next slice
    /// planned with.
    now_ns: u64,
    /// A generation this process flipped names its lease, and no later flip let it go.
    leased: bool,
    /// [`Plain::release_lease`] was asked: no later commit sets the lease again.
    released: bool,
    /// Commit durability policy (initialized from `cfg.durable`; overridable via
    /// [`Plain::set_commit_durability`]).
    commit_durability: CommitDurability,
    // Frozen before the first segment write, including retries under a new lock.
    active_commit_durability: CommitDurability,
    /// This process's OS PID (`0` when unknown/simulated), recorded in committed [`Lease`] rows.
    pid: u32,
    staged_owner_check: &'static (dyn PidCheck + Sync),
    /// Earliest wall-clock timestamp (`opened_ns` or `now_ns - ACTIVE_SESSION_GRACE_NS`) of any
    /// live external `blaze` process holding a session lease under `~/.blaze/store/locks/`.
    /// Prevents GC from unlinking retired segments or staged temp files whose grace window
    /// overlaps a live reader that has not yet committed a manifest lease.
    external_reader_since: Option<u64>,
    /// Start of the authoritative session scan. Without a scan, GC cannot unlink retired files.
    session_scan_ns: Option<u64>,
    /// True when this process published an active on-disk session lease before opening the store
    /// (guaranteeing concurrent GC will not unlink segments named by our open generation past
    /// `GRACE_NS`).
    session_pinned: bool,
    /// A death observation applies only to the exact lease probed before taking the flip lock.
    reclaimed_leases: Map<u64, Lease, BuildKeyHasher, A>,
    /// The slice [`Plain::fold_slice`] wrote, for the next commit's flip; then, being flipped.
    folding: Option<Folded<A>>,
    /// The slice in flight is [`Plain::fold_slice`]'s: it parks in `folding`, not flipped.
    fold_asked: bool,
    /// The commit in flight's reused records, by segment ([`Plain::reused`]).
    touches: CapVec<(u64, ContentId)>,
    /// Wall clock (`now_ns`) used by `reused_par` for the commit in flight, so the flip checks
    /// every root that `reused_par` trusted as unexpired against the on-disk manifest.
    reused_now_ns: u64,
    /// The commit in flight's reused records whose segment the flip found replaced: what its
    /// next round carries forward ([`Plain::carry`]).
    carrying: CapVec<(u64, ContentId)>,
    /// Sorted, deduplicated keys whose bytes are actually placed in the segments (`segs`) of the
    /// commit in flight — covering `self.sealed`, external `batches`/`records` (`LentRecord`),
    /// `carry()`, and `retry_union_commit()`, and excluding records omitted by `SkipSame`.
    /// Checked by `recheck_roots_against_manifest` so newly committed records are never refused
    /// as `SweptUnder { why: CarryStop::Missing, .. }` while skipped duplicates still carry if their segment fell.
    committed_in_commit: CapVec<(Namespace, ContentId)>,
    /// Immutable committed records (`(namespace, key) -> seg_id`) relied on by this unreleased command
    /// via `get`/`holds`/`Put::Same`/`SkipSame` from segments not yet covered by this process's
    /// lease. Carried forward if concurrent GC sweeps their segment before a mid-command phase
    /// commit adopts the post-GC manifest.
    relied_reads: Map<(Namespace, [u8; 32]), u64, BuildKeyHasher, A>,
    /// Sorted, deduplicated segment IDs currently referenced by `relied_reads`, for an O(segs)
    /// check under the flip lock in the uncontended case.
    relied_segs: CapVec<u64>,
    /// The rounds the commit in flight carried records forward: at most [`CARRY_ROUNDS`].
    carry_rounds: u32,
    /// The rounds the commit in flight mapped newly landed segments from `m.segments` to verify
    /// whether missing touched keys survived a concurrent compaction merge: at most [`CARRY_ROUNDS`].
    carry_probe_rounds: u32,
    /// Newly landed segments from `m.segments` currently being mapped by [`Then::RetryCarryProbe`].
    carry_probe_segs: CapVec<Segment>,
    /// The rounds the commit in flight refreshed and union-merged an indexed root: at most
    /// [`UNION_ROUNDS`].
    union_rounds: u32,
    /// The rounds the commit in flight re-materialized an unlinked `already_named` segment
    /// from `Plain::maps`: at most [`CARRY_ROUNDS`].
    materialize_rounds: u32,
    /// Records carried forward by this process's commits, ever ([`Plain::carried`]).
    carried: u64,
    /// Parked commit change waiting for [`Then::RetryCommit`] after concurrent eviction.
    retry_commit: Option<Change<A>>,
    /// The bytes of the segments this process's commits named, and how many: what its
    /// cleanup's budget is ([`Plain::cleanup_goes_on`]).
    written_here: u64,
    segments_here: u64,
    /// The indexes this process made, with how many keys each holds: what an indexed root
    /// that names one counts ([`Plain::named`]).
    indexes_made: Map<[u8; 32], u64, BuildKeyHasher, A>,
    /// The roots this process set and the keys they name ([`Plain::named`]).
    named: Named,
    /// What this process's commits did on the disk side of the put path ([`Plain::put_path`]).
    put_path: PutPath,
}

/// Outcomes of the sealed-segment accelerator on this store's lookup path.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SealedIndexProbes {
    pub ribbon_rejects: u64,
    pub ptrhash_hits: u64,
    pub re_pgm_hits: u64,
    /// Accelerators are built at seal time, so reads never rebuild one.
    pub cold_rebuilds: u64,
}

/// The roots one process set and the keys they name: the command's cleanup line.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Named {
    /// Roots set (each `root_for` or `root_through` call that named one).
    pub roots: u32,
    /// Keys named, directly or through an index this process made.
    pub keys: u64,
    /// Of them, through index records.
    pub indexed: u64,
}

/// What this process's commits did on the disk side of the put path (rule 16: the measure before
/// any change of it; rule 67: the floor it is held against, said in [`super::lent::PutTally`]):
/// counted where each step runs, never estimated.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct PutPath {
    /// Commits that laid out at least one segment ([`Plain::commit`]).
    pub laid_commits: u32,
    /// Bytes copied into a commit's layout ([`Plain::lay_out`]: payloads and their padding).
    pub laid_bytes: u64,
    /// Bytes a commit's or a carry's segment digest read ([`format::seal_parts`]: header,
    /// payloads, index, footer head), on the thread that commits.
    pub digested_bytes: u64,
    /// Segments a commit or a carry wrote (bytes already under a named segment write none).
    pub segments_written: u32,
    /// Bytes of the segments a compaction's merge streamed (each byte hashed as it is written).
    pub merged_bytes: u64,
    /// `Effect::Barrier`s the seal issued, and `Effect::Sync`s of a segment (the seal's of a
    /// published one, a durable store's of every one).
    pub barriers: u32,
    pub syncs: u32,
    /// Keys a root record names directly, each looked for when the root was set (super::driven
    /// `Driven::root_names_held`, D200's set-time guard): its cost, visible.
    pub root_probes: u64,
}

/// One namespace's held puts, and where each key is in them.
pub(crate) struct Held {
    batch: Batch,
    at: BTreeMap<Key, usize>,
}

impl Held {
    pub(crate) fn new(namespace: Namespace) -> Held {
        Held { batch: Batch::new(namespace), at: BTreeMap::new() }
    }

    fn entry(&self, key: &Key) -> Option<&Entry> {
        self.at.get(key).and_then(|&i| self.batch.entries.get(i))
    }

    pub(crate) fn batch(&self) -> &Batch {
        &self.batch
    }

    /// The record under `key` held here: its tag and payload.
    pub(crate) fn get(&self, key: &Key) -> Option<(Tag, &[u8])> {
        self.entry(key).map(|entry| (entry.tag, self.batch.payload(entry)))
    }

    /// `value` under `key`, unless held already: [`Put::Same`] for the same record, a
    /// [`PutError::Mismatch`] naming both for other bytes.
    pub(crate) fn put(&mut self, key: Key, tag: Tag, value: &[u8]) -> Result<Put, PutError> {
        if let Some(entry) = self.entry(&key) {
            if entry.tag == tag && self.batch.payload(entry) == value {
                return Ok(Put::Same);
            }
            let kept = self.batch.payload(entry);
            return Err(PutError::Mismatch(two_values(&key, Holder::ThisProcess, entry.tag, kept, tag, value)));
        }
        self.batch.put(key, tag, value)?;
        self.at.insert(key, self.batch.entries.len() - 1);
        Ok(Put::Written)
    }

    /// Every record of `other` not held here, copied in after this one's (a commit that failed
    /// gives its records back ahead of the puts made while it ran; a put checked both, so no
    /// key is held with two values).
    pub(crate) fn absorb(&mut self, other: &Held) {
        for entry in &other.batch.entries {
            let key = Key(entry.key);
            if self.at.contains_key(&key) {
                continue;
            }
            // put_in reserves room for both batches while the lane is flushing.
            let at = self.batch.bytes();
            self.batch.bytes.extend_from_slice(other.batch.payload(entry));
            let padded = crate::round_up(self.batch.bytes.len(), ALIGN.saturate::<usize>());
            self.batch.bytes.resize(padded, 0);
            self.batch.entries.push(Entry { at, ..*entry });
            self.at.insert(key, self.batch.entries.len() - 1);
        }
    }
}

fn flip_op(op: u8) -> bool {
    matches!(op, HEAD_READ | MANIFEST_READ | LIST | SIDECAR_STAGE | LOCK | LOCK_WAIT | REMOVE | INSTALL_SEGMENT | LOG_TRUNCATE
        | LOG_WRITE | LOG_SYNC | EXTENT_WRITE | DIR_SYNC | SIDECAR_WRITE | SIDECAR_BARRIER
        | SLOT_WRITE | HEAD_SYNC | RETIRE_FILE | UNLOCK)
}

fn tag_of(tags: u64, op: u8, index: u32) -> EffectTag {
    EffectTag(tags.wrapping_add((u64::from(op) << 32) | u64::from(index)))
}

fn failed(done: &Done) -> Option<String> {
    match done {
        Done::Failed(error) => Some(error.0.clone()),
        Done::Broken { error, .. } => Some(error.0.clone()),
        Done::Read(..) | Done::ReadInto { .. } | Done::ReadMany(..) | Done::Appended | Done::Synced | Done::Ordered
        | Done::WrittenBack | Done::Truncated | Done::Written | Done::Listed(..) | Done::Renamed | Done::Moded
        | Done::Private(..) | Done::Timed | Done::Cloned | Done::Copied { .. } | Done::Prewarmed { .. } | Done::Linked
        | Done::Stat(..) | Done::Removed | Done::Locked | Done::Contended | Done::Unlocked | Done::Changed { .. }
        | Done::Journaled(..) | Done::Stamped(..) | Done::Entries(..) | Done::Unwatched | Done::Pressed { .. }
        | Done::Flushed | Done::Fired | Done::Mapped(..) | Done::MappedWrite(..) | Done::Exited(..)
        | Done::Accepted { .. } | Done::Connected { .. } | Done::Unlistened | Done::Sent(..) | Done::HungUp
        | Done::Bound { .. } | Done::Datagrams(..) | Done::SentDatagrams(..) | Done::DatagramsFailed { .. }
        | Done::Unbound | Done::Resolved(..) | Done::Unresolved(..) | Done::Wall(..) | Done::Random(..) | Done::Roots(..)
        | Done::Untrusted(..) | Done::MadeDir | Done::RemovedDir | Done::Ancestors(..) | Done::Allocated
        | Done::Discarded | Done::Advised | Done::Swapped | Done::WrittenMany { .. } => None,
    }
}

/// Which of the store's files `file` (the store's directory, or a file in it) is, for an
/// error that names it by role and id.
fn store_file_in(dir: &FileName, file: &FileName) -> Option<StoreFile> {
    if file.as_str() == dir.as_str() {
        return Some(StoreFile::Directory);
    }
    let leaf = file.as_str().strip_prefix(dir.as_str())?.strip_prefix('/')?;
    match parse_leaf(leaf) {
        Some((id, true)) => Some(StoreFile::Log { id }),
        Some((id, false)) => Some(StoreFile::Segment { id }),
        None if leaf == HEAD => Some(StoreFile::Head),
        None if leaf == FLIP => Some(StoreFile::FlipLock),
        None if leaf == CACHEDIR_TAG => Some(StoreFile::CacheTag),
        None => parse_staged_segment(leaf).map(|(_, _, id)| StoreFile::Segment { id }),
    }
}

#[cfg(test)]
mod directory_io_tests {
    use blaze_core::{Driver, IoError, sim::{Faults, Sim}, wait::Deadline};

    use super::{
        CACHEDIR_TAG, Completion, ContentId, DIR_SYNC, Done, EffectList, FLIP, FileName, HEAD, Key,
        Namespace, Plain, StoreError, StoreFile, Tag, UNLOCK, store_file_in,
    };
    use crate::plain::{root_commit_tests::durable_local, test_root};
    use crate::{must_ok, must_some};

    #[test]
    fn last_effect_tag_range_includes_the_maximum_tag() {
        let root = test_root();
        let mut config = durable_local(1, 900, &root);
        config.tags = u64::MAX - (super::TAGS - 1);
        let store = Plain::new(config, &root);
        let last = store.tag(u8::MAX, u32::MAX);
        assert_eq!(last.0, u64::MAX);
        assert!(store.owns(last));
        assert!(!store.owns(super::EffectTag(0)));
    }

    #[test]
    fn nested_directory_and_its_children_have_distinct_error_roles() {
        let root = test_root();
        let mut cfg = durable_local(1, 900, &root);
        // The directory's own leaf could even look like one of the store's files.
        cfg.dir = must_some(FileName::new("root/head"), "directory");
        assert_eq!(store_file_in(&cfg.dir, &cfg.dir), Some(StoreFile::Directory));
        for (leaf, role) in [
            (HEAD, StoreFile::Head),
            (FLIP, StoreFile::FlipLock),
            (CACHEDIR_TAG, StoreFile::CacheTag),
            ("manifests-0000000000000001", StoreFile::Log { id: 1 }),
            ("seg-0000000000000002", StoreFile::Segment { id: 2 }),
            ("stage-00000001-0000000000000002-0000000000000003", StoreFile::Segment { id: 3 }),
            ("seg-stage-00000001-0000000000000002-0000000000000004", StoreFile::Segment { id: 4 }),
        ] {
            let file = must_some(FileName::new(&format!("root/head/{leaf}")), "child");
            assert_eq!(store_file_in(&cfg.dir, &file), Some(role));
        }
        let sidecar = must_some(FileName::new("root/head/ribbon"), "sidecar");
        let failed = Done::Failed(IoError("injected".into()));
        assert!(matches!(
            cfg.io("reading", &sidecar, &failed),
            Some(StoreError::Io { file: StoreFile::Directory, error, .. }) if error == "root/head/ribbon: injected"
        ));
    }

    #[test]
    fn nested_directory_sync_failure_releases_the_flip_lock() {
        let root = test_root();
        let mut cfg = durable_local(1, 900, &root);
        cfg.dir = must_some(FileName::new("nested/dir/plain"), "directory");
        let mut store = Plain::new(cfg, &root);
        let mut sim = Sim::new(405, Faults::default());
        let mut effects = EffectList::new();
        let mut done: Vec<Completion> = Vec::new();
        store.open(&mut effects);
        for _ in 0..1_000 {
            if store.ready() && effects.is_empty() && sim.in_flight() == 0 {
                let key = Key(ContentId::of("directory sync test", b"record"));
                must_ok(store.put(key, Namespace::LOCAL, Tag(1), b"value"), "put");
                must_ok(store.commit(&[], sim.wall_ns(), &mut effects), "start commit");
            }
            sim.submit(&mut effects);
            sim.poll(&mut done, Deadline::NEVER);
            for mut completion in done.drain(..) {
                // Sim's fail_syncs targets file barriers, so inject at the directory completion.
                if completion.tag == store.tag(DIR_SYNC, 0) {
                    assert!(store.holds_lock);
                    completion.done = Done::Failed(IoError("injected directory sync failure".into()));
                }
                if completion.tag == store.tag(UNLOCK, 0) && store.broken().is_some() {
                    assert!(matches!(completion.done, Done::Unlocked));
                    assert!(matches!(
                        store.broken(),
                        Some(StoreError::Io { file: StoreFile::Directory, error, .. })
                            if error == "injected directory sync failure"
                    ));
                    assert!(!store.holds_lock);
                    return;
                }
                store.complete(completion, sim.wall_ns(), &mut effects);
            }
        }
        panic!("no unlock after directory sync failure in {}", store.what());
    }
}

/// Whether `leaf` is the name of one of a plain store's own files, the cache tag apart: its
/// head, its flip lock, the Ribbon sidecar and its staging files, a segment (`seg-<16 hex>`,
/// a merge's temporary copy too), a private staged segment or a log (`manifests-<16 hex>`). What a folder of another form is told by (blaze-cli's note of other
/// forms, and the legacy layout of format 4 and before, whose files lay directly in the
/// store's root).
pub fn store_leaf(leaf: &str) -> bool {
    // The extent directory only exists inside a versioned store. A loose
    // file named "extents" cannot belong to a legacy store.
    leaf == HEAD || leaf == FLIP || leaf == SIDECAR || parse_sidecar_temp(leaf)
        || parse_staged_segment(leaf).is_some() || parse_leaf(leaf).is_some()
}

/// Private names are separate from segments that can be adopted or retired by id.
fn parse_staged_segment(leaf: &str) -> Option<(u32, u64, u64)> {
    let rest = leaf
        .strip_prefix(STAGED_SEGMENT_PREFIX.strip_prefix('/')?)
        .or_else(|| leaf.strip_prefix(PULL_STAGED_PREFIX.strip_prefix('/')?))?;
    let (pid, rest) = rest.split_once('-')?;
    let (nonce, id) = rest.split_once('-')?;
    let pid = u32::from_be_bytes(leaf_hex(blaze_hex::decode_array::<4>(pid.as_bytes()))?);
    let nonce = leaf_hex(blaze_hex::decode_u64(nonce.as_bytes()))?;
    let id = leaf_hex(blaze_hex::decode_u64(id.as_bytes()))?;
    Some((pid, nonce, id))
}

fn parse_sidecar_temp(leaf: &str) -> bool {
    SIDECAR_TEMP_PREFIX.strip_prefix('/').and_then(|prefix| leaf.strip_prefix(prefix))
        .is_some_and(|hex| hex.len() == 16 && hex.bytes().all(|byte| byte.is_ascii_hexdigit()))
}

/// The id of a file named `seg-<16 hex>` or `manifests-<16 hex>`, and whether it is a log.
fn parse_leaf(leaf: &str) -> Option<(u64, bool)> {
    let (hex, log) = match (leaf.strip_prefix("seg-"), leaf.strip_prefix("manifests-")) {
        (Some(hex), _) => (hex, false),
        (_, Some(hex)) => (hex, true),
        (None, None) => return None,
    };
    // Exactly 16 hex digits, read with `blaze_hex` (the one home): a sign or any other byte is
    // no store file, as `write_hex_u64` never writes one.
    Some((leaf_hex(blaze_hex::decode_u64(hex.as_bytes()))?, log))
}

fn leaf_hex<T>(decoded: Result<T, blaze_hex::DecodeError>) -> Option<T> {
    match decoded {
        Ok(value) => Some(value),
        Err(
            blaze_hex::DecodeError::Length { .. }
            | blaze_hex::DecodeError::NotADigit { .. }
            | blaze_hex::DecodeError::OddLength { .. }
            | blaze_hex::DecodeError::OutputTooSmall(..),
        ) => None,
    }
}

impl<A: Allocator + Clone> Drop for Plain<A> {
    fn drop(&mut self) {
        let owner = Erased::new(&self.alloc);
        let alloc = owner.handle();
        replace_linear(&mut self.pending_extents, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.marks, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.clearable, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.late_sync, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.touches, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.carrying, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.carry_probe_segs, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.orphans, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.roots_relied, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.maps, CapVec::new()).drop_with_fn(&self.alloc, drop);
        replace_linear(&mut self.held, CapVec::new()).drop_with_fn(&self.alloc, drop);
        replace_linear(&mut self.sealed, CapVec::new()).drop_with_fn(&self.alloc, drop);
        replace_linear(&mut self.staged_segments, CapVec::new()).drop_with_fn(&self.alloc, drop);
        replace_linear(&mut self.listed, CapVec::new()).drop_with_fn(&self.alloc, drop);
        replace_linear(&mut self.unreported, CapVec::new()).drop_with_fn(&self.alloc, drop);
        replace_linear(&mut self.checked_ids, CapVec::new()).drop_with_fn(&self.alloc, drop);
        replace_linear(&mut self.sealed_ids, CapVec::new()).drop_with_fn(&self.alloc, drop);
        replace_linear(&mut self.pending_map_files, CapVec::new()).drop_with_fn(&self.alloc, drop);
        replace_linear(&mut self.view, CapVec::new()).drop_with_fn(&self.alloc, drop);
        replace_linear(&mut self.unopened, CapVec::new()).drop_with_fn(&self.alloc, drop);
        replace_linear(&mut self.pending_sidecar, CapVec::new()).drop_with_fn(SIDECAR_ALLOC, drop);
        replace_linear(&mut self.replaced_index_hints, CapVec::new()).drop_with_fn(&self.alloc, drop);
        replace_linear(&mut self.committed_in_commit, CapVec::new()).drop_with_fn(&self.alloc, drop);
        replace_linear(&mut self.relied_segs, CapVec::new()).drop_with_fn(&self.alloc, drop);
    }
}

impl<A: Allocator + Clone> Plain<A> {
    #[cfg(test)]
    pub(crate) fn planted(cfg: PlainConfig<A>, alloc: A, plant: Plant) -> Plain<A> {
        let mut it = Plain::new(cfg, alloc);
        it.plant = plant;
        it
    }

    #[cfg(test)]
    pub(crate) fn plant(&self) -> Plant {
        self.plant
    }

    #[cfg(test)]
    pub(super) fn skip_unlink_guard_for_test(&mut self) {
        self.plant = Plant::CommitSkipsUnlinkGuard;
    }

    #[cfg(not(test))]
    #[inline(always)]
    pub(crate) fn plant(&self) -> Plant {
        Plant::None
    }

    /// A store merging by `tiers` (a test's geometry, or its planted policy), its copies
    /// streamed through a buffer of `merge_buffer` bytes and their indexes in chunks of
    /// `index_chunk` (a test's, so KiB merges take many chunks).
    #[cfg(test)]
    pub(crate) fn tiered(cfg: PlainConfig<A>, alloc: A, plant: Plant, tiers: Tiers, merge_buffer: u64, index_chunk: u64) -> Plain<A> {
        let mut it = Plain::planted(cfg, alloc, plant);
        it.tiers = tiers;
        it.merge_buffer = merge_buffer;
        it.index_chunk = index_chunk;
        it
    }

    #[cfg(test)]
    pub(crate) fn merge_buffer(&self) -> u64 {
        self.merge_buffer
    }

    /// The bytes of records a compaction's copy holds at once: [`MERGE_BUFFER`].
    #[cfg(not(test))]
    #[inline(always)]
    pub(crate) fn merge_buffer(&self) -> u64 {
        MERGE_BUFFER
    }

    pub(super) fn set_stream_commits(&mut self, on: bool) {
        self.stream_commits = on;
    }

    #[cfg(test)]
    pub(crate) fn set_commit_piece_bytes(&mut self, bytes: usize) {
        self.commit_piece_bytes = bytes.max(64);
    }

    fn coalesce_segment(&self, len: u64) -> bool {
        len <= SMALL_SEGMENT_COALESCE_BYTES.min(self.commit_piece_bytes().widen_to::<u64>())
            && self.plant() != Plant::CommitWholeWindow
            && self.plant() != Plant::SealBeforeBarrier
    }

    #[cfg(test)]
    fn commit_piece_bytes(&self) -> usize {
        self.commit_piece_bytes
    }

    #[cfg(not(test))]
    #[inline(always)]
    fn commit_piece_bytes(&self) -> usize {
        COMMIT_PIECE_BYTES
    }

    #[cfg(test)]
    pub(crate) fn index_chunk(&self) -> u64 {
        self.index_chunk
    }

    /// The most bytes of index a compaction's copy holds at once: [`INDEX_CHUNK`].
    #[cfg(not(test))]
    #[inline(always)]
    pub(crate) fn index_chunk(&self) -> u64 {
        INDEX_CHUNK
    }

    /// The most bytes a streamed copy built at once since the last call (its index chunk and
    /// its cursors), cleared: what the merge meter checks beside the writes in flight.
    #[cfg(test)]
    pub(crate) fn take_merge_held_most(&mut self) -> u64 {
        core::mem::take(&mut self.merge_held_most)
    }

    #[cfg(test)]
    pub(crate) fn tiers(&self) -> Tiers {
        self.tiers
    }

    /// The merge policy's geometry: [`Tiers::STORE`].
    #[cfg(not(test))]
    #[inline(always)]
    pub(crate) fn tiers(&self) -> Tiers {
        Tiers::STORE
    }

    /// The most segments this generation may name once cleanup has run: [`SEGMENTS_MOST`]
    /// (the invariant's bound at [`NAMESPACE_BYTES_STATED`]) for each lifetime stream it names. What
    /// blaze-cli's "its compaction is behind" line counts against.
    pub fn named_most(&self) -> u32 {
        let mut streams = blaze_own::BTreeSet::new_in(&self.alloc);
        streams.extend(self.manifest.segments.iter().map(|seg| (seg.namespace, seg.temperature)));
        streams.len().max(1).saturating_mul(SEGMENTS_MOST).saturate::<u32>()
    }

    /// Whether one command's cleanup runs another slice after `so_far` (its slices summed,
    /// [`Sliced::and`]) of `slices` slices, the last of which was `last`: the last was a TIERED
    /// MERGE ([`Sliced::merged`]: a pruning or sweeping run ends it, so a cold build's thousands
    /// of dead records never buy a long cleanup after the answer, each command sweeping one
    /// slice), replaced something and was not aborted (a slice that finds nothing to do ends
    /// it, and so does another process's), fewer than [`CLEANUP_SLICES_MOST`] ran, and the bytes they read are
    /// under THE WORK BUDGET: the amortisation's bound (`Tiers::merged_most`) of what this
    /// process committed, the bytes of its commits' segments and their count. So the first
    /// slice always runs (what a command did before, amortised over the history), and the
    /// slices after it read at most the budget and one slice more; what is left over, a
    /// namespace still over its bound, is the next command's. One namespace's invariant is
    /// restored by one merge, so a command that commits enough restores every namespace.
    ///
    /// Under [`Liveness::Reached`] it also goes on whenever a MERGE IS DUE next (a namespace
    /// breaks the invariant over the rows a slice may take; `plan_reached` plans that merge
    /// first): after a sweep whose copy landed in a full tier, and after a FIRST slice that
    /// replaced nothing because the command's own rows were still leased when it was planned
    /// (the answer's commit, which named that slice, let the lease go: `release_lease`), so the
    /// command's own commits are merged in its own cleanup. A slice that replaced nothing goes
    /// on only while the cleanup has read nothing at all (`so_far.bytes_in == 0`: every
    /// planned slice reads its candidates), so a merge planned and then found to change nothing
    /// ends it (rule 18: no loop of empty slices). Still only merges go on, and the invariant
    /// holds after every cleanup in sweep mode too.
    pub fn cleanup_goes_on(&self, so_far: &Sliced, slices: u32, last: &Sliced) -> bool {
        if self.plant() == Plant::CleanupOneSlice {
            return false;
        }
        let merge_due = || {
            if self.cfg.liveness != Liveness::Reached {
                return false;
            }
            let storage = Erased::new(&self.alloc);
            with (alloc = storage.handle()) {
                let candidates = self.plan_tiered();
                !candidates.is_empty()
            }
        };
        let replaced = last.segments > 0;
        // The planted starvation keeps the old stop after a sweep, not the lease's case.
        let after_sweep = replaced && self.plant() != Plant::SweepBeforeMerge;
        let on = last.evicted_roots > 0 || (last.merged && replaced) || ((after_sweep || so_far.bytes_in == 0) && merge_due());
        on && !last.aborted && slices < CLEANUP_SLICES_MOST && so_far.bytes_in < self.cleanup_budget()
    }

    /// The budget [`Plain::cleanup_goes_on`] holds a cleanup to, in bytes read.
    pub fn cleanup_budget(&self) -> u64 {
        self.tiers().merged_most(self.written_here, self.segments_here)
    }

    /// The rows this generation names, in its order: what the tier oracle counts.
    pub(crate) fn named_rows(&self) -> &[Segment] {
        &self.manifest.segments
    }

    /// Order-independent checksum of the segment digests named by this committed generation.
    pub fn segment_set_checksum(&self) -> [u8; 32] {
        self.manifest.segment_set_checksum()
    }

    pub fn sealed_index_probes(&self) -> SealedIndexProbes {
        self.sealed_index_probes.get()
    }

    /// The store `cfg` names, what it keeps in `alloc` (the caller's: rule 75).
    pub fn new(cfg: PlainConfig<A>, alloc: A) -> Plain<A> {
        let writable = cfg.writes.contains(&Namespace::LOCAL);
        let commit_durability = if cfg.durable { CommitDurability::Full } else { CommitDurability::Unsynced };
        let name = |leaf: &str| FileName::new(&format!("{}/{leaf}", cfg.dir.as_str()));
        let (head, flip, sidecar_file, broken) = match (name(HEAD), name(FLIP), name(SIDECAR)) {
            (Some(head), Some(flip), Some(sidecar)) => {
                let broken = (!writable).then_some(StoreError::NotWritable { namespace: Namespace::LOCAL });
                (head, flip, sidecar, broken)
            }
            (None, _, _) | (Some(_), None, _) | (Some(_), Some(_), None) => {
                let broken = Some(StoreError::Other { what: "invalid store directory" });
                (cfg.dir.share(), cfg.dir.share(), cfg.dir.share(), broken)
            }
        };
        let a = || alloc.clone();
        let storage = Erased::new(&alloc);
        let held = with (alloc = storage.handle()) {
            let mut batches = CapVec::new();
            batches.extend_from_iter(cfg.writes.iter().map(|it| Held::new(*it)));
            batches
        };
        Plain {
            head,
            flip,
            extents: ExtentDirectory::new(a()),
            pending_extents: CapVec::new(),
            direct_extent: None,
            direct_checks: Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: a(), capacity: None }),
            extent_reload: None,
            sidecar_file,
            sidecar: SidecarIndex::new(),
            pending_root_digests: PendingRoots::new(),
            sidecar_loading: false,
            open_parked: None,
            pending_sidecar: CapVec::new(),
            pending_sidecar_slots: Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: SIDECAR_ALLOC, capacity: None }),
            replaced_index_hints: CapVec::new(),
            last_hit: None,
            hint_gen: None,
            boot: Boot(cfg.boot),
            checks: core::cell::Cell::new(Checks::default()),
            #[cfg(test)]
            reverse_work: core::cell::Cell::new(0),
            #[cfg(test)]
            reverse_probes: core::cell::Cell::new((0, 0)),
            sealed_index_probes: core::cell::Cell::new(SealedIndexProbes::default()),
            checked_ids: CapVec::new(),
            sealed_ids: CapVec::new(),
            scrubbing: None,
            held,
            sealed: CapVec::new(),
            committing: Vec::new_in(a()),
            active_commit_durability: commit_durability,
            commit_durability,
            cfg,
            temperature: None,
            #[cfg(test)]
            plant: Plant::None,
            #[cfg(test)]
            tiers: Tiers::STORE,
            #[cfg(test)]
            merge_buffer: MERGE_BUFFER,
            #[cfg(test)]
            index_chunk: INDEX_CHUNK,
            #[cfg(test)]
            commit_piece_bytes: COMMIT_PIECE_BYTES,
            stream_commits: false,
            #[cfg(test)]
            merge_held_most: 0,
            phase: if broken.is_none() { Phase::New } else { Phase::Broken },
            slot: None,
            chain: None,
            #[cfg(test)]
            log_limit: 16 << 10,
            manifest: Manifest::default(),
            root_positions: RootPositions::new(a()),
            maps: CapVec::new(),
            staged_segments: CapVec::new(),
            by_id: Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: a(), capacity: None }),
            pending_map_files: CapVec::new(),
            reach_epoch: 0,
            reach_cache: None,
            view: CapVec::new(),
            unchecked: BTreeMap::new(),
            eager: false,
            opened_ns: 0,
            probes: Probes::default(),
            roots_pending: Vec::new_in(a()),
            roots_relied: CapVec::new(),
            root_map_now_ns: None,
            checked: BTreeSet::new(),
            scrubbed_here: BTreeSet::new(),
            dropped: BTreeSet::new(),
            orphans: CapVec::new(),
            marks: CapVec::new(),
            unreported: CapVec::new(),
            clearable: CapVec::new(),
            report: Report::default(),
            committed: None,
            sliced: None,
            broken,
            seq: 0,
            stage_ticket: 0,
            listed: CapVec::new(),
            flip_parked: None,
            orphans_for_compact: Vec::new_in(a()),
            planning_compact: None,
            touched_roots: blaze_own::BTreeSet::new_in(a()),
            late_sync: CapVec::new(),
            unopened: CapVec::new(),
            head_made: false,
            holds_lock: false,
            flip_base: 0,
            map_requests: MapRequests {
                next: 0,
                live: Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: a(), capacity: None }),
            },
            segment_requests: SegmentRequests {
                next: 0,
                live: Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: a(), capacity: None }),
            },
            draining_segment: None,
            // Keep open-time head, manifest and listing replies out of the first flip.
            flip_end: FLIP_MIN_WIDTH,
            lock_index: 0,
            lock_waited: LockWaited::default(),
            head_torn: None,
            torn_stamp: false,
            opened_generation: 0,
            now_ns: 0,
            leased: false,
            released: false,
            pid: 0,
            staged_owner_check: &NoPidCheck,
            external_reader_since: None,
            session_scan_ns: None,
            session_pinned: false,
            reclaimed_leases: Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: a(), capacity: None }),
            folding: None,
            fold_asked: false,
            touches: CapVec::new(),
            reused_now_ns: 0,
            carrying: CapVec::new(),
            committed_in_commit: CapVec::new(),
            relied_reads: Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: a(), capacity: None }),
            relied_segs: CapVec::new(),
            carry_rounds: 0,
            carry_probe_rounds: 0,
            carry_probe_segs: CapVec::new(),
            union_rounds: 0,
            materialize_rounds: 0,
            carried: 0,
            retry_commit: None,
            written_here: 0,
            segments_here: 0,
            indexes_made: Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: a(), capacity: None }),
            named: Named::default(),
            put_path: PutPath::default(),
            alloc,
        }
    }

    /// What this process's commits did on the disk side of the put path, so far.
    pub fn put_path(&self) -> PutPath {
        self.put_path
    }

    /// Sets the policy for future commits. A running commit keeps its original fences.
    pub fn set_commit_durability(&mut self, durability: CommitDurability) {
        self.commit_durability = durability;
    }

    /// Configured policy for the next commit.
    pub fn commit_durability(&self) -> CommitDurability {
        self.commit_durability
    }

    /// Records this process's OS PID (`0` when unknown/simulated) for committed [`Lease`] rows.
    pub fn set_pid(&mut self, pid: u32) {
        self.pid = pid;
    }

    pub(super) fn set_staged_owner_check(&mut self, check: &'static (dyn PidCheck + Sync)) {
        self.staged_owner_check = check;
    }

    /// Authorizes one GC flip. Capture `scanned_ns` before listing the locks.
    /// `None` means a complete scan found no readers. Pass `Some(0)` for an incomplete scan.
    pub fn set_external_reader_since(&mut self, since_ns: Option<u64>, scanned_ns: u64) {
        self.external_reader_since = since_ns;
        self.session_scan_ns = Some(scanned_ns);
    }

    /// Marks whether this process holds an active on-disk session lease acquired before open.
    pub fn set_session_pinned(&mut self, pinned: bool) {
        self.session_pinned = pinned;
    }

    /// Latest retirement whose grace elapsed before any reader could have opened, including
    /// readers that started during the scan and may be absent from its results.
    fn retired_through(&self, opens: impl Iterator<Item = u64>, now_ns: u64, scanned_ns: u64) -> Option<u64> {
        opens.chain(self.external_reader_since)
            .fold(now_ns.min(scanned_ns), u64::min)
            .checked_sub(GRACE_NS)
    }

    fn planned_retirements(&self, now_ns: u64, scan_ns: Option<u64>) -> impl Iterator<Item = &Retired> {
        let opens = self.manifest.leases.iter().filter(|lease| self.lease_live(lease, now_ns)).map(|lease| lease.opened_ns);
        let through = scan_ns.and_then(|scanned_ns| self.retired_through(opens, now_ns, scanned_ns));
        through.into_iter().flat_map(move |limit| {
            self.manifest.retired.iter().filter(move |it| it.lost.is_none() && it.since_ns <= limit)
        })
    }

    /// This process's recorded OS PID (`0` when unknown/simulated).
    pub fn pid(&self) -> u32 {
        self.pid
    }

    /// Probes same-boot leases named in the current manifest through the injected `check` seam
    /// (rules 14, 75), marking any lease whose owning OS process is provably dead on this boot
    /// for immediate reclamation by `plan_gc`, `needs_housekeeping`, `compact`, and the next flip.
    ///
    /// Never reclaims:
    /// - this process's own lease (`lease.holder == self.cfg.nonce`),
    /// - any lease with unknown PID (`lease.pid == 0`),
    /// - any lease from another or unknown boot (`self.cfg.boot == 0 || lease.boot != self.cfg.boot`),
    /// - any lease whose PID is [`PidLiveness::Alive`] or [`PidLiveness::Unknown`].
    ///
    /// Returns the number of newly reclaimed dead-PID leases.
    pub fn reclaim_dead_leases(&mut self, check: &dyn PidCheck) -> u32 {
        if self.plant() == Plant::IgnoreDeadPid || self.plant() == Plant::LeaseNeverExpires {
            return 0;
        }
        let own_nonce = self.cfg.nonce;
        let own_boot = self.cfg.boot;
        let reap_live = self.plant() == Plant::ReapLivePid;
        let reap_other_boot = self.plant() == Plant::ReapOtherBootPid;
        let mut newly_reclaimed = 0u32;
        for lease in &self.manifest.leases {
            if lease.holder == own_nonce || self.reclaimed_leases.get(&lease.holder) == Some(lease) {
                continue;
            }
            if lease.pid == 0 {
                continue;
            }
            if !reap_other_boot && (own_boot == 0 || lease.boot == 0 || lease.boot != own_boot) {
                continue;
            }
            let dead = match check.check_pid(lease.pid) {
                PidLiveness::Dead => true,
                PidLiveness::Alive => reap_live,
                PidLiveness::Unknown => false,
            };
            if dead {
                self.reclaimed_leases.insert(lease.holder, *lease);
                newly_reclaimed = newly_reclaimed.saturating_add(1);
            }
        }
        if newly_reclaimed > 0 {
            self.reach_cache = None;
        }
        newly_reclaimed
    }

    /// Single source of truth for whether `lease` is live at `now_ns` (rule 30).
    fn lease_live(&self, lease: &Lease, now_ns: u64) -> bool {
        if self.plant() == Plant::LeaseNeverExpires {
            return true;
        }
        if !format::unexpired(lease.expires_ns, now_ns) {
            return false;
        }
        if self.plant() != Plant::IgnoreDeadPid && self.reclaimed_leases.get(&lease.holder) == Some(lease) {
            return false;
        }
        true
    }

    fn retain_reclaimed_leases(&mut self) {
        if self.reclaimed_leases.is_empty() {
            return;
        }
        let mut retained = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: self.alloc.clone(), capacity: None });
        for lease in &self.manifest.leases {
            if self.reclaimed_leases.get(&lease.holder) == Some(lease) {
                retained.insert(lease.holder, *lease);
            }
        }
        self.reclaimed_leases = retained;
    }

    /// The allocator the caller handed this store: what it keeps, and what its lists are
    /// answered in.
    pub fn alloc(&self) -> &A {
        &self.alloc
    }

    // Both callers pass fixed single-component names. Since cfg.dir is already
    // a FileName this cannot fail validation. A directory cannot serve as a file.
    fn name(&self, leaf: &str) -> FileName {
        FileName::new(&format!("{}/{leaf}", self.cfg.dir.as_str())).unwrap_or_else(|| self.cfg.dir.share())
    }

    fn prefixed_hex_file(&self, prefix: &str, id: u64) -> FileName {
        let mut hex = [0u8; 16];
        write_hex_u64(id, &mut hex);
        let dir = self.cfg.dir.as_str();
        let total = dir.len().saturating_add(prefix.len()).saturating_add(16);
        let mut buf = [0u8; 128];
        if let Some(target) = buf.get_mut(..total) {
            let (head, rest) = target.split_at_mut(dir.len());
            head.copy_from_slice(dir.as_bytes());
            let (mid, tail) = rest.split_at_mut(prefix.len());
            mid.copy_from_slice(prefix.as_bytes());
            tail.copy_from_slice(&hex);
            // UTF-8 by construction (two `str`s and ASCII digits), so `utf8` is `Some`.
            if let Some(file) = super::utf8(target).and_then(FileName::new) {
                return file;
            }
        }
        let mut path = blaze_own::String::new_in(&self.alloc);
        path.push_str(dir);
        path.push_str(prefix);
        for digit in hex {
            path.push(char::from(digit));
        }
        // All prefixes are a slash plus one fixed component, followed only by
        // ASCII hex digits and hyphens. As in name(), the directory is validated.
        FileName::new(path.as_str()).unwrap_or_else(|| self.cfg.dir.share())
    }

    pub(super) fn extent_file(&self) -> FileName {
        self.name(EXTENT_FILE)
    }

    pub(super) fn restore_extents(&mut self, bytes: &[u8], from: usize) {
        if from != 0 {
            if let Some(delta) = bytes.get(from..) {
                if self.extents.restore_delta(&self.manifest, delta) {
                    self.extents.bytes = bytes.len();
                    return;
                }
            }
        }
        self.extents.restore(&self.manifest, bytes);
    }

    pub(super) fn extent_locations(&self) -> impl Iterator<Item = (Key, ExtentLoc)> + '_ {
        self.extents.entries().filter(|(_, loc)| {
            self.extents.row(&self.manifest, *loc).is_some() && !self.dropped.contains(&loc.segment)
        })
    }

    pub(crate) fn segment_file(&self, id: u64) -> FileName {
        self.prefixed_hex_file("/seg-", id)
    }

    #[inline]
    pub(crate) fn row_segment(&self, row: usize) -> Option<Segment> {
        self.manifest.segments.get(row).copied()
    }

    #[inline]
    pub(crate) fn is_row_dropped(&self, id: u64) -> bool {
        self.dropped.contains(&id)
    }

    #[inline]
    pub(crate) fn current_boot(&self) -> Boot {
        self.boot
    }

    fn log_file(&self, id: u64) -> FileName {
        self.prefixed_hex_file("/manifests-", id)
    }

    fn sidecar_temp_file(&mut self) -> FileName {
        self.seq = self.seq.saturating_add(1);
        let id = format::id_of(SIDECAR_DOMAIN, &[&self.cfg.nonce.to_le_bytes(), &self.seq.to_le_bytes(), &self.now_ns.to_le_bytes()]);
        self.prefixed_hex_file(SIDECAR_TEMP_PREFIX, id)
    }

    fn queue_map<E: Allocator>(&mut self, row: usize, id: u64, effects: &mut Vec<Effect, E>) {
        let tag = match self.map_requests.issue_map(self.cfg.tags, row) {
            Ok(tag) => tag,
            Err(why) => return self.stop(why),
        };
        self.queue_tagged_map(row, id, tag, effects);
    }

    fn await_maps(&mut self, then: Then) {
        if self.broken.is_some() {
            return;
        }
        let left = self.map_requests.live.len().saturate::<u32>();
        self.phase = Phase::Mapping { left, then };
    }

    fn queue_tagged_map<E: Allocator>(&mut self, row: usize, id: u64, tag: EffectTag, effects: &mut Vec<Effect, E>) {
        let file = self.segment_file(id);
        let slot = if self.parks() { 0 } else { row };
        if self.pending_map_files.len() <= slot {
            let storage = Erased::new(&self.alloc);
            with (alloc = storage.handle()) { self.pending_map_files.resize(slot.saturating_add(1), None); }
        }
        if let Some(slot) = self.pending_map_files.get_mut(slot) {
            *slot = Some(file.share());
        }
        effects.push(Effect::Map { file, extent: Extent::Whole, tag });
    }

    /// Pre-reserves per-segment tables for `additional` upcoming `Effect::Map`s so `map_all` /
    /// `map_new` avoid repeated reallocations.
    pub(super) fn reserve_maps<E: Allocator>(&mut self, additional: usize, sealed_additional: usize, effects: &mut Vec<Effect, E>) {
        if additional == 0 {
            return;
        }
        effects.reserve(additional);
        self.map_requests.live.reserve(additional);
        self.by_id.reserve(additional);
        let storage = Erased::new(&self.alloc);
        with (alloc = storage.handle()) {
            self.maps.reserve(additional);
            if sealed_additional > 0 {
                self.sealed_ids.reserve(sealed_additional);
            }
            let need_slots = self.manifest.segments.len();
            if self.pending_map_files.len() < need_slots {
                self.pending_map_files.resize(need_slots, None);
            }
        }
    }

    /// Namespace of manifest row `row`, if in bounds (used by `Snapshot::of`).
    #[inline]
    pub(crate) fn row_namespace(&self, row: usize) -> Option<Namespace> {
        self.manifest.segments.get(row).map(|seg| seg.namespace)
    }


    pub(super) fn tag(&self, op: u8, index: u32) -> EffectTag {
        let base = if flip_op(op) { self.flip_base } else { 0 };
        tag_of(self.cfg.tags, op, base.wrapping_add(index))
    }

    /// Whether `tag` is one of this store's.
    pub fn owns(&self, tag: EffectTag) -> bool {
        tag.0.wrapping_sub(self.cfg.tags) < TAGS
    }

    /// A probe may request one row or maintenance may request the entire
    /// manifest before the next transition back to Ready.
    fn enter_ready(&mut self) {
        if let Err(why) = self.map_requests.reserve(self.manifest.segments.len().max(1)) {
            return self.stop(why);
        }
        self.phase = Phase::Ready;
    }

    pub fn ready(&self) -> bool {
        matches!(self.phase, Phase::Ready)
    }

    /// What this process's flips waited on the flip lock so far: contended asks and the summed
    /// steps they were asked again after (thoughts2 5.3; the command's store line prints it).
    pub fn lock_waited(&self) -> LockWaited {
        self.lock_waited
    }

    pub fn broken(&self) -> Option<&StoreError> {
        self.broken.as_ref()
    }

    /// The generation this process reads.
    pub fn generation(&self) -> u64 {
        self.manifest.generation
    }

    /// Compare the incremental sidecar with the full snapshot before checking disk replay.
    #[cfg(test)]
    pub(super) fn manifest_for_test(&self) -> &Manifest {
        self.sidecar.assert_matches(&self.manifest, |id| self.by_id.contains_key(&id));
        &self.manifest
    }

    #[cfg(test)]
    pub(super) fn sidecar_loading_for_test(&self) -> bool {
        self.sidecar_loading
    }

    #[cfg(test)]
    pub(super) fn set_map_serial_for_test(&mut self, next: u64) {
        assert!(self.map_requests.live.is_empty());
        assert!((self.map_requests.next..=MAP_SERIAL_LIMIT).contains(&next));
        self.map_requests.next = next;
    }

    #[cfg(test)]
    pub(super) fn exhaust_segment_tags_for_test(&mut self) {
        self.segment_requests.next = INDEX_PIECE;
    }

    #[cfg(test)]
    pub(super) fn use_large_log_for_test(&mut self) {
        self.log_limit = LOG_MOST;
    }

    fn log_limit(&self) -> u64 {
        #[cfg(test)]
        { self.log_limit }
        #[cfg(not(test))]
        { LOG_MOST }
    }

    pub fn report(&self) -> &Report {
        &self.report
    }

    /// How many of the mapped `ribbon` sidecar's records failed their CRC at a first probe so
    /// far: each is marked corrupt once and its segment is probed instead (safe, slower), which
    /// no error says; this count does, for the store line to print.
    pub fn sidecar_corrupt(&self) -> u32 {
        self.sidecar.corrupt()
    }

    pub fn dir(&self) -> &FileName {
        &self.cfg.dir
    }

    pub(crate) fn head_file(&self) -> &FileName {
        &self.head
    }

    /// The last commit's outcome, once.
    pub fn take_committed(&mut self) -> Option<Result<Committed<A>, StoreError>> {
        self.committed.take()
    }

    /// The last compaction slice's outcome, once.
    pub fn take_sliced(&mut self) -> Option<Sliced> {
        self.sliced.take()
    }

    /// Records put and not yet committed.
    pub fn unsynced(&self) -> usize {
        self.held.iter().map(|it| it.batch.records()).sum()
    }

    /// The namespaces puts may name.
    pub fn writes(&self) -> &[Namespace] {
        &self.cfg.writes
    }

    /// Invalidates the cached root reachability map whenever non-compaction state changes.
    fn invalidate_reach(&mut self) {
        self.reach_epoch = self.reach_epoch.wrapping_add(1);
        self.reach_cache = None;
    }

    /// Allocates an empty vector in the store's allocator.
    fn alloc_vec<T>(&self) -> Vec<T, A> {
        Vec::new_in(self.alloc.clone())
    }

    /// Compaction prunes while the segments hold more than `cap_bytes`.
    pub fn set_cap(&mut self, cap_bytes: u64) {
        self.cfg.cap_bytes = cap_bytes;
    }

    /// Sets the lifetime stream for subsequently committed records without a batch override.
    pub fn set_temperature(&mut self, temperature: format::Temperature) {
        self.temperature = Some(temperature);
    }

    fn commit_temperature(&self, namespace: Namespace) -> format::Temperature {
        use format::Temperature::{Cold, Hot, Warm};
        if let Some(temperature) = self.temperature {
            return temperature;
        }
        if namespace != Namespace::LOCAL {
            return format::Temperature::for_namespace(namespace);
        }
        self.roots_pending
            .iter()
            .filter_map(|edit| match edit {
                RootEdit::Set { life_ns, renew_only: false, .. } => Some(match *life_ns {
                    NEVER => Warm,
                    life if life >= 2 * ROOT_LIFE_NS => Cold,
                    life if life < ROOT_LIFE_NS => Hot,
                    _ => Warm,
                }),
                RootEdit::Set { renew_only: true, .. } | RootEdit::EnsureFresh { .. } | RootEdit::Access { .. }
                | RootEdit::Unset(_) | RootEdit::Lease { .. } | RootEdit::Release => None,
            })
            .reduce(|first, next| if first == next { first } else { Warm })
            .unwrap_or(Warm)
    }

    /// The store's configured byte budget (`u64::MAX` = unlimited).
    pub fn cap_bytes(&self) -> u64 {
        self.cfg.cap_bytes
    }

    /// The high watermark (`WATERMARK_HIGH_PCT`% of `cap_bytes`): root eviction triggers
    /// once committed and live bytes exceed this threshold.
    pub fn high_watermark_bytes(&self) -> u64 {
        watermark_bytes(self.cfg.cap_bytes, WATERMARK_HIGH_PCT)
    }

    /// The low watermark (`WATERMARK_LOW_PCT`% of `cap_bytes`): S3-FIFO evicts roots down
    /// toward this threshold for hysteresis.
    pub fn low_watermark_bytes(&self) -> u64 {
        watermark_bytes(self.cfg.cap_bytes, WATERMARK_LOW_PCT)
    }

    /// Whether total committed segment bytes exceed the high watermark of a finite budget.
    pub fn over_budget(&self) -> bool {
        self.cfg.cap_bytes != u64::MAX && self.manifest.bytes() > self.high_watermark_bytes()
    }

    /// Protects `name` from this process's budget eviction.
    fn mark_touched_root(&mut self, name: &str) {
        if self.is_touched_root(name) {
            return;
        }
        self.touched_roots.insert(blaze_own::String::from_str_in(name, self.alloc.clone()));
        self.invalidate_reach();
    }

    /// Whether `name` was set or renewed by this process (including fresh no-op renewals).
    fn is_touched_root(&self, name: &str) -> bool {
        self.touched_roots.contains(name)
    }

    /// The bytes this generation's segments hold.
    pub fn bytes(&self) -> u64 {
        self.manifest.bytes()
    }

    /// The segments this generation names, oldest first: `(id, records)`.
    pub fn segments(&self) -> Vec<(u64, u32), A> {
        let mut out = Vec::with_capacity_in(self.manifest.segments.len(), self.alloc.clone());
        out.extend(self.manifest.segments.iter().map(|it| (it.id, it.count)));
        out
    }

    /// Segments available locally in this generation after mapping the store.
    pub fn mapped_segments(&self, namespace: Namespace) -> impl Iterator<Item = &Segment> {
        self.manifest.segments.iter().filter(move |it| {
            it.namespace == namespace && self.by_id.get(&it.id).is_some()
        })
    }

    #[cfg(test)]
    pub(crate) fn segment_touched(&self, id: u64) -> Option<u64> {
        self.manifest.segments.iter().find(|it| it.id == id).map(|it| it.touched)
    }

    /// The roots this generation names: `(name, record key)`.
    pub fn roots(&self) -> Vec<(String, Key), A> {
        let mut out = Vec::with_capacity_in(self.manifest.roots.len(), self.alloc.clone());
        out.extend(self.manifest.roots.iter().map(|it| (it.name.clone(), Key(it.key))));
        out
    }

    /// A live slot's row is the number of live slots strictly before it.
    fn root_row(&self, slot: usize) -> Option<usize> {
        if self.root_positions.retired_total == 0 {
            return Some(slot);
        }
        self.live_root_span(0, slot)
    }

    /// Both callers choose a start on the Fenwick prefix path from end.
    fn live_root_span(&self, start: usize, mut end: usize) -> Option<usize> {
        let mut count = 0;
        while end > start {
            self.count_reach_work();
            count += *self.root_positions.live.get(end - 1)?;
            end &= end - 1;
        }
        Some(count)
    }

    fn retire_root_slot(&mut self, mut slot: usize) {
        self.root_positions.retired_total += 1;
        while let Some(count) = self.root_positions.live.get_mut(slot) {
            *count -= 1;
            self.count_reach_work();
            slot |= slot + 1;
        }
    }

    fn root_position(&self, name: &str) -> Option<usize> {
        self.root_row(*self.root_positions.names.get(name)?)
    }

    fn named_row(&self, name: &str) -> Option<&Root> {
        self.manifest.roots.get(self.root_position(name)?)
    }

    fn has_expired_roots(&self, now_ns: u64) -> bool {
        !format::unexpired(self.root_positions.earliest, now_ns)
    }

    fn rebuild_root_positions(&mut self) {
        self.root_positions = RootPositions::new(self.alloc.clone());
        self.count_reach_units(self.manifest.roots.len());
        for (at, root) in self.manifest.roots.iter().enumerate() {
            self.count_reach_work();
            self.root_positions.live.push((at + 1) - (at & (at + 1)));
            self.root_positions.insert(at, root, &self.sidecar);
        }
    }

    /// The record the root `name` names, when the head names it unexpired at the store's clock
    /// (its last completion's wall time): what a writer renewing a root reads first, so an
    /// expired root, whose records a slice may have swept, is never named again.
    pub fn root_named(&self, name: &str) -> Option<Key> {
        self.named_row(name).filter(|it| it.live_at(self.now_ns)).map(|it| Key(it.key))
    }

    /// The roots this generation names with their expiry: `(name, record key, expires ns)`
    /// ([`format::NEVER`]: none).
    pub fn roots_expiring(&self) -> Vec<(String, Key, u64), A> {
        let mut out = Vec::with_capacity_in(self.manifest.roots.len(), self.alloc.clone());
        out.extend(self.manifest.roots.iter().map(|it| (it.name.clone(), Key(it.key), it.expires_ns)));
        out
    }

    /// Zero-allocation lookup of root `name` in the current manifest: returns its record key and
    /// the generation that wrote/updated it (used as a segment-locality probe hint).
    pub fn root_target(&self, name: &str) -> Option<(Key, u64)> {
        self.named_row(name).map(|it| (Key(it.key), it.generation))
    }

    /// Stage a hit after a successful root read. A concurrent replacement never inherits a
    /// hit for the old key, and the next flip combines the delta with other writers' hits.
    pub(super) fn note_root_hit(&mut self, name: &str, key: Key) {
        let Some(root) = self.named_row(name).filter(|it| it.key == key.0 && it.live_at(self.now_ns)) else { return };
        let count = root.fifo.hits();
        self.mark_touched_root(name);
        if count == 3 {
            return;
        }
        for edit in self.roots_pending.iter_mut().rev() {
            if let RootEdit::Access { name: prior, key: old, hits } = edit {
                if prior == name && *old == key {
                    *hits = (*hits + 1).min(3);
                    return;
                }
            }
        }
        self.roots_pending.push(RootEdit::Access { name: name.to_owned(), key, hits: 1 });
    }

    /// Number of active leases named by the current manifest, without allocating.
    pub fn leases_len(&self) -> usize {
        self.manifest.leases.len()
    }

    /// Sets an optional segment-generation locality hint consulted by [`Plain::find`].
    pub fn set_probe_hint(&mut self, generation: Option<u64>) {
        self.hint_gen = generation;
    }

    /// Whether [`Plain::commit`] / [`Plain::commit_records`] with empty inputs has any pending
    /// work (held records, root edits, open stamps, acknowledged loss marks, or a folded
    /// compaction slice). Fresh roots constrain the next real flip but do not change the
    /// manifest, even when retained across commands on a reused store.
    pub fn needs_commit(&self) -> bool {
        self.holds_uncommitted() || self.pending_metadata()
    }

    fn pending_metadata(&self) -> bool {
        !self.staged_segments.is_empty()
            || !self.roots_pending.is_empty()
            || (self.released && self.leased)
            || self.pending_stamps()
            || self.folding.is_some()
            || !self.clearable.is_empty()
    }

    /// Whether any root edits (`Set` / `Unset`) or fresh-shortcut relied roots are currently
    /// staged for the next commit transaction. Intermediate flushes use the payload scope
    /// while these edits are pending, preserving the answer's fate group.
    pub fn has_pending_roots(&self) -> bool {
        self.roots_pending
            .iter()
            .any(|it| matches!(it, RootEdit::Set { .. } | RootEdit::Unset(_)))
            || !self.roots_relied.is_empty()
    }

    /// Unknown boot IDs cannot prove a row. Only seal such a file after this
    /// process verified its mapping, including the full segment digest.
    fn can_seal(&self, seg: &Segment) -> bool {
        self.boot.proof(seg) == ProofKind::Recorded
            || (self.cfg.boot == 0 && self.by_id.get(&seg.id).and_then(|&at| self.maps.get(at)).is_some_and(|map| map.seg().digest == seg.digest))
    }

    /// Whether [`Plain::seal`] can seal a segment, backfill its accelerator, or record a stamp.
    pub fn needs_seal(&self) -> bool {
        self.pending_stamps() || self.manifest.segments.iter().any(|seg| {
            seg.local && !self.dropped.contains(&seg.id)
                && if seg.sealed { !self.sidecar.has_sealed(seg) } else { self.can_seal(seg) }
        })
    }

    /// Whether row `row` of `self.manifest.segments` may contain `key` according to its
    /// verified per-segment Ribbon filter (never returns `false` for earlier-boot unsealed
    /// crash-tail segments or segments without a valid filter).
    #[inline]
    pub(super) fn may_contain_row(&self, row: usize, key: &Key) -> bool {
        let Some(seg) = self.manifest.segments.get(row) else {
            return true;
        };
        if seg.count == 0 {
            return false;
        }
        if self.boot.proof(seg) == ProofKind::Check {
            return true;
        }
        let may_contain = self.sidecar.may_contain(seg, &key.0.0, self.plant() == Plant::TrustsCorruptSidecar);
        if !may_contain {
            self.note_ribbon_rejection();
        }
        may_contain
    }

    fn note_ribbon_rejection(&self) {
        let mut counts = self.sealed_index_probes.get();
        counts.ribbon_rejects = counts.ribbon_rejects.saturating_add(1);
        self.sealed_index_probes.set(counts);
    }

    /// Shared mapped `ribbon` sidecar handle for [`super::snapshot::Snapshot`] (one clone per
    /// snapshot, zero per-segment `Mapping` clones).
    pub(crate) fn sidecar_shared_mapped(&self) -> Option<SidecarMapped> {
        self.sidecar.shared_mapped()
    }

    /// Lightweight `Send + Sync` Sidecar handle for `seg` (for [`super::snapshot::Snapshot`]);
    /// mapped-record CRC verification is deferred lazily to the first probe of `seg`.
    pub(crate) fn sidecar_ref_for(&self, seg: &Segment) -> Option<SnapshotSidecar> {
        if self.boot.proof(seg) == ProofKind::Check {
            return None;
        }
        self.sidecar.snapshot_ref(seg, self.plant() == Plant::TrustsCorruptSidecar)
    }

    fn missing_sidecar_record(&self, seg: &Segment) -> bool {
        if seg.sealed { !self.sidecar.has_sealed(seg) } else { !self.sidecar.has(seg) }
    }

    /// Records a newly built framed Sidecar record for `digest`, awaiting the next flip.
    fn record_pending_sidecar(&mut self, digest: ContentId, record: SidecarRecord) {
        if record.as_slice().is_empty() {
            return;
        }
        if let Some((_, existing)) = self.pending_sidecar_slots.get(&digest.0).and_then(|&at| self.pending_sidecar.get_mut(at)) {
            *existing = record;
        } else {
            self.pending_sidecar_slots.insert(digest.0, self.pending_sidecar.len());
            with (alloc = SIDECAR_OWNER.handle()) {
                self.pending_sidecar.push((digest, record));
            }
        }
    }

    fn staged_digests(segments: &[StagedSegment]) -> Map<[u8; 32], (), BuildKeyHasher, Kept> {
        let mut digests = Map::new(MapOpts {
            hasher: BuildKeyHasher::default(), alloc: SIDECAR_ALLOC, capacity: Some(segments.len()),
        });
        for item in segments {
            digests.insert(item.seg.digest.0, ());
        }
        digests
    }

    fn keep_private_sidecars(&mut self) {
        self.pending_sidecar_slots.clear();
        if self.pending_sidecar.is_empty() {
            return;
        }
        let staged = Self::staged_digests(self.staged_segments.as_slice());
        self.pending_sidecar.retain_mut(|(digest, _)| staged.contains_key(&digest.0));
        for (at, (digest, _)) in self.pending_sidecar.iter().enumerate() {
            self.pending_sidecar_slots.insert(digest.0, at);
        }
    }

    /// Project the generation only for a full rewrite. Appends inspect the pending
    /// records and mapped runs awaiting backfill, independently of manifest size.
    fn prepare_staged_sidecar(&mut self, change: &Change<A>) -> Option<(StagedSidecar, Effect)> {
        let compact_sidecar = matches!(change, Change::Compact { .. });
        let payloads_only = matches!(change, Change::Commit { scope: CommitScope::PayloadsOnly, .. });

        let folded = if matches!(change, Change::Commit { scope: CommitScope::All, .. }) { self.folding.as_ref() } else { None };
        let (drop_candidates, add_slice_seg, evict_plan): (&[u64], Option<Segment>, Option<&EvictPlan<A>>) = match change {
            Change::Compact { seg, candidates, evict, .. } => (candidates.as_slice(), *seg, evict.as_ref()),
            Change::Commit { .. } => match folded {
                Some(slice) => (slice.candidates.as_slice(), slice.seg, slice.evict.as_ref()),
                None => (&[], None, None),
            },
            Change::Stamp | Change::Adopt { .. } | Change::Publish { .. } | Change::Seal { .. } => (&[], None, None),
        };

        self.sidecar.drain_corrupt(|id| self.by_id.contains_key(&id));
        let backfill = matches!(change, Change::Commit { .. } | Change::Compact { .. } | Change::Seal { .. });
        let mut pending_bytes: u64 = self.pending_sidecar.iter().map(|(_, rec)| rec.as_slice().len().widen_to::<u64>()).sum();
        let rewrite = self.sidecar.has_torn_tail() || self.sidecar.needs_compact(pending_bytes, !compact_sidecar);
        if !rewrite && (!backfill || !self.sidecar.has_missing()) {
            return None;
        }

        // A dropped id excludes the old segment but can be supplied anew by
        // this commit. Track both states in one table, preserving first writer.
        let mut projected: Map<u64, bool, BuildKeyHasher, Kept> = Map::new(MapOpts {
            hasher: BuildKeyHasher::default(),
            alloc: SIDECAR_ALLOC,
            capacity: Some(if rewrite { self.manifest.segments.len() } else { drop_candidates.len() }),
        });
        for &id in drop_candidates {
            projected.insert(id, false);
        }
        let mut backfilled_any = false;
        if backfill {
            for (digest, sealed) in self.sidecar.missing() {
                let id = format::segment_id(&digest);
                if (!payloads_only && self.dropped.contains(&id))
                    || projected.contains_key(&id)
                    || self.pending_sidecar_slots.contains_key(&digest.0)
                {
                    continue;
                }
                let Some(mapped) = self.by_id.get(&id).and_then(|&at| self.maps.get(at)) else { continue };
                if mapped.seg().digest == digest {
                    let rec = if sealed {
                        SidecarBuilder::build_sealed_from_run(mapped.run(), &digest)
                    } else {
                        SidecarBuilder::build_ribbon_from_run(mapped.run(), &digest)
                    };
                    if !rec.as_slice().is_empty() {
                        pending_bytes = pending_bytes.saturating_add(rec.as_slice().len().widen_to::<u64>());
                        let idx = self.pending_sidecar.len();
                        with (alloc = SIDECAR_OWNER.handle()) {
                            self.pending_sidecar.push((digest, rec));
                        }
                        self.pending_sidecar_slots.insert(digest.0, idx);
                        backfilled_any = true;
                    }
                }
            }
        }

        if !rewrite && !backfilled_any {
            return None;
        }

        with (alloc = SIDECAR_OWNER.handle()) {
            let mut proj_segs = CapVec::with_capacity(self.manifest.segments.len().saturating_add(4));
            let mut proj_root_digests = CapVec::with_capacity(self.manifest.roots.len().saturating_add(4));

            projected.reserve(self.manifest.segments.len().saturating_sub(projected.len()));
            for seg in self.manifest.segments.iter() {
                if !seg.local || (!payloads_only && self.dropped.contains(&seg.id)) || projected.get(&seg.id) == Some(&false) {
                    continue;
                }
                projected.insert(seg.id, true);
                proj_segs.push(seg.digest);
            }
            if let Some(seg) = add_slice_seg {
                if seg.local && projected.insert(seg.id, true) != Some(true) {
                    proj_segs.push(seg.digest);
                }
            }
            if let Change::Commit { segs, .. } = change {
                for item in segs.iter() {
                    if item.seg.local && projected.insert(item.seg.id, true) != Some(true) {
                        proj_segs.push(item.seg.digest);
                    }
                }
            }
            {
                let mut removed_root_names = CapVec::with_capacity(
                    evict_plan.map_or(0, EvictPlan::len).saturating_add(match change {
                        Change::Commit { roots, .. } => roots.len(),
                        Change::Compact { .. } | Change::Stamp | Change::Adopt { .. } | Change::Publish { .. }
                        | Change::Seal { .. } => 0,
                    }),
                );
                if let Some(plan) = evict_plan {
                    for (name, _) in plan.iter() {
                        removed_root_names.push(name);
                    }
                }
                if let Change::Commit { roots, .. } = change {
                    for edit in roots.iter() {
                        if let RootEdit::Set { name, renew_only: false, .. } | RootEdit::Unset(name) = edit {
                            removed_root_names.push(name.as_str());
                        }
                    }
                }
                removed_root_names.sort_unstable();
                for root in self.manifest.roots.iter() {
                    if (!payloads_only && !root.live_at(self.now_ns))
                        || removed_root_names.binary_search(&root.name.as_str()).is_ok()
                    {
                        continue;
                    }
                    proj_root_digests.push(self.sidecar.root_digest(&root.key));
                }
            }
            if let Change::Commit { roots, .. } = change {
                for edit in roots.iter() {
                    if let RootEdit::Set { key, renew_only: false, .. } = edit {
                        proj_root_digests.push(self.pending_root_digests.digest(&self.sidecar, &key.0));
                    }
                }
            }
            proj_root_digests.sort_unstable();
            proj_root_digests.dedup();
            proj_segs.sort_unstable();
            proj_segs.dedup();

            // Build the complete compact `ribbon` bytes OUTSIDE the exclusive flip lock (lazy CRC-32C
            // verification of existing mapped records happens here so lock hold time is O(1)).
            // fits: the live filters are mapped or held in this process's memory.
            let Ok(estimated) = usize::try_from(self.sidecar.live_bytes().checked_add(pending_bytes)?) else { return None };
            if estimated > (usize::MAX >> 1) {
                return None;
            }
            let mut bytes = effect_bytes(estimated);
            for want in proj_segs.iter().chain(proj_root_digests.iter()) {
                if let Some(&idx) = self.pending_sidecar_slots.get(&want.0) {
                    bytes.extend_from_slice(self.pending_sidecar.get(idx)?.1.as_slice());
                } else if let Some(raw) = self.sidecar.raw_record_digest(want) {
                    bytes.extend_from_slice(raw);
                    if let Some(frame) = self.sidecar.reverse_frame(want) {
                        bytes.extend_from_slice(frame);
                    }
                }
            }
            Coverage::projected(&proj_root_digests).append(self.manifest.generation.checked_add(1)?, &mut bytes);
            let temp = self.sidecar_temp_file();
            let len = bytes.len().widen_to::<u64>();
            let info = StagedSidecar { file: temp.share(), base_gen: self.manifest.generation, len };
            let effect = Effect::WriteUnsynced { file: temp, bytes, tag: self.tag(SIDECAR_STAGE, 0) };
            Some((info, effect))
        }
    }

    /// Plans the optional `ribbon` sidecar write from the selected live prefix,
    /// running strictly under the exclusive `flip` lock.
    ///
    /// Heavy multi-MB compaction/backfill bytes are NEVER built or written under the lock: they
    /// were already staged to a temporary file in `Phase::StagingSidecar` before acquiring `flip`.
    /// Under the lock we ONLY perform either:
    /// - an O(1) atomic `Effect::RenameUnsynced` of the staged temp file over `ribbon` when
    ///   `staged_ok && base_gen == staged.base_gen` (no concurrent commit or folded-slice abort
    ///   invalidated the staged snapshot); or
    /// - a tiny O(new records) `Effect::Append` of `self.pending_sidecar` (leaving any stale staged
    ///   temp file to be unlinked via `SIDECAR_CLEANUP` after unlock).
    /// Returns `(effect, replaced, written_bytes)`.
    fn plan_sidecar_effect(
        &self,
        live_pending: usize,
        single_append: Option<Vec<u8>>,
        base_gen: u64,
        staged_ok: bool,
        staged: &Option<StagedSidecar>,
        delta: &SidecarDelta,
    ) -> Option<(Effect, bool, u64)> {
        if let Some(info) = staged.as_ref().filter(|info| staged_ok && info.base_gen == base_gen) {
            return Some((
                Effect::RenameUnsynced {
                    from: info.file.share(),
                    to: self.sidecar_file.share(),
                    tag: self.tag(SIDECAR_WRITE, 0),
                },
                true,
                info.len,
            ));
        }
        if self.sidecar.has_torn_tail() {
            return None;
        }
        let mut bytes = if live_pending == 0 {
            effect_bytes(0)
        } else if let Some(bytes) = single_append {
            bytes
        } else {
            let records = self.pending_sidecar.get(..live_pending)?;
            let mut bytes = effect_bytes(records.iter().map(|(_, rec)| rec.as_slice().len()).sum());
            for (_, record) in records {
                bytes.extend_from_slice(record.as_slice());
            }
            bytes
        };
        self.sidecar.next_coverage(delta).append(base_gen.checked_add(1)?, &mut bytes);
        if bytes.is_empty() {
            return None;
        }
        let len = bytes.len().widen_to::<u64>();
        Some((Effect::Append { file: self.sidecar_file.share(), bytes, tag: self.tag(SIDECAR_WRITE, 0) }, false, len))
    }

    /// Whether this process currently holds the exclusive `flip` lock (for DST lock-hold checks).
    #[cfg(test)]
    pub(crate) fn holds_flip_lock(&self) -> bool {
        self.holds_lock
    }

    /// The leases this generation names: `(holder's nonce, expires ns)`.
    pub fn leases(&self) -> Vec<(u64, u64), A> {
        let mut out = Vec::with_capacity_in(self.manifest.leases.len(), self.alloc.clone());
        out.extend(self.manifest.leases.iter().map(|it| (it.holder, it.expires_ns)));
        out
    }

    /// This process holds the flip lock for a flip of cleanup's own (a slice not folded into a
    /// commit): what another process's wait on the lock then waits for (cleanup_tests counts
    /// these; the folded slice makes none).
    #[cfg(test)]
    pub(crate) fn cleanup_holds_lock(&self) -> bool {
        self.holds_lock && matches!(&self.phase, Phase::Flipping(flip) if matches!(flip.change, Change::Compact { .. }))
    }

    fn stop(&mut self, why: StoreError) {
        self.planning_compact = None;
        self.broken = Some(why);
        self.phase = Phase::Broken;
    }

    /// Opens the head and its manifest alongside the optional read-only Ribbon sidecar map.
    #[blaze::max_complexity(O(1))]
    pub fn open(&mut self, effects: &mut Vec<Effect>) {
        if !matches!(self.phase, Phase::New) {
            return;
        }
        self.phase = Phase::ReadHead(Ctx::Open);
        self.sidecar_loading = true;
        effects.push(Effect::ReadAll { file: self.head.share(), tag: self.tag(HEAD_READ, 0) });
        effects.push(Effect::Map { file: self.sidecar_file.share(), extent: Extent::Whole, tag: self.tag(SIDECAR_MAP, 0) });
    }

    // ---- reads: no lock, no write to anything shared ----

    /// The newest committed entry of `key` in the mapped segments of `spaces`, asked in the
    /// order given (each namespace's segments newest first): one probe of each segment's index
    /// until one holds it. Each segment here is proved ([`Verified`]): the probe reads the entry
    /// it lands on and checks nothing (its layout was checked once, with every byte), so a
    /// lookup cannot fail.
    ///
    /// The MAPPED rows alone, in probe order: every row once the store is whole
    /// ([`Plain::map_all`]); before that only [`Plain::find`] reaches the rest, and the `&self`
    /// reads that call this require a whole store. (A put asks it before whole: it sees what is
    /// mapped, and the commit, which needs a whole store, refuses two values under one key.)
    fn find_in(&self, spaces: &[Namespace], key: &Key) -> Option<(usize, Entry)> {
        if self.plant() == Plant::IgnoresNamespace {
            if let Some(hit) = self.probe_staged(None, key) {
                return Some(hit);
            }
            return self
                .view
                .iter()
                .filter_map(|&row| self.mapped_row(row))
                .find_map(|at| self.probe(at, key));
        }
        spaces.iter().find_map(|space| {
            if let Some(hit) = self.probe_staged(Some(*space), key) {
                return Some(hit);
            }
            self.view
                .iter()
                .filter(|&&row| self.manifest.segments.get(row).is_some_and(|seg| seg.namespace == *space))
                .filter_map(|&row| self.mapped_row(row))
                .find_map(|at| self.probe(at, key))
        })
    }

    fn probe_staged(&self, space: Option<Namespace>, key: &Key) -> Option<(usize, Entry)> {
        self.staged_segments.iter().rev()
            .filter(|item| space.map_or(true, |ns| item.seg.namespace == ns))
            .find_map(|item| self.probe(item.map_idx, key))
    }

    pub(super) fn staged_segments_len(&self) -> usize {
        self.staged_segments.len()
    }

    pub(super) fn staged_bytes(&self) -> u64 {
        self.staged_segments
            .iter()
            .map(|item| item.seg.file_len())
            .fold(0u64, u64::saturating_add)
    }

    pub(super) fn staged_rows_in(&self, space: Namespace) -> impl Iterator<Item = (usize, usize)> + '_ {
        self.staged_segments.iter().enumerate().rev()
            .filter(move |(_, item)| item.seg.namespace == space)
            .map(move |(i, item)| (self.manifest.segments.len() + i, item.map_idx))
    }

    fn probe(&self, at: usize, key: &Key) -> Option<(usize, Entry)> {
        self.probe_index(at, key).1
    }

    pub(super) fn probe_counted(&mut self, at: usize, key: &Key) -> Option<(usize, Entry)> {
        let (probes, hit) = self.probe_index(at, key);
        self.probes.probes = self.probes.probes.saturating_add(probes);
        hit
    }

    /// Return the number of index probes and the hit, if any. Empty segments and Ribbon
    /// rejections skip the index entirely. An index miss still counts as one probe.
    fn probe_index(&self, at: usize, key: &Key) -> (u64, Option<(usize, Entry)>) {
        use super::verified::IndexProbe;
        let Some(mapped) = self.maps.get(at) else { return (0, None) };
        let seg = mapped.seg();
        if seg.count == 0 {
            return (0, None);
        }
        if mapped.boot() != self.boot {
            return (0, None);
        }
        let accel = if self.boot.proof(seg) == ProofKind::Check {
            None
        } else {
            self.sidecar.accel(seg, self.plant() == Plant::TrustsCorruptSidecar)
        };
        let row = match mapped.find(key, accel) {
            IndexProbe::Sorted(row) => row,
            IndexProbe::Learned(row) => {
                if row.is_some() {
                    let mut counts = self.sealed_index_probes.get();
                    counts.re_pgm_hits = counts.re_pgm_hits.saturating_add(1);
                    self.sealed_index_probes.set(counts);
                }
                row
            }
            IndexProbe::RibbonRejected => {
                self.note_ribbon_rejection();
                return (0, None);
            }
            IndexProbe::Perfect(row) => {
                if row.is_some() {
                    let mut counts = self.sealed_index_probes.get();
                    counts.ptrhash_hits = counts.ptrhash_hits.saturating_add(1);
                    self.sealed_index_probes.set(counts);
                }
                row
            }
        };
        let hit = row.and_then(|row| {
            let run = mapped.run();
            let start = row.checked_mul(ENTRY)?;
            Some((at, Entry::read(run.get(start..start.checked_add(ENTRY)?)?)))
        });
        (1, hit)
    }

    /// [`Plain::get`] in `spaces` alone, asked in their order (the caller's, never more): for
    /// each, what this process holds uncommitted under it, then its committed segments.
    pub fn get_in(&self, spaces: &[Namespace], key: &Key) -> Option<Got<'_>> {
        if !self.eager {
            return None;
        }
        self.get_mapped_in(spaces, key)
    }

    /// Internal lookup across uncommitted batches and already-mapped segments only, for commit
    /// paths that have already mapped every Sidecar-matching segment for the keys being queried
    /// ([`Plain::map_for_commit`], [`Plain::map_for_commit_roots`]).
    fn get_mapped_in(&self, spaces: &[Namespace], key: &Key) -> Option<Got<'_>> {
        for space in spaces {
            if let Some((held, entry)) = self.held_batch_in(*space, key) {
                return Some(Got { tag: entry.tag, namespace: *space, bytes: held.batch.payload(&entry) });
            }
            if let Some((mapped, entry)) = self.find_in(core::slice::from_ref(space), key)
                .and_then(|(at, entry)| self.maps.get(at).map(|mapped| (mapped, entry)))
            {
                let mut checks = self.checks.get();
                checks.reads = checks.reads.saturating_add(1);
                self.checks.set(checks);
                return Some(Got { tag: entry.tag, namespace: mapped.seg().namespace, bytes: mapped.payload(&entry) });
            }
        }
        if self.plant() == Plant::IgnoresNamespace {
            return self.held.iter().chain(self.sealed.iter()).find_map(|held| held.entry(key).map(|entry| Got { tag: entry.tag, namespace: held.batch.namespace, bytes: held.batch.payload(entry) }));
        }
        None
    }

    /// The proved segment `at` of this process's maps, for the store handle's table.
    pub(crate) fn try_mapped_at(&self, at: usize) -> Option<&Verified> {
        self.maps.get(at)
    }

    #[cfg(test)]
    pub(crate) fn mapped_at(&self, at: usize) -> &Verified {
        &self.maps[at]
    }

    /// How many segments this process has mapped: the handle's table grows to it.
    pub(crate) fn mapped_count(&self) -> usize {
        self.maps.len()
    }

    /// Whether segment `id` was marked dropped locally (e.g. corrupt on open/scrub).
    pub(crate) fn is_segment_dropped(&self, id: u64) -> bool {
        self.dropped.contains(&id)
    }

    /// `(segment_id, file_name)` of mapped segment `at`, for incremental `pread` descriptor opening.
    pub(crate) fn mapped_segment_file(&self, at: usize) -> Option<(u64, &FileName)> {
        let mapped = self.maps.get(at)?;
        Some((mapped.seg().id, mapped.file()))
    }

    #[cfg(test)]
    pub(super) fn reverse_probes(&self) -> (usize, usize) {
        self.reverse_probes.get()
    }

    /// How many full checks this process made and records it read; reads check nothing.
    pub fn checks(&self) -> Checks {
        self.checks.get()
    }

    /// The ids of the segments this process checked in full: each at most once a boot.
    pub fn fully_checked(&self) -> &[u64] {
        &self.checked_ids
    }

    /// The ids of the segments of another boot this process proved by their sealed rows: no
    /// byte of them read at the open.
    pub fn proved_by_seal(&self) -> &[u64] {
        &self.sealed_ids
    }

    /// The ids of the segments the generation this process holds names sealed.
    pub fn sealed_segments(&self) -> Vec<u64, A> {
        let mut out = Vec::new_in(self.alloc.clone());
        out.extend(self.manifest.segments.iter().filter(|it| it.sealed).map(|it| it.id));
        out
    }

    /// The caller's explicit ask (a `scrub` command), never a read's: every record of every
    /// segment mapped here checked against its CRC-32C as its bytes lie now. A byte that changed
    /// on the disk after its segment was proved is found here, or by the consumer that fails on
    /// it; a read never looks.
    pub fn scrub(&self) -> Vec<Corrupt, A> {
        let mut out = Vec::new_in(self.alloc.clone());
        for map in self.maps.iter() {
            map.scrub_into(|row| out.push(row));
        }
        out
    }

    /// The segments of `spaces` this generation names that are not here: what a source is
    /// asked to fetch from on a miss.
    pub fn remote(&self, spaces: &[Namespace]) -> Vec<Segment, A> {
        let mut out = Vec::new_in(self.alloc.clone());
        out.extend(self.manifest.segments.iter().filter(|it| !it.local && spaces.contains(&it.namespace)).copied());
        out
    }

    /// The namespaces reads answer from.
    pub fn reads(&self) -> &[Namespace] {
        &self.cfg.reads
    }

    /// The files of the segments this process has mapped (each once, for its life).
    pub fn mapped_files(&self) -> impl Iterator<Item = &FileName> {
        self.maps.iter().map(|it| it.file())
    }

    /// What this process holds uncommitted under `key` in `namespace`: held, or sealed by the
    /// commit in flight.
    fn held_batch_in(&self, namespace: Namespace, key: &Key) -> Option<(&Held, Entry)> {
        self.held.iter().chain(self.sealed.iter()).filter(|it| it.batch.namespace == namespace).find_map(|held| held.entry(key).map(|entry| (held, *entry)))
    }

    /// The lazy probe's command-private path covers both pending puts and staged mappings.
    fn held_in(&self, namespace: Namespace, key: &Key) -> Option<(&[u8], Entry)> {
        if let Some((held, entry)) = self.held_batch_in(namespace, key) {
            return Some((held.batch.payload(&entry), entry));
        }
        let (at, entry) = self.probe_staged(Some(namespace), key)?;
        Some((self.maps.get(at)?.payload(&entry), entry))
    }

    pub(super) fn held_get(&self, namespace: Namespace, key: &Key) -> Option<Got<'_>> {
        self.held_in(namespace, key).map(|(bytes, entry)| Got { tag: entry.tag, namespace, bytes })
    }

    /// Whether any record is held uncommitted: a reader that finds none asks only the mapped
    /// segments.
    pub(crate) fn holds_uncommitted(&self) -> bool {
        self.held.iter().chain(self.sealed.iter()).any(|it| !it.batch.is_empty())
    }

    /// Whether the store currently holds zero committed local segments and zero uncommitted
    /// records in `held`/`sealed`, so batch puts can skip store probing completely.
    pub fn is_empty_for_reads(&self) -> bool {
        self.view.is_empty() && self.staged_segments.is_empty() && !self.holds_uncommitted()
    }

    /// Parallel read-namespace probe of `keys` across uncommitted `held`/`sealed` batches and
    /// already-mapped committed segments in `self.cfg.reads` order (requires [`Plain::whole`]).
    ///
    /// Returns one entry per key in `keys`:
    /// - `Ok(None)` when absent across all read namespaces;
    /// - `Ok(Some(ReadProbeHit::Held(ns)))` when present in `self.held`/`self.sealed` of `ns`;
    /// - `Ok(Some(ReadProbeHit::Mapped(map_idx, entry)))` when present in `self.maps[map_idx]`.
    pub(super) fn probe_reads_batch_par<P: Par>(
        &self,
        keys: &[Key],
        par: &P,
        scratch: blaze_own::Alloc<'_>,
    ) -> Result<CapVec<Option<ReadProbeHit>>, StoreError> {
        if let Some(why) = &self.broken {
            return Err(why.clone());
        }
        if !self.ready() {
            return Err(StoreError::Busy { phase: self.what() });
        }
        if !self.eager {
            return Err(StoreError::Other { what: "batch reads require Plain::map_all first" });
        }
        let count = keys.len();
        with (alloc = scratch) {
            let mut out = CapVec::with_capacity(count);
            out.resize(count, None);
            if count == 0 || (self.maps.is_empty() && !self.holds_uncommitted()) {
                return Ok(out);
            }
            let ignores_ns = self.plant() == Plant::IgnoresNamespace;
            // Build per-namespace probe lists in exact `self.cfg.reads` order matching `find_in`.
            let mut probe_segs = CapVec::with_capacity(self.view.len());
            let mut space_ranges = CapVec::with_capacity(self.cfg.reads.len().max(1));
            if ignores_ns {
                probe_segs.extend_from_iter(self.staged_segments.iter().rev().map(|item| (item.map_idx, self.sidecar_ref_for(&item.seg))));
                for &row in self.view.iter() {
                    let Some(seg) = self.manifest.segments.get(row) else { continue };
                    if seg.count == 0 {
                        continue;
                    }
                    if let Some(at) = self.mapped_row(row) {
                        probe_segs.push((at, self.sidecar_ref_for(seg)));
                    }
                }
                space_ranges.push((Namespace::LOCAL, 0, probe_segs.len()));
            } else {
                for &space in self.cfg.reads.iter() {
                    let start = probe_segs.len();
                    probe_segs.extend_from_iter(self.staged_segments.iter().rev()
                        .filter(|item| item.seg.namespace == space)
                        .map(|item| (item.map_idx, self.sidecar_ref_for(&item.seg))));
                    for &row in self.view.iter() {
                        let Some(seg) = self.manifest.segments.get(row) else { continue };
                        if seg.count == 0 || seg.namespace != space {
                            continue;
                        }
                        if let Some(at) = self.mapped_row(row) {
                            probe_segs.push((at, self.sidecar_ref_for(seg)));
                        }
                    }
                    space_ranges.push((space, start, probe_segs.len()));
                }
            }
            let has_held = self.holds_uncommitted();
            let sidecar_shared = self.sidecar_shared_mapped();
            let sidecar_ref = sidecar_shared.as_ref();
            let maps = self.maps.as_slice();
            let probe_slice = probe_segs.as_slice();
            let ranges_slice = space_ranges.as_slice();
            let held_slice = self.held.as_slice();
            let sealed_slice = self.sealed.as_slice();
            let probe_one = |key: &Key| -> Option<ReadProbeHit> {
                if ignores_ns {
                    if has_held {
                        if let Some(held) = held_slice.iter().chain(sealed_slice.iter()).find(|h| h.entry(key).is_some()) {
                            return Some(ReadProbeHit::Held(held.batch.namespace));
                        }
                    }
                    return probe_slice.iter().find_map(|(at, sidecar)| {
                        let mapped = maps.get(*at)?;
                        let run = mapped.run();
                        let i = match sidecar {
                            Some(sidecar) => sidecar.probe_segment(sidecar_ref, run, key).row(),
                            None => format::find(run, &key.0),
                        }?;
                        let slice = run.get(i.saturating_mul(ENTRY)..i.saturating_add(1).saturating_mul(ENTRY))?;
                        Some(ReadProbeHit::Mapped(*at, Entry::read(slice)))
                    });
                }
                for &(space, start, end) in ranges_slice {
                    if has_held
                        && held_slice
                            .iter()
                            .chain(sealed_slice.iter())
                            .any(|h| h.batch.namespace == space && h.entry(key).is_some())
                    {
                        return Some(ReadProbeHit::Held(space));
                    }
                    if let Some(hit) = probe_slice.get(start..end)
                        .and_then(|slice| slice.iter().find_map(|(at, sidecar)| {
                            let mapped = maps.get(*at)?;
                            let run = mapped.run();
                            let i = match sidecar {
                                Some(sidecar) => sidecar.probe_segment(sidecar_ref, run, key).row(),
                                None => format::find(run, &key.0),
                            }?;
                            let entry_bytes = run.get(i.saturating_mul(ENTRY)..i.saturating_add(1).saturating_mul(ENTRY))?;
                            Some(ReadProbeHit::Mapped(*at, Entry::read(entry_bytes)))
                        }))
                    {
                        return Some(hit);
                    }
                }
                None
            };
            if count >= PAR_TWO_VALUES_MIN_KEYS && par.workers() > 1 {
                let grain = crate::ceil_ratio(count, par.workers().saturating_mul(2)).max(16);
                par.for_each_mut_chunks(out.as_mut_slice(), grain, |start, chunk| {
                    for (offset, slot) in chunk.iter_mut().enumerate() {
                        if let Some(key) = keys.get(start.saturating_add(offset)) {
                            *slot = probe_one(key);
                        }
                    }
                });
            } else {
                for (slot, key) in out.iter_mut().zip(keys.iter()) {
                    *slot = probe_one(key);
                }
            }
            Ok(out)
        }
    }

    /// The record under `key`, read in place from its proved segment's mapping: no check (the
    /// segment's bytes were proved once, `Verified`).
    pub fn get(&self, key: &Key) -> Option<Got<'_>> {
        self.get_in(&self.cfg.reads, key)
    }

    /// Where the committed record under `key` lies in `spaces` (asked in their order), for a
    /// read into the caller's buffer (`pread`) of a proved segment. Records put and not
    /// committed are [`Plain::get`]'s.
    pub fn locate_in(&self, spaces: &[Namespace], key: &Key) -> Option<Placed> {
        if !self.eager {
            return None;
        }
        self.find_in(spaces, key).and_then(|(at, entry)| {
            let mapped = self.maps.get(at)?;
            let mut checks = self.checks.get();
            checks.reads = checks.reads.saturating_add(1);
            self.checks.set(checks);
            Some(Placed { key: *key, tag: entry.tag, namespace: mapped.seg().namespace, segment: mapped.seg().digest, file: mapped.file().share(), at: entry.at, len: entry.len })
        })
    }

    pub fn locate(&self, key: &Key) -> Option<Placed> {
        self.locate_in(&self.cfg.reads, key)
    }

    pub fn has(&self, key: &Key) -> bool {
        self.get(key).is_some()
    }

    // ---- puts ----

    /// Keeps `value` under `key` in the store's own batch, written by the next commit. A key
    /// already held with the same record is a no-op; with other bytes, a refusal naming it.
    ///
    /// A matching CRC-32C is a filter. Compare the bytes before eliding a duplicate put.
    pub fn put(&mut self, key: Key, namespace: Namespace, tag: Tag, value: &[u8]) -> Result<Put, PutError> {
        let crc = record_crc(&key.0, tag, value);
        self.put_computed(key, namespace, tag, value, crc)
    }

    /// Records that this unreleased command relied on an immutable committed
    /// record `(seg_id, key)` from `self.maps[map]` (via `get`/`holds`/`Put::Same`/`SkipSame`),
    /// so a mid-command phase commit adopting a newer post-GC manifest never silently drops `key`
    /// from `self.view` without carrying it forward into a leased segment.
    pub(crate) fn note_relied_mapped(&mut self, map: usize, key: ContentId, tag: Tag) {
        if self.released
            || self.cfg.liveness != Liveness::Reached
            || ReservedTag::Pointer.is(tag)
            || self.plant() == Plant::PhaseCommitDropsReliedReads
        {
            return;
        }
        let Some(mapped) = self.maps.get(map) else { return };
        let seg = mapped.seg();
        if !self.cfg.reads.contains(&seg.namespace) || self.staged_segments.iter().any(|item| item.map_idx == map) {
            return;
        }
        if self.leased && seg.generation > self.opened_generation {
            return;
        }
        let seg_id = seg.id;
        self.relied_reads.insert((seg.namespace, key.0), seg_id);
        let storage = Erased::new(&self.alloc);
        if let Err(pos) = self.relied_segs.binary_search(&seg_id) {
            with (alloc = storage.handle()) {
                self.relied_segs.insert_shift(pos, seg_id);
            }
        }
    }

    fn record_committed_keys(&mut self, nexts: &[NextCommit<A>]) -> Result<(), StoreError> {
        let storage = Erased::new(&self.alloc);
        for item in &self.staged_segments {
            if self.cfg.reads.contains(&item.seg.namespace) {
                let run = self.maps.get(item.map_idx).ok_or(StoreError::Other { what: "missing staged segment" })?.run();
                with (alloc = storage.handle()) {
                    self.committed_in_commit.extend_from_iter((0..run.len() / ENTRY).map(|i| (item.seg.namespace, format::key_at(run, i))));
                }
            }
        }
        for next in nexts {
            match next {
                NextCommit::Planned(plan) => {
                    if !self.cfg.reads.contains(&plan.sealed.described.namespace) {
                        continue;
                    }
                    let ns = plan.sealed.described.namespace;
                    with (alloc = storage.handle()) {
                        self.committed_in_commit.reserve(plan.sealed.described.count.widen_to::<usize>());
                    }
                    match &plan.payload {
                        PlannedPayload::Stream(rows) => {
                            with (alloc = storage.handle()) {
                                self.committed_in_commit.extend_from_iter(rows.entries.iter().map(|entry| (ns, entry.key)));
                            }
                        }
                        PlannedPayload::Whole(bytes) => {
                            // fits: the run is inside this contiguous segment.
                            let Ok(start) = usize::try_from(plan.sealed.described.index_at) else {
                                return Err(StoreError::Other { what: "committed index offset exceeds address space" });
                            };
                            let run = bytes.len().checked_sub(FOOTER).and_then(|end| bytes.get(start..end))
                                .ok_or(StoreError::Other { what: "invalid committed index range" })?;
                            with (alloc = storage.handle()) {
                                self.committed_in_commit.extend_from_iter((0..run.len() / ENTRY).map(|i| (ns, format::key_at(run, i))));
                            }
                        }
                    }
                }
                NextCommit::Laid(laid) => {
                    if !self.cfg.reads.contains(&laid.namespace) {
                        continue;
                    }
                    with (alloc = storage.handle()) {
                        self.committed_in_commit.reserve(laid.run.len() / ENTRY);
                    }
                    with (alloc = storage.handle()) {
                        self.committed_in_commit.extend_from_iter((0..laid.run.len() / ENTRY).map(|i| (laid.namespace, format::key_at(&laid.run, i))));
                    }
                }
                NextCommit::Materialize { .. } => {}
            }
        }
        if !self.committed_in_commit.is_empty() {
            self.committed_in_commit.sort_unstable();
            self.committed_in_commit.dedup();
        }
        Ok(())
    }

    #[blaze::max_complexity(O(N log N))]
    fn rebuild_relied_segs(&mut self) {
        let storage = Erased::new(&self.alloc);
        self.relied_segs.clear();
        if self.relied_reads.is_empty() {
            return;
        }
        if self.leased {
            let opened_gen = self.opened_generation;
            with (alloc = storage.handle()) {
                let mut leased_ids = CapVec::with_capacity(self.manifest.segments.len());
                for seg in self.manifest.segments.iter() {
                    if seg.generation > opened_gen {
                        leased_ids.push(seg.id);
                    }
                }
                if !leased_ids.is_empty() {
                    leased_ids.sort_unstable();
                    self.relied_reads.retain(|_, seg_id| leased_ids.binary_search(seg_id).is_err());
                }
            }
        }
        if self.relied_reads.is_empty() {
            return;
        }
        let mut first_id: Option<u64> = None;
        let mut seen: Map<u64, (), BuildKeyHasher, &A> = Map::new(MapOpts {
            hasher: BuildKeyHasher::default(),
            alloc: &self.alloc,
            capacity: None,
        });
        for &seg_id in self.relied_reads.values() {
            match first_id {
                None => first_id = Some(seg_id),
                Some(first) if first == seg_id && seen.is_empty() => {}
                Some(first) => {
                    if seen.is_empty() {
                        seen.insert(first, ());
                    }
                    seen.insert(seg_id, ());
                }
            }
        }
        if seen.is_empty() {
            if let Some(first) = first_id {
                with (alloc = storage.handle()) {
                    self.relied_segs.push(first);
                }
            }
        } else {
            with (alloc = storage.handle()) {
                self.relied_segs.reserve(seen.len());
            }
            for (&seg_id, _) in seen.iter() {
                with (alloc = storage.handle()) {
                    self.relied_segs.push(seg_id);
                }
            }
            self.relied_segs.sort_unstable();
        }
    }

    /// [`Plain::put`] taking a caller-computed [`record_crc`]. A bare checksum cannot
    /// prove which bytes were hashed. Always persist the checksum of the actual value.
    pub fn put_with_crc(&mut self, key: Key, namespace: Namespace, tag: Tag, value: &[u8], _crc: u32) -> Result<Put, PutError> {
        self.put(key, namespace, tag, value)
    }

    fn put_computed(&mut self, key: Key, namespace: Namespace, tag: Tag, value: &[u8], crc: u32) -> Result<Put, PutError> {
        let Some(at) = self.cfg.writes.iter().position(|it| *it == namespace) else {
            return Err(PutError::NotWritable { namespace });
        };
        if namespace != Namespace::LOCAL {
            if let Some((at, needle)) = self.machine_at(value) {
                return Err(PutError::Machine { key, namespace, at, needle });
            }
        }
        let same = |entry: &Entry| entry.tag == tag && entry.len.widen_to::<usize>() == value.len() && entry.crc == crc;
        if let Some((held, entry)) = self.held_batch_in(namespace, &key) {
            if same(&entry) && held.batch.payload(&entry) == value {
                return Ok(Put::Same);
            }
            let kept = held.batch.payload(&entry);
            return Err(PutError::Mismatch(two_values(&key, Holder::ThisProcess, entry.tag, kept, tag, value)));
        }
        if let Some((mapped, entry)) = self.find_in(core::slice::from_ref(&namespace), &key) {
            let kept = self.maps.get(mapped).ok_or(PutError::NotWritable { namespace })?.payload(&entry);
            if same(&entry) && kept == value {
                self.note_relied_mapped(mapped, key.0, entry.tag);
                return Ok(Put::Same);
            }
            return Err(PutError::Mismatch(two_values(&key, Holder::Committed, entry.tag, kept, tag, value)));
        }
        let sealed = self.sealed.get(at).map_or(0, |h| h.batch.bytes());
        let held = self.held.get_mut(at).ok_or(PutError::NotWritable { namespace })?;
        let end = sealed.saturating_add(held.batch.bytes()).saturating_add(value.len().widen_to::<u64>());
        if end > OFFSET_MOST || aligned(end) > (usize::MAX >> 1).widen_to::<u64>() {
            return Err(PutError::TooLong { key, len: value.len().widen_to::<u64>() });
        }
        held.batch.put_crc(key, tag, value, crc)?;
        held.at.insert(key, held.batch.entries.len() - 1);
        Ok(Put::Written)
    }

    /// Names `keys` as kept under `name` at the next commit: a [`ReservedTag::Root`] record of the
    /// sorted keys under [`Namespace::LOCAL`], and the root. Compaction keeps every record a
    /// root names.
    pub fn root(&mut self, name: &str, keys: &[Key]) -> Result<Key, StoreError> {
        self.root_for(name, keys, NEVER)
    }

    /// [`Plain::root`], kept for `life_ns` from the flip that sets it ([`NEVER`]: until it is
    /// unset): a checkout's answer, [`ROOT_LIFE_NS`]. A root already named with these keys and
    /// more than its life less [`TOUCH_NS`] left is not set again, so a build that changed
    /// nothing flips nothing for it.
    pub fn root_for(&mut self, name: &str, keys: &[Key], life_ns: u64) -> Result<Key, StoreError> {
        if keys.len() > ROOT_KEYS_MOST {
            return Err(StoreError::IndexOver { keys: keys.len().widen_to::<u64>(), most: ROOT_KEYS_MOST.widen_to::<u64>() });
        }
        let storage = Erased::new(self.alloc.clone());
        with (alloc = storage.handle()) {
            let bytes = sorted_keys(keys);
            let key = self.set_root(name, &bytes, life_ns, ReservedTag::Root.tag(), ROOT_DOMAIN)?;
            self.named.roots = self.named.roots.saturating_add(1);
            self.named.keys = self.named.keys.saturating_add((bytes.len() / 32).widen_to::<u64>());
            Ok(key)
        }
    }

    /// The roots this process set so far and the keys they name (an index counted by its keys
    /// when this process made it, else as one key): the command's cleanup line.
    pub fn named(&self) -> Named {
        self.named
    }

    /// An INDEX of `keys` ([`ReservedTag::Index`]): one record of their sorted 32-byte keys under
    /// [`Namespace::LOCAL`], keyed by its bytes, so equal sets are one record that many roots
    /// share. It keeps nothing by itself: a root that names it through
    /// [`Plain::root_through`] keeps it and every key it holds (reach follows one level).
    /// Over [`INDEX_KEYS_MOST`] keys is refused by name ([`StoreError::IndexOver`]).
    pub fn index(&mut self, keys: &[Key]) -> Result<Key, StoreError> {
        let storage = Erased::new(self.alloc.clone());
        with (alloc = storage.handle()) {
            let bytes = sorted_keys(keys);
            let count = (bytes.len() / 32).widen_to::<u64>();
            if count > INDEX_KEYS_MOST.widen_to::<u64>() {
                return Err(StoreError::IndexOver { keys: count, most: INDEX_KEYS_MOST.widen_to::<u64>() });
            }
            let key = Key(ContentId::of(INDEX_DOMAIN, &bytes));
            let index = ReservedTag::Index.tag();
            self.put(key, Namespace::LOCAL, index, &bytes).map_err(|it| it.into_store(index))?;
            if let HashEntry::Vacant(vacant) = self.indexes_made.entry(key.0.0) {
                vacant.insert(count);
            }
            Ok(key)
        }
    }

    /// An index of `keys` filed BESIDE the record `owner`: under [`beside_key`]`(owner)`, not
    /// under its content, so a writer that names `owner` in a root finds the index again from
    /// the owner's key alone (`owner`'s records made with it: a names record's expansion
    /// records). The owner's key must cover what `keys` are (its record is a function of them):
    /// other keys under one owner are the store's two-values refusal (rule 21).
    pub fn index_beside(&mut self, owner: Key, keys: &[Key]) -> Result<Key, StoreError> {
        let storage = Erased::new(self.alloc.clone());
        with (alloc = storage.handle()) {
            let bytes = sorted_keys(keys);
            let count = (bytes.len() / 32).widen_to::<u64>();
            if count > INDEX_KEYS_MOST.widen_to::<u64>() {
                return Err(StoreError::IndexOver { keys: count, most: INDEX_KEYS_MOST.widen_to::<u64>() });
            }
            let key = beside_key(owner);
            let index = ReservedTag::Index.tag();
            self.put(key, Namespace::LOCAL, index, &bytes).map_err(|it| it.into_store(index))?;
            if let HashEntry::Vacant(vacant) = self.indexes_made.entry(key.0.0) {
                vacant.insert(count);
            }
            Ok(key)
        }
    }

    /// Pre-sorted, pre-hashed, pre-CRC'd twin of [`Plain::index_beside`]: takes `owner_beside`
    /// (`beside_key(owner)`), packed strictly ascending unique 32-byte key `bytes`, and precomputed
    /// `crc` (`record_crc(&owner_beside.0, ReservedTag::Index.tag(), bytes)`).
    ///
    /// Wire-identical to [`Plain::index_beside`] while skipping `sorted_keys` reallocation/sort,
    /// and `beside_key` BLAKE3 hashing.
    pub fn index_beside_presorted(&mut self, owner_beside: Key, bytes: &[u8], crc: u32) -> Result<Key, StoreError> {
        if bytes.len() % 32 != 0 {
            return Err(StoreError::Other { what: "a pre-sorted beside index must hold whole 32-byte keys" });
        }
        let count = (bytes.len() / 32).widen_to::<u64>();
        if count > INDEX_KEYS_MOST.widen_to::<u64>() {
            return Err(StoreError::IndexOver { keys: count, most: INDEX_KEYS_MOST.widen_to::<u64>() });
        }
        if !is_strictly_sorted_keys(bytes) {
            return Err(StoreError::Other { what: "a pre-sorted beside index must be strictly ascending and deduplicated" });
        }
        let index = ReservedTag::Index.tag();
        if crc != record_crc(&owner_beside.0, index, bytes) {
            return Err(StoreError::Other { what: "a pre-sorted beside index has the wrong record CRC" });
        }
        self.put_computed(owner_beside, Namespace::LOCAL, index, bytes, crc).map_err(|it| it.into_store(index))?;
        if let HashEntry::Vacant(vacant) = self.indexes_made.entry(owner_beside.0.0) {
            vacant.insert(count);
        }
        Ok(owner_beside)
    }

    /// Batched twin of [`Plain::index_beside_presorted`]: validates every item (`len % 32 == 0`,
    /// `count <= INDEX_KEYS_MOST`, strictly ascending) and runs committed-segment `TwoValues`
    /// probes in parallel through `par` (Rule 21, Rule 25), skipping `sorted_keys`, `beside_key`,
    /// and validating the supplied CRCs in the same parallel pass.
    pub fn index_beside_presorted_batch_par<P: Par>(
        &mut self,
        items: &[(Key, &[u8], u32)],
        par: &P,
    ) -> Result<(), StoreError> {
        if items.is_empty() {
            return Ok(());
        }
        let index = ReservedTag::Index.tag();
        let Some(local_at) = self.cfg.writes.iter().position(|it| *it == Namespace::LOCAL) else {
            return Err(PutError::NotWritable { namespace: Namespace::LOCAL }.into_store(index));
        };
        // Validate every item's framing, cap, and strict ascending order (in parallel when large).
        let storage = Erased::new(self.alloc.clone());
        let scratch = storage.handle();
        with (alloc = scratch) {
            let mut bad = CapVec::with_capacity(items.len());
            bad.resize(items.len(), 0u8);
            let validate_one = |(key, bytes, crc): (Key, &[u8], u32)| -> u8 {
                if bytes.len() % 32 != 0 {
                    return 1;
                }
                if (bytes.len() / 32) > INDEX_KEYS_MOST {
                    return 2;
                }
                if !is_strictly_sorted_keys(bytes) {
                    return 3;
                }
                if crc != record_crc(&key.0, index, bytes) {
                    return 4;
                }
                0
            };
            if items.len() >= PAR_TWO_VALUES_MIN_KEYS && par.workers() > 1 {
                let grain = crate::ceil_ratio(items.len(), par.workers().saturating_mul(2)).max(16);
                par.for_each_mut_chunks(bad.as_mut_slice(), grain, |start, chunk| {
                    for (offset, flag) in chunk.iter_mut().enumerate() {
                        if let Some(&item) = items.get(start.saturating_add(offset)) {
                            *flag = validate_one(item);
                        }
                    }
                });
            } else {
                for (flag, &item) in bad.iter_mut().zip(items.iter()) {
                    *flag = validate_one(item);
                }
            }
            for (idx, &code) in bad.iter().enumerate() {
                match code {
                    0 => {}
                    1 => return Err(StoreError::Other { what: "a pre-sorted beside index must hold whole 32-byte keys" }),
                    2 => {
                        let count = items.get(idx).map_or(0, |(_, b, _)| (b.len() / 32).widen_to::<u64>());
                        return Err(StoreError::IndexOver { keys: count, most: INDEX_KEYS_MOST.widen_to::<u64>() });
                    }
                    4 => return Err(StoreError::Other { what: "a pre-sorted beside index has the wrong record CRC" }),
                    _ => return Err(StoreError::Other { what: "a pre-sorted beside index must be strictly ascending and deduplicated" }),
                }
            }
            bad.free();

            // Probe committed LOCAL segments in parallel (empty when cold store has 0 mapped segments).
            let committed = self.check_committed_par(
                Namespace::LOCAL,
                items.len(),
                false,
                |i| {
                    let &(key, bytes, crc) = items.get(i)?;
                    Some((Entry { key: key.0, tag: index, at: 0, len: bytes.len().saturate::<u32>(), crc }, bytes))
                },
                par,
            );
            // Check `TwoValues` and insert into `self.held[local_at]` in deterministic batch order.
            let mut to_write = CapVec::with_capacity(items.len());
            let mut skipped = CapVec::new();
            let mut first: Map<[u8; 32], usize, BuildKeyHasher, &A> = Map::new(MapOpts {
                hasher: BuildKeyHasher::default(),
                alloc: &self.alloc,
                capacity: Some(items.len()),
            });
            let mut end = self.held.get(local_at).ok_or(StoreError::Other { what: "missing LOCAL batch" })?.batch.bytes().saturating_add(self.sealed.get(local_at).map_or(0, |h| h.batch.bytes()));
            for (i, &(key, bytes, crc)) in items.iter().enumerate() {
                let same = |entry: &Entry| entry.tag == index && entry.len.widen_to::<usize>() == bytes.len() && entry.crc == crc;
                if let Some((held, entry)) = self.held_batch_in(Namespace::LOCAL, &key) {
                    if !same(&entry) || held.batch.payload(&entry) != bytes {
                        let kept = held.batch.payload(&entry);
                        return Err(PutError::Mismatch(two_values(&key, Holder::ThisProcess, entry.tag, kept, index, bytes)).into_store(index));
                    }
                    continue;
                }
                match committed.get(i).copied().ok_or(StoreError::Other { what: "missing index probe" })? {
                    CommittedCheck::Missing => return Err(StoreError::Other { what: "missing index candidate" }),
                    CommittedCheck::Keep => {
                        // Reject a conflicting duplicate before this call changes the held batch.
                        if let Some(&prior) = first.get(&key.0.0) {
                            let kept = items.get(prior).ok_or(StoreError::Other { what: "missing prior index candidate" })?.1;
                            if kept != bytes {
                                return Err(StoreError::TwoValues(two_values(&key, Holder::ThisProcess, index, kept, index, bytes)));
                            }
                        } else {
                            let len = bytes.len().widen_to::<u64>();
                            end = end.saturating_add(len);
                            if end > OFFSET_MOST || aligned(end) > (usize::MAX >> 1).widen_to::<u64>() || len > u64::from(u32::MAX) {
                                return Err(StoreError::TooLong { key: key.0, tag: index, len });
                            }
                            end = aligned(end);
                            first.insert(key.0.0, i);
                            to_write.push(i);
                        }
                    }
                    CommittedCheck::SkipSame(mapped) => skipped.push((mapped, key.0)),
                    CommittedCheck::Conflict(mapped, entry) => {
                        let kept = self.maps.get(mapped).ok_or(StoreError::Other { what: "missing committed mapping" })?.payload(&entry);
                        return Err(PutError::Mismatch(two_values(&key, Holder::Committed, entry.tag, kept, index, bytes)).into_store(index));
                    }
                }
            }
            drop(first);
            committed.free();
            for &(mapped, key) in skipped.iter() {
                self.note_relied_mapped(mapped, key, index);
            }

            // Every new entry is unique and the entire batch fits.
            for &idx in to_write.iter() {
                let &(key, bytes, crc) = items.get(idx).ok_or(StoreError::Other { what: "missing index candidate" })?;
                let held = self.held.get_mut(local_at).ok_or(StoreError::Other { what: "missing LOCAL batch" })?;
                held.batch.put_crc(key, index, bytes, crc).map_err(|it| it.into_store(index))?;
                held.at.insert(key, held.batch.entries.len() - 1);
            }
            for &(key, bytes, _) in items {
                let count = (bytes.len() / 32).widen_to::<u64>();
                if let HashEntry::Vacant(vacant) = self.indexes_made.entry(key.0.0) {
                    vacant.insert(count);
                }
            }
            Ok(())
        }
    }

    /// [`Plain::root_for`] of INDEXES: the root `name` names the index records `indexes` (each
    /// made by [`Plain::index`], in this process or before), kept for `life_ns`; reach keeps the
    /// root's record, each index and every key each index holds. Its record is filed under
    /// [`ReservedTag::IndexedRoot`], so a slice tells it from a plain root by the entry it already
    /// reads, with no probe of the keys it names. Over [`ROOT_INDEXES_MOST`] indexes is refused
    /// by name.
    pub fn root_through(&mut self, name: &str, indexes: &[Key], life_ns: u64) -> Result<Key, StoreError> {
        let storage = Erased::new(self.alloc.clone());
        with (alloc = storage.handle()) {
            let bytes = sorted_keys(indexes);
            let count = (bytes.len() / 32).widen_to::<u64>();
            if count > ROOT_INDEXES_MOST.widen_to::<u64>() {
                return Err(StoreError::IndexOver { keys: count, most: ROOT_INDEXES_MOST.widen_to::<u64>() });
            }
            let key = self.set_root(name, &bytes, life_ns, ReservedTag::IndexedRoot.tag(), INDEXED_ROOT_DOMAIN)?;
            self.named.roots = self.named.roots.saturating_add(1);
            for index in bytes.chunks_exact(32) {
                let Ok(raw) = <[u8; 32]>::try_from(index) else { continue };
                let held = self.indexes_made.get(&raw).copied().unwrap_or(1);
                self.named.keys = self.named.keys.saturating_add(held);
                self.named.indexed = self.named.indexed.saturating_add(held);
            }
            Ok(key)
        }
    }

    /// Monotonic union twin of [`Plain::root_through`]: sets indexed root `name` to
    /// `union.indexes` (for `life_ns`), recording `union.added` and `union.expected_base` so that
    /// if a concurrent writer updates `name` before this commit acquires the flip lock, the commit
    /// refreshes its manifest, unions the concurrent root's indexes with `union.added`, writes the
    /// merged indexed root, and flips without silently dropping any concurrent writer's indexes.
    /// Repeated calls for the same `name` before a commit also union their `added` deltas together.
    pub fn root_through_union(&mut self, name: &str, union: IndexedRootUnion<'_>, life_ns: u64) -> Result<Key, StoreError> {
        with (alloc = SIDECAR_OWNER.handle()) {
            let mut merged_indexes = CapVec::with_capacity(union.indexes.len().saturating_add(union.added.len()));
            merged_indexes.extend_from_slice(union.indexes);
            merged_indexes.extend_from_slice(union.added);
            let mut merged_added = CapVec::with_capacity(union.added.len());
            merged_added.extend_from_slice(union.added);
            let mut expected_base = union.expected_base;
            // A replacement or unset ends the previous union. Rewriting an earlier
            // edit in place would let that later unset erase this new union too.
            let pending = self.roots_pending.iter().rposition(|edit| {
                matches!(edit, RootEdit::Set { name: n, .. } | RootEdit::Unset(n) if n == name)
            });
            let prior = match pending {
                Some(i) => self.roots_pending.get(i),
                None => self.roots_relied.iter().find(|edit| matches!(edit, RootEdit::Set { name: n, .. } if n == name)),
            };
            let mut prev_pos = None;
            if let Some(RootEdit::Set { union: Some(prev), .. }) = prior {
                merged_indexes.extend_from_slice(&prev.added);
                merged_added.extend_from_slice(&prev.added);
                expected_base = prev.expected_base;
                prev_pos = pending;
            }
            merged_added.sort_unstable();
            merged_added.dedup();
            let bytes = sorted_keys(&merged_indexes);
            merged_indexes.free();
            let count = (bytes.len() / 32).widen_to::<u64>();
            let most = ROOT_INDEXES_MOST.widen_to::<u64>();
            if count > most {
                return Err(StoreError::IndexOver { keys: count, most });
            }
            self.mark_touched_root(name);
            let key = Key(ContentId::of(INDEXED_ROOT_DOMAIN, &bytes));
            let fresh = pending.is_none()
                && life_ns != NEVER
                && self.named_row(name).is_some_and(|it| it.key == key.0 && it.expires_ns != NEVER && it.live_at(self.now_ns) && it.expires_ns >= self.now_ns.saturating_add(life_ns.saturating_sub(TOUCH_NS)));
            if !fresh {
                self.put(key, Namespace::LOCAL, ReservedTag::IndexedRoot.tag(), &bytes).map_err(|it| it.into_store(ReservedTag::IndexedRoot.tag()))?;
            }
            self.clear_relied_root(name);
            let edit = RootEdit::Set {
                name: name.to_owned(),
                key,
                life_ns,
                renew_only: false,
                must_match_key: false,
                union: Some(PendingUnion { added: merged_added, expected_base, fresh }),
            };
            if fresh {
                // An unchanged union owes no flip, but an unrelated commit must
                // rebase it if another writer changes the root in the meantime.
                if self.plant() != Plant::RenewDropsEvictedRoot {
                    let owner = Erased::new(&self.alloc);
                    with alloc = owner.handle() { self.roots_relied.push(edit); }
                }
            } else if let Some(pos) = prev_pos {
                *self.roots_pending.get_mut(pos).ok_or(StoreError::Other { what: "missing pending root" })? = edit;
            } else {
                self.roots_pending.push(edit);
            }
            self.named.roots = self.named.roots.saturating_add(1);
            for index in bytes.chunks_exact(32) {
                let Ok(raw) = <[u8; 32]>::try_from(index) else { continue };
                let held = self.indexes_made.get(&raw).copied().unwrap_or(1);
                self.named.keys = self.named.keys.saturating_add(held);
                self.named.indexed = self.named.indexed.saturating_add(held);
            }
            Ok(key)
        }
    }

    /// Queues a root set or lease-only renewal for the next commit.
    fn push_root_set(&mut self, name: &str, key: Key, life_ns: u64, renew_only: bool, must_match_key: bool) {
        self.clear_relied_root(name);
        self.roots_pending.push(RootEdit::Set { name: name.to_owned(), key, life_ns, renew_only, must_match_key, union: None });
    }

    /// Test-only helper simulating another blaze version writing a manifest root pointing directly
    /// at a record with an unknown/foreign reserved tag (`enospc_gc_tests`).
    #[cfg(test)]
    pub(crate) fn set_foreign_root_for_test(&mut self, name: &str, key: Key, life_ns: u64) {
        self.mark_touched_root(name);
        self.push_root_set(name, key, life_ns, false, false);
    }

    /// Records a fresh-shortcut root (`EnsureFresh`) relied on by this process without triggering
    /// a commit on its own (`needs_commit`). Rides along on any real commit flip so concurrent GC
    /// eviction (and, when `must_match_key` is true, concurrent replacement with another key) is
    /// detected and restored atomically under the flip lock.
    fn record_relied_root(&mut self, name: &str, key: Key, life_ns: u64, must_match_key: bool) {
        for edit in self.roots_relied.iter_mut() {
            if let RootEdit::EnsureFresh { name: n, key: k, life_ns: l, must_match_key: m }
                | RootEdit::Set { name: n, key: k, life_ns: l, must_match_key: m, .. } = edit
            {
                if n != name {
                    continue;
                }
                *k = key;
                *m |= must_match_key;
                if life_ns == NEVER || (*l != NEVER && life_ns > *l) {
                    *l = life_ns;
                }
                return;
            }
        }
        let owner = Erased::new(&self.alloc);
        with alloc = owner.handle() {
            self.roots_relied.push(RootEdit::EnsureFresh { name: name.to_owned(), key, life_ns, must_match_key });
        }
    }

    /// Removes any prior fresh-shortcut record for `name` once an explicit `Set`/`Unset` is queued.
    fn clear_relied_root(&mut self, name: &str) {
        self.roots_relied.retain_mut(|edit| !matches!(&*edit, RootEdit::EnsureFresh { name: n, .. } | RootEdit::Set { name: n, .. } if n == name));
    }

    /// Provides optional probe-order hints to [`Plain::reused`]: old index keys superseded by
    /// this commit's root edits (e.g., replaced base-shard page indexes when updating a delta
    /// root). Each hint is verified against live unexpired roots before probing, so hints never
    /// affect soundness.
    pub fn hint_replaced_indexes(&mut self, indexes: &[Key]) {
        let storage = Erased::new(&self.alloc);
        with (alloc = storage.handle()) {
            self.replaced_index_hints.extend_from_slice(indexes);
        }
    }

    /// The root `name` set to the record `bytes` (sorted keys) under `tag`, its key derived
    /// under `domain`: the one body of [`Plain::root_for`] and [`Plain::root_through`].
    fn set_root(&mut self, name: &str, bytes: &[u8], life_ns: u64, tag: Tag, domain: &'static str) -> Result<Key, StoreError> {
        self.mark_touched_root(name);
        let key = Key(ContentId::of(domain, bytes));
        let pending = self.roots_pending.iter().any(|it| matches!(it, RootEdit::Set { name: n, .. } | RootEdit::Unset(n) if n == name));
        let fresh = life_ns != NEVER
            && !pending
            && self.named_row(name).is_some_and(|it| it.key == key.0 && it.expires_ns != NEVER && it.live_at(self.now_ns) && it.expires_ns >= self.now_ns.saturating_add(life_ns.saturating_sub(TOUCH_NS)));
        if fresh {
            // Named so already, long enough: nothing to write (its record is committed),
            // but track as a relied root so a real commit flip restores it if concurrent GC evicted
            // it or another writer replaced it with another key.
            if self.plant() != Plant::RenewDropsEvictedRoot {
                self.record_relied_root(name, key, life_ns, true);
            }
            return Ok(key);
        }
        self.put(key, Namespace::LOCAL, tag, bytes).map_err(|it| it.into_store(tag))?;
        self.push_root_set(name, key, life_ns, false, false);
        Ok(key)
    }

    /// O(1) pure lease renewal for an already-live root `name` at `now_ns`: checks the manifest's
    /// root entry without reading, probing, sorting, or hashing the keys it holds. Returns
    /// [`Renewed::Fresh`] when the root still has at least `life_ns - TOUCH_NS` remaining (no flip
    /// owed), [`Renewed::Extended`] when a metadata-only lease extension is queued for the next
    /// commit, and [`Renewed::Missing`] when `name` is absent, expired, or pending unset.
    ///
    /// If concurrent GC evicted `name` before this process's commit flips, `name` is restored
    /// atomically; if a concurrent writer updated `name` to a newer live key, the newer live key
    /// is preserved (never rolled back).
    pub fn renew_root(&mut self, name: &str, life_ns: u64, now_ns: u64) -> Renewed {
        let must_match_key = self.plant() == Plant::RenewClobbersNewerRoot;
        self.renew_root_inner(name, life_ns, now_ns, must_match_key)
    }

    /// O(1) lease renewal AND exact-key reliance for an already-live sibling root `name` that this
    /// commit's `Set` roots depend on (e.g. an unchanged base reach shard relied on by a new
    /// `.reach.delta` + `.answer` commit): restores this process's open-time key atomically under
    /// the flip lock if concurrent GC evicted it OR if a concurrent writer replaced `name` with
    /// another key.
    pub fn rely_root(&mut self, name: &str, life_ns: u64, now_ns: u64) -> Renewed {
        self.renew_root_inner(name, life_ns, now_ns, true)
    }

    fn renew_root_inner(&mut self, name: &str, life_ns: u64, now_ns: u64, must_match_key: bool) -> Renewed {
        for edit in self.roots_pending.iter_mut().rev() {
            match edit {
                RootEdit::Unset(n) if n == name => return Renewed::Missing,
                RootEdit::Set { name: n, key, life_ns: existing, must_match_key: existing_match, .. } if n == name => {
                    let key = *key;
                    *existing_match |= must_match_key;
                    self.named.roots = self.named.roots.saturating_add(1);
                    let needs_longer = (life_ns == NEVER && *existing != NEVER)
                        || (life_ns != NEVER && *existing != NEVER && life_ns > *existing);
                    if needs_longer {
                        *existing = life_ns;
                        self.mark_touched_root(name);
                        return Renewed::Extended(key);
                    }
                    self.mark_touched_root(name);
                    return Renewed::Fresh(key);
                }
                RootEdit::Set { .. } | RootEdit::EnsureFresh { .. } | RootEdit::Access { .. } | RootEdit::Unset(_)
                | RootEdit::Lease { .. } | RootEdit::Release => {}
            }
        }
        let Some(root) = self.named_row(name).filter(|it| it.live_at(now_ns)) else {
            return Renewed::Missing;
        };
        let key = Key(root.key);
        let root_expires = root.expires_ns;
        self.mark_touched_root(name);
        self.named.roots = self.named.roots.saturating_add(1);
        let fresh = (life_ns == NEVER && root_expires == NEVER)
            || (life_ns != NEVER && root_expires != NEVER && root_expires >= now_ns.saturating_add(life_ns.saturating_sub(TOUCH_NS)));
        if fresh {
            if self.plant() != Plant::RenewDropsEvictedRoot {
                self.record_relied_root(name, key, life_ns, must_match_key);
            }
            return Renewed::Fresh(key);
        }
        // A longer lease can promote an earlier exact-key dependency to a real edit.
        // A plain renewal must not weaken that dependency before the locked recheck.
        let must_match_key = must_match_key || self.roots_relied.iter().any(|edit| {
            matches!(edit, RootEdit::EnsureFresh { name: n, key: k, must_match_key: true, .. }
                if n == name && *k == key)
        });
        if let Some(pos) = self.roots_relied.iter().position(|edit| matches!(edit, RootEdit::Set { name: n, .. } if n == name)) {
            let mut edit = self.roots_relied.remove_shift(pos);
            if let RootEdit::Set { life_ns: prior, union: Some(union), .. } = &mut edit {
                *prior = (*prior).max(life_ns);
                union.fresh = false;
            }
            self.roots_pending.push(edit);
        } else {
            self.push_root_set(name, key, life_ns, true, must_match_key);
        }
        Renewed::Extended(key)
    }

    /// Whether any retired file is past `GRACE_NS`, unmarked as lost, and not held by any active
    /// lease or external session opened before its grace window elapsed (matching the unlink rule
    /// in [`Plain::build`]).
    fn has_unlinkable_retired(&self, now_ns: u64) -> bool {
        self.planned_retirements(now_ns, self.session_scan_ns).next().is_some()
    }

    /// Background GC unsealed-segment batching thresholds: detached `blaze gc --background`
    /// waits until at least this many unsealed local segments or this many unsealed bytes
    /// accumulate before spawning a background process, avoiding a spawn on every tiny edit while
    /// urgent triggers (over-budget, tier overflow, expired roots, retired files) fire at once.
    pub const BG_GC_UNSEALED_SEGMENTS: usize = 8;
    pub const BG_GC_UNSEALED_BYTES: u64 = 16 << 20;

    /// `(count, total_bytes)` of local segments in the manifest not yet barrier-sealed.
    fn unsealed_local_totals(&self) -> (usize, u64) {
        let mut count = 0usize;
        let mut bytes = 0u64;
        for seg in &self.manifest.segments {
            if seg.local && !seg.sealed {
                count = count.saturating_add(1);
                bytes = bytes.saturating_add(seg.file_len());
            }
        }
        (count, bytes)
    }

    /// Whether any local segment in the manifest is not yet barrier-sealed (`!seg.sealed`).
    /// Unsealed segments require full-segment BLAKE3 re-verification after a reboot, so
    /// `needs_housekeeping` reports them for sealing off the foreground critical path.
    pub(crate) fn has_unsealed_segments(&self) -> bool {
        self.manifest.segments.iter().any(|it| it.local && !it.sealed)
    }

    /// Whether any live local segment is unmapped, parked-unchecked, or unsealed (so a foreground
    /// commit that maps or verifies prior-boot segments must run through [`Par`] rather than
    /// degenerating to single-threaded [`Serial`]).
    pub fn has_unmapped_or_unsealed_segments(&self) -> bool {
        !self.unchecked.is_empty()
            || self.manifest.segments.iter().any(|seg| {
                seg.local
                    && seg.count > 0
                    && !self.dropped.contains(&seg.id)
                    && (!self.by_id.contains_key(&seg.id) || !seg.sealed)
            })
    }

    /// Urgent housekeeping triggers that always require immediate attention regardless of
    /// unsealed-segment batching: over budget, expired roots, unlinkable retired files, open
    /// mergeable segments at or above [`Plain::AUTO_TIER_MERGE_BG`], or any tier exceeding `K`
    /// open mergeable segments.
    fn needs_urgent_housekeeping(&self, now_ns: u64) -> bool {
        if self.over_budget() {
            return true;
        }
        if self.has_expired_roots(now_ns) {
            return true;
        }
        // Foreground scheduling must still launch GC to perform the authoritative scan.
        if self.planned_retirements(now_ns, Some(now_ns)).next().is_some() {
            return true;
        }
        if self.needs_auto_tier_merge_bg() {
            return true;
        }
        let tiers = self.tiers();
        let segs = &self.manifest.segments;
        let blind = tiers.plant == TierPlant::PastCap;
        let mut per_ns: Map<u64, [usize; TIERS_MOST], BuildKeyHasher, &A> = Map::new(MapOpts {
            hasher: BuildKeyHasher::default(),
            alloc: &self.alloc,
            capacity: None,
        });
        for seg in segs.iter() {
            if !seg.local || seg.published || (!blind && tiers.closed(seg.file_len())) {
                continue;
            }
            let tier = tiers.tier(seg.file_len());
            let counts = per_ns.entry(seg.namespace.0).or_insert([0usize; TIERS_MOST]);
            let Some(count) = counts.get_mut(tier) else { return true };
            *count += 1;
            if *count > tiers.most() {
                return true;
            }
        }
        false
    }

    /// O(segments + roots + retired) check of whether real compaction or GC housekeeping is due
    /// at `now_ns`, using only the in-memory manifest (no `map_all`, no index probes):
    /// - total committed bytes exceed the budget high watermark;
    /// - any local segment is unsealed (`!seg.sealed`), so GC barrier-seals it for O(1)
    ///   post-reboot verification;
    /// - any tier of any namespace exceeds `K` open mergeable segments (including leased open
    ///   segments, which tiered merges compact losslessly);
    /// - any finite root has expired;
    /// - any retired file is past `GRACE_NS`, not held by a live lease, and ready to unlink.
    pub fn needs_housekeeping(&self, now_ns: u64) -> bool {
        self.has_unsealed_segments() || self.needs_urgent_housekeeping(now_ns)
    }

    /// Whether detached `blaze gc --background` should be spawned at `now_ns`: fires immediately
    /// on any urgent housekeeping trigger (budget, tier overflow, expired root, unlinkable
    /// retired file) and batches routine unsealed-segment sealing until at least
    /// [`Plain::BG_GC_UNSEALED_SEGMENTS`] unsealed local segments or
    /// [`Plain::BG_GC_UNSEALED_BYTES`] of unsealed bytes have accumulated.
    pub fn needs_bg_gc(&self, now_ns: u64) -> bool {
        if self.needs_urgent_housekeeping(now_ns) {
            return true;
        }
        let (unsealed_segs, unsealed_bytes) = self.unsealed_local_totals();
        unsealed_segs >= Self::BG_GC_UNSEALED_SEGMENTS || unsealed_bytes >= Self::BG_GC_UNSEALED_BYTES
    }

    /// Background housekeeping threshold (`K * open_tiers + K` = 24 for [`Tiers::STORE`]):
    /// handled asynchronously by detached `blaze gc --background` via [`Plain::needs_bg_gc`].
    pub const AUTO_TIER_MERGE_BG: usize = 24;

    /// High-water diagnostic open-segment count (`128`, well below [`SEGMENTS_MOST`] = 276).
    /// Foreground commits NEVER run synchronous tier merges even past this threshold — they write
    /// strictly their own delta segment + manifest flip (`O(new bytes)`), leaving all tier
    /// compaction to detached `blaze gc --background` or explicit `compact*` / `fold_tiered_slice`.
    pub const AUTO_TIER_MERGE_FG: usize = 128;

    /// Background open-segment merge threshold (`K * open_tiers + K`, 24 for [`Tiers::STORE`]).
    pub(crate) fn auto_merge_bg_threshold(&self) -> usize {
        let tiers = self.tiers();
        let open_tiers = tiers.tier(tiers.segment_most()).saturating_sub(1);
        tiers.most().saturating_mul(open_tiers).saturating_add(tiers.most())
    }

    /// High-water open-segment threshold (`>= AUTO_TIER_MERGE_FG` = 128).
    pub(crate) fn auto_merge_open_threshold(&self) -> usize {
        if self.plant() == Plant::ForegroundFoldsAtBgThreshold {
            return self.auto_merge_bg_threshold().max(Self::AUTO_TIER_MERGE_BG);
        }
        self.auto_merge_bg_threshold().max(Self::AUTO_TIER_MERGE_FG)
    }

    /// Test-only planted control (`Plant::ForegroundFoldsAtBgThreshold`): reproduces premature
    /// synchronous foreground tier folding inside `Driven::commit_scoped_par`.
    #[cfg(test)]
    pub(crate) fn planted_foreground_tier_merge(&self) -> bool {
        self.plant() == Plant::ForegroundFoldsAtBgThreshold && self.needs_auto_tier_merge_bg()
    }

    fn has_open_mergeable_at_least(&self, threshold: usize) -> bool {
        if threshold == 0 {
            return true;
        }
        let tiers = self.tiers();
        let blind = tiers.plant == TierPlant::PastCap;
        let mut per_ns: Map<u64, usize, BuildKeyHasher, &A> = Map::new(MapOpts {
            hasher: BuildKeyHasher::default(),
            alloc: &self.alloc,
            capacity: None,
        });
        for seg in self.manifest.segments.iter() {
            if !seg.local || seg.published || (!blind && tiers.closed(seg.file_len())) {
                continue;
            }
            let count = per_ns.entry(seg.namespace.0).or_insert(0);
            *count += 1;
            if *count >= threshold {
                return true;
            }
        }
        false
    }

    /// Whether any namespace has reached the high-water open-segment count
    /// ([`Plain::AUTO_TIER_MERGE_FG`] = 128). Foreground commits never stall on this; detached
    /// `blaze gc --background` compacts tiers asynchronously.
    pub fn needs_auto_tier_merge(&self) -> bool {
        self.has_open_mergeable_at_least(self.auto_merge_open_threshold())
    }

    /// Whether any namespace has reached the background tier-merge threshold
    /// ([`Plain::AUTO_TIER_MERGE_BG`] = 24), handled asynchronously by detached GC.
    pub fn needs_auto_tier_merge_bg(&self) -> bool {
        self.has_open_mergeable_at_least(self.auto_merge_bg_threshold().max(Self::AUTO_TIER_MERGE_BG))
    }

    /// Lets go of the root `name` at the next commit.
    pub fn unroot(&mut self, name: &str) {
        self.clear_relied_root(name);
        self.roots_pending.push(RootEdit::Unset(name.to_owned()));
    }

    /// Lets go of this process's lease at the next commit: the command's records are rooted by
    /// then (its answer's commit). No later commit sets it again. Nothing is written for it
    /// when no generation names it.
    pub fn release_lease(&mut self) {
        self.released = true;
        self.relied_reads.clear();
        self.relied_segs.clear();
        if self.leased && !self.roots_pending.iter().any(|it| matches!(it, RootEdit::Release)) {
            self.roots_pending.push(RootEdit::Release);
        }
    }

    /// Re-enables automatic lease acquisition on the next commit that writes segments, after a
    /// previous request released its lease ([`Plain::release_lease`]).
    ///
    /// Only takes effect when no lease for this process is currently held (`!self.leased`), so a
    /// resident daemon holds zero leases while idle (never blocking `blaze gc`) yet acquires fresh
    /// lease protection starting from the current generation on the next multi-phase request.
    pub fn rearm_lease(&mut self, now_ns: u64) {
        if !self.leased && self.released {
            self.released = false;
            self.relied_reads.clear();
            self.relied_segs.clear();
            self.opened_generation = self.manifest.generation;
            self.opened_ns = now_ns;
        }
    }

    // ---- the commit ----

    /// Writes the store's batches and `batches` (the workers', borrowed: their bytes are copied
    /// into the layout here, so a worker's batch stays readable by its worker until the flip
    /// lands) as one new segment for each namespace that holds records, one after another,
    /// with no lock, then flips the head once to a generation naming them all. The outcome is
    /// [`Plain::take_committed`]'s once the store is ready again.
    pub fn commit(&mut self, batches: &[&Batch], now_ns: u64, effects: &mut Vec<Effect>) -> Result<(), StoreError> {
        self.commit_records_par(batches, &[], now_ns, &Serial, effects)
    }

    /// Parallel twin of [`Plain::commit`]: runs `TwoValues` verification, BLAKE3 segment sealing,
    /// and Sidecar construction through `par`.
    pub fn commit_with_par<P: Par>(&mut self, batches: &[&Batch], now_ns: u64, par: &P, effects: &mut EffectList) -> Result<(), StoreError> {
        self.commit_records_par(batches, &[], now_ns, par, effects)
    }

    fn empty_committed(&self) -> Committed<A> {
        Committed { generation: self.manifest.generation, segments: self.alloc_vec() }
    }

    /// Whether a commit on this store must eagerly map every segment in the manifest before
    /// committing (only for the planted [`Plant::CommitMapsAll`] control; normal commits map
    /// only the Sidecar-matching segments needed for committing keys and pending roots via
    /// [`Plain::map_for_commit`] / [`Plain::map_for_commit_roots`]).
    pub fn needs_whole_for_commit(&self) -> bool {
        self.plant() == Plant::CommitMapsAll
    }

    /// Maps and verifies ONLY the unmapped/parked local segments whose Ribbon filter matches at
    /// least one key in the sorted, deduplicated `keys` slice (plus any local segment lacking a
    /// valid Ribbon filter). Returns `Ok(true)` when `Effect::Map` effects were pushed onto
    /// `effects` (caller drives them to completion), `Ok(false)` when all matching segments are
    /// already mapped and verified.
    fn map_matching_keys_par<P: Par, E: Allocator>(
        &mut self,
        keys: &[(Namespace, [u8; 32])],
        now_ns: u64,
        par: &P,
        effects: &mut Vec<Effect, E>,
    ) -> Result<bool, StoreError> {
        const LATE_COMMIT_MAP: &str = "named by the generation this process opened, and its first commit-targeted probe came more than the grace period after the open: another process's compaction may have unlinked it since; a command maps every segment (Driven::map_all) before its first pool task";
        if keys.is_empty() {
            return Ok(false);
        }
        let all_ns = self.plant() == Plant::IgnoresNamespace;
        let trust_corrupt = self.plant() == Plant::TrustsCorruptSidecar;
        let late = !self.session_pinned && now_ns.saturating_sub(self.opened_ns) > GRACE_NS;
        let scratch = blaze_own::Erased::new(self.alloc.clone());
        let handle = scratch.handle();
        with (alloc = handle) {
            let mut to_check_parked = CapVec::<u64>::new();
            let mut to_map_rows = CapVec::<(usize, u64, bool)>::new();
            for (row, seg) in self.manifest.segments.iter().enumerate() {
                if !seg.local
                    || seg.count == 0
                    || self.by_id.contains_key(&seg.id)
                    || self.dropped.contains(&seg.id)
                {
                    continue;
                }
                let slice: &[(Namespace, [u8; 32])] = if all_ns {
                    keys
                } else {
                    let start = keys.partition_point(|(ns, _)| *ns < seg.namespace);
                    let end = keys.partition_point(|(ns, _)| *ns <= seg.namespace);
                    keys.get(start..end).unwrap_or(&[])
                };
                if slice.is_empty() {
                    continue;
                }
                let may_hit = self
                    .sidecar
                    .may_contain_any_digest(&seg.digest, slice.iter().map(|(_, k)| k), trust_corrupt)
                    .unwrap_or(true);
                if !may_hit {
                    continue;
                }
                if self.unchecked.contains_key(&seg.id) {
                    to_check_parked.push(seg.id);
                    continue;
                }
                if late {
                    return Err(StoreError::Lost {
                        segment: seg.id,
                        generation: self.manifest.generation,
                        what: LATE_COMMIT_MAP,
                    });
                }
                to_map_rows.push((row, seg.id, self.boot.proof(seg) == ProofKind::Sealed));
            }
            let checked_any = !to_check_parked.is_empty();
            for &id in to_check_parked.iter() {
                self.check_parked_par(id, par);
            }
            if to_map_rows.is_empty() {
                if checked_any {
                    self.order_view();
                }
                return Ok(false);
            }
            let sealed_to_map = to_map_rows.iter().filter(|(_, _, sealed)| *sealed).count();
            self.map_requests.reserve(to_map_rows.len())?;
            self.reserve_maps(to_map_rows.len(), sealed_to_map, effects);
            for &(row, id, _) in to_map_rows.iter() {
                self.queue_map(row, id, effects);
            }
            self.await_maps(Then::Targeted);
            Ok(true)
        }
    }

    /// Checks that the store is neither broken nor busy before starting a targeted map operation.
    fn check_ready_for_map(&self) -> Result<(), StoreError> {
        if let Some(why) = &self.broken {
            return Err(why.clone());
        }
        if !self.ready() {
            return Err(StoreError::Busy { phase: self.what() });
        }
        Ok(())
    }

    /// Maps and verifies ONLY the unmapped/parked local segments whose Ribbon filter matches at
    /// least one key being committed in `self.held`, `batches`, or `records` (plus any local
    /// segment lacking a valid Ribbon filter), leaving non-matching prior-boot segments unmapped
    /// and unhashed during foreground commits while keeping `TwoValues` detection 100% sound.
    ///
    /// Returns `Ok(true)` when map effects were pushed onto `effects` (caller drives them to
    /// completion), `Ok(false)` when all matching segments are already mapped and verified.
    pub fn map_for_commit<E: Allocator>(
        &mut self,
        batches: &[&Batch],
        records: &[LentRecord<'_>],
        now_ns: u64,
        effects: &mut EffectBuf<E>,
    ) -> Result<bool, StoreError> {
        self.map_for_commit_par(batches, records, now_ns, &Serial, effects)
    }

    /// Parallel twin of [`Plain::map_for_commit`]: checks parked matching segments through `par`.
    pub fn map_for_commit_par<P: Par, E: Allocator>(
        &mut self,
        batches: &[&Batch],
        records: &[LentRecord<'_>],
        now_ns: u64,
        par: &P,
        effects: &mut EffectBuf<E>,
    ) -> Result<bool, StoreError> {
        self.check_ready_for_map()?;
        if self.eager {
            return Ok(false);
        }
        let est = self
            .held
            .iter()
            .map(|h| h.batch.entries.len())
            .fold(0usize, usize::saturating_add)
            .saturating_add(batches.iter().map(|b| b.entries.len()).fold(0usize, usize::saturating_add))
            .saturating_add(records.len());
        if est == 0 {
            return Ok(false);
        }
        let scratch = blaze_own::Erased::new(self.alloc.clone());
        let handle = scratch.handle();
        with (alloc = handle) {
            let mut keys = CapVec::<(Namespace, [u8; 32])>::new();
            keys.try_reserve_exact(est).map_err(|failure| StoreError::Other {
                what: match failure {
                    blaze_own::AllocFailure::CapacityOverflow { .. } => "commit key list exceeds addressable capacity",
                    blaze_own::AllocFailure::Refused { .. } => "allocator refused the commit key list",
                },
            })?;
            for held in &self.held {
                let ns = held.batch.namespace;
                for entry in &held.batch.entries {
                    keys.push((ns, entry.key.0));
                }
            }
            for batch in batches {
                let ns = batch.namespace;
                for entry in &batch.entries {
                    keys.push((ns, entry.key.0));
                }
            }
            for rec in records {
                keys.push((rec.namespace, rec.key.0.0));
            }
            keys.sort_unstable();
            keys.dedup();
            self.map_matching_keys_par(keys.as_slice(), now_ns, par, effects)
        }
    }

    /// Cumulative query work, including partitioning on mapping retries,
    /// row and payload visits, rank probes, position updates and posting removals.
    #[cfg(test)]
    pub(super) fn reverse_work(&self) -> usize {
        self.reverse_work.get().saturating_add(self.sidecar.posting_work())
    }

    #[inline]
    fn count_reach_work(&self) {
        self.count_reach_units(1);
    }

    #[inline]
    fn count_reach_units(&self, _units: usize) {
        #[cfg(test)]
        self.reverse_work.set(self.reverse_work.get().saturating_add(_units));
    }

    fn certified_roots(&self) -> bool {
        self.plant() == Plant::None
            && self.sidecar.covers_roots(self.manifest.generation)
    }

    /// Only the exact fallback enumerates unrelated rows.
    fn partition_live_roots(
        &self,
        now_ns: u64,
        edited_names: &[&str],
        mut prior: impl FnMut(usize, ContentId),
        mut other: impl FnMut(usize),
    ) {
        let mut edited = Map::new(MapOpts { hasher: FixedState, alloc: &self.alloc, capacity: Some(edited_names.len()) });
        let skip_first = self.plant() == Plant::ReachSkipsRoot;
        for &name in edited_names {
            self.count_reach_work();
            let Some(i) = self.root_position(name) else { continue };
            self.count_reach_work();
            if edited.insert(i, ()).is_none() && !(i == 0 && skip_first)
                && let Some(root) = self.manifest.roots.get(i).filter(|root| root.live_at(now_ns))
            {
                prior(i, root.key);
            }
        }
        if !self.certified_roots() {
            for (i, root) in self.manifest.roots.iter().enumerate() {
                self.count_reach_work();
                if root.live_at(now_ns) && !(i == 0 && skip_first) && !edited.contains_key(&i) {
                    other(i);
                }
            }
        }
    }

    // Only displaced representatives need a replacement. Walk each alias
    // list at most once, stopping at the first name still eligible to testify.
    fn witness_replacements<'e>(
        &self,
        edits: impl Iterator<Item = &'e RootEdit>,
        now_ns: u64,
    ) -> Map<usize, Option<usize>, FixedState, &A> {
        let mut excluded = Map::new(MapOpts { hasher: FixedState, alloc: &self.alloc, capacity: None });
        let displaced = edits.filter_map(|edit| {
            self.count_reach_work();
            match edit {
                RootEdit::Set { name, renew_only: false, .. } | RootEdit::Unset(name) => self.root_positions.names.get(name.as_str()).copied(),
                RootEdit::Set { renew_only: true, .. } | RootEdit::EnsureFresh { .. } | RootEdit::Access { .. }
                | RootEdit::Lease { .. } | RootEdit::Release => None,
            }
        });
        for idx in displaced.chain(
            self.root_positions.expiries.range(..=(now_ns, usize::MAX)).map(|&(_, at)| at)
        ) {
            self.count_reach_units(2);
            excluded.insert(idx, ());
        }
        let mut replacements = Map::new(MapOpts { hasher: FixedState, alloc: &self.alloc, capacity: None });
        for &idx in excluded.keys() {
            self.count_reach_work();
            let Some(root) = self.root_row(idx).and_then(|row| self.manifest.roots.get(row)) else { continue };
            let digest = self.sidecar.root_digest(&root.key);
            let Some((first, aliases)) = self.root_positions.filters.get(&digest.0) else { continue };
            if *first == idx {
                let next = aliases.iter().copied().find(|at| {
                    self.count_reach_work();
                    !excluded.contains_key(at)
                });
                self.count_reach_work();
                replacements.insert(idx, next);
            }
        }
        replacements
    }

    fn candidate_root(
        &self,
        key: &[u8; 32],
        replacements: &Map<usize, Option<usize>, FixedState, &A>,
        now_ns: u64,
    ) -> Option<usize> {
        self.count_reach_work();
        for filter in self.sidecar.candidates(key) {
            self.count_reach_work();
            let Some(&(first, _)) = self.root_positions.filters.get(&filter.0) else { continue };
            let Some(slot) = replacements.get(&first).copied().unwrap_or(Some(first)) else { continue };
            let Some(idx) = self.root_row(slot) else { continue };
            let Some(root) = self.manifest.roots.get(idx) else { continue };
            if root.live_at(now_ns) && self.sidecar.root_digest(&root.key) == *filter {
                return Some(idx);
            }
        }
        None
    }

    fn small_replacement(
        &self,
        followed: &Map<[u8; 32], (), BuildKeyHasher, &A>,
        sets: &Map<[u8; 32], (), BuildKeyHasher, &A>,
    ) -> bool {
        let replaced = followed.keys().filter(|&key| {
            self.count_reach_work();
            !sets.contains_key(key)
        }).take(Self::PRIOR_DIFF_MAX_INDEXES + 1).count();
        (1..=Self::PRIOR_DIFF_MAX_INDEXES).contains(&replaced)
    }

    /// Maximum number of replaced prior-root page indexes subtracted upfront in `reused` /
    /// `map_for_commit_roots` to avoid scanning untouched segments on incremental edits.
    const PRIOR_DIFF_MAX_INDEXES: usize = 64;

    /// Maximum targeted rounds needed by [`Plain::map_for_commit_roots_par`] to settle
    /// (r1 roots+prior+hints -> r2 changed+replaced indexes -> r3 reused leaf keys -> r4
    /// Ribbon-matching `other_roots` -> r5 bounded matching `other_roots` indexes -> final `Ready`).
    pub(crate) const COMMIT_ROOT_MAP_ROUNDS: u32 = 6;

    /// Upper bound on unfiltered `other_roots` mapped during targeted commit-root resolution so
    /// large stores with many small unfiltered roots stay `O(1)` rather than mapping every segment.
    const MAX_UNFILTERED_OTHER_ROOTS: usize = 32;

    /// Upper bound on Ribbon-matching `other_roots` mapped in Round 4 so pathological multi-root
    /// collisions stay bounded; any remaining unresolved keys are conservatively kept in `touches`.
    const MAX_MATCHING_OTHER_ROOTS: usize = 64;

    /// Targeted Sidecar-filtered segment mapping for pending `Liveness::Reached` root edits so
    /// normal incremental edits NEVER run `map_all()` over unrelated segments in the store:
    /// - Round 1: edited root keys, unexpired prior roots of the same name, and index hints.
    /// - Round 2: changed index keys not already followed by prior roots, plus replaced prior
    ///   indexes (up to [`Plain::PRIOR_DIFF_MAX_INDEXES`]). Never maps untouched unchanged indexes
    ///   just to build optional root sidecars on the foreground commit path.
    /// - Round 3: changed leaf keys not already live in replaced prior indexes / prior roots.
    /// - Round 4 & 5: if `still_pending` is non-empty, probes `other_roots` via their Ribbon
    ///   sidecars (`root_filter_digest`) and maps ONLY the bounded matching `other_roots` (and
    ///   their small index sets) via `map_matching_keys_par`, never bailing unconditionally to
    ///   [`CommitRootMap::NeedAll`] on `TagReach::Indexes` roots. Any still-unresolved pending key
    ///   already has its own segment mapped from Rounds 1–3 and is conservatively marked touched by
    ///   [`Plain::reused_par`], preserving 100% GC reachability safety in `O(matching segments)`.
    pub fn map_for_commit_roots<E: Allocator>(
        &mut self,
        now_ns: u64,
        effects: &mut EffectBuf<E>,
    ) -> Result<CommitRootMap, StoreError> {
        self.map_for_commit_roots_par(now_ns, &Serial, effects)
    }

    /// Parallel twin of [`Plain::map_for_commit_roots`]: checks parked matching segments through `par`.
    pub fn map_for_commit_roots_par<P: Par, E: Allocator>(
        &mut self,
        now_ns: u64,
        par: &P,
        effects: &mut EffectBuf<E>,
    ) -> Result<CommitRootMap, StoreError> {
        self.check_ready_for_map()?;
        if self.eager {
            return Ok(CommitRootMap::Ready);
        }
        if self.cfg.liveness == Liveness::Everything {
            // Never map untouched prior segments on the foreground commit path just to build an
            // optional root Ribbon accelerator; `stage_commit_root_sidecars` still builds the
            // filter automatically whenever all indexes are in the commit.
            return Ok(CommitRootMap::Ready);
        }
        let has_non_renew_set = self
            .roots_pending
            .iter()
            .chain(self.roots_relied.iter())
            .any(|edit| {
                self.count_reach_work();
                matches!(edit, RootEdit::Set { renew_only: false, .. })
            });
        if !has_non_renew_set {
            return Ok(CommitRootMap::Ready);
        }
        self.root_map_now_ns = Some(self.root_map_now_ns.map_or(now_ns, |prev| prev.min(now_ns)));
        let has_unmapped_local = self
            .manifest
            .segments
            .iter()
            .any(|s| s.local && s.count > 0 && !self.by_id.contains_key(&s.id) && !self.dropped.contains(&s.id));
        if !has_unmapped_local {
            return Ok(CommitRootMap::Ready);
        }

        let follow_indexes = self.plant() != Plant::IndexNotFollowed;
        let trust_corrupt = self.plant() == Plant::TrustsCorruptSidecar;

        let pending_cap = self.roots_pending.len().saturating_add(self.roots_relied.len());
        let roots_cap = pending_cap;
        let r1_cap = pending_cap.saturating_add(roots_cap).saturating_add(self.replaced_index_hints.len());
        let scratch = blaze_own::Erased::new(self.alloc.clone());
        let handle = scratch.handle();
        with (alloc = handle) {
            let mut sets = CapVec::<Key>::with_capacity(pending_cap);
            let mut prior_roots = CapVec::<usize>::with_capacity(roots_cap);
            let mut other_roots = CapVec::<usize>::new();
            // Each round consumes the prior key list before reusing its storage.
            let mut round_keys = CapVec::<(Namespace, [u8; 32])>::with_capacity(r1_cap);
            {
                let mut edited_names = CapVec::<&str>::with_capacity(pending_cap);
                for edit in self.roots_pending.iter().chain(self.roots_relied.iter()) {
                    self.count_reach_work();
                    if let RootEdit::Set { name, key, renew_only: false, .. } = edit {
                        sets.push(*key);
                        edited_names.push(name.as_str());
                        round_keys.push((Namespace::LOCAL, key.0.0));
                    }
                }
                self.partition_live_roots(now_ns, edited_names.as_slice(), |i, key| {
                    with (alloc = handle) {
                        prior_roots.push(i);
                        round_keys.push((Namespace::LOCAL, key.0));
                    }
                }, |i| with (alloc = handle) { other_roots.push(i) });
                for hint in self.replaced_index_hints.iter() {
                    self.count_reach_work();
                    round_keys.push((Namespace::LOCAL, hint.0.0));
                }
            }
            round_keys.sort_unstable();
            round_keys.dedup();
            if self.map_matching_keys_par(round_keys.as_slice(), now_ns, par, effects)? {
                return Ok(CommitRootMap::Mapped);
            }

            round_keys.clear();
            let mut changed_indexes = CapVec::<[u8; 32]>::new();
            let subtract_replaced;
            {
                let mut prior_followed: Map<[u8; 32], (), BuildKeyHasher, &A> = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: None });
                if follow_indexes {
                    for &i in prior_roots.iter() {
                        self.count_reach_work();
                        let Some(root) = self.manifest.roots.get(i) else { continue };
                        let Some((at, entry)) = self.find_in(&[Namespace::LOCAL], &Key(root.key)) else { continue };
                        if reach_of(entry.tag) != TagReach::Indexes {
                            continue;
                        }
                        let Some(map) = self.maps.get(at) else { continue };
                        for chunk in map.payload(&entry).chunks_exact(32) {
                            self.count_reach_work();
                            if let Some(&raw) = crate::prefix::<32>(chunk) {
                                self.count_reach_work();
                                prior_followed.insert(raw, ());
                            }
                        }
                    }
                }
                let mut sets_indexes: Map<[u8; 32], (), BuildKeyHasher, &A> = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: None });
                for root in sets.iter() {
                    self.count_reach_work();
                    let Some(got) = self.get_mapped_in(&[Namespace::LOCAL], root) else { continue };
                    if reach_of(got.tag) == TagReach::Indexes && follow_indexes {
                        for chunk in got.bytes.chunks_exact(32) {
                            self.count_reach_work();
                            if let Some(&raw) = crate::prefix::<32>(chunk) {
                                self.count_reach_work();
                                sets_indexes.insert(raw, ());
                                if !prior_followed.contains_key(&raw) {
                                    round_keys.push((Namespace::LOCAL, raw));
                                    changed_indexes.push(raw);
                                }
                            }
                        }
                    }
                }
                subtract_replaced = follow_indexes && self.small_replacement(&prior_followed, &sets_indexes);
                if subtract_replaced {
                    for raw in prior_followed.keys() {
                        self.count_reach_work();
                        if !sets_indexes.contains_key(raw) {
                            round_keys.push((Namespace::LOCAL, *raw));
                        }
                    }
                }
            }
            changed_indexes.sort_unstable();
            changed_indexes.dedup();
            round_keys.sort_unstable();
            round_keys.dedup();
            if self.map_matching_keys_par(round_keys.as_slice(), now_ns, par, effects)? {
                return Ok(CommitRootMap::Mapped);
            }

            round_keys.clear();
            {
                let mut prior_followed: Map<[u8; 32], (), BuildKeyHasher, &A> = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: None });
                let mut prior_direct: Map<[u8; 32], (), BuildKeyHasher, &A> = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: None });
                for &i in prior_roots.iter() {
                    self.count_reach_work();
                    let Some(root) = self.manifest.roots.get(i) else { continue };
                    self.count_reach_work();
                    prior_direct.insert(root.key.0, ());
                    let Some((at, entry)) = self.find_in(&[Namespace::LOCAL], &Key(root.key)) else { continue };
                    let Some(map) = self.maps.get(at) else { continue };
                    let payload = map.payload(&entry);
                    if reach_of(entry.tag) == TagReach::Indexes && follow_indexes {
                        for chunk in payload.chunks_exact(32) {
                            self.count_reach_work();
                            if let Some(&raw) = crate::prefix::<32>(chunk) {
                                self.count_reach_work();
                                prior_followed.insert(raw, ());
                                self.count_reach_work();
                                prior_direct.insert(raw, ());
                            }
                        }
                    } else if reach_of(entry.tag) == TagReach::RootKeys {
                        for chunk in payload.chunks_exact(32) {
                            self.count_reach_work();
                            if let Some(&raw) = crate::prefix::<32>(chunk) {
                                self.count_reach_work();
                                prior_direct.insert(raw, ());
                            }
                        }
                    }
                }
                let mut sets_indexes: Map<[u8; 32], (), BuildKeyHasher, &A> = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: None });
                for root in sets.iter() {
                    self.count_reach_work();
                    let Some(got) = self.get_mapped_in(&[Namespace::LOCAL], root) else { continue };
                    if reach_of(got.tag) == TagReach::Indexes && follow_indexes {
                        for chunk in got.bytes.chunks_exact(32) {
                            self.count_reach_work();
                            if let Some(&raw) = crate::prefix::<32>(chunk) {
                                self.count_reach_work();
                                sets_indexes.insert(raw, ());
                            }
                        }
                    }
                }
                let mut prior_diff_keys: Map<[u8; 32], (), BuildKeyHasher, &A> = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: None });
                if subtract_replaced {
                    for raw in prior_followed.keys() {
                        self.count_reach_work();
                        if sets_indexes.contains_key(raw) {
                            continue;
                        }
                        if let Some((map, entry)) = self.find_in(&[Namespace::LOCAL], &Key(ContentId(*raw)))
                            .filter(|(_, entry)| reach_of(entry.tag) == TagReach::IndexKeys)
                            .and_then(|(at, entry)| self.maps.get(at).map(|map| (map, entry)))
                        {
                            for key_chunk in map.payload(&entry).chunks_exact(32) {
                                self.count_reach_work();
                                if let Some(&key_raw) = crate::prefix::<32>(key_chunk) {
                                    self.count_reach_work();
                                    prior_diff_keys.insert(key_raw, ());
                                }
                            }
                        }
                    }
                }
                let mut checked_idx: Map<[u8; 32], (), BuildKeyHasher, &A> = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: None });
                for root in sets.iter() {
                    self.count_reach_work();
                    let Some(got) = self.get_mapped_in(&[Namespace::LOCAL], root) else { continue };
                    if reach_of(got.tag) == TagReach::Indexes && follow_indexes {
                        for chunk in got.bytes.chunks_exact(32) {
                            self.count_reach_work();
                            let Ok(raw) = <[u8; 32]>::try_from(chunk) else { continue };
                            if prior_followed.contains_key(&raw) {
                                continue;
                            }
                            self.count_reach_work();
                            if checked_idx.insert(raw, ()).is_some() {
                                continue;
                            }
                            let Some(held) = self.get_mapped_in(&[Namespace::LOCAL], &Key(ContentId(raw))) else { continue };
                            if reach_of(held.tag) != TagReach::IndexKeys {
                                continue;
                            }
                            for key_chunk in held.bytes.chunks_exact(32) {
                                self.count_reach_work();
                                if let Some(&key_raw) = crate::prefix::<32>(key_chunk) {
                                    if !prior_diff_keys.contains_key(&key_raw) && !prior_direct.contains_key(&key_raw) {
                                        round_keys.extend_from_iter(self.cfg.reads.iter().map(|&space| (space, key_raw)));
                                    }
                                }
                            }
                        }
                    } else if reach_of(got.tag) == TagReach::RootKeys {
                        for key_chunk in got.bytes.chunks_exact(32) {
                            self.count_reach_work();
                            if let Some(&key_raw) = crate::prefix::<32>(key_chunk) {
                                if !prior_direct.contains_key(&key_raw) && !prior_diff_keys.contains_key(&key_raw) {
                                    round_keys.extend_from_iter(self.cfg.reads.iter().map(|&space| (space, key_raw)));
                                }
                            }
                        }
                    }
                }
            }
            round_keys.sort_unstable();
            round_keys.dedup();
            if self.map_matching_keys_par(round_keys.as_slice(), now_ns, par, effects)? {
                return Ok(CommitRootMap::Mapped);
            }

            // Verify whether any candidate key actually exists in a readable committed segment outside
            // `prior_roots`: if none does (the common incremental edit case), `reused()` finishes with
            // an empty `pending` set without ever probing `other_roots` or unmapped segments.
            let mut still_pending = CapVec::<[u8; 32]>::new();
            {
                let mut prior_keys: Map<[u8; 32], (), BuildKeyHasher, &A> = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: None });
                for &i in prior_roots.iter() {
                    self.count_reach_work();
                    if let Some(root) = self.manifest.roots.get(i) {
                        self.count_reach_work();
                        prior_keys.insert(root.key.0, ());
                    }
                }
                for root in sets.iter() {
                    self.count_reach_work();
                    if !prior_keys.contains_key(&root.0.0) && self.find_in(&[Namespace::LOCAL], root).is_some() {
                        still_pending.push(root.0.0);
                    }
                }
                for &raw in changed_indexes.iter() {
                    self.count_reach_work();
                    if self.find_in(&[Namespace::LOCAL], &Key(ContentId(raw))).is_some() {
                        still_pending.push(raw);
                    }
                }
                for (space, raw) in round_keys.iter() {
                    self.count_reach_work();
                    if self.find_in(core::slice::from_ref(space), &Key(ContentId(*raw))).is_some() {
                        still_pending.push(*raw);
                    }
                }
            }
            still_pending.sort_unstable();
            still_pending.dedup();
            if still_pending.is_empty() {
                return Ok(CommitRootMap::Ready);
            }
            if self.plant() == Plant::PoisonOnDanglingRoot {
                return Ok(CommitRootMap::NeedAll);
            }
            if self.certified_roots() {
                // First map the candidate roots, then only indexes listed
                // by those authoritative records.
                let mut witnesses = CapVec::new();
                {
                    let mut seen = Map::new(MapOpts { hasher: FixedState, alloc: &self.alloc, capacity: None });
                    let replacements = self.witness_replacements(
                        self.roots_pending.iter().chain(self.roots_relied.iter()), now_ns,
                    );
                    for key in still_pending.iter() {
                        self.count_reach_work();
                        if let Some(idx) = self.candidate_root(key, &replacements, now_ns) {
                            self.count_reach_work();
                            if seen.insert(idx, ()).is_none() {
                                witnesses.push(idx);
                            }
                        }
                    }
                }
                round_keys.clear();
                for &idx in witnesses.iter() {
                    self.count_reach_work();
                    if let Some(root) = self.manifest.roots.get(idx) {
                        round_keys.push((Namespace::LOCAL, root.key.0));
                    }
                }
                round_keys.sort_unstable();
                round_keys.dedup();
                if self.map_matching_keys_par(round_keys.as_slice(), now_ns, par, effects)? {
                    return Ok(CommitRootMap::Mapped);
                }
                round_keys.clear();
                for &idx in witnesses.iter() {
                    self.count_reach_work();
                    let Some(root) = self.manifest.roots.get(idx) else { continue };
                    let Some((at, entry)) = self.find_in(&[Namespace::LOCAL], &Key(root.key)) else { continue };
                    if reach_of(entry.tag) == TagReach::Indexes && let Some(map) = self.maps.get(at) {
                        for chunk in map.payload(&entry).chunks_exact(32) {
                            self.count_reach_work();
                            if let Some(&raw) = crate::prefix::<32>(chunk) {
                                round_keys.push((Namespace::LOCAL, raw));
                            }
                        }
                    }
                }
                round_keys.sort_unstable();
                round_keys.dedup();
                if self.map_matching_keys_par(round_keys.as_slice(), now_ns, par, effects)? {
                    return Ok(CommitRootMap::Mapped);
                }
                return Ok(CommitRootMap::Ready);
            }

            // Round 4: filter `other_roots` via their per-root Ribbon sidecar (`root_filter_digest`),
            // skipping disjoint roots in O(1) and mapping ONLY the bounded matching root records.
            let mut matching_other_roots = CapVec::<usize>::new();
            let mut unfiltered_other_roots = CapVec::<usize>::new();
            round_keys.clear();
            {
                for &idx in other_roots.iter() {
                    self.count_reach_work();
                    let Some(root) = self.manifest.roots.get(idx) else { continue };
                    let sidecar_id = self.sidecar.root_digest(&root.key);
                    match self.sidecar.may_contain_any_digest(
                        &sidecar_id,
                        still_pending.iter().chain(self.replaced_index_hints.iter().map(|hint| &hint.0.0)),
                        trust_corrupt,
                    ) {
                        Some(false) => continue,
                        Some(true) => {
                            if matching_other_roots.len() < Self::MAX_MATCHING_OTHER_ROOTS {
                                matching_other_roots.push(idx);
                                if self.find_in(&[Namespace::LOCAL], &Key(root.key)).is_none() {
                                    round_keys.push((Namespace::LOCAL, root.key.0));
                                }
                            }
                        }
                        None => unfiltered_other_roots.push(idx),
                    }
                }
                if unfiltered_other_roots.len() <= Self::MAX_UNFILTERED_OTHER_ROOTS {
                    for &idx in unfiltered_other_roots.iter() {
                        self.count_reach_work();
                        let Some(root) = self.manifest.roots.get(idx) else { continue };
                        if self.find_in(&[Namespace::LOCAL], &Key(root.key)).is_none() {
                            round_keys.push((Namespace::LOCAL, root.key.0));
                        }
                    }
                }
            }
            round_keys.sort_unstable();
            round_keys.dedup();
            if self.map_matching_keys_par(round_keys.as_slice(), now_ns, par, effects)? {
                return Ok(CommitRootMap::Mapped);
            }

            // Round 5: subtract keys already covered by mapped, verified `replaced_index_hints` or
            // direct payloads of matching `other_roots`; if any remain uncovered, map only the
            // bounded index sets of small matching `other_roots` via `map_matching_keys_par`.
            round_keys.clear();
            {
                let mut uncovered: Map<[u8; 32], (), BuildKeyHasher, &A> = Map::new(MapOpts {
                    hasher: BuildKeyHasher::default(),
                    alloc: &self.alloc,
                    capacity: Some(still_pending.len()),
                });
                for &raw in still_pending.iter() {
                    self.count_reach_units(2); // Visit and insert.
                    uncovered.insert(raw, ());
                }
                let use_unfiltered = unfiltered_other_roots.len() <= Self::MAX_UNFILTERED_OTHER_ROOTS;
                if follow_indexes && !self.replaced_index_hints.is_empty() {
                    for hint in self.replaced_index_hints.iter() {
                        self.count_reach_work();
                        let raw = hint.0.0;
                        let live = self.index_in_live_roots(&raw, &prior_roots, trust_corrupt)?
                            || self.index_in_live_roots(&raw, &matching_other_roots, trust_corrupt)?
                            || (use_unfiltered && self.index_in_live_roots(&raw, &unfiltered_other_roots, trust_corrupt)?);
                        if !live {
                            continue;
                        }
                        uncovered.remove(&raw);
                        if let Some((idx_map, idx_entry)) = self.find_in(&[Namespace::LOCAL], hint)
                            .filter(|(_, entry)| reach_of(entry.tag) == TagReach::IndexKeys)
                            .and_then(|(at, entry)| self.maps.get(at).map(|map| (map, entry)))
                        {
                            for key_chunk in idx_map.payload(&idx_entry).chunks_exact(32) {
                                self.count_reach_work();
                                if let Some(&key_raw) = crate::prefix::<32>(key_chunk) {
                                    uncovered.remove(&key_raw);
                                }
                            }
                        }
                    }
                }
                if !uncovered.is_empty() {
                    let extra = if use_unfiltered { unfiltered_other_roots.as_slice() } else { &[] };
                    for &idx in matching_other_roots.iter().chain(extra.iter()) {
                        self.count_reach_work();
                        let Some(root) = self.manifest.roots.get(idx) else { continue };
                        uncovered.remove(&root.key.0);
                        let Some((at, entry)) = self.find_in(&[Namespace::LOCAL], &Key(root.key)) else { continue };
                        if !matches!(reach_of(entry.tag), TagReach::RootKeys | TagReach::Indexes) {
                            continue;
                        }
                        let Some(map) = self.maps.get(at) else { continue };
                        let payload = map.payload(&entry);
                        for chunk in payload.chunks_exact(32) {
                            self.count_reach_work();
                            if let Some(&raw) = crate::prefix::<32>(chunk) {
                                uncovered.remove(&raw);
                            }
                        }
                    }
                }
                if !uncovered.is_empty() && follow_indexes {
                    let extra = if use_unfiltered { unfiltered_other_roots.as_slice() } else { &[] };
                    'collect_r5: for &idx in matching_other_roots.iter().chain(extra.iter()) {
                        self.count_reach_work();
                        let Some(root) = self.manifest.roots.get(idx) else { continue };
                        let Some((at, entry)) = self.find_in(&[Namespace::LOCAL], &Key(root.key)) else { continue };
                        if reach_of(entry.tag) != TagReach::Indexes {
                            continue;
                        }
                        let Some(map) = self.maps.get(at) else { continue };
                        let payload = map.payload(&entry);
                        let index_count = payload.len() / 32;
                        if index_count > Self::PRIOR_DIFF_MAX_INDEXES {
                            continue;
                        }
                        for chunk in payload.chunks_exact(32) {
                            self.count_reach_work();
                            if let Some(raw) = crate::prefix::<32>(chunk).copied()
                                .filter(|&raw| self.find_in(&[Namespace::LOCAL], &Key(ContentId(raw))).is_none())
                            {
                                if round_keys.len() >= Self::PRIOR_DIFF_MAX_INDEXES {
                                    break 'collect_r5;
                                }
                                round_keys.push((Namespace::LOCAL, raw));
                            }
                        }
                    }
                }
            }
            round_keys.sort_unstable();
            round_keys.dedup();
            if self.map_matching_keys_par(round_keys.as_slice(), now_ns, par, effects)? {
                return Ok(CommitRootMap::Mapped);
            }
            Ok(CommitRootMap::Ready)
        }
    }

    /// [`Plain::commit`] with borrowed records alongside the batches. Private chunks and
    /// shared arena slabs supply their bytes and CRCs directly to the same layout.
    pub fn commit_records(&mut self, batches: &[&Batch], records: &[LentRecord<'_>], now_ns: u64, effects: &mut Vec<Effect>) -> Result<(), StoreError> {
        self.commit_records_par(batches, records, now_ns, &Serial, effects)
    }

    /// Parallel twin of [`Plain::commit_records`]: runs `TwoValues` verification across prior
    /// segments, BLAKE3 segment sealing ([`format::seal_entries_par`]), and segment/root Sidecar
    /// construction ([`SidecarBuilder::build_par_from`]) through `par`.
    pub fn commit_records_par<P: Par>(
        &mut self,
        batches: &[&Batch],
        records: &[LentRecord<'_>],
        now_ns: u64,
        par: &P,
        effects: &mut EffectList,
    ) -> Result<(), StoreError> {
        self.commit_scoped_par(CommitScope::All, batches, records, now_ns, par, effects)
    }

    fn reset_commit(&mut self) {
        // Shared by batch commits and direct extent publication. Retries
        // preserve this snapshot even if the next commit's setting changes.
        self.active_commit_durability = self.commit_durability;
        self.direct_extent = None;
        self.direct_checks.clear();
        self.committing.clear();
        self.carrying.clear();
        self.committed_in_commit.clear();
        self.carry_rounds = 0;
        self.carry_probe_rounds = 0;
        self.carry_probe_segs.clear();
        self.union_rounds = 0;
        self.materialize_rounds = 0;
        self.touches.clear();
    }

    pub(super) fn commit_scoped_par<P: Par>(
        &mut self,
        scope: CommitScope,
        batches: &[&Batch],
        records: &[LentRecord<'_>],
        now_ns: u64,
        par: &P,
        effects: &mut EffectList,
    ) -> Result<(), StoreError> {
        if !self.ready() {
            return Err(StoreError::Busy { phase: self.what() });
        }
        // `Liveness::Reached` root-set commits walk existing roots (`reused`) and need a whole
        // store; plain record/phase/pointer commits only require Sidecar-matching segments to be
        // mapped and verified (`Plain::map_for_commit` or `Plain::map_all`).
        if scope == CommitScope::All && !self.eager && self.needs_whole_for_commit() {
            return Err(StoreError::Other { what: "root-set edits require Plain::map_all first" });
        }
        if !self.eager && (self.holds_uncommitted() || batches.iter().any(|it| !it.is_empty()) || !records.is_empty()) {
            let trust_corrupt = self.plant() == Plant::TrustsCorruptSidecar;
            let all_ns = self.plant() == Plant::IgnoresNamespace;
            for seg in &self.manifest.segments {
                if !seg.local
                    || seg.count == 0
                    || self.by_id.contains_key(&seg.id)
                    || self.dropped.contains(&seg.id)
                {
                    continue;
                }
                let ns_keys = self
                    .held
                    .iter()
                    .filter(|h| all_ns || h.batch.namespace == seg.namespace)
                    .flat_map(|h| h.batch.entries.iter().map(|e| &e.key.0))
                    .chain(
                        batches
                            .iter()
                            .filter(|b| all_ns || b.namespace == seg.namespace)
                            .flat_map(|b| b.entries.iter().map(|e| &e.key.0)),
                    )
                    .chain(
                        records
                            .iter()
                            .filter(|r| all_ns || r.namespace == seg.namespace)
                            .map(|r| &r.key.0.0),
                    );
                let mut peekable = ns_keys.peekable();
                if peekable.peek().is_none() {
                    continue;
                }
                if self.sidecar.may_contain_any_digest(&seg.digest, peekable, trust_corrupt) != Some(false) {
                    return Err(StoreError::Other { what: "an unmapped segment may contain a committing key: call Plain::map_for_commit first" });
                }
            }
        }
        if let Some(batch) = batches.iter().find(|it| !self.cfg.writes.contains(&it.namespace)) {
            return Err(StoreError::NotWritable { namespace: batch.namespace });
        }
        if let Some(record) = records.iter().find(|it| !self.cfg.writes.contains(&it.namespace)) {
            return Err(StoreError::NotWritable { namespace: record.namespace });
        }
        // Fast path: nothing to lay out, no pending roots/stamps/folded slice — skip batch
        // replacement and layout allocations completely.
        let has_metadata = (scope == CommitScope::All && self.pending_metadata())
            || (scope == CommitScope::PayloadsOnly && !self.staged_segments.is_empty());
        if batches.iter().all(|it| it.is_empty()) && records.is_empty() && !self.holds_uncommitted() && !has_metadata {
            self.committed = Some(Ok(self.empty_committed()));
            return Ok(());
        }
        // A worker's batch for a shared namespace is scanned as a put is (rule 25), before
        // anything of the commit is laid out.
        for batch in batches.iter().filter(|it| it.namespace != Namespace::LOCAL) {
            for entry in &batch.entries {
                if let Some((at, needle)) = self.machine_at(batch.payload(entry)) {
                    return Err(PutError::Machine { key: Key(entry.key), namespace: batch.namespace, at, needle }.into_store(entry.tag));
                }
            }
        }
        for record in records.iter().filter(|it| it.namespace != Namespace::LOCAL) {
            if let Some((at, needle)) = self.machine_at(record.bytes) {
                return Err(PutError::Machine { key: record.key, namespace: record.namespace, at, needle }.into_store(record.tag));
            }
        }
        let sink = if self.stream_commits || (batches.is_empty() && records.is_empty()) {
            LayoutSink::Borrowed
        } else {
            LayoutSink::Owned
        };
        let scratch = Erased::new(self.alloc.clone());
        with (alloc = scratch.handle()) {
            // Reuse the previous commit's storage for fresh batches. The old held
            // batches stay readable as sealed until this commit ends.
            self.sealed.clear();
            self.sealed.extend_from_iter(self.cfg.writes.iter().map(|it| Held::new(*it)));
            blaze_own::swap_linear(&mut self.held, &mut self.sealed);
            let mut nexts = CapVec::with_capacity(self.cfg.writes.len());
            let mut skipped = CapVec::new();
            if let Err(why) = self.lay_out_plan_par(sink, batches, records, par, &mut nexts, &mut skipped) {
                self.sealed_back();
                return Err(why);
            }
            // The measure (rule 16): what the layout planned/copied, counted once it is made.
            if !nexts.is_empty() {
                self.put_path.laid_commits = self.put_path.laid_commits.saturating_add(1);
            }
            let header_u64 = HEADER.widen_to::<u64>();
            let footer_u64 = FOOTER.widen_to::<u64>();
            self.put_path.laid_bytes = nexts
                .iter()
                .map(|it| match it {
                    NextCommit::Laid(l) => l.pieces.iter().map(|(_, bytes)| bytes.len().widen_to::<u64>()).sum::<u64>(),
                    NextCommit::Planned(p) => p.sealed.described.index_at.saturating_sub(header_u64),
                    NextCommit::Materialize { seg, .. } => seg.file_len(),
                })
                .fold(self.put_path.laid_bytes, u64::saturating_add);
            // A request larger than the cap alone can never fit under it: refused by name, as no
            // reclamation could make room for it (a commit is never refused for the cap otherwise:
            // over it, reclamation is owed, and the next slices pay it).
            let mut planned = CapVec::new();
            if !self.staged_segments.is_empty() {
                planned.reserve(nexts.len());
                for next in nexts.iter() {
                    match next {
                        NextCommit::Planned(p) => planned.push(p.sealed.described.digest),
                        NextCommit::Materialize { seg, .. } => planned.push(seg.digest),
                        NextCommit::Laid(_) => {}
                    }
                }
                planned.sort_unstable();
            }
            let request = nexts
                .iter()
                .map(|it| match it {
                    NextCommit::Laid(l) => l.index_at.saturating_add(l.run.len().widen_to::<u64>()).saturating_add(footer_u64),
                    NextCommit::Planned(p) => p.sealed.len,
                    NextCommit::Materialize { seg, .. } => seg.file_len(),
                })
                .chain(self.staged_segments.iter()
                    .filter(|item| planned.binary_search(&item.seg.digest).is_err())
                    .map(|item| item.seg.file_len()))
                .fold(0u64, u64::saturating_add);
            planned.free();
            if request > self.cfg.cap_bytes {
                self.sealed_back();
                return Err(StoreError::OverCap { request_bytes: request, cap_bytes: self.cfg.cap_bytes });
            }
            self.reset_commit();
            for &(mapped, key, tag) in skipped.iter() {
                self.note_relied_mapped(mapped, key, tag);
            }
            if scope != CommitScope::StagePayloads && self.plant() != Plant::RecheckIgnoresCommitKeys {
                if let Err(why) = self.record_committed_keys(&nexts) {
                    self.sealed_back();
                    return Err(why);
                }
            }
            let mut roots = self.alloc_vec();
            // Layout can discard every input as already committed. In that case leave
            // fresh dependencies in place just as on the empty-input fast path.
            if scope == CommitScope::All && (!nexts.is_empty() || has_metadata) {
                if self.released && self.leased {
                    self.release_lease();
                }
                self.reused_now_ns = self.root_map_now_ns.take().map_or(now_ns, |t| t.min(now_ns));
                // The roots this commit's records were put with: one set after it started is the next's.
                core::mem::swap(&mut self.roots_pending, &mut roots);
                if !self.roots_relied.is_empty() {
                    self.count_reach_units(roots.len().saturating_add(self.roots_relied.len()));
                }
                let relied = &mut self.roots_relied;
                if !relied.is_empty() && !roots.is_empty() {
                    let mut names = CapVec::with_capacity(roots.len());
                    for edit in &roots {
                        if let RootEdit::Set { name, .. } | RootEdit::Unset(name) = edit {
                            names.push(name.as_str());
                        }
                    }
                    names.sort_unstable();
                    relied.retain_mut(|edit| match edit {
                        RootEdit::EnsureFresh { name, .. } | RootEdit::Set { name, .. } => names.binary_search(&name.as_str()).is_err(),
                        RootEdit::Unset(_) | RootEdit::Access { .. } | RootEdit::Lease { .. } | RootEdit::Release => false,
                    });
                }
                roots.reserve(relied.len());
                relied.reverse();
                while let Some(edit) = relied.pop() {
                    roots.push(edit);
                }
                // Find segments these roots reuse before taking the lock. The flip marks them touched.
                if self.cfg.liveness == Liveness::Reached {
                    with (alloc = SIDECAR_OWNER.handle()) {
                        let mut sidecars = CapVec::new();
                        match self.reused_par(&roots, now_ns, par, &mut sidecars) {
                            Ok(touches) => {
                                replace_linear(&mut self.touches, touches).drop_with_fn(&self.alloc, drop);
                                sidecars.reverse();
                                while let Some((digest, rec)) = sidecars.pop() {
                                    self.record_pending_sidecar(digest, rec);
                                }
                            }
                            Err(why) => {
                                self.restore_root_edits(roots);
                                self.sealed_back();
                                return Err(why);
                            }
                        }
                    }
                }
                self.replaced_index_hints.clear();
                self.stage_commit_root_sidecars(&roots, batches, records, par);
            }
            if self.cfg.liveness == Liveness::Reached
                && scope != CommitScope::StagePayloads
                && (!nexts.is_empty() || !self.staged_segments.is_empty())
                && (scope == CommitScope::PayloadsOnly || !self.released)
            {
                // Records no root names yet: this process's lease keeps them, and every segment
                // newer than the generation it opened on, until its answer roots them.
                roots.push(RootEdit::Lease { since: self.opened_generation.saturating_add(1), opened_ns: self.opened_ns });
            }
            let first = if nexts.is_empty() { None } else { Some(nexts.remove_shift(0)) };
            match first {
                None if scope == CommitScope::StagePayloads || (roots.is_empty()
                    && self.staged_segments.is_empty()
                    && (scope == CommitScope::PayloadsOnly || (!self.pending_stamps() && self.folding.is_none() && self.clearable.is_empty()))) =>
                {
                    self.committed = Some(Ok(self.empty_committed()));
                    self.sealed.clear();
                }
                None => {
                    let segs = self.alloc_vec();
                    self.publish_staged(scope, segs, now_ns, roots, effects);
                }
                Some(first) => {
                    let mut left = self.alloc_vec();
                    left.reserve(nexts.len());
                    while let Some(next) = nexts.pop() {
                        left.push(next);
                    }
                    let done = self.alloc_vec();
                    self.write_segment_par(first, Why::Commit { scope, started_ns: now_ns, roots, rest: left, done, materializing: None }, par, effects);
                }
            }
            Ok(())
        }
    }

    /// Advances an in-flight commit's `started_ns` to `now_ns` right before the driver submits the
    /// commit's first disk write effects, excluding pre-write CPU/mmap work (`lay_out_plan_par`,
    /// `reused_par`) that ran before any segment file existed on disk.
    pub fn stamp_commit_write_start(&mut self, now_ns: u64) {
        match &mut self.phase {
            Phase::Writing(_, why) => {
                if let Why::Commit { started_ns, .. } = &mut **why {
                    *started_ns = (*started_ns).max(now_ns);
                }
            }
            Phase::Flipping(flip) => {
                if let Change::Commit { started_ns, .. } = &mut flip.change {
                    *started_ns = (*started_ns).max(now_ns);
                }
            }
            Phase::New | Phase::ReadHead(..) | Phase::ReadManifest { .. } | Phase::CheckLog { .. }
            | Phase::LoadingSidecar | Phase::MakeHead(_) | Phase::Orphans | Phase::ReadingFooters | Phase::Listing(_) | Phase::Mapping { .. }
            | Phase::CheckMaps { .. } | Phase::Ready | Phase::Renaming { .. } | Phase::Unwriting { .. }
            | Phase::SyncingSegment(..) | Phase::MappingStaged(..) | Phase::OrderingStaged { .. } | Phase::Sealing { .. }
            | Phase::Broken => {}
        }
    }

    /// Checks `count` unique candidate commit entries (accessed via `entry_at`) against prior
    /// committed segments in `namespace`, using [`Par::for_each_mut_chunks`] when
    /// `count >= PAR_TWO_VALUES_MIN_KEYS && par.workers() > 1 && !self.maps.is_empty()`.
    ///
    /// Produces bit-for-bit identical [`CommittedCheck`] outcomes per index to serial
    /// `find_in` / `newest_mapped` regardless of chunk execution order (Rule 25).
    fn check_committed_par<'b, P: Par>(
        &self,
        namespace: Namespace,
        count: usize,
        has_pointers: bool,
        entry_at: impl Fn(usize) -> Option<(Entry, &'b [u8])> + Sync,
        par: &P,
    ) -> CapVec<CommittedCheck> using alloc: blaze_own::Alloc<'_> {
        let mut statuses = CapVec::with_capacity(count);
        statuses.resize(count, CommittedCheck::Keep);
        if count == 0 || self.maps.is_empty() {
            return statuses;
        }
        let ignores_ns = self.plant() == Plant::IgnoresNamespace;
        let mut probe_segs = CapVec::with_capacity(self.view.len());
        probe_segs.extend_from_iter(self.staged_segments.iter().rev()
            .filter(|item| ignores_ns || item.seg.namespace == namespace)
            .map(|item| (item.map_idx, self.sidecar_ref_for(&item.seg))));
        for &row in self.view.iter() {
            let Some(seg) = self.manifest.segments.get(row) else { continue };
            if seg.count == 0 || (!ignores_ns && seg.namespace != namespace) {
                continue;
            }
            if let Some(at) = self.mapped_row(row) {
                probe_segs.push((at, self.sidecar_ref_for(seg)));
            }
        }
        let mut newest_segs = CapVec::new();
        if has_pointers {
            newest_segs.extend_from_iter(self.staged_segments.iter().rev()
                .filter(|item| item.seg.namespace == namespace)
                .map(|item| (item.map_idx, self.sidecar_ref_for(&item.seg))));
            for row in self.newest_rows(namespace) {
                let Some(seg) = self.manifest.segments.get(row) else { continue };
                if seg.count == 0 {
                    continue;
                }
                if let Some(at) = self.mapped_row(row) {
                    newest_segs.push((at, self.sidecar_ref_for(seg)));
                }
            }
        }
        let sidecar_shared = self.sidecar_shared_mapped();
        let sidecar_ref = sidecar_shared.as_ref();
        let maps = self.maps.as_slice();
        let probe_slice = probe_segs.as_slice();
        let newest_slice = newest_segs.as_slice();
        let check_one = |(entry, payload): (Entry, &[u8])| -> CommittedCheck {
            if ReservedTag::Pointer.is(entry.tag) {
                let hit = newest_slice.iter().find_map(|(at, sidecar)| {
                    let mapped = maps.get(*at)?;
                    let run = mapped.run();
                    let i = match sidecar {
                        Some(sidecar) => sidecar.probe_segment(sidecar_ref, run, &Key(entry.key)).row(),
                        None => format::find(run, &entry.key),
                    }?;
                    let slice = run.get(i.saturating_mul(ENTRY)..i.saturating_add(1).saturating_mul(ENTRY))?;
                    Some((*at, Entry::read(slice)))
                });
                if let Some((at, kept_entry)) = hit.filter(|(_, entry)| !ReservedTag::Pointer.is(entry.tag)) {
                    return CommittedCheck::Conflict(at, kept_entry);
                }
                CommittedCheck::Keep
            } else {
                let hit = probe_slice.iter().find_map(|(at, sidecar)| {
                    let mapped = maps.get(*at)?;
                    let run = mapped.run();
                    let i = match sidecar {
                        Some(sidecar) => sidecar.probe_segment(sidecar_ref, run, &Key(entry.key)).row(),
                        None => format::find(run, &entry.key),
                    }?;
                    let slice = run.get(i.saturating_mul(ENTRY)..i.saturating_add(1).saturating_mul(ENTRY))?;
                    Some((*at, Entry::read(slice)))
                });
                match hit {
                    Some((at, kept_entry)) if kept_entry.same_record(&entry) && maps.get(at).is_some_and(|map| map.payload(&kept_entry) == payload) => CommittedCheck::SkipSame(at),
                    Some((at, kept_entry)) => CommittedCheck::Conflict(at, kept_entry),
                    None => CommittedCheck::Keep,
                }
            }
        };
        if count >= PAR_TWO_VALUES_MIN_KEYS && par.workers() > 1 {
            let grain = crate::ceil_ratio(count, par.workers().saturating_mul(2)).max(16);
            par.for_each_mut_chunks(statuses.as_mut_slice(), grain, |start, chunk| {
                for (offset, status) in chunk.iter_mut().enumerate() {
                    *status = entry_at(start.saturating_add(offset)).map_or(CommittedCheck::Missing, &check_one);
                }
            });
        } else {
            for (idx, status) in statuses.iter_mut().enumerate() {
                *status = entry_at(idx).map_or(CommittedCheck::Missing, &check_one);
            }
        }
        statuses
    }

    fn entry_sidecar<P: Par>(entries: &[Entry], digest: &ContentId, par: &P) -> Result<SidecarRecord, StoreError> {
        use core::sync::atomic::{AtomicBool, Ordering};
        // A parallel callback cannot return an error. Discard the entire result on a bad range.
        let missing = AtomicBool::new(false);
        let bytes = SidecarBuilder::build_par_from(entries.len(), |idx| {
            entries.get(idx).map_or_else(|| {
                missing.store(true, Ordering::Relaxed);
                [0; 32]
            }, |entry| entry.key.0)
        }, Width::Eight, digest, par);
        if missing.into_inner() {
            return Err(StoreError::Other { what: "invalid sidecar entry range" });
        }
        Ok(bytes)
    }

    /// Both borrowed and owned batches can write straight to the final effect buffer.
    fn plan_whole<'p, P: Par>(
        &self,
        namespace: Namespace,
        temperature: format::Temperature,
        index_at: u64,
        entries: &[Entry],
        payloads: impl Iterator<Item = (&'p [u8], usize)>,
        par: &P,
    ) -> Result<NextCommit<A>, StoreError> {
        let mut bytes = effect_bytes(0);
        let mut complete = false;
        let sealed = format::seal_into(
            namespace,
            temperature,
            index_at,
            entries.len().saturate::<u32>(),
            &mut bytes,
            |out| {
                for (payload, pad_len) in payloads {
                    out.extend_from_slice(payload);
                    out.resize(out.len() + pad_len, 0);
                }
                complete = out.len().widen_to::<u64>() == index_at;
                for entry in entries {
                    entry.encode_into(out);
                }
            },
            |prefix| format::hash_prefix_par(prefix, par, &self.alloc),
        );
        if !complete {
            return Err(StoreError::Other { what: "commit payload length mismatch" });
        }
        let sidecar = Self::entry_sidecar(entries, &sealed.described.digest, par)?;
        Ok(NextCommit::Planned(PlannedSegment { sealed, sidecar, payload: PlannedPayload::Whole(bytes) }))
    }

    /// Sort and check entries before sealing. Coalesced writes hash their final bytes.
    /// Streamed writes use [`format::seal_entries_par`] without copying the payload.
    fn lay_out_plan_par<'b, P: Par>(
        &'b self,
        sink: LayoutSink,
        batches: &[&'b Batch],
        records: &[LentRecord<'b>],
        par: &P,
        out: &mut CapVec<NextCommit<A>>,
        skipped: &mut CapVec<(usize, ContentId, Tag)>,
    ) -> Result<(), StoreError> using alloc: blaze_own::Alloc<'_> {
        let track_skipped = !self.released && self.cfg.liveness == Liveness::Reached;
        let header_u64 = HEADER.widen_to::<u64>();
        let entry_u64 = ENTRY.widen_to::<u64>();
        let footer_u64 = FOOTER.widen_to::<u64>();
        for &namespace in self.cfg.writes.iter() {
            let default = self.commit_temperature(namespace);
            let est: usize = self
                .sealed
                .iter()
                .filter(|h| h.batch.namespace == namespace)
                .map(|h| h.batch.entries.len())
                .sum::<usize>()
                .saturating_add(batches.iter().filter(|b| b.namespace == namespace).map(|b| b.entries.len()).fold(0usize, usize::saturating_add))
                .saturating_add(records.iter().filter(|r| r.namespace == namespace).count());
            let mut all = CapVec::new();
            let reserved = all.try_reserve_exact(est);
            reserved.map_err(|failure| StoreError::Other {
                what: match failure {
                    blaze_own::AllocFailure::CapacityOverflow { .. } => "commit entry list exceeds address space",
                    blaze_own::AllocFailure::Refused { .. } => "allocator refused the commit entry list",
                },
            })?;
            for (s_idx, held) in self.sealed.iter().enumerate() {
                if held.batch.namespace != namespace {
                    continue;
                }
                for it in held.batch.entries.iter() {
                    all.push((*it, RecordFrom::Sealed { batch: s_idx, at: it.at, len: it.len }, held.batch.temperature.unwrap_or(default)));
                }
            }
            for (b_idx, batch) in batches.iter().enumerate() {
                if batch.namespace != namespace {
                    continue;
                }
                for it in batch.entries.iter() {
                    all.push((*it, RecordFrom::Batch { batch: b_idx, at: it.at, len: it.len }, batch.temperature.unwrap_or(default)));
                }
            }
            for (index, rec) in records.iter().enumerate() {
                if rec.namespace != namespace {
                    continue;
                }
                let entry = rec.entry()?;
                all.push((entry, RecordFrom::Lent { index }, default));
            }
            let refresh = |src| match src {
                RecordFrom::Lent { index } => records.get(index).is_some_and(|record| record.refresh),
                RecordFrom::Sealed { .. } | RecordFrom::Batch { .. } => false,
            };
            all.sort_unstable_by(|a, b| a.0.key.cmp(&b.0.key).then(refresh(b.1).cmp(&refresh(a.1))).then(a.2.cmp(&b.2)));
            let mut unique = CapVec::with_capacity(all.len());
            let mut has_pointers = false;
            let mut first_this_proc_err: Option<StoreError> = None;
            let mut last: Option<(Entry, RecordFrom)> = None;
            for &(entry, src, temperature) in all.iter() {
                if let Some((prev, prev_src)) = last.filter(|(prev, _)| prev.key == entry.key) {
                    let prev_payload = resolve_record(prev_src, &self.sealed, batches, records).ok_or(StoreError::Other { what: "missing commit payload" })?;
                    let payload = resolve_record(src, &self.sealed, batches, records).ok_or(StoreError::Other { what: "missing commit payload" })?;
                    if !prev.same_record(&entry) || prev_payload != payload {
                        first_this_proc_err = Some(StoreError::TwoValues(two_values(&Key(entry.key), Holder::ThisProcess, prev.tag, prev_payload, entry.tag, payload)));
                        break;
                    }
                    continue;
                }
                last = Some((entry, src));
                if ReservedTag::Pointer.is(entry.tag) {
                    has_pointers = true;
                }
                unique.push((entry, src, temperature));
            }
            all.free();
            let unique_slice = unique.as_slice();
            let sealed_batches = self.sealed.as_slice();
            let statuses = self.check_committed_par(
                namespace,
                unique_slice.len(),
                has_pointers,
                |idx| {
                    let &(entry, src, _) = unique_slice.get(idx)?;
                    Some((entry, resolve_record(src, sealed_batches, batches, records)?))
                },
                par,
            );
            let most = self.tiers().segment_most();
            let no_split = self.plant() == Plant::CommitNoSplit;
            let unpadded = self.plant() == Plant::Unpadded;
            let off_by_one = self.plant() == Plant::IndexOffByOne;
            let mut kept_unique = CapVec::with_capacity(unique_slice.len());
            for (&(entry, src, temperature), &status) in unique_slice.iter().zip(statuses.iter()) {
                match status {
                    CommittedCheck::Missing => return Err(StoreError::Other { what: "missing commit candidate" }),
                    CommittedCheck::Conflict(mapped, kept_entry) => {
                        let kept_payload = self.maps.get(mapped).ok_or(StoreError::Other { what: "missing committed mapping" })?.payload(&kept_entry);
                        let payload = resolve_record(src, &self.sealed, batches, records).ok_or(StoreError::Other { what: "missing commit payload" })?;
                        return Err(StoreError::TwoValues(two_values(&Key(entry.key), Holder::Committed, kept_entry.tag, kept_payload, entry.tag, payload)));
                    }
                    CommittedCheck::SkipSame(mapped) if !refresh(src) => {
                        if track_skipped {
                            skipped.push((mapped, entry.key, entry.tag));
                        }
                        continue;
                    }
                    CommittedCheck::SkipSame(_) | CommittedCheck::Keep => {}
                }
                let single_end = header_u64.saturating_add(u64::from(entry.len));
                if single_end > OFFSET_MOST {
                    return Err(StoreError::TooLong { tag: entry.tag, key: entry.key, len: single_end });
                }
                if !no_split {
                    let single_padded = if unpadded { single_end } else { aligned(single_end) };
                    let single_len = single_padded.saturating_add(entry_u64).saturating_add(footer_u64);
                    if single_len > most {
                        return Err(StoreError::Shape { namespace, why: RowRefused::TooLong { len: single_len, most } });
                    }
                }
                kept_unique.push((entry, src, temperature));
            }
            statuses.free();
            unique.free();
            if let Some(err) = first_this_proc_err {
                return Err(err);
            }
            // Deduplicate by key above, then pack each lifetime stream contiguously.
            kept_unique.sort_unstable_by_key(|(entry, _, temperature)| (*temperature, entry.key));
            let flush_chunk = |rows: CommitRows<A>,
                               payload_bytes: u64,
                               temperature: format::Temperature,
                               out: &mut CapVec<NextCommit<A>>|
             -> Result<(), StoreError> {
                let entries = &rows.entries;
                let index_at = header_u64.saturating_add(payload_bytes);
                let count_u64 = entries.len().widen_to::<u64>();
                let len = index_at.saturating_add(count_u64.saturating_mul(entry_u64).saturating_add(footer_u64));
                if len > most {
                    return Err(StoreError::Shape { namespace, why: RowRefused::TooLong { len, most } });
                }
                let kept_slice = rows.kept.as_slice();
                let missing = core::sync::atomic::AtomicBool::new(false);
                let payload_at = |idx: usize| {
                    if let Some(&(src, pad_len)) = kept_slice.get(idx) {
                        if let Some(payload) = resolve_record(src, sealed_batches, batches, records) {
                            return (payload, pad_len);
                        }
                    }
                    missing.store(true, core::sync::atomic::Ordering::Relaxed);
                    (b"".as_slice(), 0)
                };
                let validate = || {
                    if missing.load(core::sync::atomic::Ordering::Relaxed) {
                        return Err(StoreError::Other { what: "missing commit payload" });
                    }
                    Ok(())
                };
                if self.coalesce_segment(len) {
                    let payloads = (0..entries.len()).map(payload_at).map(|(bytes, pad)| (bytes, usize::from(pad)));
                    let plan = self.plan_whole(namespace, temperature, index_at, entries.as_slice(), payloads, par)?;
                    validate()?;
                    with (alloc = alloc) {
                        out.push(plan);
                    }
                    return Ok(());
                }
                if let LayoutSink::Owned = sink {
                    let plan = self.plan_owned(namespace, temperature, index_at, entries.as_slice(), payload_at, par)?;
                    validate()?;
                    with (alloc = alloc) {
                        out.push(plan);
                    }
                    return Ok(());
                }
                let sealed = format::seal_entries_par(namespace, temperature, entries.as_slice(), index_at, payload_at, par, &self.alloc);
                validate()?;
                let sidecar = Self::entry_sidecar(entries.as_slice(), &sealed.described.digest, par)?;
                let payload = PlannedPayload::Stream(rows);
                with (alloc = alloc) {
                    out.push(NextCommit::Planned(PlannedSegment { sealed, sidecar, payload }));
                }
                Ok(())
            };
            let mut payload_bytes: u64 = 0;
            let Some(&(_, _, mut temperature)) = kept_unique.first() else { continue };
            let mut rows = CommitRows::new(self.alloc.clone(), kept_unique.len());
            for (entry, src, next_temperature) in kept_unique.iter().copied() {
                if !rows.entries.is_empty() {
                    let at = header_u64.saturating_add(payload_bytes);
                    let end = at.saturating_add(u64::from(entry.len));
                    let padded = if unpadded { end } else { aligned(end) };
                    let next_count = rows.entries.len().saturating_add(1).widen_to::<u64>();
                    let next_len = padded.saturating_add(next_count.saturating_mul(entry_u64)).saturating_add(footer_u64);
                    if temperature != next_temperature || (!no_split && (end > OFFSET_MOST || next_len > most || rows.entries.len() == u32::MAX.widen_to::<usize>())) {
                        // Each streamed plan retains its buffers until the last write.
                        // Reserving the entire remainder on each split is quadratic.
                        flush_chunk(rows, payload_bytes, temperature, out)?;
                        rows = CommitRows::new(self.alloc.clone(), 0);
                        payload_bytes = 0;
                    }
                }
                temperature = next_temperature;
                let at = header_u64.saturating_add(payload_bytes);
                let end = at.saturating_add(u64::from(entry.len));
                if end > OFFSET_MOST {
                    return Err(StoreError::TooLong { tag: entry.tag, key: entry.key, len: end });
                }
                let padded = if unpadded { end } else { aligned(end) };
                // fits: an alignment pad, below ALIGN.
                let padding = padded.saturating_sub(end);
                let Ok(pad_len) = u8::try_from(padding) else {
                    return Err(StoreError::Shape {
                        namespace,
                        why: RowRefused::TooLong { len: padding, most: u64::from(u8::MAX) },
                    });
                };
                payload_bytes = padded.saturating_sub(header_u64);
                let mut placed = entry;
                placed.at = at;
                if off_by_one {
                    placed.at = placed.at.saturating_add(ALIGN);
                }
                let storage = Erased::new(&rows.alloc);
                with (alloc = storage.handle()) {
                    rows.entries.push(placed);
                    rows.kept.push((src, pad_len));
                }
            }
            if !rows.entries.is_empty() {
                flush_chunk(rows, payload_bytes, temperature, out)?;
            }
        }
        Ok(())
    }

    /// Emits the next bounded-window writes of a streamed commit: up to
    /// [`COMMIT_PIECES_IN_FLIGHT`] payload chunks (`piece_bytes` each), then 1 MiB index chunks
    /// one at a time, then the 48-byte footer.
    fn commit_stream_on_par<P: Par>(&mut self, batches: &[&Batch], records: &[LentRecord<'_>], par: &P, effects: &mut EffectList) -> Result<(), StoreError> {
        let tags = self.cfg.tags;
        let whole_window = self.plant() == Plant::CommitWholeWindow;
        let Phase::Writing(writing, _) = &mut self.phase else { return Ok(()) };
        let Some(commit) = writing.commit.as_mut() else { return Ok(()) };
        let file = writing.file.share();
        let mut asked = 0u32;
        loop {
            match commit.leg {
                CommitLeg::Payloads if whole_window || commit.flying < COMMIT_PIECES_IN_FLIGHT => {
                    if commit.at >= commit.index_at {
                        commit.leg = CommitLeg::Index;
                    } else {
                        let rem = commit.index_at.saturating_sub(commit.at);
                        let cap_u64 = commit.piece_bytes.widen_to::<u64>();
                        // fits: at most `piece_bytes`, a usize.
                        let take = rem.min(cap_u64).saturate::<usize>();
                        let mut bytes = effect_bytes(take);
                        while bytes.len() < take {
                            let Some(&(src, pad_len)) = commit.rows.kept.get(commit.rec) else {
                                return Err(StoreError::Other { what: "incomplete commit payload range" });
                            };
                            let Some(payload) = resolve_record(src, &self.sealed, batches, records) else {
                                return Err(StoreError::Other { what: "missing streamed commit payload" });
                            };
                            let pad = usize::from(pad_len);
                            let span = payload.len().saturating_add(pad);
                            let room = take.saturating_sub(bytes.len());
                            let step = span.saturating_sub(commit.within).min(room);
                            let real_end = payload.len().min(commit.within.saturating_add(step));
                            let real = real_end.saturating_sub(commit.within);
                            if let Some(slice) = payload.get(commit.within..real_end).filter(|_| real > 0) {
                                bytes.extend_from_slice(slice);
                            }
                            let zeros = step.saturating_sub(real);
                            if zeros > 0 {
                                bytes.resize(bytes.len().saturating_add(zeros), 0);
                            }
                            commit.within = commit.within.saturating_add(step);
                            if commit.within >= span {
                                commit.rec = commit.rec.saturating_add(1);
                                commit.within = 0;
                            }
                        }
                        let at = commit.at;
                        commit.at = commit.at.saturating_add(bytes.len().widen_to::<u64>());
                        commit.asked = commit.asked.saturating_add(1);
                        effects.push(Effect::WriteAt { file: file.share(), at, bytes, tag: self.segment_requests.issue(tags, SEG_PIECE, commit.asked)? });
                        commit.flying = commit.flying.saturating_add(1);
                        asked = asked.saturating_add(1);
                    }
                }
                CommitLeg::Index if !commit.index_flying => {
                    let left = commit.rows.entries.len().saturating_sub(commit.indexed);
                    if left == 0 {
                        let mut bytes = effect_bytes(FOOTER);
                        bytes.extend_from_slice(&commit.footer);
                        let at = commit.at;
                        commit.at = commit.at.saturating_add(FOOTER.widen_to::<u64>());
                        commit.leg = CommitLeg::Done;
                        effects.push(Effect::WriteAt { file: file.share(), at, bytes, tag: self.segment_requests.issue(tags, SEG_PIECE, FOOTER_PIECE)? });
                        asked = asked.saturating_add(1);
                    } else {
                        let fit = left.min(commit.index_entries.max(1));
                        let mut bytes = effect_bytes(fit.saturating_mul(ENTRY));
                        let Some(rows) = commit.rows.entries.get(commit.indexed..commit.indexed + fit) else {
                            return Err(StoreError::Other { what: "invalid commit index range" });
                        };
                        if fit >= 512 && par.workers() > 1 {
                            bytes.resize(fit * ENTRY, 0);
                            let slots: &mut [[u8; ENTRY]] = blaze_own::pod::must_cast_slice_mut(&mut bytes);
                            par.for_each_mut_chunks(slots, crate::ceil_ratio(fit, par.workers()), |at, chunk| {
                                for (dst, entry) in chunk.iter_mut().zip(rows.iter().skip(at)) {
                                    *dst = entry.encode_array();
                                }
                            });
                        } else {
                            for entry in rows {
                                entry.encode_into(&mut bytes);
                            }
                        }
                        let at = commit.at;
                        commit.at = commit.at.saturating_add(bytes.len().widen_to::<u64>());
                        commit.indexed = commit.indexed.saturating_add(fit);
                        commit.index_asked = commit.index_asked.saturating_add(1);
                        effects.push(Effect::WriteAt { file: file.share(), at, bytes, tag: self.segment_requests.issue(tags, SEG_PIECE, INDEX_PIECE.saturating_add(commit.index_asked))? });
                        commit.index_flying = true;
                        asked = asked.saturating_add(1);
                    }
                }
                CommitLeg::Payloads | CommitLeg::Index | CommitLeg::Done => break,
            }
        }
        writing.left = writing.left.saturating_add(asked);
        Ok(())
    }

    /// Materialize whole records in bounded groups so writes can outlive the input batches.
    fn plan_owned<'p, P: Par>(
        &self,
        namespace: Namespace,
        temperature: format::Temperature,
        index_at: u64,
        entries: &[Entry],
        payload_at: impl Fn(usize) -> (&'p [u8], u8) + Sync,
        par: &P,
    ) -> Result<NextCommit<A>, StoreError> {
        let storage = Erased::new(&self.alloc);
        with (alloc = storage.handle()) {
            let mut spans = CapVec::new();
            let mut span_start = 0usize;
            let mut span_bytes = 0usize;
            for idx in 0..entries.len() {
                let (payload, pad_len) = payload_at(idx);
                let rec_len = payload.len().saturating_add(usize::from(pad_len));
                if span_bytes > 0 && span_bytes.saturating_add(rec_len) > COMMIT_PIECE_BYTES {
                    spans.push((span_start, idx, span_bytes));
                    span_start = idx;
                    span_bytes = 0;
                }
                span_bytes = span_bytes.saturating_add(rec_len);
            }
            if span_bytes > 0 {
                spans.push((span_start, entries.len(), span_bytes));
            }
            let mut pieces = Vec::with_capacity_in(spans.len(), self.alloc.clone());
            let copy_span = |(from, to, cap): (usize, usize, usize)| {
                let mut bytes = effect_bytes(cap);
                for idx in from..to {
                    let (payload, pad_len) = payload_at(idx);
                    bytes.extend_from_slice(payload);
                    if pad_len > 0 {
                        bytes.resize(bytes.len() + usize::from(pad_len), 0);
                    }
                }
                bytes
            };
            let mut piece_at = HEADER.widen_to::<u64>();
            let mut add_piece = |bytes: Vec<u8>| {
                let at = piece_at;
                piece_at += bytes.len().widen_to::<u64>();
                pieces.push((at, bytes));
            };
            if spans.len() >= 2 && par.workers() > 1 {
                let spans = spans.as_slice();
                let copied = par.map_range(spans.len(), 1, &self.alloc, |lo, _| spans.get(lo).copied().map(&copy_span));
                for piece in copied {
                    add_piece(piece.ok_or(StoreError::Other { what: "missing commit span" })?);
                }
            } else {
                spans.iter().copied().map(copy_span).for_each(add_piece);
            }
            // The planner has already rejected conflicts and sorted each temperature by key.
            if entries.iter().zip(entries.iter().skip(1)).any(|(a, b)| a.key >= b.key) {
                return Err(StoreError::Other { what: "unordered commit entries" });
            }
            let mut run = effect_bytes(entries.len().saturating_mul(ENTRY));
            for entry in entries {
                entry.encode_into(&mut run);
            }
            Ok(NextCommit::Laid(Laid { pieces, index_at, run, namespace, temperature }))
        }
    }

    /// Whether an open found what the next flip must write.
    fn pending_stamps(&self) -> bool {
        !self.checked.is_empty() || !self.dropped.is_empty() || !self.orphans.is_empty() || self.torn_stamp
    }

    pub(crate) fn what(&self) -> &'static str {
        match self.phase {
            Phase::New => "not opened",
            Phase::ReadHead(_) | Phase::MakeHead(_) | Phase::ReadManifest { .. } | Phase::CheckLog { .. } | Phase::Orphans | Phase::ReadingFooters => "opening",
            Phase::LoadingSidecar => "mapping the Ribbon sidecar",
            Phase::Mapping { .. } | Phase::CheckMaps { .. } => "mapping a new generation",
            Phase::Ready => "ready",
            Phase::Listing(_) => "compacting",
            Phase::Writing(..) | Phase::Renaming { .. } | Phase::Unwriting { .. } | Phase::SyncingSegment(..) | Phase::MappingStaged(..) => "writing a segment",
            Phase::OrderingStaged { .. } => "ordering staged segments",
            Phase::Flipping(ref flip) if matches!(flip.stage, FlipStage::Staging) => "staging Ribbon sidecar",
            Phase::Flipping(_) => "flipping its head",
            Phase::Sealing { .. } => "sealing the exit tail",
            Phase::Broken => "broken",
        }
    }

    /// Lays out a segment ([`format::seal_into`] or streamed [`format::seal_parts`]: its
    /// header; the payloads of `pieces`, from [`HEADER`] to `index_at`; `run`; the footer and
    /// the digest of all before it), names it by its digest, and starts its write: the file
    /// made at its length, then each piece written at its offset, in parallel. A segment of the
    /// same bytes already here is not written again (a published file is never rewritten).
    fn write_segment(&mut self, next: NextCommit<A>, why: Why<A>, effects: &mut EffectList) {
        self.write_segment_par(next, why, &Serial, effects);
    }

    /// The generic owned writer also takes opaque caller-supplied batches.
    /// A matching tag alone cannot establish the identity of their payload.
    fn record_carried_extent(&mut self, sealed: &format::Sealed, run: &[u8], body: &[u8]) {
        if run.len() != ENTRY {
            return;
        }
        let entry = Entry::read(run);
        if entry.tag == EXTENT_TAG && entry.at == HEADER.widen_to::<u64>() {
            let seg = Segment::of(&sealed.described, sealed.len);
            if let Some(loc) = body.get(..entry.len.widen_to::<usize>()).and_then(|record| {
                checked_record(&seg, entry, record)
                    .filter(|loc| record.get(EXTENT_ENVELOPE_HEAD_LEN..).is_some_and(|bytes| loc.spec.extent.matches_bytes(bytes)))
            }) {
                let owner = Erased::new(&self.alloc);
                with alloc = owner.handle() { self.pending_extents.push((Key(entry.key), loc)); }
            }
        }
    }

    fn write_segment_par<P: Par>(&mut self, next: NextCommit<A>, why: Why<A>, par: &P, effects: &mut EffectList) {
        // A whole run of reused segments can finish without yielding an IO
        // effect. Consume its queue here instead of nesting one call per row.
        let mut pending = Some((next, why));
        while let Some((next, why)) = pending {
            pending = self.begin_segment_par(next, why, par, effects);
        }
    }

    fn begin_segment_par<P: Par>(&mut self, next: NextCommit<A>, why: Why<A>, par: &P, effects: &mut EffectList) -> Option<(NextCommit<A>, Why<A>)> {
        match next {
            NextCommit::Laid(laid) => {
                let Laid { pieces, index_at, run, namespace, temperature } = laid;
                if !pieces.iter().scan(HEADER.widen_to::<u64>(), |at, (piece_at, bytes)| {
                    let ok = *piece_at == *at;
                    *at += bytes.len().widen_to::<u64>();
                    Some(ok)
                }).all(|it| it) {
                    self.stop(StoreError::Other { what: "noncontiguous commit pieces" });
                    return None;
                }
                let len = index_at + run.len().widen_to::<u64>() + FOOTER.widen_to::<u64>();
                if self.coalesce_segment(len) {
                    let mut bytes = effect_bytes(0);
                    let sealed = format::seal_into(
                        namespace,
                        temperature,
                        index_at,
                        (run.len() / ENTRY).saturate::<u32>(),
                        &mut bytes,
                        |out| {
                            for (_, piece) in pieces {
                                out.extend_from_slice(&piece);
                            }
                            out.extend_from_slice(&run);
                        },
                        |prefix| format::hash_prefix_par(prefix, par, &self.alloc),
                    );
                    let sidecar = sidecar_from_run_par(&run, &sealed.described.digest, par);
                    if let Some(body) = bytes.get(HEADER..) {
                        self.record_carried_extent(&sealed, &run, body);
                    }
                    return self.start_write_par(sealed, sidecar, WriteBody::Whole(bytes), why, effects);
                }
                let sealed = format::seal_parts_par(namespace, temperature, &run, index_at, &pieces, par, &self.alloc);
                if let Some((_, body)) = pieces.first() {
                    self.record_carried_extent(&sealed, &run, body);
                }
                let sidecar = sidecar_from_run_par(&run, &sealed.described.digest, par);
                self.start_write_par(sealed, sidecar, WriteBody::Run { pieces, run }, why, effects)
            }
            NextCommit::Planned(planned) => {
                let PlannedSegment { sealed, sidecar, payload } = planned;
                let rows = match payload {
                    PlannedPayload::Whole(bytes) => {
                        return self.start_write_par(sealed, sidecar, WriteBody::Whole(bytes), why, effects);
                    }
                    PlannedPayload::Stream(rows) => rows,
                };
                let index_at = sealed.described.index_at;
                // fits: a piece of the index written from memory.
                let index_entries = (self.index_chunk() / ENTRY.widen_to::<u64>()).max(1).saturate::<usize>();
                let commit = CommitStream {
                    rows,
                    footer: sealed.footer,
                    leg: CommitLeg::Payloads,
                    rec: 0,
                    within: 0,
                    at: HEADER.widen_to::<u64>(),
                    index_at,
                    indexed: 0,
                    piece_bytes: self.commit_piece_bytes(),
                    index_entries,
                    asked: 0,
                    flying: 0,
                    index_asked: 0,
                    index_flying: false,
                };
                self.start_write_par(sealed, sidecar, WriteBody::Stream(commit), why, effects)
            }
            NextCommit::Materialize { seg, file, map, slot } => {
                let mut why = why;
                let Why::Commit { materializing, .. } = &mut why else {
                    self.stop(StoreError::Unfinished { what: "segment materialization outside a commit" });
                    return None;
                };
                *materializing = Some(slot);
                self.start_materialize(seg, file, map, why, effects);
                None
            }
        }
    }

    /// Allocates a fresh unique temporary segment file (`seg-<temp>`) using this process's
    /// nonce, driver ticket, monotonic sequence counter, and wall clock, verified not to collide with any
    /// mapped, live, retired, or forbidden segment id.
    fn fresh_temp_segment(&mut self, now_ns: u64, forbid: Option<u64>, what: &'static str) -> Result<FileName, StoreError> {
        self.seq = self.seq.saturating_add(1);
        let temp = format::id_of(
            MERGE_TEMP_DOMAIN,
            &[&self.cfg.nonce.to_le_bytes(), &self.stage_ticket.to_le_bytes(), &self.seq.to_le_bytes(), &now_ns.to_le_bytes()],
        );
        if forbid == Some(temp)
            || self.by_id.contains_key(&temp)
            || self.manifest.segments.iter().any(|it| it.id == temp)
            || self.manifest.retired.iter().any(|it| it.id == temp && !it.log)
        {
            return Err(StoreError::Unfinished { what });
        }
        Ok(self.segment_file(temp))
    }

    pub(crate) fn fresh_pull_temp(&mut self) -> Result<FileName, StoreError> {
        // Owner-protected like `/stage-*` (invisible to `parse_leaf`, protected from live GC),
        // while keeping the `/seg-` prefix matched by pull fault-injection tests.
        self.private_segment_file_with(PULL_STAGED_PREFIX)
    }

    pub(super) fn remove_staged(&self, file: FileName) -> Effect {
        Effect::Remove { file, tag: self.tag(SIDECAR_CLEANUP, 1) }
    }

    pub(super) fn set_stage_owner(&mut self, owner: u32) -> Result<(), StoreError> {
        if self.stage_ticket != 0 {
            return Err(StoreError::Other { what: "stage owner is fixed before the first reservation" });
        }
        self.stage_ticket = u64::from(owner) << 32;
        Ok(())
    }

    fn private_segment_file(&mut self) -> Result<FileName, StoreError> {
        self.private_segment_file_with(STAGED_SEGMENT_PREFIX)
    }

    fn private_segment_file_with(&mut self, head: &str) -> Result<FileName, StoreError> {
        // Ordinary staging, direct extents, and pulls share this sequence. Never carry
        // into the high word belonging to the next driver.
        if self.stage_ticket & u64::from(u32::MAX) == u64::from(u32::MAX) {
            return Err(StoreError::Other { what: "private segment tickets exhausted" });
        }
        self.stage_ticket += 1;
        let head_bytes = head.as_bytes();
        let start = head_bytes.len();
        let mut prefix = [b'-'; 16 + 8 + 1 + 16 + 1];
        let mut hex = [0u8; 16];
        let invalid = || StoreError::Other { what: "invalid private segment prefix" };
        prefix.get_mut(..start).ok_or_else(invalid)?.copy_from_slice(head_bytes);
        write_hex_u64(u64::from(self.pid), &mut hex);
        prefix.get_mut(start..start + 8).ok_or_else(invalid)?.copy_from_slice(hex.get(8..).ok_or_else(invalid)?);
        write_hex_u64(self.cfg.nonce, &mut hex);
        prefix.get_mut(start + 9..start + 25).ok_or_else(invalid)?.copy_from_slice(&hex);
        let total = start + 8 + 1 + 16 + 1;
        let name = super::utf8(prefix.get(..total).ok_or_else(invalid)?).ok_or_else(invalid)?;
        Ok(self.prefixed_hex_file(name, self.stage_ticket))
    }

    /// Streams the next bounded-window chunks of a [`MapCopyStream`] from `self.maps[copy.map]`
    /// into its temporary segment file.
    fn map_copy_on<E: Allocator>(&mut self, effects: &mut Vec<Effect, E>) -> Result<(), StoreError> {
        let tags = self.cfg.tags;
        let Phase::Writing(writing, _) = &mut self.phase else { return Ok(()) };
        let Some(copy) = writing.map_copy.as_mut() else { return Ok(()) };
        let file = writing.file.share();
        let mut asked = 0u32;
        {
            let mapped = self.maps.get(copy.map).ok_or(StoreError::Other { what: "missing segment copy mapping" })?;
            let src = mapped.bytes();
            while copy.at < copy.len && copy.flying < COMMIT_PIECES_IN_FLIGHT {
                let rem = copy.len.saturating_sub(copy.at);
                let cap_u64 = copy.piece_bytes.widen_to::<u64>();
                let take = rem.min(cap_u64).saturate::<usize>();
                let Ok(from) = usize::try_from(copy.at) else {
                    return Err(StoreError::Layout {
                        segment: blaze_keyed::store::SegmentId(mapped.seg().digest),
                        what: "segment copy offset exceeds address space",
                        at: copy.at,
                    });
                };
                let slice = src.get(from..).and_then(|rest| rest.get(..take))
                    .ok_or(StoreError::Other { what: "invalid mapped segment copy range" })?;
                let mut bytes = effect_bytes(take);
                bytes.extend_from_slice(slice);
                let at = copy.at;
                copy.at = copy.at.saturating_add(bytes.len().widen_to::<u64>());
                copy.asked = copy.asked.saturating_add(1);
                effects.push(Effect::WriteAt {
                    file: file.share(),
                    at,
                    bytes,
                    tag: self.segment_requests.issue(tags, SEG_PIECE, copy.asked)?,
                });
                copy.flying = copy.flying.saturating_add(1);
                asked = asked.saturating_add(1);
            }
        }
        writing.left = writing.left.saturating_add(asked);
        Ok(())
    }

    /// Re-materializes an `already_named` segment from its still-valid open mapping in
    /// `self.maps[map]` onto disk after the exclusive flip lock discovered concurrent compaction
    /// had already retired and unlinked `seg-<id>`: both small segments (single-shot
    /// `Effect::WriteUnsynced`) and large segments (bounded [`MapCopyStream`]) stage into a fresh
    /// unique temp file, ALWAYS barrier `temp` before renaming (independently of commit
    /// durability), and atomically `RenameUnsynced` to `seg-<id>`.
    fn start_materialize(&mut self, seg: Segment, file: FileName, map: usize, why: Why<A>, effects: &mut EffectList) {
        let len = seg.file_len();
        let mapped_len = match self.maps.get(map) {
            Some(mapped) => mapped.bytes().len().widen_to::<u64>(),
            None => return self.stop(StoreError::Unfinished { what: "materializing an already_named segment whose open mapping is missing" }),
        };
        if mapped_len != len {
            return self.stop(StoreError::Unfinished { what: "materializing an already_named segment whose mapping length disagrees with its row" });
        }
        self.put_path.segments_written += 1;
        let (write_file, rename_to) = if self.plant() == Plant::DirectCanonicalWrite {
            (file, None)
        } else {
            let ts = match &why {
                Why::Commit { started_ns, .. } => *started_ns,
                Why::Compact { .. } => self.now_ns,
            };
            match self.fresh_temp_segment(
                ts,
                Some(seg.id),
                "re-materializing an unlinked segment, whose fresh temporary name a named or retired segment holds (one 64-bit id met twice)",
            ) {
                Ok(temp) => (temp, Some(file)),
                Err(why_err) => return self.stop(why_err),
            }
        };
        if self.coalesce_segment(len) {
            let Some(mapped) = self.maps.get(map) else {
                return self.stop(StoreError::Unfinished { what: "materializing an already_named segment whose open mapping is missing" });
            };
            let cap = mapped.bytes().len();
            let mut whole = effect_bytes(cap);
            // Re-borrow: `fresh_temp_segment` above needs `&mut self`, and it leaves `maps` intact.
            whole.extend_from_slice(mapped.bytes());
            let writing = Writing { seg, file: write_file, rename_to, pieces: self.alloc_vec(), left: 1, stream: None, commit: None, map_copy: None };
            return self.start_segment_io(writing, why, Some(whole), effects);
        }
        let map_copy = MapCopyStream {
            map,
            at: 0,
            len,
            piece_bytes: self.commit_piece_bytes(),
            asked: 0,
            flying: 0,
        };
        let writing = Writing { seg, file: write_file, rename_to, pieces: self.alloc_vec(), left: 0, stream: None, commit: None, map_copy: Some(map_copy) };
        self.start_segment_io(writing, why, None, effects);
    }

    /// Own the completed segments before reserving the next request. Until that
    /// succeeds the new temporary name is only a plan, not a file to remove.
    fn start_segment_io(&mut self, writing: Writing<A>, why: Why<A>, whole: Option<Vec<u8>>, effects: &mut EffectList) {
        let file = writing.file.share();
        let len = writing.seg.file_len();
        self.phase = Phase::Writing(Box::new(writing), Box::new(why));
        let op = if whole.is_some() { SEG_PIECE } else { SEG_TRUNCATE };
        let tag = match self.segment_requests.issue(self.cfg.tags, op, 0) {
            Ok(tag) => tag,
            Err(error) => {
                if let Phase::Writing(writing, _) = &mut self.phase {
                    writing.rename_to = None;
                }
                return self.fail_completion(error, effects);
            }
        };
        effects.push(match whole {
            Some(bytes) => Effect::WriteUnsynced { file, bytes, tag },
            None => Effect::Truncate { file, len, tag },
        });
    }

    /// A streamed copy's next writes ([`Plain::stream_segment`]): payload chunks while fewer
    /// than [`MERGE_CHUNKS_IN_FLIGHT`] are in flight; once the last is asked, index chunks,
    /// each built only once the one before completed (one [`INDEX_CHUNK`] alive); once the last
    /// is asked, the footer. Nothing for a commit's segment. Logical piece indices:
    /// [`INDEX_PIECE`] and [`FOOTER_PIECE`].
    fn stream_on_par<P: Par>(&mut self, par: &P, effects: &mut Vec<Effect>) -> Result<(), StoreError> {
        let tags = self.cfg.tags;
        let whole_index = self.plant() == Plant::MergeWholeIndex;
        let Phase::Writing(writing, _) = &mut self.phase else { return Ok(()) };
        let Some(mut stream) = writing.stream.take() else { return Ok(()) };
        let file = writing.file.share();
        let mut asked = 0u32;
        #[cfg(test)]
        let mut built = 0u64;
        let result = loop {
            match stream.leg {
                Leg::Payloads if stream.flying < MERGE_CHUNKS_IN_FLIGHT => match stream.next_chunk(self, par) {
                    Err(why) => break Err(why),
                    Ok(Some((at, bytes))) => {
                        let tag = match self.segment_requests.issue(tags, SEG_PIECE, stream.asked) {
                            Ok(tag) => tag,
                            Err(why) => break Err(why),
                        };
                        effects.push(Effect::WriteAt { file: file.share(), at, bytes, tag });
                        stream.flying += 1;
                        asked += 1;
                    }
                    Ok(None) => stream.leg = Leg::Index,
                },
                Leg::Index if !stream.index_flying => match stream.next_index(self, whole_index, par) {
                    Err(why) => break Err(why),
                    Ok(Some((at, bytes))) => {
                        #[cfg(test)]
                        {
                            built = built.max(bytes.len().widen_to::<u64>());
                        }
                        let tag = match self.segment_requests.issue(tags, SEG_PIECE, INDEX_PIECE + stream.index_asked) {
                            Ok(tag) => tag,
                            Err(why) => break Err(why),
                        };
                        effects.push(Effect::WriteAt { file: file.share(), at, bytes, tag });
                        stream.index_flying = true;
                        asked += 1;
                    }
                    Ok(None) => {
                        let (at, bytes) = match stream.seal(&self.alloc) {
                            Ok(footer) => footer,
                            Err(why) => break Err(why),
                        };
                        let tag = match self.segment_requests.issue(tags, SEG_PIECE, FOOTER_PIECE) {
                            Ok(tag) => tag,
                            Err(why) => break Err(why),
                        };
                        effects.push(Effect::WriteAt { file: file.share(), at, bytes, tag });
                        asked += 1;
                    }
                },
                Leg::Payloads | Leg::Index | Leg::Sealed => break Ok(()),
            }
        };
        #[cfg(test)]
        {
            self.merge_held_most = self.merge_held_most.max(built);
        }
        let Phase::Writing(writing, _) = &mut self.phase else {
            effects.push(self.remove_staged(file));
            return Err(StoreError::Other { what: "merge stream lost its writing phase" });
        };
        writing.left += asked;
        // Completion cleanup needs the temporary file owned by this stream.
        writing.stream = Some(stream);
        result
    }

    /// Stream the merged payloads and sorted index into a private file. GC must
    /// preserve it while its owner lives, through the barrier and locked install
    /// in [`Plain::named_copy`], even if the copy outlasts the orphan grace period.
    fn stream_segment<E: core::iter::Extend<Effect>>(&mut self, copied: Copied<A>, why: Why<A>, effects: &mut E) {
        let Copied { namespace, temperature, count, index_at, .. } = copied;
        let header = format::header(namespace);
        let len = index_at + u64::from(count) * ENTRY.widen_to::<u64>() + FOOTER.widen_to::<u64>();
        let file = match self.private_segment_file() {
            Ok(file) => file,
            Err(why) => return self.stop(why),
        };
        self.put_path.merged_bytes = self.put_path.merged_bytes.saturating_add(len);
        let mut hasher = StreamHasher::new_in(format::SEGMENT_DIGEST, self.alloc.clone());
        hasher.update_par(&header, &Serial, &self.alloc);
        let chunk = if self.plant() == Plant::MergeWholeBatch { index_at } else { self.merge_buffer() / u64::from(MERGE_CHUNKS_IN_FLIGHT) };
        let index_entries = (self.index_chunk() / ENTRY.widen_to::<u64>()).max(1).saturate::<u32>();
        let stream = Stream {
            copied,
            picked: 0,
            hasher,
            leg: Leg::Payloads,
            current: None,
            at: HEADER.widen_to::<u64>(),
            placed: HEADER.widen_to::<u64>(),
            indexed: 0,
            chunk: chunk.max(ALIGN),
            index_entries,
            asked: 0,
            flying: 0,
            index_asked: 0,
            index_flying: false,
            sidecar: Some(SidecarBuilder::new(count)),
            sealed: None,
        };
        // Its row until the stream seals it: no digest yet, so no id.
        let mut seg = Segment::of(&format::Described { namespace, count, index_at, digest: ContentId([0; 32]) }, len);
        seg.temperature = temperature;
        seg.boot = self.cfg.boot;
        let mut head = effect_bytes(HEADER);
        head.extend_from_slice(&header);
        let mut pieces = self.alloc_vec();
        pieces.push((0, head));
        let tag = match self.segment_requests.issue(self.cfg.tags, SEG_TRUNCATE, 0) {
            Ok(tag) => tag,
            Err(why) => return self.stop(why),
        };
        effects.extend(core::iter::once(Effect::Truncate { file: file.share(), len, tag }));
        self.phase = Phase::Writing(Box::new(Writing { seg, file, rename_to: None, pieces, left: 0, stream: Some(stream), commit: None, map_copy: None }), Box::new(why));
    }

    /// A streamed copy every write of which completed ([`Plain::stream_segment`]): its row
    /// made from what its footer says. Bytes one of its own inputs holds (the slice would write
    /// back what it read) remove its temporary file and write nothing more ([`Phase::Unwriting`]).
    /// Otherwise the temporary file is barriered and passed to the flip for installation
    /// under its digest's canonical name, never skipping the rename
    /// based on stale `self.by_id` (which could already be retired and unlinked on disk).
    fn named_copy<P: Par>(&mut self, writing: Writing<A>, why: Why<A>, par: &P, effects: &mut EffectList) {
        let Writing { seg: unnamed, file: temp, stream, .. } = writing;
        let Some(stream) = stream else {
            effects.push(self.remove_staged(temp));
            return self.fail_completion(StoreError::Other { what: "missing completed copy stream" }, effects);
        };
        let Some(described) = stream.sealed else {
            effects.push(self.remove_staged(temp));
            return self.fail_completion(StoreError::Other { what: "copy completed without a sealed footer" }, effects);
        };
        let mut seg = Segment::of(&described, unnamed.file_len());
        seg.temperature = unnamed.temperature;
        seg.boot = self.cfg.boot;
        let owner = Erased::new(&self.alloc);
        with alloc = owner.handle() {
            for &(key, loc) in stream.copied.extents.iter() {
                self.pending_extents.push((key, ExtentLoc { segment: seg.id, segment_digest: seg.digest, ..loc }));
            }
        }
        if let Some(builder) = stream.sidecar {
            self.record_pending_sidecar(seg.digest, builder.finish(&seg.digest));
        }
        let file = self.segment_file(seg.id);
        let back = matches!(&why, Why::Compact { candidates, .. } if candidates.contains(&seg.id));
        if back || (self.plant() == Plant::AlreadyNamedResurrects && self.by_id.contains_key(&seg.id)) {
            let named = Writing { seg, file, rename_to: None, pieces: Vec::new_in(self.alloc.clone()), left: 0, stream: None, commit: None, map_copy: None };
            let file = temp.share();
            self.phase = Phase::Unwriting { writing: Box::new(named), why: Box::new(why), temp };
            let tag = match self.segment_requests.issue(self.cfg.tags, SEG_UNWRITE, 0) {
                Ok(tag) => tag,
                Err(why) => return self.fail_completion(why, effects),
            };
            effects.push(Effect::Remove { file, tag });
            return;
        }
        // ALWAYS barrier `temp` (independently of `self.commit_durability` — enforced by
        // `Synced::not_durable` whenever `rename_to.is_some()`) BEFORE `RenameUnsynced` exposes
        // `seg-<id>`, so neither a process kill nor a power cut can ever leave an unbarriered
        // inode at `seg-<id>` or corrupt an already-durable canonical segment.
        let staged = Writing { seg, file: temp, rename_to: Some(file), pieces: Vec::new_in(self.alloc.clone()), left: 0, stream: None, commit: None, map_copy: None };
        self.segment_done_par(staged, why, par, effects);
    }

    /// A segment every byte of which is written: ordered by [`Effect::Barrier`]
    /// (`F_BARRIERFSYNC` on macOS, `fdatasync` on Linux) when durable OR whenever staged for
    /// atomic `RenameUnsynced` onto a canonical `seg-<id>` (`rename_to.is_some()`, enforced by
    /// [`Synced::not_durable`] independently of commit durability), then
    /// handed to [`Plain::segment_written`] (the planted controls hand some to the flip before
    /// their barrier).
    fn segment_done_par<P: Par>(&mut self, writing: Writing<A>, why: Why<A>, par: &P, effects: &mut EffectList) {
        if matches!(&why, Why::Commit { scope: CommitScope::StagePayloads, .. }) {
            let file = writing.file.share();
            self.phase = Phase::MappingStaged(Box::new(writing), Box::new(why));
            let tag = match self.segment_requests.issue(self.cfg.tags, STAGE_MAP, 0) {
                Ok(tag) => tag,
                Err(why) => return self.fail_completion(why, effects),
            };
            effects.push(Effect::Map { file, extent: Extent::Whole, tag });
            return;
        }
        // The planted controls: a segment handed to the flip before its barrier (every
        // segment's, or a merge's alone), never barriered, or an `Unsynced` staged rename
        // skipping its barrier before overwriting a canonical segment.
        let merge_early = self.plant() == Plant::MergeFlipsBeforeSync && matches!(why, Why::Compact { .. });
        let durability = match &why {
            Why::Commit { .. } => self.active_commit_durability,
            Why::Compact { .. } => self.commit_durability,
        };
        let unsynced_rename_plant = self.plant() == Plant::UnsyncedRenameSkipsBarrier
            && !durability.orders_before_flip()
            && writing.rename_to.is_some();
        let planted = self.plant() == Plant::SkipDataSync || self.plant() == Plant::FlipBeforeSync || merge_early || unsynced_rename_plant;
        let synced = match Synced::not_durable(writing, durability.orders_before_flip()) {
            Ok(synced) => synced,
            Err(writing) if planted => {
                if self.plant() != Plant::SkipDataSync && !unsynced_rename_plant {
                    let canonical = writing.rename_to.as_ref().unwrap_or(&writing.file).share();
                    let owner = Erased::new(&self.alloc);
                    with alloc = owner.handle() { self.late_sync.push(canonical); }
                }
                Synced::for_a_plant(writing)
            }
            Err(writing) => {
                self.put_path.barriers += 1;
                let file = writing.file.share();
                self.phase = Phase::SyncingSegment(Box::new(writing), Box::new(why));
                let tag = match self.segment_requests.issue(self.cfg.tags, SEG_SYNC, 0) {
                    Ok(tag) => tag,
                    Err(why) => return self.fail_completion(why, effects),
                };
                effects.push(Effect::Barrier { file, tag });
                return;
            }
        };
        self.segment_synced_par(synced, why, par, effects);
    }

    /// Carry the ordered temporary name to the flip. Only the planted race publishes
    /// outside the exclusive lock that also protects retirement.
    fn segment_synced_par<P: Par>(&mut self, mut synced: Synced<A>, why: Why<A>, par: &P, effects: &mut EffectList) {
        if self.plant() != Plant::CommitSkipsUnlinkGuard {
            self.segment_written_par(synced, why, par, effects);
            return;
        }
        if let Some(canonical) = synced.writing_mut().rename_to.take() {
            let tag = match self.segment_requests.issue(self.cfg.tags, SEG_RENAME, 0) {
                Ok(tag) => tag,
                Err(error) => {
                    let (mut writing, _) = synced.into_ready();
                    writing.rename_to = Some(canonical);
                    self.phase = Phase::SyncingSegment(Box::new(writing), Box::new(why));
                    return self.fail_completion(error, effects);
                }
            };
            let temp = core::mem::replace(&mut synced.writing_mut().file, canonical.share());
            // Unsynced rename: `temp`'s bytes are ALWAYS ordered by the barrier above (even under
            // `CommitDurability::Unsynced`), so a power cut before `DIR_SYNC` either keeps the
            // complete barriered file at `seg-<id>` or puts it back under its temporary name and
            // restores any prior durable inode at `seg-<id>` intact.
            effects.push(Effect::RenameUnsynced { from: temp.share(), to: canonical, tag });
            self.phase = Phase::Renaming { synced: Box::new(synced), why: Box::new(why), temp };
            return;
        }
        self.segment_written_par(synced, why, par, effects);
    }

    /// The write of a segment `sealed` describes (a commit's, or a carry's): small segments
    /// (`<= SMALL_SEGMENT_COALESCE_BYTES`, bounded by `commit_piece_bytes`) are assembled into
    /// one contiguous buffer and written in a single `Effect::WriteUnsynced` syscall; larger
    /// segments pre-size via `Truncate` and stream `pieces` + `run`/index + footer.
    fn start_write_par(
        &mut self,
        sealed: format::Sealed,
        sidecar_record: SidecarRecord,
        body: WriteBody<A>,
        why: Why<A>,
        effects: &mut EffectList,
    ) -> Option<(NextCommit<A>, Why<A>)> {
        // Every byte before the digest itself was read by it.
        self.put_path.digested_bytes += sealed.len.saturating_sub(32);
        let index_at = sealed.described.index_at;
        let (count, len) = (sealed.described.count, sealed.len);
        let mut seg = Segment::of(&sealed.described, len);
        seg.temperature = sealed.temperature;
        seg.boot = self.cfg.boot;
        let file = self.segment_file(seg.id);
        let stage_only = matches!(&why, Why::Commit { scope: CommitScope::StagePayloads, .. });
        if let Some(&at) = self.by_id.get(&seg.id) {
            if self.maps.get(at).map_or(true, |map| map.seg().digest != seg.digest) {
                self.stop(StoreError::Unfinished { what: "a segment id names a mapped segment with a different digest" });
                return None;
            }
        }
        if let Why::Compact { candidates, stats, .. } = &why {
            if candidates.contains(&seg.id) {
                // The slice would write back what it read: nothing to do.
                self.fold_asked = false;
                self.sliced = Some(Sliced { segments: 0, ..*stats });
                self.enter_ready();
                return None;
            }
        }
        let staged = if stage_only {
            self.staged_segments.iter().position(|item| item.seg.id == seg.id)
        } else {
            None
        };
        if let Some(at) = staged {
            let Some(tail) = self.staged_segments.get_mut(at..).filter(|rows| rows.first().is_some_and(|item| item.seg.digest == seg.digest)) else {
                self.stop(StoreError::Unfinished { what: "a staged segment id names two different digests" });
                return None;
            };
            tail.rotate_left(1);
        } else {
            self.record_pending_sidecar(sealed.described.digest, sidecar_record);
        }
        if staged.is_some() || (!stage_only && self.by_id.contains_key(&seg.id)) {
            // These bytes were staged or mapped already. Skip writing upfront, tagged
            // `written == false` via `Synced::already_named`. Under the exclusive flip lock,
            // `Plain::build` verifies `seg.id` is still live and local. If
            // concurrent compaction retired it, `Plain::materialize_already_named`
            // writes it from `self.maps` via temp+rename before retrying the flip.
            let writing = Writing { seg, file, rename_to: None, pieces: self.alloc_vec(), left: 0, stream: None, commit: None, map_copy: None };
            return match Synced::already_named(writing) {
                Ok(synced) => self.finish_segment(synced, why, effects),
                Err(error) => {
                    self.fail_completion(error, effects);
                    None
                }
            };
        }
        self.put_path.segments_written += 1;
        // Even a single write can race a retirement or replace a sealed inode.
        // All segment sizes use the same ordered installation under the flip lock.
        let (write_file, rename_to) = if stage_only {
            match self.private_segment_file() {
                Ok(temp) => (temp, Some(file)),
                Err(why) => {
                    self.stop(why);
                    return None;
                }
            }
        } else if matches!(self.plant(), Plant::DirectCanonicalWrite | Plant::SealBeforeBarrier)
            || (self.plant() == Plant::CommitSkipsUnlinkGuard && matches!(&body, WriteBody::Whole(_)))
        {
            (file, None)
        } else {
            let ts = match &why {
                Why::Commit { started_ns, .. } => *started_ns,
                Why::Compact { .. } => self.now_ns,
            };
            match self.fresh_temp_segment(
                ts,
                Some(seg.id),
                "a segment write, whose fresh temporary name a named or retired segment holds (one 64-bit id met twice)",
            ) {
                Ok(temp) => (temp, Some(file)),
                Err(why_err) => {
                    self.stop(why_err);
                    return None;
                }
            }
        };
        let (pieces, commit) = match body {
            WriteBody::Whole(bytes) => {
                let writing = Writing { seg, file: write_file, rename_to, pieces: self.alloc_vec(), left: 1, stream: None, commit: None, map_copy: None };
                self.start_segment_io(writing, why, Some(bytes), effects);
                return None;
            }
            WriteBody::Run { mut pieces, run } => {
                let mut header = effect_bytes(HEADER);
                header.extend_from_slice(&sealed.header);
                let mut footer = effect_bytes(FOOTER);
                footer.extend_from_slice(&sealed.footer);
                pieces.insert(0, (0, header));
                let footer_at = index_at + u64::from(count) * ENTRY.widen_to::<u64>();
                pieces.push((index_at, run));
                pieces.push((footer_at, footer));
                (pieces, None)
            }
            WriteBody::Stream(commit) => {
                let mut header = effect_bytes(HEADER);
                header.extend_from_slice(&sealed.header);
                let mut pieces = self.alloc_vec();
                pieces.push((0, header));
                (pieces, Some(commit))
            }
        };
        let writing = Writing { seg, file: write_file, rename_to, pieces, left: 0, stream: None, commit, map_copy: None };
        self.start_segment_io(writing, why, None, effects);
        None
    }

    /// Names segments fetched from a source (their files already written here, unchanged,
    /// each checked by [`super::format::check_segment`] and its statement verified by the
    /// driver) in a new generation: here, published.
    pub fn adopt(&mut self, fetched: Vec<Segment, A>, effects: &mut Vec<Effect>) -> Result<(), StoreError> {
        let mut segs = Vec::with_capacity_in(fetched.len(), self.alloc.clone());
        segs.extend(fetched.into_iter().map(|seg| (seg, None)));
        self.adopt_staged(segs, effects)
    }

    pub(crate) fn adopt_staged(&mut self, fetched: Vec<(Segment, Option<FileName>), A>, effects: &mut Vec<Effect>) -> Result<(), StoreError> {
        if !self.ready() {
            return Err(StoreError::Busy { phase: self.what() });
        }
        self.start_flip(Change::Adopt { segs: fetched }, effects);
        Ok(())
    }

    /// Marks segments as published (pushed to a shared bucket): compaction never rewrites them.
    pub fn publish(&mut self, ids: Vec<u64, A>, effects: &mut Vec<Effect>) -> Result<(), StoreError> {
        if !self.ready() {
            return Err(StoreError::Busy { phase: self.what() });
        }
        self.start_flip(Change::Publish { ids }, effects);
        Ok(())
    }

    /// The segment `id` of this generation, and its bytes when it is mapped here: what a push
    /// uploads unchanged.
    pub fn segment(&self, id: u64) -> Option<(Segment, Option<&[u8]>)> {
        let seg = *self.manifest.segments.iter().find(|it| it.id == id)?;
        Some((seg, self.by_id.get(&id).copied()
            .and_then(|at| self.maps.get(at))
            .filter(|map| map.seg().digest == seg.digest)
            .map(|map| map.bytes())))
    }

    // ---- compaction ----

    /// Starts one compaction slice: the directory looked at for files no generation names,
    /// then the segments `Plain::plan` picks (a pruning run of at most [`SLICE_BYTES`], or a
    /// namespace's tiered merge) copied (what is live of them) into one new segment, with no
    /// lock, and a flip that names it in their place. Returns whether
    /// it started; the outcome is [`Plain::take_sliced`]'s once the store is ready again.
    pub fn compact(&mut self, effects: &mut Vec<Effect>) -> bool {
        if !self.ready() {
            return false;
        }
        // Reserve beyond the current flip's range even when this slice returns
        // directly to Ready. The next listing or flip starts after this index.
        let raw = self.flip_end;
        let Some(end) = raw.checked_add(1) else {
            self.stop(StoreError::Other { what: "compaction listing tag space exhausted" });
            return false;
        };
        self.flip_end = end;
        self.phase = Phase::Listing(raw);
        effects.push(Effect::List { dir: self.cfg.dir.share().into(), tag: tag_of(self.cfg.tags, LIST, raw) });
        true
    }

    /// Cleanup that no command waits for: one slice listed, planned and its copy written with
    /// no lock, as [`Plain::compact`]'s, then parked for this process's next [`Plain::commit`],
    /// whose flip (made anyway, for the command's own records and roots) names it. The lock
    /// is never taken for cleanup, so no other process's flip waits on it; one that finds
    /// cleanup running elsewhere reads its own generation and goes on (a reader takes no
    /// lock). The commit's flip applies the slice only while every segment it replaces is
    /// named as it planned; else the commit lands alone and the copy, named by no generation,
    /// is removed. Whether it started (not when one is parked already); the store is ready
    /// again with the slice parked ([`Plain::slice_parked`]) or with nothing to do (its
    /// [`Plain::take_sliced`] then), and the commit carries a parked one to
    /// [`Plain::take_sliced`].
    pub fn fold_slice(&mut self, effects: &mut Vec<Effect>) -> Result<bool, StoreError> {
        if !self.ready() {
            return Err(StoreError::Busy { phase: self.what() });
        }
        if self.folding.is_some() {
            return Ok(false);
        }
        if !self.compact(effects) {
            return match self.broken() {
                Some(why) => Err(why.clone()),
                None => Ok(false),
            };
        }
        self.fold_asked = self.plant() != Plant::SliceFlipsAlone;
        Ok(true)
    }

    /// Plans and streams ONE lossless tiered-merge slice directly (no pruning, no directory
    /// listing, no sparse sweep, no root eviction) and parks it for the next commit's flip
    /// ([`Plain::slice_parked`]).
    ///
    /// Always passes `prune = false` (`Keep::All`) so a mid-build commit never drops records from
    /// unleased or not-yet-rooted segments written by earlier phases or concurrent runs; pruning
    /// stays strictly in explicit `compact` / GC.
    /// Returns `Ok(true)` if stream effects were queued, `Ok(false)` if no effects are pending
    /// (already parked, no tier over `K`, or an empty copy already parked synchronously).
    pub fn fold_tiered_slice<E: core::iter::Extend<Effect>>(&mut self, now_ns: u64, effects: &mut E) -> Result<bool, StoreError> {
        if !self.ready() {
            return Err(StoreError::Busy { phase: self.what() });
        }
        if !self.eager {
            return Err(StoreError::Busy { phase: "waiting for map_all before a tiered fold" });
        }
        if self.folding.is_some() {
            return Ok(false);
        }
        let mut stats = Sliced { merged: true, ..Sliced::default() };
        let storage = Erased::new(self.alloc.clone());
        let (out, ids) = with (alloc = storage.handle()) {
            let candidates = self.plan_tiered();
            if candidates.is_empty() {
                return Ok(false);
            }
            self.copy_live(&candidates, false, false, now_ns, &mut stats)?
        };
        self.fold_asked = true;
        if out.count == 0 {
            let empty_orphans = self.alloc_vec();
            self.fold_asked = false;
            self.folding = Some(Folded { seg: None, staged: None, candidates: ids, orphans: empty_orphans, evict: None, mode: SliceMode::Lossless, stats });
            self.enter_ready();
            return Ok(false);
        }
        let entry_bytes = ENTRY.widen_to::<u64>();
        let footer_bytes = FOOTER.widen_to::<u64>();
        stats.bytes_out = out.index_at + u64::from(out.count) * entry_bytes + footer_bytes;
        self.orphans_for_compact.clear();
        self.stream_segment(out, Why::Compact { candidates: ids, mode: SliceMode::Lossless, stats }, effects);
        if let Some(why) = self.broken() {
            return Err(why.clone());
        }
        Ok(true)
    }

    /// A slice [`Plain::fold_slice`] wrote waits for the next commit's flip.
    pub fn slice_parked(&self) -> bool {
        self.folding.is_some()
    }

    /// Which segments a slice replaces, and whether it prunes: over the budget high watermark,
    /// a pruning run from the oldest prunable row (bounded by [`SLICE_BYTES`]); else, or when
    /// nothing is old enough to prune, the tiered merge ([`Tiers`]) of the first namespace that
    /// needs one.
    fn plan(&self) -> (CapVec<Segment>, bool) using alloc: blaze_own::Alloc<'_> {
        let current = self.manifest.generation;
        // Merging never reads a published segment, nor one not here.
        if !self.over_budget() {
            return (self.plan_tiered(), false);
        }
        // Pruning reads published segments too (it lets go of this machine's copy, rewriting
        // nothing). One namespace a slice: no segment mixes two.
        let eligible = |it: &&Segment| it.local && !self.dropped.contains(&it.id) && current.saturating_sub(it.generation) >= WINDOW;
        let Some(first) = self.manifest.segments.iter().find(eligible) else {
            return (self.plan_tiered(), false);
        };
        let mut out = CapVec::new();
        let mut bytes = 0u64;
        // A CONTIGUOUS run of the namespace's rows held here: a pruned copy keeps a row's
        // records whole, so a row the slice skipped stays where it was against the copy.
        for seg in self.manifest.segments.iter().filter(|it| it.local && same_stream(it, first)) {
            if !eligible(&seg) {
                if out.is_empty() {
                    continue;
                }
                break;
            }
            let next_bytes = bytes.saturating_add(seg.file_len());
            let next_count = out.len().saturating_add(1).widen_to::<u64>();
            if !out.is_empty() && (next_bytes > SLICE_BYTES || Tiers::estimate(next_bytes, next_count) > self.tiers().segment_most()) {
                break;
            }
            bytes = next_bytes;
            out.push(*seg);
        }
        (out, true)
    }

    /// Builds the root reachability map and (when `need_sizes` is true) per-root marginal live
    /// byte accounting for `now_ns`.
    ///
    /// Pass A walks unexpired roots (and their one-level index records) in keep-priority order,
    /// recording each key's first claiming root slot in an O(1) hash map (`owner`).
    /// Pass B (only when `need_sizes` is true) sizes all uncounted keys in one sequential scan of
    /// mapped segment runs in `(reads, self.view)` order (or direct probes when very few keys are
    /// live), avoiding O(live_keys * segments) per-key binary searches.
    fn compute_reach(&self, now_ns: u64, need_sizes: bool) -> Result<ReachCache, StoreError> {
        let roots_hash = hash_roots(&self.manifest.roots);
        let leases_hash = hash_leases(&self.manifest.leases);
        let mut valid_from_ns = 0u64;
        let mut valid_until_ns = NEVER;
        let mut min_other_lease_since: Option<u64> = None;
        let lease_never_expires = self.plant() == Plant::LeaseNeverExpires;
        for lease in &self.manifest.leases {
            if lease.holder == self.cfg.nonce {
                continue;
            }
            if !self.lease_live(lease, now_ns) {
                if !lease_never_expires && !format::unexpired(lease.expires_ns, now_ns) {
                    valid_from_ns = valid_from_ns.max(lease.expires_ns);
                }
                continue;
            }
            if !lease_never_expires {
                valid_until_ns = valid_until_ns.min(lease.expires_ns);
            }
            min_other_lease_since = Some(match min_other_lease_since {
                None => lease.since,
                Some(cur) => cur.min(lease.since),
            });
        }
        let mut active_toolchain: Option<(usize, u64, u64)> = None;
        for (idx, root) in self.manifest.roots.iter().enumerate() {
            if !root.live_at(now_ns) {
                valid_from_ns = valid_from_ns.max(root.expires_ns);
                continue;
            }
            valid_until_ns = valid_until_ns.min(root.expires_ns);
            if !root.name.starts_with("tool.") {
                continue;
            }
            let better = match active_toolchain {
                None => true,
                Some((_, best_exp, best_gen)) => (root.expires_ns, root.generation) > (best_exp, best_gen),
            };
            if better {
                active_toolchain = Some((idx, root.expires_ns, root.generation));
            }
        }
        let active_toolchain_idx = active_toolchain.map(|(idx, _, _)| idx);
        let skip_first = self.plant() == Plant::ReachSkipsRoot;
        let arena = Erased::new(&self.alloc);
        let scratch = arena.handle();
        with (alloc = scratch) {
            let mut tool_bases = CapVec::<(&str, u64, u64, &str, usize)>::new();
            for (idx, root) in self.manifest.roots.iter().enumerate() {
                if !root.live_at(now_ns) || (idx == 0 && skip_first) {
                    continue;
                }
                if let Some(prefix) = tool_base_prefix(&root.name) {
                    tool_bases.push((prefix, root.expires_ns, root.generation, root.name.as_str(), idx));
                }
            }
            let mut superseded_tool_bases = CapVec::<usize>::new();
            if tool_bases.len() > TOOL_BASE_KEEP_MOST {
                tool_bases.sort_unstable_by(|a, b| {
                    a.0.cmp(b.0)
                        .then_with(|| b.1.cmp(&a.1))
                        .then_with(|| b.2.cmp(&a.2))
                        .then_with(|| a.3.cmp(b.3))
                });
                let mut cur_prefix = "";
                let mut rank = 0usize;
                for &(prefix, _, _, _, idx) in tool_bases.iter() {
                    if prefix == cur_prefix {
                        rank = rank.saturating_add(1);
                    } else {
                        cur_prefix = prefix;
                        rank = 0;
                    }
                    if rank >= TOOL_BASE_KEEP_MOST {
                        superseded_tool_bases.push(idx);
                    }
                }
                superseded_tool_bases.sort_unstable();
            }
            with (alloc = SIDECAR_OWNER.handle()) {
                let mut order = CapVec::new();
                let mut has_foreign_roots = false;
                let check_foreign = self.plant() != Plant::GcIgnoresForeignRoot;
                let poison_dangling = self.plant() == Plant::PoisonOnDanglingRoot;
                let follow_indexes = self.plant() != Plant::IndexNotFollowed;
                let mut idx_ok: Map<[u8; 32], bool, BuildKeyHasher, &A> = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: None });
                for (idx, root) in self.manifest.roots.iter().enumerate() {
                    if !root.live_at(now_ns) || (idx == 0 && skip_first) {
                        continue;
                    }
                    let mut dangling = false;
                    let mut foreign = false;
                    match self.find_in(&[Namespace::LOCAL], &Key(root.key)) {
                        None => {
                            if poison_dangling {
                                return Err(StoreError::RootGone { generation: self.manifest.generation, key: root.key });
                            }
                            dangling = true;
                        }
                        Some((at, entry)) => {
                            foreign = check_foreign && !matches!(reach_of(entry.tag), TagReach::RootKeys | TagReach::Indexes);
                            if let (true, Some(map)) = (
                                reach_of(entry.tag) == TagReach::Indexes && follow_indexes,
                                self.maps.get(at),
                            ) {
                                for chunk in map.payload(&entry).chunks_exact(32) {
                                    let Ok(raw) = <[u8; 32]>::try_from(chunk) else { continue };
                                    if let Some(&present) = idx_ok.get(&raw) {
                                        if !present {
                                            if poison_dangling {
                                                return Err(StoreError::IndexGone { generation: self.manifest.generation, root: root.key, index: ContentId(raw) });
                                            }
                                            dangling = true;
                                            break;
                                        }
                                        continue;
                                    }
                                    let index = ContentId(raw);
                                    match self.find_in(&[Namespace::LOCAL], &Key(index)) {
                                        None => {
                                            if poison_dangling {
                                                return Err(StoreError::IndexGone { generation: self.manifest.generation, root: root.key, index });
                                            }
                                            idx_ok.insert(raw, false);
                                            dangling = true;
                                            break;
                                        }
                                        Some((_, idx_entry)) => {
                                            if reach_of(idx_entry.tag) != TagReach::IndexKeys {
                                                return Err(StoreError::NotAnIndex { root: root.key, key: index, tag: idx_entry.tag });
                                            }
                                            idx_ok.insert(raw, true);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if !dangling && foreign {
                        has_foreign_roots = true;
                    }
                    let touched = self.plant() != Plant::LruEvictsTouched && self.is_touched_root(&root.name);
                    let leased = min_other_lease_since.is_some_and(|since| root.generation >= since);
                    let tier = if dangling {
                        KEEP_TIER_DANGLING
                    } else if foreign || root.expires_ns == NEVER || touched || leased {
                        KEEP_TIER_PROTECTED
                    } else if superseded_tool_bases.binary_search(&idx).is_ok() {
                        KEEP_TIER_SUPERSEDED_TOOL_BASE
                    } else if active_toolchain_idx == Some(idx) {
                        if self.plant() == Plant::LruEvictsToolchainFirst {
                            KEEP_TIER_REGULAR
                        } else {
                            KEEP_TIER_ACTIVE_TOOLCHAIN
                        }
                    } else if root.name.starts_with("tool.") || root.name.starts_with("pubf.") {
                        KEEP_TIER_OLD_TOOLCHAIN
                    } else {
                        KEEP_TIER_REGULAR
                    };
                    order.push((idx, tier, 0));
                }
                let mut fates = CapVec::with_capacity(order.len());
                let mut fifo_moves = CapVec::with_capacity(order.len());
                let mut fifo_ghosts = CapVec::new();
                self.fate_order(&mut order, &mut fates, &mut fifo_moves, &mut fifo_ghosts);
                let entry_overhead = ENTRY.widen_to::<u64>();
                let mut owner: Map<[u8; 32], u32, BuildKeyHasher, Kept> = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: SIDECAR_ALLOC, capacity: None });
                let mut followed: Map<[u8; 32], (), BuildKeyHasher, &A> = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: None });
                let mut total_live = 0u64;
                let mut uncounted = 0usize;
                for (pos, slot) in order.iter_mut().enumerate() {
                    if slot.1 == KEEP_TIER_DANGLING {
                        continue;
                    }
                    // Below SIZED_BIT, as the value past u32 was: a position from 2^31 up is clamped too,
                    // where before it ran into the SIZED_BIT it is ORed with.
                    let slot_idx = pos.saturate::<u32>().min(u32::MAX & !SIZED_BIT);
                    let Some(root) = self.manifest.roots.get(slot.0) else { continue };
                    let Some((at, entry)) = self.find_in(&[Namespace::LOCAL], &Key(root.key)) else {
                        return Err(StoreError::RootGone { generation: self.manifest.generation, key: root.key });
                    };
                    let mut marginal = 0u64;
                    if let HashEntry::Vacant(vacant) = owner.entry(root.key.0) {
                        vacant.insert(slot_idx | SIZED_BIT);
                        marginal = marginal.saturating_add(aligned(u64::from(entry.len)).saturating_add(entry_overhead));
                    }
                    let Some(map) = self.maps.get(at) else { continue };
                    let payload = map.payload(&entry);
                    match reach_of(entry.tag) {
                        TagReach::Indexes if self.plant() != Plant::IndexNotFollowed => {
                            for chunk in payload.chunks_exact(32) {
                                let Ok(raw) = <[u8; 32]>::try_from(chunk) else { continue };
                                if followed.insert(raw, ()).is_some() {
                                    continue;
                                }
                                let index = ContentId(raw);
                                let Some((idx_at, idx_entry)) = self.find_in(&[Namespace::LOCAL], &Key(index)) else {
                                    return Err(StoreError::IndexGone { generation: self.manifest.generation, root: root.key, index });
                                };
                                if reach_of(idx_entry.tag) != TagReach::IndexKeys {
                                    return Err(StoreError::NotAnIndex { root: root.key, key: index, tag: idx_entry.tag });
                                }
                                if let HashEntry::Vacant(vacant) = owner.entry(raw) {
                                    vacant.insert(slot_idx | SIZED_BIT);
                                    marginal = marginal.saturating_add(aligned(u64::from(idx_entry.len)).saturating_add(entry_overhead));
                                }
                                let Some(idx_map) = self.maps.get(idx_at) else { continue };
                                for key_chunk in idx_map.payload(&idx_entry).chunks_exact(32) {
                                    let Ok(key_raw) = <[u8; 32]>::try_from(key_chunk) else { continue };
                                    #[cfg(test)]
                                    if self.plant() == Plant::ReachSkipsIndexLeaf(ContentId(key_raw)) {
                                        continue;
                                    }
                                    if let HashEntry::Vacant(vacant) = owner.entry(key_raw) {
                                        vacant.insert(slot_idx);
                                        uncounted = uncounted.saturating_add(1);
                                    }
                                }
                            }
                        }
                        TagReach::RootKeys | TagReach::Indexes => {
                            for chunk in payload.chunks_exact(32) {
                                let Ok(key_raw) = <[u8; 32]>::try_from(chunk) else { continue };
                                if let HashEntry::Vacant(vacant) = owner.entry(key_raw) {
                                    vacant.insert(slot_idx);
                                    uncounted = uncounted.saturating_add(1);
                                }
                            }
                        }
                        TagReach::Opaque | TagReach::IndexKeys | TagReach::Target => {}
                    }
                    slot.2 = marginal;
                    total_live = total_live.saturating_add(marginal);
                }
                if need_sizes && uncounted > 0 {
                    let mut total_entries = 0u64;
                    for &row in self.view.iter() {
                        if let Some(seg) = self.manifest.segments.get(row) {
                            total_entries = total_entries.saturating_add(u64::from(seg.count));
                        }
                    }
                    let reads: &[Namespace] = &self.cfg.reads;
                    let every = self.plant() == Plant::IgnoresNamespace;
                    let probe_cost = uncounted.widen_to::<u64>()
                        .saturating_mul(self.view.len().widen_to::<u64>());
                    if probe_cost <= total_entries {
                        for (key_raw, val) in owner.iter_mut() {
                            if (*val & SIZED_BIT) != 0 {
                                continue;
                            }
                            let slot_idx = *val;
                            *val = slot_idx | SIZED_BIT;
                            if let Some((_, rec_entry)) = self.find_in(reads, &Key(ContentId(*key_raw))) {
                                let bytes = aligned(u64::from(rec_entry.len)).saturating_add(entry_overhead);
                                if let Some(slot) = order.get_mut(slot_idx.widen_to::<usize>()) {
                                    slot.2 = slot.2.saturating_add(bytes);
                                }
                                total_live = total_live.saturating_add(bytes);
                            }
                        }
                    } else {
                        for space in reads {
                            if uncounted == 0 {
                                break;
                            }
                            for &row in self.view.iter() {
                                if uncounted == 0 {
                                    break;
                                }
                                let Some(seg) = self.manifest.segments.get(row) else { continue };
                                if !every && seg.namespace != *space {
                                    continue;
                                }
                                let Some(at) = self.mapped_row(row) else { continue };
                                let Some(mapped) = self.maps.get(at) else { continue };
                                let run = mapped.run();
                                let mut off = 0usize;
                                while let Some(chunk) = run.get(off..off.saturating_add(ENTRY)) {
                                    off = off.saturating_add(ENTRY);
                                    let Some(key_slice) = chunk.get(..32) else { continue };
                                    let Ok(key_raw) = <[u8; 32]>::try_from(key_slice) else { continue };
                                    if let Some(val) = owner.get_mut(&key_raw).filter(|v| (**v & SIZED_BIT) == 0) {
                                        let slot_idx = *val;
                                        *val = slot_idx | SIZED_BIT;
                                        let len = chunk
                                            .get(40..44)
                                            .and_then(|b| crate::prefix::<4>(b).copied())
                                            .map_or(0, u32::from_le_bytes);
                                        let bytes = aligned(u64::from(len)).saturating_add(entry_overhead);
                                        if let Some(slot) = order.get_mut(slot_idx.widen_to::<usize>()) {
                                            slot.2 = slot.2.saturating_add(bytes);
                                        }
                                        total_live = total_live.saturating_add(bytes);
                                        uncounted -= 1;
                                        if uncounted == 0 {
                                            break;
                                        }
                                    }
                                }
                            }
                            if every {
                                break;
                            }
                        }
                    }
                }
                let owner = blaze_own::Arc::new_in(owner, SIDECAR_ALLOC);
                Ok(ReachCache {
                    epoch: self.reach_epoch,
                    roots_hash,
                    leases_hash,
                    valid_from_ns,
                    valid_until_ns,
                    sized: need_sizes,
                    order,
                    fates,
                    fifo_moves,
                    fifo_ghosts,
                    total_live,
                    owner,
                    has_foreign_roots,
                })
            }
        }
    }

    /// Whether any unexpired manifest root names a record with a tag outside `{RootKeys, Indexes}`
    /// (e.g. written by a newer/foreign blaze version sharing the same store): disables pruning
    /// and sparse sweeping so this binary never deletes records reachable through a foreign root.
    fn has_foreign_live_root(&self, now_ns: u64) -> bool {
        if self.plant() == Plant::GcIgnoresForeignRoot {
            return false;
        }
        self.manifest.roots.iter().any(|root| {
            root.live_at(now_ns)
                && self
                    .find_in(&[Namespace::LOCAL], &Key(root.key))
                    .is_some_and(|(_, entry)| !matches!(reach_of(entry.tag), TagReach::RootKeys | TagReach::Indexes))
        })
    }

    /// Orders `order` (one row per unexpired root, at its own tier) by FATE GROUP
    /// ([`fate_head`]): each group's rows together, the group at its tier (protected when any
    /// member is; a superseded toolchain base's group pruned with its head; else the most kept
    /// member's tier). The order runs from the last eviction victim to the first, so shared
    /// records are charged to the surviving group and eviction needs only a suffix.
    fn fate_order(
        &self,
        order: &mut CapVec<(usize, u8, u64)>,
        fates: &mut CapVec<usize>,
        fifo_moves: &mut CapVec<FifoMove>,
        ghosts: &mut CapVec<usize>,
    ) {
        struct FateRow<'a> {
            group: &'a str,
            idx: usize,
            tier: u8,
        }
        struct Fate {
            from: usize,
            to: usize,
            head: usize,
            tier: u8,
            expires_ns: u64,
            generation: u64,
            hits: u8,
            main: bool,
        }
        let roots = &self.manifest.roots;
        let split = self.plant() == Plant::FateSplit;
        let arena = Erased::new(&self.alloc);
        let scratch = arena.handle();
        with (alloc = scratch) {
            let mut live = CapVec::<(&str, usize)>::with_capacity(order.len());
            for &(idx, _, _) in order.iter() {
                if let Some(root) = roots.get(idx) {
                    live.push((root.name.as_str(), idx));
                }
            }
            live.sort_unstable();
            let find = |name: &str| match live.binary_search_by(|(it, _)| (*it).cmp(name)) {
                Ok(at) => live.get(at).map(|pair| pair.1),
                Err(_) => None,
            };
            let mut rows = CapVec::<FateRow<'_>>::with_capacity(order.len());
            for &(idx, tier, _) in order.iter() {
                let Some(root) = roots.get(idx) else { continue };
                let group = if split { root.name.as_str() } else { fate_head(root.name.as_str(), |prefix| find(prefix).is_some()) };
                rows.push(FateRow { group, idx, tier });
            }
            rows.sort_unstable_by(|a, b| a.group.cmp(b.group).then_with(|| a.idx.cmp(&b.idx)));
            let mut groups = CapVec::new();
            let mut from = 0usize;
            while from < rows.len() {
                let group = rows.get(from).map_or("", |row| row.group);
                let to = rows.get(from..).map_or(rows.len(), |rest| from + rest.iter().take_while(|row| row.group == group).count());
                let run = rows.get(from..to).unwrap_or(&[]);
                let head = find(group).unwrap_or_else(|| run.first().map_or(0, |row| row.idx));
                let tier = if run.iter().any(|row| row.tier == KEEP_TIER_DANGLING) {
                    KEEP_TIER_DANGLING
                } else if run.iter().any(|row| row.tier == KEEP_TIER_PROTECTED) {
                    KEEP_TIER_PROTECTED
                } else if run.iter().any(|row| row.tier == KEEP_TIER_SUPERSEDED_TOOL_BASE) {
                    KEEP_TIER_SUPERSEDED_TOOL_BASE
                } else {
                    run.iter().map(|row| row.tier).min().unwrap_or(KEEP_TIER_REGULAR)
                };
                let members = || run.iter().filter_map(|row| roots.get(row.idx));
                let (expires_ns, generation) = members().map(|root| (root.expires_ns, root.generation)).max().unwrap_or((0, 0));
                let hits = members().map(|root| root.fifo.hits()).max().unwrap_or(0);
                let main = members().any(|root| root.fifo.in_main());
                groups.push(Fate { from, to, head, tier, expires_ns, generation, hits, main });
                from = to.max(from + 1);
            }
            let name = |idx: usize| roots.get(idx).map_or("", |root| root.name.as_str());
            groups.sort_unstable_by_key(|group| (core::cmp::Reverse(group.tier), group.head));
            let mut victims = CapVec::with_capacity(groups.len());
            let mut evicted_rows = 0;
            let mut rest = groups.as_mut_slice();
            while let Some(first) = rest.first() {
                let tier = first.tier;
                let count = rest.iter().take_while(|group| group.tier == tier).count();
                let (tier_groups, next) = rest.split_at_mut(count);
                rest = next;
                let planted = matches!(self.plant(), Plant::RootLru | Plant::LruEvictsNewest);
                if planted || tier > KEEP_TIER_REGULAR || tier == KEEP_TIER_PROTECTED {
                    tier_groups.sort_unstable_by(|a, b| {
                        let recency = (a.expires_ns, a.generation).cmp(&(b.expires_ns, b.generation));
                        let recency = if self.plant() == Plant::LruEvictsNewest { recency.reverse() } else { recency };
                        recency.then_with(|| name(b.head).cmp(name(a.head)))
                    });
                    for group in tier_groups.iter() {
                        victims.push((group.from, group.to, group.head, group.tier));
                        evicted_rows += group.to - group.from;
                    }
                    continue;
                }
                // Count fate groups, so one checkout's many reach shards occupy one queue slot.
                // Physical bytes still determine how many groups the GC pass must evict.
                let mut small = blaze_own::cap::VecDeque::<(&Fate, u8)>::with_capacity(tier_groups.len());
                let mut main = blaze_own::cap::VecDeque::<(&Fate, u8)>::with_capacity(tier_groups.len());
                for group in tier_groups.iter() {
                    let queue = if group.main { &mut main } else { &mut small };
                    queue.push_back((group, group.hits));
                }
                while !small.is_empty() || !main.is_empty() {
                    let small_limit = crate::ceil_ratio(small.len() + main.len(), 10);
                    let probation = small.len() > small_limit || main.is_empty();
                    let queue = if probation { &mut small } else { &mut main };
                    let Some((group, hits)) = queue.pop_front() else { break };
                    if (probation && hits > 1) || (!probation && hits > 0) {
                        let hits = if probation { 0 } else { hits - 1 };
                        for row in rows.iter().skip(group.from).take(group.to - group.from) {
                            with (alloc = SIDECAR_OWNER.handle()) { fifo_moves.push(FifoMove { before: evicted_rows, root: row.idx, hits }); }
                        }
                        main.push_back((group, hits));
                    } else {
                        if probation {
                            with (alloc = SIDECAR_OWNER.handle()) { ghosts.push(group.head); }
                        }
                        victims.push((group.from, group.to, group.head, group.tier));
                        evicted_rows += group.to - group.from;
                    }
                }
            }
            ghosts.sort_unstable();
            order.clear();
            for &(from, to, head, tier) in victims.iter().rev() {
                for row in rows.iter().skip(from).take(to - from) {
                    with (alloc = SIDECAR_OWNER.handle()) {
                        order.push((row.idx, tier, 0));
                        fates.push(head);
                    }
                }
            }
        }
    }

    fn has_reach(&self, now_ns: u64, need_sizes: bool) -> bool {
        self.reach_cache.as_ref().is_some_and(|cache| {
            cache.epoch == self.reach_epoch
                && (!need_sizes || cache.sized)
                && now_ns >= cache.valid_from_ns
                && format::unexpired(cache.valid_until_ns, now_ns)
                && cache.roots_hash == hash_roots(&self.manifest.roots)
                && cache.leases_hash == hash_leases(&self.manifest.leases)
        })
    }

    /// Only after mapping the roots, their indexes and (for sizing) the reachable leaves.
    fn ensure_reach(&mut self, now_ns: u64, need_sizes: bool) -> Result<(), StoreError> {
        if !self.has_reach(now_ns, need_sizes) {
            let built = self.compute_reach(now_ns, need_sizes)?;
            self.reach_cache = Some(built);
        }
        Ok(())
    }


    /// Estimates live bytes before and after the eviction plan in O(roots).
    ///
    /// Always prunes trailing [`KEEP_TIER_SUPERSEDED_TOOL_BASE`] roots first, then when over the
    /// high watermark continues in S3-FIFO order down toward the 75% low watermark.
    #[blaze::max_complexity(O(N log N))]
    fn evict_from_reach(&self, cache: &ReachCache) -> (u64, u64, Option<EvictPlan<A>>) {
        let total_live = cache.total_live;
        let framing = (HEADER + FOOTER).widen_to::<u64>();
        let over_high = self.over_budget() && total_live.saturating_add(framing) > self.high_watermark_bytes();
        let target = self.low_watermark_bytes().saturating_sub(framing);
        let mut remaining = total_live;
        // THE FATE GROUPS ([`fate_head`]): a group's rows are contiguous at one tier, and
        // eviction stops only between groups, so a group goes whole or stays whole.
        // Pre-scan without allocating so a no-op eviction pass allocates zero bytes and an active
        // eviction pass reserves exact capacities (avoiding bounded-allocator over-reservation).
        let mut evict_count = 0usize;
        let mut evict_name_bytes = 0usize;
        let mut evicting: Option<usize> = None;
        for (pos, &(idx, tier, marginal)) in cache.order.iter().enumerate().rev() {
            let fate = cache.fates.get(pos).copied().unwrap_or(idx);
            if evicting != Some(fate) {
                if tier == KEEP_TIER_PROTECTED {
                    break;
                }
                if tier != KEEP_TIER_DANGLING && tier != KEEP_TIER_SUPERSEDED_TOOL_BASE && (!over_high || remaining <= target) {
                    break;
                }
                evicting = Some(fate);
            }
            let Some(root) = self.manifest.roots.get(idx) else { continue };
            evict_count += 1;
            evict_name_bytes = evict_name_bytes.saturating_add(root.name.len());
            remaining = remaining.saturating_sub(marginal);
        }
        if evict_count == 0 {
            return (total_live, total_live, None);
        }
        let fifo_count = cache.fifo_moves.iter().take_while(|edit| edit.before < evict_count).count();
        let mut plan = EvictPlan::new(self.alloc.clone(), evict_name_bytes, evict_count, fifo_count);
        let arena = Erased::new(&self.alloc);
        let scratch = arena.handle();
        with (alloc = scratch) {
            let mut evicted_idx = CapVec::<usize>::with_capacity(evict_count);
            let mut rem_fill = total_live;
            let mut evicting_fill: Option<usize> = None;
            for (pos, &(idx, tier, marginal)) in cache.order.iter().enumerate().rev() {
                let fate = cache.fates.get(pos).copied().unwrap_or(idx);
                if evicting_fill != Some(fate) {
                    if tier == KEEP_TIER_PROTECTED {
                        break;
                    }
                    if tier != KEEP_TIER_DANGLING && tier != KEEP_TIER_SUPERSEDED_TOOL_BASE && (!over_high || rem_fill <= target) {
                        break;
                    }
                    evicting_fill = Some(fate);
                }
                let Some(root) = self.manifest.roots.get(idx) else { continue };
                plan.push(root, idx == fate && cache.fifo_ghosts.binary_search(&idx).is_ok());
                evicted_idx.push(idx);
                rem_fill = rem_fill.saturating_sub(marginal);
            }
            evicted_idx.sort_unstable();
            let selected = plan.len();
            for edit in cache.fifo_moves.iter().take_while(|edit| edit.before < selected) {
                if let Some(root) = self.manifest.roots.get(edit.root)
                    .filter(|_| evicted_idx.binary_search(&edit.root).is_err())
                {
                    plan.push_fifo(FifoEdit { name: root.name.clone(), generation: root.generation, old: root.fifo, new: RootFifo::main(edit.hits) });
                }
            }
            let out = (!plan.is_empty()).then_some(plan);
            (total_live, remaining, out)
        }
    }

    /// Read-only GC plan at `now_ns`. The caller maps reachability candidates first.
    /// Reuses `self.reach_cache` across calls and subsequent compaction slices.
    pub fn plan_gc(&mut self, now_ns: u64) -> Result<GcPlan, StoreError> {
        self.check_ready_for_map()?;
        let total_bytes = self.manifest.bytes();
        let cap_bytes = self.cfg.cap_bytes;
        let high_watermark_bytes = self.high_watermark_bytes();
        let low_watermark_bytes = self.low_watermark_bytes();
        let (live_bytes, surviving_live, evict) = if self.manifest.roots.is_empty() {
            (0, 0, None)
        } else {
            // A lazy dry run must never publish an incomplete walk into the cache shared
            // with destructive compaction. Driven prepares the sized walk before calling us.
            if self.eager {
                self.ensure_reach(now_ns, true)?;
            } else if !self.has_reach(now_ns, true) {
                return Err(StoreError::Unfinished { what: "mapping GC reachability candidates" });
            }
            let reach = self.reach_cache.as_ref().ok_or(StoreError::Unfinished { what: "sizing GC reachability" })?;
            self.evict_from_reach(reach)
        };
        let expired_roots = self.manifest.roots.iter().filter(|it| !it.live_at(now_ns)).count().saturate::<u32>();
        let evict_roots = evict.as_ref().map_or(0, |it| it.len().saturate::<u32>());
        let retired_ready = self.planned_retirements(now_ns, self.session_scan_ns).count().saturate::<u32>();
        let reclaimable_bytes = total_bytes.saturating_sub(surviving_live);
        Ok(GcPlan {
            total_bytes,
            cap_bytes,
            high_watermark_bytes,
            low_watermark_bytes,
            live_bytes,
            reclaimable_bytes,
            total_roots: self.manifest.roots.len().saturate::<u32>(),
            expired_roots,
            evict_roots,
            segments: self.manifest.segments.len().saturate::<u32>(),
            retired_ready,
        })
    }

    /// Only verified mappings can identify a dedicated extent stream. A lazy
    /// plan is reconsidered after mapping its candidates, before any copy.
    fn extent_stream(&self, seg: &Segment) -> bool {
        let Some(&at) = self.by_id.get(&seg.id) else { return false };
        let Some(mapped) = self.maps.get(at) else { return false };
        let Some(first) = mapped.run().get(..ENTRY) else { return false };
        extent_entry(mapped, Entry::read(first))
    }

    /// A singleton may acquire a tail in a multi-extent output. Account for
    /// that growth before selecting a tier or admitting another sweep input.
    fn merge_len(&self, seg: &Segment) -> u64 {
        if seg.count == 1 && self.extent_stream(seg) {
            let body = seg.index_at - HEADER.widen_to::<u64>();
            return seg.file_len() - body + crate::ceil_ratio_u64(body, STORE_EXTENT_ALIGNMENT) * STORE_EXTENT_ALIGNMENT;
        }
        seg.file_len()
    }

    /// The tiered merge, over the rows `mergeable` admits, of the namespace whose merge starts
    /// at the oldest row (so a namespace left over by one slice is the next slice's before any
    /// namespace that went over since); none when every namespace keeps the invariant.
    /// (Whether another slice has work is planned again after the flip: [`Sliced::more`].) A
    /// merge's rows need not be contiguous: its copy takes the NEWEST one's place
    /// ([`Plain::build`]) and holds a pointer only at its newest value (`copy_live`), so no row
    /// the merge skipped moves past a pointer's newest value.
    #[blaze::max_complexity(O(N log N))]
    fn plan_tiered(&self) -> CapVec<Segment> using alloc: blaze_own::Alloc<'_> {
        let tiers = self.tiers();
        let segs = &self.manifest.segments;
        let mut out = CapVec::new();
        if segs.is_empty() {
            return out;
        }
        let mut oldest = usize::MAX;
        // Group by namespace, temperature and packing in a single O(S log S) pass instead of
        // `O(S * T + T^2)` rescanning, pre-sizing reusable scratch buffers to avoid interleaved
        // bump-arena growth.
        let mut by_stream = CapVec::with_capacity(segs.len());
        for (i, seg) in segs.iter().enumerate() {
            by_stream.push(((seg.namespace.0, seg.temperature, self.extent_stream(seg)), i));
        }
        by_stream.sort_unstable_by_key(|&(stream, i)| (stream, i));
        let mut rows = CapVec::<TierRow>::with_capacity(segs.len());
        let mut best = None;
        let mut rest = by_stream.as_slice();
        while let Some((stream, _)) = rest.first() {
            let count = rest.iter().take_while(|row| row.0 == *stream).count();
            let (group, next) = rest.split_at(count);
            rest = next;
            rows.clear();
            // complexity-proof: disjoint stream chunks partition `segs`, total iterations == `segs.len()`
            for &(_, i) in group {
                let Some(seg) = segs.get(i) else { return CapVec::new() };
                rows.push(TierRow { len: self.merge_len(seg), mergeable: self.mergeable(seg) });
            }
            let merge = tiers.merge(&rows, &self.alloc);
            let Some(&start) = merge.rows.first() else { continue };
            let Some(&(_, first)) = group.get(start) else { continue };
            if first < oldest {
                oldest = first;
                best = Some((group, merge));
            }
        }
        let Some((group, merge)) = best else { return out };
        for &row in merge.rows.iter() {
            let Some(&seg) = group.get(row).and_then(|&(_, i)| segs.get(i)) else { return CapVec::new() };
            out.push(seg);
        }
        out
    }

    /// The rotating window that a reachability sweep may inspect. A budget violation
    /// needs full ranking among eligible rows. Otherwise cap the index work.
    fn sweep_candidates(&self, now_ns: u64, over_or_evict: bool) -> impl Iterator<Item = (usize, &Segment)> {
        const SWEEP_SEGMENTS_MIN: usize = 16;
        const SWEEP_INDEX_BYTES: u64 = 16 << 20;
        let rows = &self.manifest.segments;
        let start = (self.manifest.generation % rows.len().max(1).widen_to::<u64>()).saturate::<usize>();
        let cap_by_payload = self.plant() == Plant::SweepCappedByPayload;
        let leased_since = self.leased_since(now_ns);
        rows.iter()
            .enumerate()
            .skip(start)
            .chain(rows.iter().enumerate().take(start))
            .filter(move |(_, seg)| self.sweepable(seg, leased_since))
            .scan((0usize, 0u64), move |(scanned, bytes), (row, seg)| {
                if cap_by_payload {
                    if *bytes >= SWEEP_BYTES {
                        return None;
                    }
                    *bytes = bytes.saturating_add(seg.file_len());
                } else if !over_or_evict {
                    if *scanned >= SWEEP_SEGMENTS_MIN && *bytes >= SWEEP_INDEX_BYTES {
                        return None;
                    }
                    *scanned = scanned.saturating_add(1);
                    *bytes = bytes.saturating_add(u64::from(seg.count).saturating_mul(ENTRY.widen_to::<u64>()));
                }
                Some((row, seg))
            })
    }

    /// Which segments a [`Liveness::Reached`] slice replaces: the tiered merge ([`Tiers`]) of
    /// the first namespace that breaks the invariant, FIRST, so the invariant holds after every
    /// cleanup in sweep mode too (a sparse row always present would else take every first
    /// slice, and only merges go on: [`Plain::cleanup_goes_on`]); else a contiguous run of one
    /// namespace's rows.
    ///
    /// When `over_or_evict` is true (over budget or evicting roots), scans ALL sweepable segments
    /// (since [`Plain::live_of`] inspects only the 48-byte index entries, never payloads) and
    /// prioritizes 100%-dead segments first (0 bytes written, instant reclaim) followed by the
    /// highest dead ratio (tie-broken by most dead bytes). When under budget, bounds the scan by
    /// index bytes (`SWEEP_INDEX_BYTES`) with a floor of `SWEEP_SEGMENTS_MIN` sweepable segments
    /// so a single large live closed segment never blinds GC to sparse segments behind it.
    fn plan_reached(&mut self, now_ns: u64, over_or_evict: bool) -> Result<(CapVec<Segment>, bool), StoreError> using alloc: blaze_own::Alloc<'_> {
        let merge = self.plan_tiered();
        self.ensure_reach(now_ns, false)?;
        let (owner, has_foreign_roots) = match self.reach_cache.as_ref() {
            Some(cache) => (cache.owner.share(), cache.has_foreign_roots),
            None => return Ok((merge, true)),
        };
        if has_foreign_roots {
            return Ok((merge, true));
        }
        let segs = &self.manifest.segments;
        // A dead transient stream can be removed before its rows get rewritten by tiering.
        let mut sparse = self.sweep_candidates(now_ns, over_or_evict)
            .find(|(_, seg)| seg.temperature == format::Temperature::Hot
                && self.by_id.contains_key(&seg.id)
                && self.live_of(seg, &owner).0 == 0)
            .map(|(row, _)| (row, true));
        if sparse.is_none() && !merge.is_empty() && self.plant() != Plant::SweepBeforeMerge {
            return Ok((merge, true));
        }
        if sparse.is_none() && !segs.is_empty() {
            if self.plant() == Plant::SweepCappedByPayload {
                for (i, seg) in self.sweep_candidates(now_ns, over_or_evict) {
                    let (live, all) = self.live_of(seg, &owner);
                    if live.saturating_mul(2) < seg.file_len() || (over_or_evict && live < all) {
                        sparse = Some((i, false));
                        break;
                    }
                }
            } else if over_or_evict {
                // Over budget: scan every sweepable segment and pick the highest-value reclaim
                // candidate (100%-dead segments first for zero write amplification, else highest
                // dead ratio, tie-breaking by most dead bytes).
                let mut best: Option<(usize, bool, u64, u64)> = None;
                for (i, seg) in self.sweep_candidates(now_ns, over_or_evict) {
                    let (live, all) = self.live_of(seg, &owner);
                    if live >= all {
                        continue;
                    }
                    let dead = all.saturating_sub(live);
                    let all_dead = live == 0;
                    let better = match best {
                        None => true,
                        Some((_, best_all_dead, best_dead, best_all)) => match (all_dead, best_all_dead) {
                            (true, false) => true,
                            (false, true) => false,
                            (true, true) => dead > best_dead,
                            (false, false) => {
                                let lhs = u128::from(dead).saturating_mul(u128::from(best_all));
                                let rhs = u128::from(best_dead).saturating_mul(u128::from(all));
                                lhs > rhs || (lhs == rhs && dead > best_dead)
                            }
                        },
                    };
                    if better {
                        best = Some((i, all_dead, dead, all));
                    }
                }
                if let Some((idx, all_dead, _, _)) = best {
                    sparse = Some((idx, all_dead));
                }
            } else {
                for (i, seg) in self.sweep_candidates(now_ns, over_or_evict) {
                    let (live, all) = self.live_of(seg, &owner);
                    // Framing alone can be larger than a tiny fully live segment's run.
                    // Rewriting that run produces the same digest indefinitely.
                    if live < all && should_sweep_under_budget(live, seg.file_len()) {
                        sparse = Some((i, live == 0));
                        break;
                    }
                }
            }
        }
        // No sparse row: the tiered merge (empty here unless planted to sweep first).
        let Some((from, all_dead)) = sparse else { return Ok((merge, true)) };
        let Some(first) = segs.get(from) else { return Ok((merge, true)) };
        let mut out = CapVec::new();
        let mut bytes = 0u64;
        // A contiguous run from the sparse row: its copy takes the newest one's place, past no
        // row it skipped. When the picked segment is 100%-dead, bundle only adjacent 100%-dead
        // segments so zero live bytes are rewritten.
        if let Some(tail) = segs.get(from..) {
            let cap = self.tiers().segment_most();
            let leased_since = self.leased_since(now_ns);
            for seg in tail.iter().filter(|it| it.local && same_stream(it, first)) {
                let next_bytes = bytes.saturating_add(seg.file_len());
                let next_count = out.len().saturating_add(1).widen_to::<u64>();
                if !self.sweepable(seg, leased_since)
                    || (!out.is_empty() && (next_bytes > SLICE_BYTES || Tiers::estimate(next_bytes, next_count) > cap))
                {
                    break;
                }
                if all_dead && !out.is_empty() {
                    let (live, _) = self.live_of(seg, &owner);
                    if live > 0 {
                        break;
                    }
                }
                bytes = next_bytes;
                out.push(*seg);
            }
        }
        Ok((out, false))
    }

    /// A tiered merge may take `seg`: held here and not published or lost. Unlike
    /// [`Plain::sweepable`], leased segments remain mergeable — [`Plain::copy_live`] preserves
    /// 100% of their records (`Cursor::leased`) and [`Plain::build`] keeps the merged row's
    /// generation under the active lease so live leases never stall tier compaction.
    fn mergeable(&self, seg: &Segment) -> bool {
        seg.local && !seg.published && !self.dropped.contains(&seg.id)
    }

    /// A [`Liveness::Reached`] sweep slice may take `seg`: held here, neither published nor lost, and
    /// kept whole by no live lease.
    fn sweepable(&self, seg: &Segment, leased_since: Option<u64>) -> bool {
        self.mergeable(seg) && leased_since.map_or(true, |since| seg.generation < since)
    }

    /// Live leases cover a single suffix of generations. Compute it once per scan.
    fn leased_since(&self, now_ns: u64) -> Option<u64> {
        self.manifest.leases.iter().filter(|it| self.lease_live(it, now_ns)).map(|it| it.since).min()
    }

    /// Collects the top-level index keys directly listed by unexpired `TagReach::Indexes` roots
    /// at `indices` into `followed` (without reading any index payloads).
    fn collect_followed_indexes(&self, indices: &[usize], followed: &mut Map<[u8; 32], (), BuildKeyHasher, &A>) -> Result<(), StoreError> {
        if self.plant() == Plant::IndexNotFollowed {
            return Ok(());
        }
        let poison_dangling = self.plant() == Plant::PoisonOnDanglingRoot;
        for &i in indices {
            self.count_reach_work();
            let Some(root) = self.manifest.roots.get(i) else { continue };
            let Some((at, entry)) = self.find_in(&[Namespace::LOCAL], &Key(root.key)) else {
                if poison_dangling {
                    return Err(StoreError::RootGone { generation: self.manifest.generation, key: root.key });
                }
                continue;
            };
            if reach_of(entry.tag) != TagReach::Indexes {
                continue;
            }
            let Some(map) = self.maps.get(at) else { continue };
            for chunk in map.payload(&entry).chunks_exact(32) {
                self.count_reach_work();
                let Ok(raw) = <[u8; 32]>::try_from(chunk) else { continue };
                self.count_reach_work();
                followed.insert(raw, ());
            }
        }
        Ok(())
    }

    /// Minimum number of index records in a `TagReach::Indexes` root to persist a per-root reach
    /// Ribbon filter in the `ribbon` sidecar.
    const ROOT_SIDECAR_MIN_INDEXES: usize = 16;

    /// Binary search for 32-byte `target` inside a sorted 32-byte-chunk payload (`sorted_keys`).
    #[inline]
    fn sorted_chunks_contains(payload: &[u8], target: &[u8; 32]) -> bool {
        let count = payload.len() / 32;
        let mut lo = 0usize;
        let mut hi = count;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let at = mid * 32;
            let Some(chunk) = payload.get(at..at + 32) else { return false };
            match chunk.cmp(target.as_slice()) {
                core::cmp::Ordering::Less => lo = mid + 1,
                core::cmp::Ordering::Greater => hi = mid,
                core::cmp::Ordering::Equal => return true,
            }
        }
        false
    }

    /// Returns true when `target` is listed in at least one unexpired `TagReach::Indexes` root in
    /// `roots`, using per-root Ribbon filters when present and binary searching sorted root
    /// payloads otherwise (zero 65k hash-map build on small delta commits).
    fn index_in_live_roots(&self, target: &[u8; 32], roots: &[usize], trust_corrupt: bool) -> Result<bool, StoreError> {
        if self.plant() == Plant::IndexNotFollowed {
            return Ok(false);
        }
        let poison_dangling = self.plant() == Plant::PoisonOnDanglingRoot;
        for &i in roots {
            self.count_reach_work();
            let Some(root) = self.manifest.roots.get(i) else { continue };
            let sidecar_id = self.sidecar.root_digest(&root.key);
            if self.sidecar.may_contain_any_digest(&sidecar_id, core::iter::once(target), trust_corrupt) == Some(false) {
                continue;
            }
            let Some((at, entry)) = self.find_in(&[Namespace::LOCAL], &Key(root.key)) else {
                if poison_dangling {
                    return Err(StoreError::RootGone { generation: self.manifest.generation, key: root.key });
                }
                continue;
            };
            if reach_of(entry.tag) != TagReach::Indexes {
                continue;
            }
            let Some(map) = self.maps.get(at) else { continue };
            if Self::sorted_chunks_contains(map.payload(&entry), target) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn singleton_root(reach: TagReach) -> bool {
        match reach {
            TagReach::Opaque | TagReach::Target | TagReach::IndexKeys => true,
            TagReach::RootKeys | TagReach::Indexes => false,
        }
    }

    /// Publish only complete roots. Reuse already mapped index payloads for
    /// mixed edits, without requesting extra mappings for the accelerator.
    fn stage_commit_root_sidecars<P: Par>(&mut self, roots: &[RootEdit], batches: &[&Batch], records: &[LentRecord<'_>], par: &P) {
        let edits = roots.iter().filter_map(|edit| match edit {
            RootEdit::Set { key, renew_only: false, .. } => Some(*key),
            RootEdit::Set { renew_only: true, .. } | RootEdit::EnsureFresh { .. } | RootEdit::Access { .. }
            | RootEdit::Unset(_) | RootEdit::Lease { .. } | RootEdit::Release => None,
        });
        if edits.clone().next().is_none() {
            return;
        }
        let mut pending = PendingRoots::new();
        with (alloc = SIDECAR_OWNER.handle()) {
            let mut built = CapVec::new();
            {
                let mut built_slots = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: None });
                let mut incoming = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: None });
                // Opaque records may themselves be roots. Index by key without
                // interpreting their payload as a list of children.
                for record in records.iter().filter(|r| r.namespace == Namespace::LOCAL) {
                    self.count_reach_units(2); // Visit and insert.
                    incoming.insert(record.key.0.0, (record.tag, record.bytes));
                }
                for batch in batches.iter().filter(|b| b.namespace == Namespace::LOCAL) {
                    self.count_reach_work();
                    for entry in &batch.entries {
                        self.count_reach_units(2); // Visit and insert.
                        incoming.insert(entry.key.0, (entry.tag, batch.payload(entry)));
                    }
                }
                let lookup = |key: Key| {
                    incoming.get(&key.0.0).copied().or_else(|| {
                        self.get_mapped_in(&[Namespace::LOCAL], &key).map(|got| (got.tag, got.bytes))
                    })
                };
                let arena = Erased::new(&self.alloc);
                for root in edits {
                    self.count_reach_work();
                    let digest = pending.digest(&self.sidecar, &root.0);
                    if self.sidecar.reverse_frame(&digest).is_some()
                        || self.pending_sidecar_slots.contains_key(&digest.0)
                        || built_slots.contains_key(&digest.0)
                    {
                        continue;
                    }
                    let Some((tag, payload)) = lookup(root) else { continue };
                    let reach = reach_of(tag);
                    if Self::singleton_root(reach) {
                        self.count_reach_work();
                        built_slots.insert(digest.0, built.len());
                        built.push((digest, self.build_root_sidecar(root.0, &digest, &[], par)));
                        continue;
                    }
                    if reach == TagReach::RootKeys && payload.len() % 32 == 0 {
                        let count = 1 + payload.len() / 32;
                        if SidecarBuilder::supports(count, Width::Ten) {
                            let mut builder = SidecarBuilder::with_width(count, Width::Ten);
                            self.count_reach_work();
                            builder.insert(&root.0.0);
                            for key in payload.chunks_exact(32).filter_map(crate::prefix::<32>) {
                                self.count_reach_units(2); // Visit and insert.
                                builder.insert(key);
                            }
                            self.count_reach_work();
                            built_slots.insert(digest.0, built.len());
                            built.push((digest, builder.finish(&digest).with_reach(root.0, &[], payload)));
                        }
                        continue;
                    }
                    if reach != TagReach::Indexes || payload.len() % 32 != 0 {
                        continue;
                    }
                    let count = payload.len() / 32;
                    with (alloc = arena.handle()) {
                        let mut indexes = CapVec::with_capacity(count.min(4096));
                        for chunk in payload.chunks_exact(32) {
                            self.count_reach_work();
                            let Some(&raw) = crate::prefix::<32>(chunk) else { break };
                            let Some((tag, bytes)) = lookup(Key(ContentId(raw))) else { break };
                            if reach_of(tag) != TagReach::IndexKeys || bytes.len() % 32 != 0 {
                                break;
                            }
                            indexes.push((raw, bytes));
                        }
                        if indexes.len() == count {
                            self.count_reach_work();
                            built_slots.insert(digest.0, built.len());
                            with (alloc = SIDECAR_OWNER.handle()) { built.push((digest, self.build_root_sidecar(root.0, &digest, indexes.as_slice(), par))); }
                        }
                    }
                }
            }
            self.pending_root_digests = pending;
            built.reverse();
            while let Some((digest, record)) = built.pop() {
                self.record_pending_sidecar(digest, record);
            }
        }
    }

    fn build_root_sidecar<P: Par>(&self, root: ContentId, digest: &ContentId, index_payloads: &[([u8; 32], &[u8])], par: &P) -> SidecarRecord {
        // A root can reach more keys than fit in a single filter. Omit the optional
        // accelerator before allocating or enumerating any leaves in either builder.
        let Some(total_keys) = index_payloads.iter().try_fold(1usize, |sum, (_, bytes)| {
            sum.checked_add(1 + bytes.len() / 32)
        }).filter(|&count| SidecarBuilder::supports(count, Width::Ten)) else {
            return SidecarRecord::new();
        };
        let record = if total_keys >= PAR_SIDECAR_MIN_KEYS && par.workers() > 1 {
            let arena = Erased::new(&self.alloc);
            let scratch = arena.handle();
            with (alloc = scratch) {
                let mut starts = CapVec::<usize>::with_capacity(index_payloads.len().saturating_add(1));
                let mut acc = 1usize;
                for &(_, idx_bytes) in index_payloads {
                    starts.push(acc);
                    acc = acc.saturating_add(1).saturating_add(idx_bytes.len() / 32);
                }
                starts.push(acc);
                let root_raw = root.0;
                let starts_slice = starts.as_slice();
                let payloads_slice = index_payloads;
                SidecarBuilder::build_par_from(
                    acc,
                    |i| {
                        if i == 0 {
                            return root_raw;
                        }
                        let pos = starts_slice.partition_point(|&s| s <= i).saturating_sub(1);
                        let Some(&(idx_raw, idx_bytes)) = payloads_slice.get(pos) else {
                            return [0u8; 32];
                        };
                        let local = i.saturating_sub(starts_slice.get(pos).copied().unwrap_or(1));
                        if local == 0 {
                            idx_raw
                        } else {
                            let off = local.saturating_sub(1).saturating_mul(32);
                            idx_bytes
                                .get(off..off.saturating_add(32))
                                .and_then(|slice| crate::prefix::<32>(slice).copied())
                                .unwrap_or([0u8; 32])
                        }
                    },
                    Width::Ten,
                    digest,
                    par,
                )
            }
        } else {
            let mut builder = SidecarBuilder::with_width(total_keys, Width::Ten);
            builder.insert(&root.0);
            for &(idx_raw, idx_bytes) in index_payloads {
                builder.insert(&idx_raw);
                for key_chunk in idx_bytes.chunks_exact(32) {
                    if let Some(&key_raw) = crate::prefix::<32>(key_chunk) {
                        builder.insert(&key_raw);
                    }
                }
            }
            builder.finish(digest)
        };
        record.with_reach(root, index_payloads, &[])
    }

    /// Semi-join probe of one unexpired root at manifest index `idx`, removing every key it
    /// reaches from `pending` and returning early as soon as `pending` empties. When
    /// `prioritize_diff` is true, index records absent from `sets_indexes` (the replaced page
    /// indexes of the root being updated) are scanned before unchanged indexes. When
    /// `filter_by_sidecar` is true, large `TagReach::Indexes` roots whose verified per-root Sidecar
    /// filter proves none of `pending` is present are skipped in O(|pending|); roots lacking a
    /// filter have one built lazily and returned in `new_sidecars`.
    #[expect(clippy::too_many_arguments, reason = "internal semi-join probe with sidecar acceleration")]
    fn probe_live_root_par<P: Par>(
        &self,
        idx: usize,
        prioritize_diff: bool,
        filter_by_sidecar: bool,
        sets_indexes: &Map<[u8; 32], (), BuildKeyHasher, &A>,
        visited_indexes: &mut Map<[u8; 32], (), BuildKeyHasher, &A>,
        pending: &mut Map<[u8; 32], u64, BuildKeyHasher, &A>,
        new_sidecars: &mut CapVec<(ContentId, SidecarRecord)>,
        par: &P,
    ) -> Result<(), StoreError> {
        self.count_reach_work();
        let Some(root) = self.manifest.roots.get(idx) else { return Ok(()) };
        let trust_corrupt = self.plant() == Plant::TrustsCorruptSidecar;
        let sidecar_id = self.sidecar.root_digest(&root.key);
        let mut need_root_sidecar = false;
        if filter_by_sidecar && self.plant() != Plant::IndexNotFollowed {
            match self.sidecar.may_contain_any_digest(&sidecar_id, pending.keys(), trust_corrupt) {
                Some(false) => return Ok(()),
                Some(true) => {}
                None => need_root_sidecar = true,
            }
        }
        let poison_dangling = self.plant() == Plant::PoisonOnDanglingRoot;
        let Some((at, entry)) = self.find_in(&[Namespace::LOCAL], &Key(root.key)) else {
            if poison_dangling {
                return Err(StoreError::RootGone { generation: self.manifest.generation, key: root.key });
            }
            return Ok(());
        };
        pending.remove(&root.key.0);
        let reach = reach_of(entry.tag);
        if Self::singleton_root(reach) {
            // The verified entry proves only its own key, even when an
            // untrusted reverse frame claims children in the opaque bytes.
            if self.sidecar.reverse_frame(&sidecar_id).is_none()
                && !self.pending_sidecar_slots.contains_key(&sidecar_id.0)
            {
                self.count_reach_work();
                let record = self.build_root_sidecar(root.key, &sidecar_id, &[], par);
                with (alloc = SIDECAR_OWNER.handle()) { new_sidecars.push((sidecar_id, record)); }
            }
            return Ok(());
        }
        let Some(map) = self.maps.get(at) else { return Ok(()) };
        let payload = map.payload(&entry);
        for chunk in payload.chunks_exact(32) {
            self.count_reach_work();
            let Ok(raw) = <[u8; 32]>::try_from(chunk) else { continue };
            pending.remove(&raw);
        }
        if reach != TagReach::Indexes || self.plant() == Plant::IndexNotFollowed {
            return Ok(());
        }
        let lookup_index = |raw: [u8; 32]| -> Result<Option<(usize, Entry)>, StoreError> {
            let index = ContentId(raw);
            let Some((at, entry)) = self.find_in(&[Namespace::LOCAL], &Key(index)) else {
                if poison_dangling {
                    return Err(StoreError::IndexGone { generation: self.manifest.generation, root: root.key, index });
                }
                return Ok(None);
            };
            if reach_of(entry.tag) != TagReach::IndexKeys {
                return Err(StoreError::NotAnIndex { root: root.key, key: index, tag: entry.tag });
            }
            Ok(Some((at, entry)))
        };
        // Lazily build and persist the per-root reach Ribbon filter on the first scan of a large
        // indexed root so every subsequent commit skips it in O(1) when disjoint from `pending`.
        if need_root_sidecar
            && payload.len() >= Self::ROOT_SIDECAR_MIN_INDEXES * 32
            && !new_sidecars.iter().any(|(d, _)| *d == sidecar_id)
        {
            let index_count = payload.len() / 32;
            let arena = Erased::new(&self.alloc);
            let scratch = arena.handle();
            with (alloc = scratch) {
                let mut index_payloads = CapVec::<([u8; 32], &[u8])>::with_capacity(index_count.min(4096));
                let mut missing_any_index = false;
                for chunk in payload.chunks_exact(32) {
                    self.count_reach_work();
                    let Ok(raw) = <[u8; 32]>::try_from(chunk) else { continue };
                    let Some((idx_at, idx_entry)) = lookup_index(raw)? else {
                        missing_any_index = true;
                        continue;
                    };
                    let idx_map = self.maps.get(idx_at).ok_or(StoreError::Unfinished { what: "missing index mapping" })?;
                    let idx_bytes = idx_map.payload(&idx_entry);
                    index_payloads.push((raw, idx_bytes));
                    self.count_reach_work();
                    if visited_indexes.insert(raw, ()).is_none() && !pending.is_empty() {
                        for key_chunk in idx_bytes.chunks_exact(32) {
                            self.count_reach_work();
                            let Ok(key_raw) = <[u8; 32]>::try_from(key_chunk) else { continue };
                            pending.remove(&key_raw);
                        }
                    }
                }
                if missing_any_index {
                    return Ok(());
                }
                let record = self.build_root_sidecar(root.key, &sidecar_id, index_payloads.as_slice(), par);
                with (alloc = SIDECAR_OWNER.handle()) { new_sidecars.push((sidecar_id, record)); }
                return Ok(());
            }
        }
        if pending.is_empty() {
            return Ok(());
        }
        let mut probe_index = |raw: [u8; 32]| -> Result<bool, StoreError> {
            self.count_reach_work();
            if visited_indexes.insert(raw, ()).is_some() {
                return Ok(false);
            }
            let Some((idx_at, idx_entry)) = lookup_index(raw)? else { return Ok(false) };
            if let Some(idx_map) = self.maps.get(idx_at) {
                for key_chunk in idx_map.payload(&idx_entry).chunks_exact(32) {
                    self.count_reach_work();
                    let Ok(key_raw) = <[u8; 32]>::try_from(key_chunk) else { continue };
                    pending.remove(&key_raw);
                }
            }
            Ok(pending.is_empty())
        };
        if prioritize_diff {
            for chunk in payload.chunks_exact(32) {
                self.count_reach_work();
                let Ok(raw) = <[u8; 32]>::try_from(chunk) else { continue };
                if !sets_indexes.contains_key(&raw) && probe_index(raw)? {
                    return Ok(());
                }
            }
            for chunk in payload.chunks_exact(32) {
                self.count_reach_work();
                let Ok(raw) = <[u8; 32]>::try_from(chunk) else { continue };
                if sets_indexes.contains_key(&raw) && probe_index(raw)? {
                    return Ok(());
                }
            }
        } else {
            for chunk in payload.chunks_exact(32) {
                self.count_reach_work();
                let Ok(raw) = <[u8; 32]>::try_from(chunk) else { continue };
                if probe_index(raw)? {
                    return Ok(());
                }
            }
        }
        Ok(())
    }

    /// Whether this generation names a segment an earlier boot wrote and never sealed: the
    /// tail a power cut may have torn, known from the rows alone, no byte read. Only then can
    /// an open have lost a segment a root reaches (this boot's writes are in the page cache;
    /// a sealed row's bytes reached the media before the flip that sealed it), so only then
    /// does [`super::Driven`]'s open check the tail and walk the roots (D200).
    pub(crate) fn earlier_tail(&self) -> bool {
        self.manifest.segments.iter().any(|it| it.local && self.boot.proof(it) == ProofKind::Check)
    }

    /// Whether this generation names any root: with none, no root can have a hole, and an
    /// open keeps its lazy maps whatever its tail ([`super::Driven`]'s open, D200).
    pub(crate) fn names_a_root(&self) -> bool {
        !self.manifest.roots.is_empty()
    }

    /// `keys` more root names looked for when a root was set ([`PutPath::root_probes`]).
    pub(crate) fn count_root_probes(&mut self, keys: u64) {
        self.put_path.root_probes += keys;
    }

    /// [`Plant::KeepsHoledRoot`]: the open's unrooting skipped (a control).
    pub(crate) fn keeps_holed_root(&self) -> bool {
        self.plant() == Plant::KeepsHoledRoot
    }

    /// The roots this generation names (every one, expired too) that reach a record no mapped
    /// segment holds: the root's own record, an index an indexed root names, or a key a root
    /// or an index names (looked for in every namespace this store reads). Asked of a whole
    /// store, after an open that lost a segment: each is dropped by one flip before any reader
    /// sees it (D200), so a reader finds a root whole or no root, never a root with a hole.
    /// The walk: one find for each root, each index and each key they name (index pages
    /// probed; no payload read but the roots' and the indexes' own); nothing when the store
    /// lost nothing (the caller asks only then).
    pub(crate) fn holed_roots(&self) -> CapVec<String> using alloc: blaze_own::Alloc<'_> {
        let reads: &[Namespace] = &self.cfg.reads;
        let held = |key: &[u8; 32]| self.find_in(reads, &Key(ContentId(*key))).is_some();
        let mut direct_holed = CapVec::<usize>::new();
        for (idx, root) in self.manifest.roots.iter().enumerate() {
            let whole = match self.find_in(&[Namespace::LOCAL], &Key(root.key)).and_then(|(at, entry)| self.maps.get(at).map(|map| (map, entry))) {
                None => false,
                Some((map, entry)) => {
                    let (named, tail) = crate::byte_rows::<32>(map.payload(&entry));
                    match reach_of(entry.tag) {
                        TagReach::RootKeys => tail.is_empty() && named.iter().all(held),
                        TagReach::Indexes => tail.is_empty() && named.iter().all(|index| match self.find_in(&[Namespace::LOCAL], &Key(ContentId(*index))) {
                            Some((at, entry)) if reach_of(entry.tag) == TagReach::IndexKeys => {
                                let Some(map) = self.maps.get(at) else { return false };
                                let (keys, tail) = crate::byte_rows::<32>(map.payload(&entry));
                                tail.is_empty() && keys.iter().all(held)
                            }
                            Some(_) | None => false,
                        }),
                        // A root names a root's or an indexed root's record (`root_for`,
                        // `root_through`): any other is its record alone, held.
                        TagReach::Opaque | TagReach::IndexKeys | TagReach::Target => true,
                    }
                }
            };
            if !whole {
                direct_holed.push(idx);
            }
        }
        self.expand_holed_roots(&self.manifest.roots, &direct_holed)
    }

    /// Expands `direct_holed` indices in `roots` to full fate groups (`fate_head`) so losing a
    /// segment reached by a child shard drops the entire answer group atomically.
    fn expand_holed_roots(&self, roots: &[Root], direct_holed: &[usize]) -> CapVec<String> using alloc: blaze_own::Alloc<'_> {
        let mut out = CapVec::new();
        if direct_holed.is_empty() {
            return out;
        }
        if self.plant() == Plant::HoledRootsSplitFate {
            for &idx in direct_holed {
                if let Some(root) = roots.get(idx) {
                    out.push(root.name.clone());
                }
            }
            return out;
        }
        let mut names = CapVec::<&str>::with_capacity(roots.len());
        for root in roots {
            names.push(root.name.as_str());
        }
        names.sort_unstable();
        let has_name = |prefix: &str| names.binary_search(&prefix).is_ok();
        let mut bad_heads = CapVec::<&str>::with_capacity(direct_holed.len());
        for &idx in direct_holed {
            if let Some(root) = roots.get(idx) {
                bad_heads.push(fate_head(root.name.as_str(), has_name));
            }
        }
        bad_heads.sort_unstable();
        bad_heads.dedup();
        for root in roots {
            let head = fate_head(root.name.as_str(), has_name);
            if bad_heads.binary_search(&head).is_ok() {
                out.push(root.name.clone());
            }
        }
        out
    }

    /// Prunes every root (and its fate group) in `m.roots` that references a missing root record,
    /// missing index record, or missing leaf key after `self.dropped` removed segments from
    /// `m.segments`. Requires every surviving local segment in `m.segments` to be mapped.
    fn prune_holed_roots_in(&self, m: &mut Manifest, delta: &mut SidecarDelta) {
        // Search the locked snapshot directly. A hit in a retired row (or a private
        // stage) in our old view must not hide a second, surviving copy of the key.
        let arena = Erased::new(&self.alloc);
        let scratch = arena.handle();
        with (alloc = scratch) {
            let mut surviving = CapVec::<usize>::with_capacity(m.segments.len());
            for seg in m.segments.iter().rev().filter(|seg| seg.local) {
                let Some(&at) = self.by_id.get(&seg.id) else { return };
                surviving.push(at);
            }
            let find_surviving = |spaces: &[Namespace], key: &Key| {
                spaces.iter().find_map(|space| {
                    surviving.iter().copied()
                        .filter(|&at| self.maps.get(at).is_some_and(|map| map.seg().namespace == *space))
                        .find_map(|at| self.probe(at, key))
                })
            };
            let reads: &[Namespace] = &self.cfg.reads;
            let held = |key: &[u8]| {
                let Ok(raw) = <[u8; 32]>::try_from(key) else { return false };
                find_surviving(reads, &Key(ContentId(raw))).is_some()
            };
            let mut direct_holed = CapVec::<usize>::new();
            for (idx, root) in m.roots.iter().enumerate() {
                let whole = match find_surviving(&[Namespace::LOCAL], &Key(root.key)) {
                    None => false,
                    Some((at, entry)) => {
                        let Some(map) = self.maps.get(at) else { continue };
                        let named = map.payload(&entry);
                        match reach_of(entry.tag) {
                            TagReach::RootKeys => named.chunks_exact(32).all(held),
                            TagReach::Indexes => named.chunks_exact(32).all(|index| {
                                let Ok(raw) = <[u8; 32]>::try_from(index) else { return false };
                                match find_surviving(&[Namespace::LOCAL], &Key(ContentId(raw))) {
                                    Some((idx_at, idx_entry)) if reach_of(idx_entry.tag) == TagReach::IndexKeys => self
                                        .maps
                                        .get(idx_at)
                                        .is_some_and(|idx_map| idx_map.payload(&idx_entry).chunks_exact(32).all(held)),
                                    Some(_) | None => false,
                                }
                            }),
                            TagReach::Opaque | TagReach::IndexKeys | TagReach::Target => true,
                        }
                    }
                };
                if !whole {
                    direct_holed.push(idx);
                }
            }
            if direct_holed.is_empty() {
                return;
            }
            let mut drop_names = self.expand_holed_roots(&m.roots, &direct_holed);
            drop_names.sort_unstable();
            delta.retain_roots(m, |root| drop_names.binary_search(&root.name).is_err());
        }
    }

    /// `(live, all)`: the bytes `seg`'s records take (each payload aligned, and its entry),
    /// those reached from `roots` (a pointer's only in the row of its newest value) and all.
    /// The committed segment of each record a root in `edits` names (the root's own record
    /// too) that this view holds and no unexpired root of this view reaches: a slice planned
    /// from a view like this one may have judged it dead, so the flip marks the segment
    /// touched ([`Segment::touched`]) and a slice that replaces it aborts. Sorted, each once.
    fn reused_par<P: Par>(
        &self,
        edits: &[RootEdit],
        now_ns: u64,
        par: &P,
        new_sidecars: &mut CapVec<(ContentId, SidecarRecord)>,
    ) -> Result<CapVec<(u64, ContentId)>, StoreError> {
        let arena = Erased::new(&self.alloc);
        let scratch = arena.handle();
        with (alloc = scratch) {
            let mut out = CapVec::new();
            let mut sets = CapVec::<Key>::with_capacity(edits.len());
            let mut edited_names = CapVec::<&str>::with_capacity(edits.len());
            for edit in edits {
                self.count_reach_work();
                if let RootEdit::Set { name, key, renew_only: false, .. } = edit {
                    sets.push(*key);
                    edited_names.push(name.as_str());
                }
            }
            if sets.is_empty() {
                return Ok(out);
            }
            // Cold / no-mapped-segments fast path: with zero mapped segments (either cold store or
            // targeted commit mapping proved no committing/root key matched any existing segment), no
            // record can be reused from a prior segment (`out` is empty). Still validate `RootGone` /
            // `IndexGone` / `NotAnIndex` before the commit builds filters for its new indexed roots.
            if self.maps.is_empty() {
                let follow_indexes = self.plant() != Plant::IndexNotFollowed;
                for root in sets.iter() {
                    self.count_reach_work();
                    let Some(got) = self.get_mapped_in(&[Namespace::LOCAL], root) else {
                        return Err(StoreError::RootGone { generation: self.manifest.generation, key: root.0 });
                    };
                    if reach_of(got.tag) == TagReach::Indexes && follow_indexes {
                        for index_chunk in got.bytes.chunks_exact(32) {
                            self.count_reach_work();
                            let Ok(bytes) = <[u8; 32]>::try_from(index_chunk) else { continue };
                            let index = ContentId(bytes);
                            let Some(held) = self.get_mapped_in(&[Namespace::LOCAL], &Key(index)) else {
                                return Err(StoreError::IndexGone { generation: self.manifest.generation, root: root.0, index });
                            };
                            if reach_of(held.tag) != TagReach::IndexKeys {
                                return Err(StoreError::NotAnIndex { root: root.0, key: index, tag: held.tag });
                            }
                        }
                    }
                }
                return Ok(out);
            }
            let mut prior_roots = CapVec::new();
            let mut other_roots = CapVec::new();
            self.partition_live_roots(
                now_ns,
                edited_names.as_slice(),
                |i, _| with (alloc = scratch) { prior_roots.push(i) },
                |i| with (alloc = scratch) { other_roots.push(i) },
            );
            // Candidate-driven semi-join: collect ONLY the keys named by `edits` that already live in
            // a readable committed segment and are not already reached by `prior_roots` (unchanged
            // followed page indexes, replaced prior page indexes, or prior direct roots). This avoids
            // both eager foreground Sidecar builds and segment-wide `find_in` over unchanged keys.
            let mut pending: Map<[u8; 32], u64, BuildKeyHasher, &A> = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: None });
            // Private maps resolve keys during validation. Their segment rows belong to this flip.
            let mut staged_ids = CapVec::<u64>::new();
            staged_ids.extend_from_iter(self.staged_segments.iter().map(|item| item.seg.id));
            staged_ids.sort_unstable();
            let reused_id = |at: usize| {
                let id = self.maps.get(at)?.seg().id;
                staged_ids.binary_search(&id).is_err().then_some(id)
            };
            let mut followed: Map<[u8; 32], (), BuildKeyHasher, &A> = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: None });
            let mut sets_indexes: Map<[u8; 32], (), BuildKeyHasher, &A> = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: None });
            let mut checked_indexes: Map<[u8; 32], (), BuildKeyHasher, &A> = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: None });
            let mut visited_indexes: Map<[u8; 32], (), BuildKeyHasher, &A> = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: None });
            let mut prior_direct: Map<[u8; 32], (), BuildKeyHasher, &A> = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: None });
            let mut prior_diff_keys: Map<[u8; 32], (), BuildKeyHasher, &A> = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: None });
            let certified = self.certified_roots();
            let mut other_followed_loaded = false;
            let follow_indexes = self.plant() != Plant::IndexNotFollowed;
            let trust_corrupt = self.plant() == Plant::TrustsCorruptSidecar;
            let mut set_index_checks = 0usize;

            if !prior_roots.is_empty() {
                if follow_indexes {
                    self.collect_followed_indexes(&prior_roots, &mut followed)?;
                }
                for &i in prior_roots.iter() {
                    self.count_reach_work();
                    let Some(root) = self.manifest.roots.get(i) else { continue };
                    self.count_reach_work();
                    prior_direct.insert(root.key.0, ());
                    if let Some((map, entry)) = self.find_in(&[Namespace::LOCAL], &Key(root.key))
                        .filter(|(_, entry)| matches!(reach_of(entry.tag), TagReach::RootKeys | TagReach::Indexes))
                        .and_then(|(at, entry)| self.maps.get(at).map(|map| (map, entry)))
                    {
                        for chunk in map.payload(&entry).chunks_exact(32) {
                            self.count_reach_work();
                            if let Some(&raw) = crate::prefix::<32>(chunk) {
                                self.count_reach_work();
                                prior_direct.insert(raw, ());
                            }
                        }
                    }
                }
                if follow_indexes && !followed.is_empty() {
                    for root in sets.iter() {
                        self.count_reach_work();
                        let Some(got) = self.get_mapped_in(&[Namespace::LOCAL], root) else { continue };
                        if reach_of(got.tag) == TagReach::Indexes {
                            for chunk in got.bytes.chunks_exact(32) {
                                self.count_reach_work();
                                if let Some(&raw) = crate::prefix::<32>(chunk) {
                                    self.count_reach_work();
                                    sets_indexes.insert(raw, ());
                                }
                            }
                        }
                    }
                    if self.small_replacement(&followed, &sets_indexes) {
                        for raw in followed.keys() {
                            self.count_reach_work();
                            if sets_indexes.contains_key(raw) {
                                continue;
                            }
                            if let Some((idx_map, idx_entry)) = self.find_in(&[Namespace::LOCAL], &Key(ContentId(*raw)))
                                .filter(|(_, entry)| reach_of(entry.tag) == TagReach::IndexKeys)
                                .and_then(|(at, entry)| self.maps.get(at).map(|map| (map, entry)))
                            {
                                self.count_reach_work();
                                visited_indexes.insert(*raw, ());
                                for key_chunk in idx_map.payload(&idx_entry).chunks_exact(32) {
                                    self.count_reach_work();
                                    if let Some(&key_raw) = crate::prefix::<32>(key_chunk) {
                                        self.count_reach_work();
                                        prior_diff_keys.insert(key_raw, ());
                                    }
                                }
                            }
                        }
                    }
                }
            }

            for root in sets.iter() {
                self.count_reach_work();
                if !prior_direct.contains_key(&root.0.0) {
                    if let Some(id) = self.find_in(&[Namespace::LOCAL], root).and_then(|(at, _)| reused_id(at)) {
                        self.count_reach_work();
                        pending.insert(root.0.0, id);
                    }
                }
                let Some(got) = self.get_mapped_in(&[Namespace::LOCAL], root) else {
                    return Err(StoreError::RootGone { generation: self.manifest.generation, key: root.0 });
                };
                if reach_of(got.tag) == TagReach::Indexes && follow_indexes {
                    for index_chunk in got.bytes.chunks_exact(32) {
                        self.count_reach_work();
                        let Ok(bytes) = <[u8; 32]>::try_from(index_chunk) else { continue };
                        self.count_reach_work();
                        sets_indexes.insert(bytes, ());
                        if followed.contains_key(&bytes) {
                            // Already followed by an unexpired indexed root in this view: both the
                            // index record and every key it lists are already live.
                            pending.remove(&bytes);
                            continue;
                        }
                        if let Some(id) = self.find_in(&[Namespace::LOCAL], &Key(ContentId(bytes)))
                            .and_then(|(at, _)| reused_id(at))
                        {
                            set_index_checks += 1;
                            // With complete coverage the final join subtracts both
                            // indexes and their leaves, without looking up each root.
                            if !certified && !other_followed_loaded {
                                if set_index_checks <= 32 {
                                    // Small delta edit: avoid building a 65k-entry hash map by
                                    // querying `other_roots` via per-root Sidecar + binary search.
                                    if self.index_in_live_roots(&bytes, &other_roots, trust_corrupt)? {
                                        self.count_reach_work();
                                        followed.insert(bytes, ());
                                        pending.remove(&bytes);
                                        continue;
                                    }
                                } else {
                                    self.collect_followed_indexes(&other_roots, &mut followed)?;
                                    other_followed_loaded = true;
                                }
                            }
                            if followed.contains_key(&bytes) {
                                pending.remove(&bytes);
                                continue;
                            }
                            self.count_reach_work();
                            pending.insert(bytes, id);
                        }
                        self.count_reach_work();
                        if checked_indexes.insert(bytes, ()).is_some() {
                            continue;
                        }
                        let index = ContentId(bytes);
                        let Some(held) = self.get_mapped_in(&[Namespace::LOCAL], &Key(index)) else {
                            return Err(StoreError::IndexGone { generation: self.manifest.generation, root: root.0, index });
                        };
                        if reach_of(held.tag) != TagReach::IndexKeys {
                            return Err(StoreError::NotAnIndex { root: root.0, key: index, tag: held.tag });
                        }
                        for key_chunk in held.bytes.chunks_exact(32) {
                            self.count_reach_work();
                            let Ok(key_bytes) = <[u8; 32]>::try_from(key_chunk) else { continue };
                            if prior_diff_keys.contains_key(&key_bytes) || prior_direct.contains_key(&key_bytes) {
                                continue;
                            }
                            if let Some(id) = self.find_in(&self.cfg.reads, &Key(ContentId(key_bytes))).and_then(|(at, _)| reused_id(at)) {
                                self.count_reach_work();
                                pending.insert(key_bytes, id);
                            }
                        }
                    }
                } else if reach_of(got.tag) == TagReach::RootKeys {
                    for key_chunk in got.bytes.chunks_exact(32) {
                        self.count_reach_work();
                        let Ok(bytes) = <[u8; 32]>::try_from(key_chunk) else { continue };
                        if prior_direct.contains_key(&bytes) || prior_diff_keys.contains_key(&bytes) {
                            continue;
                        }
                        if let Some(id) = self.find_in(&self.cfg.reads, &Key(ContentId(bytes))).and_then(|(at, _)| reused_id(at)) {
                            self.count_reach_work();
                            pending.insert(bytes, id);
                        }
                    }
                }
            }
            if pending.is_empty() {
                return Ok(out);
            }
            for &idx in prior_roots.iter() {
                self.count_reach_work();
                self.probe_live_root_par(idx, true, false, &sets_indexes, &mut visited_indexes, &mut pending, new_sidecars, par)?;
                if pending.is_empty() {
                    return Ok(out);
                }
            }
            // Probe caller-hinted replaced indexes FIRST (e.g., the 8-12 old base-shard page indexes
            // superseded by a reach delta update), strictly after verifying each hint is genuinely
            // listed in an unexpired live root so bad hints can never affect soundness.
            if follow_indexes && !self.replaced_index_hints.is_empty() {
                for hint in self.replaced_index_hints.iter() {
                    self.count_reach_work();
                    let raw = hint.0.0;
                    if visited_indexes.contains_key(&raw) {
                        continue;
                    }
                    let live = followed.contains_key(&raw)
                        || self.index_in_live_roots(&raw, &prior_roots, trust_corrupt)?
                        || (!certified && self.index_in_live_roots(&raw, &other_roots, trust_corrupt)?);
                    if !live {
                        continue;
                    }
                    self.count_reach_work();
                    visited_indexes.insert(raw, ());
                    pending.remove(&raw);
                    if let Some((idx_map, idx_entry)) = self.find_in(&[Namespace::LOCAL], hint)
                        .filter(|(_, entry)| reach_of(entry.tag) == TagReach::IndexKeys)
                        .and_then(|(at, entry)| self.maps.get(at).map(|map| (map, entry)))
                    {
                        for key_chunk in idx_map.payload(&idx_entry).chunks_exact(32) {
                            self.count_reach_work();
                            let Ok(key_raw) = <[u8; 32]>::try_from(key_chunk) else { continue };
                            pending.remove(&key_raw);
                        }
                    }
                    if pending.is_empty() {
                        return Ok(out);
                    }
                }
            }
            if certified {
                let replacements = self.witness_replacements(edits.iter(), now_ns);
                let mut claims = Map::<usize, Vec<[u8; 32], &A>, FixedState, &A>::new(MapOpts {
                    hasher: FixedState, alloc: &self.alloc, capacity: None,
                });
                for key in pending.keys() {
                    self.count_reach_work();
                    #[cfg(test)]
                    {
                        let (lookups, fallback) = self.reverse_probes.get();
                        self.reverse_probes.set((lookups + 1, fallback));
                    }
                    if let Some(idx) = self.candidate_root(key, &replacements, now_ns) {
                        self.count_reach_work();
                        claims.entry(idx).or_insert_with(|| Vec::new_in(&self.alloc)).push(*key);
                    }
                }
                for (&idx, keys) in claims.iter() {
                    self.count_reach_work();
                    // Isolate each witness. Another root proving a key must
                    // not mask a forged posting in this frame.
                    let mut unchecked = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: Some(keys.len()) });
                    let mut visited = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: None });
                    for key in keys.iter() {
                        self.count_reach_work();
                        unchecked.insert(*key, 0);
                    }
                    self.probe_live_root_par(idx, false, false, &sets_indexes, &mut visited, &mut unchecked, new_sidecars, par)?;
                    if !unchecked.is_empty() {
                        // This frame cannot certify the query. Bypass all
                        // filters and conservatively touch any unresolved key.
                        for (i, root) in self.manifest.roots.iter().enumerate() {
                            self.count_reach_work();
                            if root.live_at(now_ns) {
                                #[cfg(test)]
                                {
                                    let (lookups, fallback) = self.reverse_probes.get();
                                    self.reverse_probes.set((lookups, fallback + 1));
                                }
                                self.probe_live_root_par(i, false, false, &sets_indexes, &mut visited_indexes, &mut pending, new_sidecars, par)?;
                                if pending.is_empty() {
                                    return Ok(out);
                                }
                            }
                        }
                        break;
                    }
                    for key in keys.iter() {
                        self.count_reach_work();
                        pending.remove(key);
                    }
                }
            }
            // Probe `other_roots`: check roots with a verified Sidecar match (or non-indexed roots)
            // first, skipping sidecar-disjoint shards in O(1); then lazily scan & sidecar-index any
            // remaining unfiltered large shards.
            let mut unfiltered = CapVec::<usize>::new();
            for &idx in other_roots.iter() {
                self.count_reach_work();
                let Some(root) = self.manifest.roots.get(idx) else { continue };
                let sidecar_id = self.sidecar.root_digest(&root.key);
                #[cfg(test)]
                {
                    let (lookups, fallback) = self.reverse_probes.get();
                    self.reverse_probes.set((lookups, fallback + 1));
                }
                match self.sidecar.may_contain_any_digest(&sidecar_id, pending.keys(), trust_corrupt) {
                    Some(false) => continue,
                    Some(true) => {
                        self.probe_live_root_par(idx, false, false, &sets_indexes, &mut visited_indexes, &mut pending, new_sidecars, par)?;
                        if pending.is_empty() {
                            return Ok(out);
                        }
                    }
                    None => unfiltered.push(idx),
                }
            }
            // Probe small / non-indexed unfiltered roots (e.g. `.answer` roots) before large unfiltered
            // indexed shards so cross-worktree commits find shared answer records without scanning
            // unfiltered 512-page shards first.
            let mut large_unfiltered = CapVec::<usize>::new();
            for &idx in unfiltered.iter() {
                self.count_reach_work();
                let Some(root) = self.manifest.roots.get(idx) else { continue };
                let is_large_indexed = self
                    .find_in(&[Namespace::LOCAL], &Key(root.key))
                    .is_some_and(|(_, entry)| reach_of(entry.tag) == TagReach::Indexes && entry.len.widen_to::<usize>() >= Self::ROOT_SIDECAR_MIN_INDEXES * 32);
                if is_large_indexed {
                    large_unfiltered.push(idx);
                } else {
                    self.probe_live_root_par(idx, false, false, &sets_indexes, &mut visited_indexes, &mut pending, new_sidecars, par)?;
                    if pending.is_empty() {
                        return Ok(out);
                    }
                }
            }
            for &idx in large_unfiltered.iter() {
                self.count_reach_work();
                self.probe_live_root_par(idx, false, true, &sets_indexes, &mut visited_indexes, &mut pending, new_sidecars, par)?;
                if pending.is_empty() {
                    return Ok(out);
                }
            }
            out.reserve(pending.len());
            for (raw, seg_id) in pending.iter() {
                self.count_reach_work();
                out.push((*seg_id, ContentId(*raw)));
            }
            out.sort_unstable();
            out.dedup();
            Ok(out)
        }
    }

    fn live_of(&self, seg: &Segment, owner: &Map<[u8; 32], u32, BuildKeyHasher, Kept>) -> (u64, u64) {
        let Some(&at) = self.by_id.get(&seg.id) else { return (seg.file_len(), seg.file_len()) };
        let Some(mapped) = self.maps.get(at) else { return (seg.file_len(), seg.file_len()) };
        let run = mapped.run();
        let (mut live, mut all) = (0u64, 0u64);
        let entry_overhead = ENTRY.widen_to::<u64>();
        let mut off = 0usize;
        while let Some(chunk) = run.get(off..off.saturating_add(ENTRY)) {
            off = off.saturating_add(ENTRY);
            let entry = Entry::read(chunk);
            let bytes = aligned(u64::from(entry.len)).saturating_add(entry_overhead);
            all = all.saturating_add(bytes);
            if owner.contains_key(&entry.key.0) {
                let newest = !ReservedTag::Pointer.is(entry.tag) || self.newest_mapped(seg.namespace, &Key(entry.key)).is_some_and(|(it, _)| it == at);
                if newest {
                    live = live.saturating_add(bytes);
                }
            }
        }
        (live, all)
    }

    /// Rechecks the keys and indexes of edited roots against the current on-disk manifest and
    /// this commit's segments. Returns live segments to touch and retired keys to carry forward.
    fn recheck_roots_against_manifest(
        &self,
        edits: &[RootEdit],
        segs: &[ReadySegment],
        m: &Manifest,
        live: &LiveRoots<'_, A>,
        restore_relied: bool,
        touches: &mut CapVec<u64>,
        carry: &mut CapVec<(u64, ContentId)>,
        scratch: blaze_own::Alloc<'_>,
    ) -> Result<(), StoreError> {
        with (alloc = scratch) {
            let mut present = CapVec::with_capacity(m.segments.len().saturating_add(segs.len()));
            present.extend_from_iter(m.segments.iter().filter(|it| it.local).map(|it| (it.id, it.digest)));
            present.extend_from_iter(segs.iter().map(|it| (it.seg.id, it.seg.digest)));
            present.sort_unstable();
            present.dedup();
            let mut seen_indexes: Map<[u8; 32], (), BuildKeyHasher, &A> = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: None });
            let reads: &[Namespace] = &self.cfg.reads;
            // Only the planted missed-commit control consults pending records here.
            // Index readable held, sealed and staged keys once for all edited roots.
            #[cfg(test)]
            let mut pending: Map<[u8; 32], (), BuildKeyHasher, &A> = Map::new(MapOpts {
                hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: None,
            });
            #[cfg(test)]
            if self.plant() == Plant::RecheckIgnoresCommitKeys {
                let mut readable: Map<u64, (), BuildKeyHasher, &A> = Map::new(MapOpts {
                    hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: Some(reads.len()),
                });
                for space in reads {
                    readable.insert(space.0, ());
                }
                for held in self.held.iter().chain(self.sealed.iter()) {
                    if readable.contains_key(&held.batch.namespace.0) {
                        for key in held.at.keys() {
                            pending.insert(key.0.0, ());
                        }
                    }
                }
                for staged in self.staged_segments.iter() {
                    if readable.contains_key(&staged.seg.namespace.0) {
                        for raw in self.maps.get(staged.map_idx).ok_or(StoreError::Unfinished { what: "missing staged mapping" })?.run().chunks_exact(ENTRY) {
                            pending.insert(Entry::read(raw).key.0, ());
                        }
                    }
                }
            }
            // Carry-probe mappings are in by_id before the flip installs the manifest they belong to.
            // The ordinary probe order still walks self.manifest.
            let probe_current = |spaces: &[Namespace], key: &Key| {
                m.segments.iter().rev()
                    .filter(|seg| seg.local && spaces.contains(&seg.namespace))
                    .filter_map(|seg| self.by_id.get(&seg.id).copied().filter(|&at| self.maps.get(at).is_some_and(|map| map.seg().digest == seg.digest)))
                    .find_map(|at| self.probe(at, key))
            };
            let read_local = |key: &Key| {
                self.get_mapped_in(&[Namespace::LOCAL], key).or_else(|| {
                    let (at, entry) = probe_current(&[Namespace::LOCAL], key)?;
                    let mapped = self.maps.get(at)?;
                    Some(Got { tag: entry.tag, namespace: Namespace::LOCAL, bytes: mapped.payload(&entry) })
                })
            };
            for edit in edits {
                self.count_reach_work();
                let root = match edit {
                    RootEdit::Set { key, renew_only: false, .. } => *key,
                    RootEdit::Set { name, key, renew_only: true, must_match_key, .. }
                    | RootEdit::EnsureFresh { name, key, must_match_key, .. } => {
                        if !restore_relied || !relied_needs_restore(live.get(name.as_str()).copied(), *key, *must_match_key) {
                            continue;
                        }
                        *key
                    }
                    RootEdit::Unset(_) | RootEdit::Access { .. } | RootEdit::Lease { .. } | RootEdit::Release => continue,
                };
                let mut check = |spaces: &[Namespace], k: ContentId| -> Result<(), StoreError> {
                    if spaces.iter().any(|&ns| self.committed_in_commit.binary_search(&(ns, k)).is_ok()) {
                        return Ok(());
                    }
                    #[cfg(test)]
                    if pending.contains_key(&k.0) {
                        return Ok(());
                    }
                    let found = self.find_in(spaces, &Key(k)).or_else(|| probe_current(spaces, &Key(k)));
                    if let Some(map) = found.and_then(|(at, _)| self.maps.get(at)) {
                        let seg_id = map.seg().id;
                        if present.binary_search(&(seg_id, map.seg().digest)).is_err() {
                            // Probe for a surviving copy before requiring write access for carry.
                            with (alloc = scratch) { carry.push((seg_id, k)); }
                        } else {
                            with (alloc = scratch) { touches.push(seg_id); }
                        }
                    } else {
                        #[cfg(test)]
                        if self.plant() == Plant::RecheckAllowsMissingLeaf && self.dropped.is_empty() {
                            return Ok(());
                        }
                        // A concurrent root edit can invalidate reuse without dropping a segment.
                        // Refuse the missing key even when there is no dropped segment to report.
                        return Err(StoreError::SweptUnder {
                            key: k,
                            rounds: self.carry_rounds,
                            why: CarryStop::Missing,
                        });
                    }
                    Ok(())
                };
                // A public leaf with the same key cannot replace the local record that
                // the root walker opens. Apply the same namespace constraint to carries.
                let local = &[Namespace::LOCAL];
                check(local, root.0)?;
                let Some(got) = read_local(&root) else {
                    return Err(StoreError::RootGone { generation: m.generation, key: root.0 });
                };
                let reach = reach_of(got.tag);
                if !matches!(reach, TagReach::RootKeys | TagReach::Indexes) {
                    continue;
                }
                let children: &[Namespace] = if reach == TagReach::Indexes { local } else { reads };
                for chunk in got.bytes.chunks_exact(32) {
                    self.count_reach_work();
                    let Ok(bytes) = <[u8; 32]>::try_from(chunk) else { continue };
                    check(children, ContentId(bytes))?;
                }
                if reach != TagReach::Indexes || self.plant() == Plant::IndexNotFollowed {
                    continue;
                }
                for chunk in got.bytes.chunks_exact(32) {
                    self.count_reach_work();
                    let Ok(bytes) = <[u8; 32]>::try_from(chunk) else { continue };
                    self.count_reach_work();
                    if seen_indexes.insert(bytes, ()).is_some() {
                        continue;
                    }
                    let index = ContentId(bytes);
                    let Some(held) = read_local(&Key(index)) else {
                        return Err(StoreError::IndexGone { generation: m.generation, root: root.0, index });
                    };
                    if reach_of(held.tag) != TagReach::IndexKeys {
                        return Err(StoreError::NotAnIndex { root: root.0, key: index, tag: held.tag });
                    }
                    for key_chunk in held.bytes.chunks_exact(32) {
                        self.count_reach_work();
                        let Ok(key_bytes) = <[u8; 32]>::try_from(key_chunk) else { continue };
                        check(reads, ContentId(key_bytes))?;
                    }
                }
            }
            touches.sort_unstable();
            touches.dedup();
            carry.sort_unstable();
            carry.dedup();
            Ok(())
        }
    }

    /// Roots and indexes are local records. The cap planner also needs sizes of
    /// reachable leaves, which can resolve in any read namespace.
    pub(super) fn map_compact_reach(&mut self, now_ns: u64, sizes: bool, effects: &mut EffectList) -> Result<bool, StoreError> {
        if self.eager || self.manifest.roots.is_empty() {
            return Ok(false);
        }
        let map_now = now_ns.max(self.now_ns);
        let arena = Erased::new(self.alloc.clone());
        let scratch = arena.handle();
        with (alloc = scratch) {
            let mut keys = CapVec::new();
            keys.extend_from_iter(self.manifest.roots.iter().filter(|root| root.live_at(now_ns)).map(|root| (Namespace::LOCAL, root.key.0)));
            keys.sort_unstable();
            keys.dedup();
            if self.map_matching_keys_par(keys.as_slice(), map_now, &Serial, effects)? {
                return Ok(true);
            }
            if self.plant() != Plant::IndexNotFollowed {
                keys.clear();
                for root in self.manifest.roots.iter().filter(|root| root.live_at(now_ns)) {
                    let index = self.find_in(&[Namespace::LOCAL], &Key(root.key))
                        .filter(|(_, entry)| reach_of(entry.tag) == TagReach::Indexes);
                    if let Some((at, entry)) = index {
                        let (chunks, _) = crate::byte_rows::<32>(self.maps.get(at).ok_or(StoreError::Unfinished { what: "missing root mapping" })?.payload(&entry));
                        keys.extend_from_iter(chunks.iter().map(|&key| (Namespace::LOCAL, key)));
                    }
                }
                keys.sort_unstable();
                keys.dedup();
                if self.map_matching_keys_par(keys.as_slice(), map_now, &Serial, effects)? {
                    return Ok(true);
                }
            }
            if sizes {
                self.ensure_reach(now_ns, false)?;
                if let Some(cache) = self.reach_cache.as_ref().filter(|cache| !cache.sized) {
                    keys.clear();
                    for space in &self.cfg.reads {
                        keys.extend_from_iter(cache.owner.iter().filter(|(_, slot)| **slot & SIZED_BIT == 0).map(|(key, _)| (*space, *key)));
                    }
                    keys.sort_unstable();
                    keys.dedup();
                    if self.map_matching_keys_par(keys.as_slice(), map_now, &Serial, effects)? {
                        return Ok(true);
                    }
                    self.ensure_reach(now_ns, true)?;
                }
            }
            Ok(false)
        }
    }

    fn map_compact_rows(&mut self, rows: &[usize], now_ns: u64, effects: &mut EffectList) -> Result<bool, StoreError> {
        let arena = Erased::new(self.alloc.clone());
        let scratch = arena.handle();
        with (alloc = scratch) {
            let mut work = CapVec::new();
            let mut sealed = 0usize;
            let mut checked = false;
            for &row in rows {
                let seg = *self.manifest.segments.get(row).ok_or(StoreError::Unfinished { what: "missing compaction row" })?;
                if self.by_id.contains_key(&seg.id) || self.dropped.contains(&seg.id) {
                    continue;
                }
                if self.unchecked.contains_key(&seg.id) {
                    self.check_parked(seg.id);
                    checked = true;
                    continue;
                }
                if !self.session_pinned && now_ns.max(self.now_ns).saturating_sub(self.opened_ns) > GRACE_NS {
                    return Err(StoreError::Lost {
                        segment: seg.id,
                        generation: self.manifest.generation,
                        what: "the compaction first mapped it past the grace period of its open generation",
                    });
                }
                if self.boot.proof(&seg) == ProofKind::Sealed {
                    sealed += 1;
                }
                work.push((row, seg.id));
            }
            if checked {
                self.order_view();
            }
            if work.is_empty() {
                return Ok(false);
            }
            self.map_requests.reserve(work.len())?;
            self.reserve_maps(work.len(), sealed, effects);
            for &(row, id) in work.iter() {
                self.queue_map(row, id, effects);
            }
            self.await_maps(Then::Targeted);
            Ok(true)
        }
    }

    /// A newer pointer may lie outside the selected rows, including in a different
    /// temperature stream. Sidecar-probe these mutable names before positioning the copy.
    fn map_compact_pointers(&mut self, candidates: &[Segment], now_ns: u64, effects: &mut EffectList) -> Result<bool, StoreError> {
        let arena = Erased::new(self.alloc.clone());
        let scratch = arena.handle();
        with (alloc = scratch) {
            let mut keys = CapVec::new();
            for seg in candidates {
                let Some(&at) = self.by_id.get(&seg.id) else { continue };
                for raw in self.maps.get(at).ok_or(StoreError::Unfinished { what: "missing pointer mapping" })?.run().chunks_exact(ENTRY) {
                    let entry = Entry::read(raw);
                    if ReservedTag::Pointer.is(entry.tag) {
                        keys.push((seg.namespace, entry.key.0));
                    }
                }
            }
            keys.sort_unstable();
            keys.dedup();
            self.map_matching_keys_par(keys.as_slice(), now_ns.max(self.now_ns), &Serial, effects)
        }
    }

    /// File IDs already accounted for by the manifest, sorted once per directory listing.
    fn known_files(&self) -> CapVec<(u64, bool)> using alloc: blaze_own::Alloc<'_> {
        let mut files = CapVec::new();
        files.extend_from_iter(self.manifest.segments.iter().map(|seg| (seg.id, false)));
        files.extend_from_iter(self.manifest.retired.iter().map(|row| (row.id, row.log)));
        if let Some(slot) = self.slot {
            files.push((slot.log, true));
        }
        files.sort_unstable();
        files
    }

    fn listed_compact(&mut self, listed: Vec<(FileName, blaze_core::Meta)>, now_ns: u64, effects: &mut Vec<Effect>) {
        let mut orphans = self.alloc_vec();
        let scratch = Erased::new(&self.alloc);
        with alloc = scratch.handle() {
            let known = self.known_files();
            for (name, meta) in &listed {
                let leaf = name.as_str().rsplit('/').next().unwrap_or(name.as_str());
                if let Some((pid, nonce, _)) = parse_staged_segment(leaf) {
                    if !meta.dir && nonce != self.cfg.nonce {
                        let owner = match pid {
                            0 => PidLiveness::Unknown,
                            pid if pid == self.pid => PidLiveness::Alive,
                            pid => self.staged_owner_check.check_pid(pid),
                        };
                        // Age cannot prove that a producer has stopped. Removing its
                        // private inode before Sync can recreate an empty file.
                        if owner == PidLiveness::Dead {
                            effects.push(Effect::Remove { file: name.share(), tag: self.tag(SIDECAR_CLEANUP, 0) });
                        }
                    }
                    continue;
                }
                if parse_sidecar_temp(leaf) {
                    // A staged file can belong to a live writer. Give it the same grace as
                    // retired objects, and also keep it while any live external session pins it.
                    let deadline = meta.modified_ns.saturating_add(GRACE_NS);
                    let held_by_session = self.external_reader_since.is_some_and(|opened| opened < deadline);
                    if !meta.dir && deadline <= now_ns && !held_by_session {
                        effects.push(Effect::Remove { file: name.share(), tag: self.tag(SIDECAR_CLEANUP, 0) });
                    }
                    continue;
                }
                let Some((id, log)) = parse_leaf(leaf) else { continue };
                if known.binary_search(&(id, log)).is_err() && (log || !self.by_id.contains_key(&id)) {
                    orphans.push((id, log));
                }
            }
        }
        let expired = self.has_unlinkable_retired(now_ns);
        // On standalone compaction (`!self.fold_asked`), unlink expired retired files in a fast,
        // zero-conflict metadata-only slice FIRST so disk space is reclaimed in <1 ms and never
        // starved by a concurrent foreground commit conflicting with a segment copy slice.
        if expired && !self.fold_asked && self.plant() != Plant::MixRetiredWithCopy {
            let stats = Sliced { orphans: orphans.len().saturate::<u32>(), ..Sliced::default() };
            let empty_ids = self.alloc_vec();
            self.slice_ready(None, empty_ids, orphans, None, SliceMode::Lossless, stats, effects);
            return;
        }
        let storage = Erased::new(self.alloc.clone());
        with (alloc = storage.handle()) {
            self.plan_compact(CompactWork { orphans, now_ns }, effects);
        }
    }

    fn plan_compact(&mut self, work: CompactWork<A>, effects: &mut EffectList) using alloc: blaze_own::Alloc<'_> {
        let now_ns = work.now_ns;
        let expired = self.has_unlinkable_retired(now_ns);
        let over = self.over_budget();
        match self.map_compact_reach(now_ns, over, effects) {
            Ok(true) => {
                self.planning_compact = Some(work);
                return;
            }
            Ok(false) => {}
            Err(why) => return self.stop(why),
        }
        let evict = if !self.manifest.roots.is_empty() {
            if let Err(why) = self.ensure_reach(now_ns, over) {
                return self.stop(why);
            }
            self.reach_cache.as_ref().and_then(|cache| self.evict_from_reach(cache).2)
        } else {
            None
        };
        // Make root eviction durable before planning any destructive copy. The next slice
        // traces the resulting manifest, so even a crash between slices can only leave extra
        // data, and the eviction ranking is never used as the authorization to delete bytes.
        if let Some(evict) = evict {
            let stats = Sliced { orphans: work.orphans.len().saturate::<u32>(), more: true, ..Sliced::default() };
            let empty_ids = self.alloc_vec();
            self.slice_ready(None, empty_ids, work.orphans, Some(evict), SliceMode::Lossless, stats, effects);
            return;
        }
        let foreign_roots = self.has_foreign_live_root(now_ns);
        let over_or_evict = over;
        let was_lost = self.dropped.len();
        if !self.eager && !foreign_roots && self.cfg.liveness == Liveness::Reached {
            let mut rows = CapVec::new();
            rows.extend_from_iter(self.sweep_candidates(now_ns, over_or_evict)
                .filter(|(_, seg)| seg.temperature == format::Temperature::Hot)
                .map(|(row, _)| row));
            match self.map_compact_rows(&rows, now_ns, effects) {
                Ok(true) => {
                    self.planning_compact = Some(work);
                    return;
                }
                Ok(false) => {}
                Err(why) => return self.stop(why),
            }
            let (chosen, merged) = match self.plan_reached(now_ns, over_or_evict) {
                Ok(plan) => plan,
                Err(why) => return self.stop(why),
            };
            // A merge has exact candidates already. A dead hot run wins before it,
            // without needing the remaining warm/cold sweep candidates.
            if !chosen.first().is_some_and(|seg| merged || seg.temperature == format::Temperature::Hot) {
                rows.clear();
                rows.extend_from_iter(self.sweep_candidates(now_ns, over_or_evict).map(|(row, _)| row));
                match self.map_compact_rows(&rows, now_ns, effects) {
                    Ok(true) => {
                        self.planning_compact = Some(work);
                        return;
                    }
                    Ok(false) => {}
                    Err(why) => return self.stop(why),
                }
            }
            if was_lost != self.dropped.len() {
                self.plan_compact(work, effects);
                return;
            }
        }
        // The candidates, whether the copy prunes, and whether it is the tiered merge.
        // Under `Liveness::Reached`, tiered merges (`merged == true`) protect `young` segments
        // (`WINDOW = 16`) when under budget: if every candidate is young or leased, the merge is
        // completely lossless (`Keep::All`), and mixed merges keep young candidates intact while
        // still pruning old (`>= WINDOW`) candidates. When any live root has a foreign/unknown
        // tag (`foreign_roots`), pruning is disabled altogether so records reachable from another
        // blaze version's root format are never deleted.
        let (candidates, prune, merged) = match self.cfg.liveness {
            Liveness::Everything => {
                if foreign_roots {
                    (self.plan_tiered(), false, true)
                } else {
                    let (it, prune) = self.plan();
                    (it, prune, !prune)
                }
            }
            Liveness::Reached => {
                let (it, merged) = match self.plan_reached(now_ns, over_or_evict) {
                    Ok(plan) => plan,
                    Err(why) => return self.stop(why),
                };
                let prune = if foreign_roots {
                    false
                } else if merged {
                    // Tiered merges consolidate segment count losslessly (`SliceMode::Lossless`) so
                    // background compaction never aborts on concurrent foreground root updates or
                    // segment `.touched` bumps (livelock prevention), while keeping young and leased
                    // records intact. Dead bytes are reclaimed cleanly by sweep slices (`merged == false`).
                    match self.plant() {
                        Plant::ReachedIgnoresYoung => true,
                        Plant::TieredMergePrunesAndAbortsOnTouch => {
                            let protect_young_merge = !over_or_evict;
                            let current = self.manifest.generation;
                            if protect_young_merge {
                                let leased_since = self.leased_since(now_ns);
                                it.iter().any(|seg| seg.generation.saturating_add(WINDOW) <= current && self.sweepable(seg, leased_since))
                            } else {
                                true
                            }
                        }
                        #[cfg(test)]
                        Plant::ReachSkipsIndexLeaf(..) | Plant::RecheckAllowsMissingLeaf | Plant::PullIgnoresBroken => false,
                        Plant::None | Plant::SkipDataSync | Plant::FlipBeforeSync | Plant::IndexOffByOne
                        | Plant::Unpadded | Plant::StaleBase | Plant::TrustBoot | Plant::ForgetCheck
                        | Plant::IgnoresNamespace | Plant::ClearMarkAtOnce | Plant::SealBeforeBarrier
                        | Plant::ScrubMarkedEarly | Plant::SkipDirSync | Plant::AppendToLostLog | Plant::TrustsUnchecked
                        | Plant::MapsAllAtOpen | Plant::PointerOldest | Plant::ReachSkipsRoot | Plant::UnlinkEarly
                        | Plant::LeaseNeverExpires | Plant::SliceFlipsAlone | Plant::CarrySkipped
                        | Plant::IndexNotFollowed | Plant::MergeFlipsBeforeSync | Plant::MergeWholeBatch
                        | Plant::MergeWholeIndex | Plant::SweepBeforeMerge | Plant::CleanupOneSlice
                        | Plant::KeepsHoledRoot | Plant::LruEvictsNewest | Plant::RootLru | Plant::LruEvictsTouched
                        | Plant::LruEvictsToolchainFirst | Plant::FateSplit | Plant::TrustsCorruptSidecar
                        | Plant::CommitWholeWindow | Plant::SweepCappedByPayload | Plant::MixRetiredWithCopy
                        | Plant::ForegroundFoldsAtBgThreshold | Plant::CommitMapsAll | Plant::IgnoreDeadPid
                        | Plant::ReapLivePid | Plant::ReapOtherBootPid | Plant::CommitTooSlowBlind
                        | Plant::CommitSkipsUnlinkGuard | Plant::CompactSkipsRootsCheck | Plant::StalePriorRootsInReused
                        | Plant::AlreadyNamedResurrects | Plant::DirectCanonicalWrite | Plant::UnsyncedRenameSkipsBarrier
                        | Plant::RenewDropsEvictedRoot | Plant::GcIgnoresForeignRoot | Plant::HoledRootsSplitFate
                        | Plant::RenewClobbersNewerRoot | Plant::SkipCarryProbe | Plant::CommitNoSplit
                        | Plant::PoisonOnDanglingRoot | Plant::RecheckIgnoresCommitKeys
                        | Plant::PhaseCommitDropsReliedReads => false,
                    }
                } else {
                    true
                };
                (it, prune, merged)
            }
        };
        if !self.eager {
            let mut rows = CapVec::new();
            let mut candidate_ids = CapVec::with_capacity(candidates.len());
            candidate_ids.extend_from_iter(candidates.iter().map(|seg| seg.id));
            candidate_ids.sort_unstable();
            let within_grace = now_ns.max(self.now_ns).saturating_sub(self.opened_ns) <= GRACE_NS;
            rows.extend_from_iter(self.manifest.segments.iter().enumerate()
                .filter(|(_, row)| {
                    candidate_ids.binary_search(&row.id).is_ok()
                        || (within_grace && row.local && self.missing_sidecar_record(row))
                })
                .map(|(row, _)| row));
            let was_lost = self.dropped.len();
            let unknown = candidates.iter().any(|seg| !self.by_id.contains_key(&seg.id));
            let mapped = self.map_compact_rows(&rows, now_ns, effects)
                .and_then(|pending| {
                    if pending || was_lost != self.dropped.len() {
                        Ok(pending)
                    } else {
                        self.map_compact_pointers(&candidates, now_ns, effects)
                    }
                });
            match mapped {
                Ok(true) => {
                    self.planning_compact = Some(work);
                    return;
                }
                Ok(false) if was_lost != self.dropped.len() || (unknown && candidates.iter().any(|seg| self.extent_stream(seg))) => {
                    self.plan_compact(work, effects);
                    return;
                }
                Ok(false) => {}
                Err(why) => return self.stop(why),
            }
        }
        let orphans = work.orphans;
        let mode = if prune { SliceMode::Pruned { plan_now_ns: now_ns } } else { SliceMode::Lossless };
        let mut stats = Sliced { orphans: orphans.len().saturate::<u32>(), merged, ..Sliced::default() };
        let expired_roots = self.has_expired_roots(now_ns);
        if candidates.is_empty() {
            if orphans.is_empty() && !expired && !expired_roots && !self.pending_stamps() {
                self.sidecar.drain_corrupt(|id| self.by_id.contains_key(&id));
                if !self.sidecar.has_missing() && !self.sidecar.has_torn_tail()
                    && !self.sidecar.needs_compact(0, false)
                {
                    self.fold_asked = false;
                    self.sliced = Some(stats);
                    self.enter_ready();
                    return;
                }
            }
            let empty_ids = self.alloc_vec();
            self.slice_ready(None, empty_ids, orphans, None, SliceMode::Lossless, stats, effects);
            return;
        }
        let protect_young = match self.cfg.liveness {
            Liveness::Everything => true,
            Liveness::Reached => merged && !over_or_evict && self.plant() != Plant::ReachedIgnoresYoung,
        };
        let copied = self.copy_live(&candidates, prune, protect_young, now_ns, &mut stats);
        let (out, ids) = match copied {
            Ok(it) => it,
            Err(why) => return self.stop(why),
        };
        if out.count == 0 {
            self.slice_ready(None, ids, orphans, None, mode, stats, effects);
            return;
        }
        stats.bytes_out = out.index_at + u64::from(out.count) * ENTRY.widen_to::<u64>() + FOOTER.widen_to::<u64>();
        self.orphans_for_compact = orphans;
        self.stream_segment(out, Why::Compact { candidates: ids, mode, stats }, effects);
    }

    /// A slice's change is ready: parked for the next commit's flip when
    /// [`Plain::fold_slice`] asked it, else flipped on its own ([`Plain::compact`]).
    fn slice_ready(
        &mut self,
        copy: Option<(Segment, Option<FileName>)>,
        candidates: Vec<u64, A>,
        orphans: Vec<(u64, bool), A>,
        evict: Option<EvictPlan<A>>,
        mode: SliceMode,
        stats: Sliced,
        effects: &mut Vec<Effect>,
    ) {
        let (seg, staged) = match copy {
            Some((seg, staged)) => (Some(seg), staged),
            None => (None, None),
        };
        if core::mem::take(&mut self.fold_asked) {
            self.folding = Some(Folded { seg, staged, candidates, orphans, evict, mode, stats });
            self.enter_ready();
            return;
        }
        self.start_flip(Change::Compact { seg, staged, candidates, orphans, evict, mode, stats }, effects);
    }

    /// What of `candidates` a slice keeps, as its copy's k-way merge ([`Merge`]) over their
    /// mapped sorted runs. Save only each surviving entry's location so the payload and index
    /// writes need no further merge. Check the output size before creating the temporary file.
    /// Return the
    /// candidates it replaces (a published one only when it holds nothing live: it is let go
    /// of whole, or kept whole, never rewritten).
    fn copy_live(&mut self, candidates: &[Segment], prune: bool, protect_young: bool, now_ns: u64, stats: &mut Sliced) -> Result<(Copied<A>, Vec<u64, A>), StoreError> {
        let keep = if !prune {
            Keep::All
        } else {
            self.ensure_reach(now_ns, false)?;
            let cache = self.reach_cache.as_ref().ok_or(StoreError::Unfinished { what: "tracing live records for compaction" })?;
            let owner = cache.owner.share();
            match self.cfg.liveness {
                Liveness::Everything => Keep::Rooted(owner),
                Liveness::Reached => Keep::Reached(owner),
            }
        };
        let current = self.manifest.generation;
        let holds_live = |seg: &Segment| -> bool {
            if matches!(keep, Keep::All) {
                return true;
            }
            let Some(&at) = self.by_id.get(&seg.id) else { return true };
            let Some(mapped) = self.maps.get(at).filter(|map| map.seg().digest == seg.digest) else { return true };
            let run = mapped.run();
            let seg_count = run.len() / ENTRY;
            let young = protect_young && seg.generation.saturating_add(WINDOW) > current;
            (0..seg_count).any(|i| keep.keeps(&format::key_at(run, i), young, false))
        };
        let storage = Erased::new(self.alloc.clone());
        let (locations, extents, namespace, temperature, count, index_at, ids) = with (alloc = storage.handle()) {
            let mut kept_candidates = CapVec::with_capacity(candidates.len());
            let extent_stream = candidates.first().is_some_and(|seg| self.extent_stream(seg));
            let mut estimate = 0u64;
            for &seg in candidates {
                if (seg.published && holds_live(&seg)) || self.extent_stream(&seg) != extent_stream {
                    continue;
                }
                if extent_stream {
                    estimate = estimate.saturating_add(self.merge_len(&seg));
                    let n = kept_candidates.len().widen_to::<u64>() + 1;
                    if n > 1 && Tiers::estimate(estimate, n) > self.tiers().segment_most() {
                        break;
                    }
                }
                kept_candidates.push(seg);
            }
            let candidates = kept_candidates.as_slice();
            let namespace = candidates.first().map_or(Namespace::LOCAL, |it| it.namespace);
            let temperature = candidates.first().map_or(format::Temperature::Warm, |it| it.temperature);
            let mut cursors = CapVec::with_capacity(candidates.len());
            let leased_since = self.leased_since(now_ns);
            for seg in candidates {
                stats.bytes_in = stats.bytes_in.saturating_add(seg.file_len());
                if seg.published {
                    stats.dropped += u64::from(seg.count);
                    continue;
                }
                let Some(map_idx) = self.by_id.get(&seg.id).copied().filter(|&at| {
                    let Some(map) = self.maps.get(at) else { return false };
                    let mapped = map.seg();
                    mapped.digest == seg.digest && mapped.count == seg.count && mapped.index_at == seg.index_at
                }) else {
                    return Err(StoreError::Lost {
                        segment: seg.id,
                        generation: self.manifest.generation,
                        what: "the compaction candidate has no checked mapping",
                    });
                };
                let map_idx = u32::from_usize(map_idx).ok_or(StoreError::Lost {
                    segment: seg.id,
                    generation: current,
                    what: "the compaction candidate's mapping exceeds the merge cursor range",
                })?;
                let leased = self.cfg.liveness == Liveness::Reached && leased_since.is_some_and(|since| seg.generation >= since);
                let young = protect_young && seg.generation.saturating_add(WINDOW) > current;
                cursors.push(Cursor { map: map_idx, next: 0, young, leased });
            }
            let heap = CapVec::with_capacity(cursors.len());
            let mut merge = Merge { keep, namespace, cursors, heap, last: None, dropped: 0 };
            if !merge.cursors.is_empty() {
                stats.merge_passes += 1;
                merge.start(&self.maps)?;
            }
            let (mut count, mut index_at) = (0u32, HEADER.widen_to::<u64>());
            let mut locations = CapVec::new();
            let mut extents = CapVec::new();
            let most = self.tiers().segment_most();
            while let Some((location, entry)) = merge.next(self)? {
                let mapped = self.maps.get(location.map.widen_to::<usize>()).ok_or(StoreError::Unfinished { what: "missing merge mapping" })?;
                if !extent_stream && extent_entry(mapped, entry) {
                    return Err(StoreError::Lost {
                        segment: mapped.seg().id, generation: current, what: "mixed extent stream during compaction",
                    });
                }
                if extent_stream {
                    let loc = mapped.checked_extent_location(entry).ok_or_else(|| StoreError::Lost {
                        segment: mapped.seg().id, generation: current, what: "malformed extent stream during compaction",
                    })?;
                    let key = Key(entry.key);
                    let known = self.extents.lookup(&self.manifest, key).is_some_and(|(_, hit)| hit.loc == loc);
                    let Ok(start) = usize::try_from(loc.payload_at) else {
                        return Err(StoreError::Lost { segment: mapped.seg().id, generation: current, what: "extent payload offset exceeds address space" });
                    };
                    let Ok(len) = usize::try_from(loc.payload_len) else {
                        return Err(StoreError::Lost { segment: mapped.seg().id, generation: current, what: "extent payload length exceeds address space" });
                    };
                    if !known && !mapped.bytes().get(start..)
                        .and_then(|bytes| bytes.get(..len))
                        .is_some_and(|bytes| loc.spec.extent.matches_bytes(bytes))
                    {
                        return Err(StoreError::Lost {
                            segment: mapped.seg().id, generation: current, what: "extent payload mismatch during compaction",
                        });
                    }
                    extents.push((key, loc));
                }
                // Where the stream will place it: the payloads end to end from [`HEADER`] in key
                // order, each at a multiple of [`ALIGN`].
                // The second survivor turns the first singleton into a padded record.
                if extent_stream && count == 1 {
                    let (key, first) = extents.first().ok_or(StoreError::Unfinished { what: "missing singleton extent" })?;
                    let len = record_len(first.payload_len, true)
                        .ok_or(StoreError::TooLong { tag: EXTENT_TAG, key: key.0, len: first.payload_len })?;
                    index_at = HEADER.widen_to::<u64>() + u64::from(len);
                }
                let len = if let Some((_, loc)) = extents.last_mut() {
                    loc.record_at = index_at;
                    loc.payload_at = index_at + EXTENT_ENVELOPE_HEAD_LEN.widen_to::<u64>();
                    record_len(loc.payload_len, count > 0)
                        .ok_or(StoreError::TooLong { tag: entry.tag, key: entry.key, len: loc.payload_len })?
                } else {
                    entry.len
                };
                let end = index_at + u64::from(len);
                if end > OFFSET_MOST {
                    return Err(StoreError::TooLong { tag: entry.tag, key: entry.key, len: end });
                }
                // A segment's count is a u32: the record past it would be one more than its
                // index can say, refused by name as a payload past its offsets is.
                let Some(more) = count.checked_add(1) else {
                    return Err(StoreError::TooLong { tag: entry.tag, key: entry.key, len: u64::from(u32::MAX) + 1 });
                };
                count = more;
                index_at = aligned(end);
                let len = index_at + u64::from(count) * ENTRY.widen_to::<u64>() + FOOTER.widen_to::<u64>();
                if len > most {
                    return Err(StoreError::Shape { namespace, why: RowRefused::TooLong { len, most } });
                }
                locations.push(location);
            }
            // THE CAP, before a byte of the copy is written: its [`format::shape`] is what its row
            // will be checked against at the flip and at every open. The policy never plans past it
            // ([`Tiers`], THE CAP); a copy that would pass it is that policy's bug, so the store
            // stops here naming the namespace and the lengths, and the command that ran the slice
            // fails, before the manifest could name a row no open reads.
            if count > 0 {
                let len = index_at + u64::from(count) * ENTRY.widen_to::<u64>() + FOOTER.widen_to::<u64>();
                format::shape(len, index_at, count, most).map_err(|why| StoreError::Shape { namespace, why })?;
            }
            stats.kept += u64::from(count);
            stats.dropped += merge.dropped;
            stats.segments = candidates.len().saturate::<u32>();
            let mut ids: Vec<u64, A> = Vec::with_capacity_in(candidates.len(), self.alloc.clone());
            ids.extend(candidates.iter().map(|it| it.id));
            (locations, extents, namespace, temperature, count, index_at, ids)
        };
        let copied = Copied { alloc: storage.into_inner(), locations, extents, namespace, temperature, count, index_at };
        Ok((copied, ids))
    }

    // ---- the flip: the one lock, held for it alone ----

    /// Order every private inode in one effects batch, then install the names under the flip lock.
    /// The private list remains readable through root validation and is consumed on success.
    fn publish_staged(&mut self, scope: CommitScope, segs: SegDoneVec<A>, started_ns: u64, roots: RootEditVec<A>, effects: &mut EffectList) {
        if scope == CommitScope::StagePayloads {
            return self.commit_refused(scope, StoreError::Unfinished { what: "staging cannot publish a commit" }, roots, segs, effects);
        }
        if self.staged_segments.is_empty() {
            self.start_flip(Change::Commit { scope, segs, started_ns, roots }, effects);
            return;
        }
        let staged_len = self.staged_segments.len();
        let segs_len = segs.len();
        // The move-to-tail pass coalesces short names. Check identities
        // first, while both digests are still available.
        if !segs.is_empty() {
            if let Err(why) = self.check_staged_names(
                self.staged_segments.iter().map(|item| &item.seg), segs.iter().map(|item| &item.seg),
            ) {
                return self.commit_refused(scope, why, roots, segs, effects);
            }
        }
        let plant = self.plant();
        let mut ready: SegDoneVec<A> = Vec::with_capacity_in(staged_len.saturating_add(segs_len), self.alloc.clone());
        if segs_len == 0 {
            for item in self.staged_segments.iter() {
                ready.push(ReadySegment {
                    seg: item.seg,
                    file: item.canonical_file.share(),
                    written: true,
                    staged: Some(item.temp_file.share()),
                });
            }
        } else {
            // `O(K + M)` deduplicated move-to-tail: avoids `O(N^2)` linear `.position()` + `.remove()`
            // shifts while preserving exact order and staged-inode preference for repeated segment IDs.
            let storage = Erased::new(self.alloc.clone());
            with (alloc = storage.handle()) {
                let mut pool = CapVec::<Option<ReadySegment>>::with_capacity(staged_len.saturating_add(segs_len));
                let mut slot_by_id: Map<u64, usize, BuildKeyHasher, &A> = Map::new(MapOpts {
                    hasher: BuildKeyHasher::default(),
                    alloc: &self.alloc,
                    capacity: Some(staged_len.saturating_add(segs_len)),
                });
                for item in self.staged_segments.iter() {
                    let idx = pool.len();
                    pool.push(Some(ReadySegment {
                        seg: item.seg,
                        file: item.canonical_file.share(),
                        written: true,
                        staged: Some(item.temp_file.share()),
                    }));
                    slot_by_id.insert(item.seg.id, idx);
                }
                for item in segs {
                    let id = item.seg.id;
                    let kept = match slot_by_id.get(&id).copied() {
                        Some(prev_idx) => {
                            let Some(kept) = pool.get_mut(prev_idx).and_then(Option::take) else {
                                drop(slot_by_id);
                                return self.stop(StoreError::Unfinished { what: "missing staged segment in commit order" });
                            };
                            // A retry may re-submit the very same private file. Discard only a
                            // distinct, redundant copy created while writing the remaining batches.
                            if item.staged != kept.staged {
                                if let Some(file) = item.staged {
                                    effects.push(self.remove_staged(file));
                                }
                            }
                            kept
                        }
                        None => item,
                    };
                    let next_idx = pool.len();
                    pool.push(Some(kept));
                    slot_by_id.insert(id, next_idx);
                }
                for seg in pool.iter_mut().filter_map(Option::take) {
                    ready.push(seg);
                }
            }
        }
        let change = Change::Commit { scope, segs: ready, started_ns, roots };
        if plant == Plant::FlipBeforeSync || plant == Plant::SkipDataSync {
            self.start_flip(change, effects);
            return;
        }
        self.phase = Phase::OrderingStaged { change: Box::new_in(change, self.alloc.clone()) };
        for (i, item) in self.staged_segments.iter().enumerate() {
            let tag = match self.segment_requests.issue(self.cfg.tags, STAGE_BARRIER, i.saturate::<u32>()) {
                Ok(tag) => tag,
                Err(why) => return self.fail_completion(why, effects),
            };
            effects.push(Effect::Barrier { file: item.temp_file.share(), tag });
        }
        self.put_path.barriers += staged_len.saturate::<u32>();
    }

    fn start_flip(&mut self, change: Change<A>, effects: &mut Vec<Effect>) {
        self.flip_base = self.flip_end;
        self.lock_index = 0;
        let (sidecar_staged, stage_effect) = match self.prepare_staged_sidecar(&change) {
            Some((info, effect)) => (Some(info), Some(effect)),
            None => (None, None),
        };
        let sidecar_staging = stage_effect.is_some();
        // Unix direct admissions and pulls must persist the rename and log before the slot.
        let durability = if cfg!(unix) && (self.direct_extent.is_some() || matches!(change, Change::Adopt { .. })) {
            CommitDurability::Full
        } else if matches!(change, Change::Commit { .. }) {
            self.active_commit_durability
        } else {
            self.commit_durability
        };
        self.phase = Phase::Flipping(Box::new(Flip {
            durability,
            change,
            waits: 0,
            waited_ns: 0,
            next: None,
            fresh: false,
            new_log: false,
            log: self.head.share(),
            manifest_bytes: Vec::new_in(Global),
            files: FlipFiles {
                alloc: self.alloc.clone(),
                removals: CapVec::new(),
                installing: CapVec::new(),
                unused_staged: CapVec::new(),
            },
            refused: None,
            aborted: false,
            carry: false,
            carry_probe_retry: false,
            map_all_retry: false,
            union_retry: false,
            materialize: false,
            stage: if sidecar_staging { FlipStage::Staging } else { FlipStage::Locking },
            deferred: None,
            retire_error: None,
            sidecar_staged,
            extent_effect: None,
            sidecar_effect: None,
            sidecar_delta: SidecarDelta::new(),
            live_pending: 0,
            // Append consumes a Global buffer. Keep the independently owned index
            // frame for readers and prepare the one required copy outside the lock.
            single_append: match self.pending_sidecar.as_slice() {
                [(_, record)] if !sidecar_staging && !self.sidecar.has_torn_tail() => Some(record.as_slice().to_vec()),
                _ => None,
            },
            sidecar_written: None,
            refreshed: None,
        }));
        let Some(end) = self.flip_base.checked_add(FLIP_MIN_WIDTH) else {
            return self.fail_completion(StoreError::Other { what: "flip tag space exhausted" }, effects);
        };
        self.flip_end = end;
        if let Some(effect) = stage_effect {
            effects.push(effect);
        } else {
            effects.push(Effect::Lock { file: self.flip.share(), mode: LockMode::Exclusive, tag: self.tag(LOCK, 0) });
        }
    }

    /// Preserve pending work and release the lock before reporting a rejected generation.
    fn refuse_built(&mut self, mut flip: Box<Flip<A>>, folded: Option<Folded<A>>, why: StoreError, effects: &mut Vec<Effect>) {
        if folded.is_some() {
            self.folding = folded;
        }
        flip.refused = Some(why);
        self.phase = Phase::Flipping(flip);
        self.unlock(effects);
    }

    fn build_current(&mut self, now_ns: u64, effects: &mut EffectList) {
        let Some(flip) = self.flip_parked.take() else { return self.fail_completion(StoreError::Unfinished { what: "missing parked flip" }, effects) };
        let sparse = self.chain.is_some_and(|chain| chain.chain_len < DELTA_CHAIN_MAX)
            && self.dropped.is_empty()
            && self.folding.as_ref().map_or(true, |s| s.evict.is_none() && s.mode == SliceMode::Lossless)
            && !matches!(flip.change, Change::Compact { .. });
        let mut manifest = if sparse { Manifest::default() } else { self.manifest.clone() };
        manifest.generation = self.manifest.generation;
        let base = Base { slot: self.slot, chain: self.chain, manifest };
        self.phase = Phase::Flipping(flip);
        self.build(base, sparse, false, now_ns, effects);
    }

    /// A private rename must never replace a different digest sharing its short name.
    fn check_staged_names<'s>(&self, mut named: impl Iterator<Item = &'s Segment>, segs: impl Iterator<Item = &'s Segment>) -> Result<(), StoreError> {
        let mut staged: Map<u64, ContentId, BuildKeyHasher, &A> = Map::new(MapOpts {
            hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: None,
        });
        for seg in segs {
            self.checked_mapping(seg)?;
            if staged.insert(seg.id, seg.digest).is_some_and(|old| old != seg.digest) {
                return Err(StoreError::Other { what: "two staged segments share a name with different digests" });
            }
        }
        if !staged.is_empty() && named.any(|seg| staged.get(&seg.id).is_some_and(|&digest| digest != seg.digest)) {
            return Err(StoreError::Other { what: "the staged segment name already holds a different digest" });
        }
        Ok(())
    }

    /// A foreign writer may have committed an ordinary record under the producer's
    /// key since its initial search. Map new candidates outside the lock and retry.
    fn recheck_extent(&mut self, manifest: &Manifest, namespace: Namespace, key: Key, loc: ExtentLoc) -> Result<bool, StoreError> {
        let owner = Erased::new(&self.alloc);
        self.carry_probe_segs.clear();
        for seg in &manifest.segments {
            if !seg.local || seg.namespace != namespace || seg.digest == loc.segment_digest
                || self.extents.local_row(&self.manifest, seg.id, seg.digest).is_some()
            {
                continue;
            }
            if self.dropped.contains(&seg.id) || self.unchecked.contains_key(&seg.id) {
                return Err(StoreError::Lost {
                    segment: seg.id, generation: manifest.generation, what: "cannot prove a concurrent extent key is absent",
                });
            }
            let Some(&at) = self.by_id.get(&seg.id) else {
                if self.boot.proof(seg) == ProofKind::Check || self.sidecar.may_contain(seg, &key.0.0, false) {
                    with alloc = owner.handle() { self.carry_probe_segs.push(*seg); }
                }
                continue;
            };
            let mapped = self.maps.get(at).ok_or(StoreError::Unfinished { what: "missing extent mapping" })?;
            if mapped.seg().digest != seg.digest {
                return Err(StoreError::Other { what: "a concurrent segment name maps a different digest" });
            }
            if self.probe(at, &key).is_some() {
                match self.direct_checks.get(&seg.digest.0) {
                    Some(true) => {}
                    Some(false) => return Err(StoreError::Other {
                        what: "a concurrent commit used the extent key for another value",
                    }),
                    None => with alloc = owner.handle() { self.carry_probe_segs.push(*seg); },
                }
            }
        }
        if !self.carry_probe_segs.is_empty() && self.carry_probe_rounds >= CARRY_ROUNDS {
            return Err(StoreError::Stalled { waited_for: "concurrent extent writers" });
        }
        Ok(!self.carry_probe_segs.is_empty())
    }

    /// The new generation, built on `base` (read under the lock): the change, what the open
    /// found, and what is retired past its grace.
    fn build(&mut self, base: Base, sparse: bool, fresh: bool, now_ns: u64, effects: &mut Vec<Effect>) {
        let Phase::Flipping(mut flip) = core::mem::replace(&mut self.phase, Phase::Broken) else { return self.fail_completion(StoreError::Unfinished { what: "manifest build outside a flip" }, effects) };
        let payloads_only = matches!(flip.change, Change::Commit { scope: CommitScope::PayloadsOnly, .. });
        let base_gen = base.manifest.generation;
        // Preserve the unmodified on-disk `(slot, manifest)` for in-place refresh if a compaction
        // slice aborts or an indexed-root union commit sees a concurrent update (avoids dropping /
        // reopening the store and keeps all existing `mmap`s & `ReachCache` alive).
        let needs_union_refresh = matches!(
            &flip.change,
            Change::Commit { roots, .. } if roots.iter().any(|edit| matches!(edit, RootEdit::Set { union: Some(_), renew_only: false, .. }))
        );
        let Some(generation) = base_gen.checked_add(1) else {
            let why = StoreError::Manifest { generation: base_gen, what: "generation exhausted", at: 0 };
            return self.refuse_built(flip, None, why, effects);
        };
        let same_base = base.slot == self.slot && base.chain == self.chain && base_gen == self.manifest.generation;
        let locked = if sparse { &self.manifest } else { &base.manifest };
        // Maps survive refreshes. A foreign generation must not transfer our
        // boot proof, carry probes or compaction plan to another digest.
        if !same_base && locked.segments.iter().any(|seg| {
            self.by_id.get(&seg.id).is_some_and(|&at| self.maps.get(at).map_or(true, |map| map.seg().digest != seg.digest))
                || self.unchecked.get(&seg.id).is_some_and(|map| map.seg().digest != seg.digest)
        }) {
            let why = StoreError::Other { what: "a concurrent segment name maps a different digest" };
            return self.refuse_built(flip, None, why, effects);
        }
        // A retired row can leave a mapping behind after its name leaves the manifest.
        let output = match &flip.change {
            Change::Compact { seg, .. } => seg.as_ref(),
            Change::Commit { scope: CommitScope::All, .. } => self.folding.as_ref().and_then(|slice| slice.seg.as_ref()),
            Change::Commit { .. } | Change::Adopt { .. } | Change::Publish { .. } | Change::Seal { .. } | Change::Stamp => None,
        };
        if let Some(seg) = output {
            if let Err(why) = self.checked_mapping(seg) {
                return self.refuse_built(flip, None, why, effects);
            }
        }
        if let Change::Adopt { segs } = &flip.change {
            if let Err(why) = self.check_staged_names(locked.segments.iter(), segs.iter().map(|(seg, _)| seg)) {
                return self.refuse_built(flip, None, why, effects);
            }
        }
        if let Change::Commit { segs, .. } = &flip.change {
            if let (true, [item]) = (
                same_base && self.direct_extent.is_some() && self.extents.covers(&self.manifest),
                segs.as_slice(),
            ) {
                // The head still names our complete index. A miss proves the
                // single staged file's name is free.
                if self.extents.named_row(&self.manifest, item.seg.id)
                    .is_some_and(|row| self.manifest.segments.get(row).map_or(true, |seg| seg.digest != item.seg.digest))
                {
                    let why = StoreError::Other { what: "the staged segment name already holds a different digest" };
                    return self.refuse_built(flip, None, why, effects);
                }
            } else if let Err(why) = self.check_staged_names(
                locked.segments.iter(), segs.iter().map(|item| &item.seg),
            ) {
                return self.refuse_built(flip, None, why, effects);
            }
            if let (false, Some((key, loc))) = (same_base, self.direct_extent) {
                let Some(first) = segs.first() else {
                    let why = StoreError::Other { what: "the direct extent has no staged segment" };
                    return self.refuse_built(flip, None, why, effects);
                };
                let namespace = first.seg.namespace;
                match self.recheck_extent(&base.manifest, namespace, key, loc) {
                    Ok(false) => {}
                    Err(why) => return self.refuse_built(flip, None, why, effects),
                    Ok(true) => {
                        flip.carry_probe_retry = true;
                        self.phase = Phase::Flipping(flip);
                        self.unlock(effects);
                        return;
                    }
                }
            }
        }
        let link = base.slot.zip(base.chain).filter(|(_, chain)| {
            chain.chain_len < DELTA_CHAIN_MAX && !matches!(flip.change, Change::Compact { .. })
        });
        let refresh = (matches!(flip.change, Change::Compact { .. }) || needs_union_refresh)
            && !same_base;
        let disk = (refresh || (!same_base && link.is_some())).then(|| Base {
            slot: base.slot, chain: base.chain, manifest: base.manifest.clone(),
        });
        let mut m = base.manifest;
        let mut projection = match sparse.then(|| Projection::prepare(self, &mut m, &flip.change, now_ns, payloads_only)).transpose() {
            Ok(view) => view,
            Err(why) => return self.refuse_built(flip, None, why, effects),
        };
        let mut delta = SidecarDelta::new();
        m.generation = generation;
        let retire = |m: &mut Manifest, id: u64, log: bool| {
            if !m.retired.iter().any(|it| it.id == id && it.log == log) {
                m.retired.push(Retired { id, log, since_ns: now_ns, lost: None });
            }
        };
        // The locked name check proved that each incoming ID has one digest.
        // Fill positions after dropping lost rows, which can move the survivors.
        let mut adopting: Map<u64, Option<usize>, BuildKeyHasher, A> = Map::new(MapOpts {
            hasher: BuildKeyHasher::default(), alloc: self.alloc.clone(), capacity: None,
        });
        if let Change::Adopt { segs } = &flip.change {
            for (seg, _) in segs.iter() {
                adopting.insert(seg.id, None);
            }
        }
        for seg in m.segments.iter_mut().filter(|_| !payloads_only) {
            if self.checked.contains(&seg.id) && self.plant() != Plant::ForgetCheck {
                if seg.local && adopting.contains_key(&seg.id) {
                    // Re-publishing an existing local copy preserves its original boot.
                    continue;
                }
                // Not sealed by the check: a segment only an open's check proved is checked
                // again at the next boot, which finds a byte that rotted on the disk since
                // (`a_loss_an_open_retires_is_reported_whatever_fails_after_its_slot_lands`).
                // Only the exit tail's barrier seals (store-next.md).
                seg.boot = self.cfg.boot;
            }
        }
        if !payloads_only && !self.dropped.is_empty() {
            // A loss belongs to the version we tried to map. A concurrent writer
            // can repair the same content-addressed name before this flip.
            let mut lost: BTreeMap<_, _> = self.manifest.segments.iter()
                .filter(|seg| self.dropped.contains(&seg.id))
                .map(|seg| (seg.id, (seg.generation, seg.digest)))
                .collect();
            delta.retain_segments(&mut m, |seg| {
                if lost.get(&seg.id) == Some(&(seg.generation, seg.digest)) {
                    return false;
                }
                lost.remove(&seg.id);
                true
            });
            for row in m.retired.iter().filter(|r| !r.log) {
                lost.remove(&row.id);
            }
            for id in lost.into_keys() {
                m.retired.push(Retired { id, log: false, since_ns: now_ns, lost: None });
            }
        }
        if !payloads_only
            && !self.dropped.is_empty()
            && !self.keeps_holed_root()
            && self.plant() != Plant::PoisonOnDanglingRoot
            && !m.roots.is_empty()
            && m.segments.iter().all(|it| {
                !it.local || self.by_id.get(&it.id).is_some_and(|&at| self.maps.get(at).is_some_and(|map| map.seg().digest == it.digest))
            })
        {
            self.prune_holed_roots_in(&mut m, &mut delta);
        }
        let current_log = base.slot.map(|it| it.log);
        let adopt_orphans = |m: &mut Manifest, list: &[(u64, bool)]| {
            if list.is_empty() {
                return;
            }
            let mut known: BTreeSet<_> = m.retired.iter().map(|r| (r.id, r.log)).collect();
            known.extend(m.segments.iter().map(|it| (it.id, false)));
            known.extend(current_log.map(|id| (id, true)));
            for &(id, log) in list {
                if known.insert((id, log)) {
                    m.retired.push(Retired { id, log, since_ns: now_ns, lost: None });
                }
            }
        };
        if !payloads_only {
            adopt_orphans(&mut m, &self.orphans);
        }
        let mut refused = None;
        let mut aborted = false;
        let mut carry = false;
        let mut carry_probe_retry = false;
        let mut map_all_retry = false;
        let mut union_retry = false;
        let mut materialize = false;
        // A slice's change, on the manifest being built: whether it aborted (a segment it
        // replaces is no longer named as this process planned it, a root it planned to
        // evict was concurrently renewed, updated, or is now covered by an active lease, or
        // `m.roots` gained/changed reachability since this pruning slice computed `ReachCache`).
        let own_nonce = self.cfg.nonce;
        let lease_never_expires = self.plant() == Plant::LeaseNeverExpires;
        let ignore_dead_pid = self.plant() == Plant::IgnoreDeadPid;
        let split_fates = self.plant() == Plant::FateSplit;
        let skip_roots_check = self.plant() == Plant::CompactSkipsRootsCheck;
        let reclaimed = &self.reclaimed_leases;
        let is_lease_live = |it: &Lease| -> bool {
            if lease_never_expires {
                return true;
            }
            if !format::unexpired(it.expires_ns, now_ns) {
                return false;
            }
            ignore_dead_pid || reclaimed.get(&it.holder) != Some(it)
        };
        let own_segments = &self.manifest.segments;
        let own_roots = &self.manifest.roots;
        // Select segments under the flip lock and map them after unlocking. Keep the staging
        // buffer separate from the store fields borrowed by the rest of the flip.
        let can_probe = self.plant() != Plant::SkipCarryProbe && self.carry_probe_rounds < CARRY_ROUNDS;
        let reads = &self.cfg.reads;
        let by_id = &self.by_id;
        let dropped = &self.dropped;
        let unchecked = &self.unchecked;
        let storage = Erased::new(flip.files.alloc.clone());
        let scratch = storage.handle();
        let stage_carry_probe = |m: &Manifest, pending: &mut CapVec<Segment>| {
            pending.clear();
            if can_probe {
                with alloc = scratch {
                    pending.extend_from_iter(m.segments.iter().filter(|seg| {
                        seg.local
                            && reads.contains(&seg.namespace)
                            && !by_id.contains_key(&seg.id)
                            && !dropped.contains(&seg.id)
                            && !unchecked.contains_key(&seg.id)
                    }).copied());
                }
            }
            !pending.is_empty()
        };
        let apply_slice = |m: &mut Manifest, delta: &mut SidecarDelta, seg: &mut Option<Segment>, candidates: &[u64], orphans: &[(u64, bool)], evict: Option<&EvictPlan<A>>, roots_conflict: bool, lossless: bool, stats: &mut Sliced| -> bool {
            // The copy's bytes may equal a named segment's (a merge of pointers keeps each
            // name's newest value alone, which can be one candidate's whole content or an
            // older row's): that file is the copy, so it is never removed or retired here.
            let copy = seg.as_ref().map(|it| it.id);
            with (alloc = scratch) {
                let mut planned_names = CapVec::<&str>::with_capacity(evict.map_or(0, EvictPlan::len));
                let mut ghost_hashes = CapVec::<ContentId>::with_capacity(evict.map_or(0, EvictPlan::len));
                let evict_conflict = if let Some(plan) = evict {
                    let min_lease = m
                        .leases
                        .iter()
                        .filter(|it| it.holder != own_nonce && is_lease_live(it))
                        .map(|it| it.since)
                        .min();
                    let mut cur_roots_by_name = CapVec::<(&str, usize)>::with_capacity(m.roots.len());
                    for (idx, root) in m.roots.iter().enumerate() {
                        cur_roots_by_name.push((root.name.as_str(), idx));
                    }
                    cur_roots_by_name.sort_unstable_by_key(|&(name, idx)| (name, idx));
                    let mut planned_families = CapVec::<&str>::with_capacity(plan.len().saturating_mul(2));
                    for (name, row) in plan.iter() {
                        planned_names.push(name);
                        planned_families.push(name);
                        if let Some(fam) = answer_family_prefix(name) {
                            planned_families.push(fam);
                        }
                        if row.ghost && cur_roots_by_name.binary_search_by_key(&name, |&(n, _)| n).is_ok() {
                            ghost_hashes.push(root_ghost(name));
                        }
                    }
                    planned_names.sort_unstable();
                    planned_families.sort_unstable();
                    planned_families.dedup();

                    let matching_roots = |name: &str| {
                        let lo = cur_roots_by_name.partition_point(|&(n, _)| n < name);
                        let hi = cur_roots_by_name.partition_point(|&(n, _)| n <= name);
                        cur_roots_by_name.get(lo..hi).unwrap_or(&[])
                    };

                    plan.iter().any(|(name, expected)| {
                        if min_lease.is_some_and(|since| expected.generation >= since) {
                            return true;
                        }
                        matching_roots(name).iter().any(|&(_, idx)| {
                            let Some(it) = m.roots.get(idx) else { return true };
                            it.generation != expected.generation || it.expires_ns != expected.expires_ns || it.fifo != expected.fifo
                        })
                    }) || plan.fifo.iter().any(|edit| {
                        matching_roots(edit.name.as_str()).iter().any(|&(_, idx)| {
                            let Some(it) = m.roots.get(idx) else { return true };
                            it.generation != edit.generation || it.fifo != edit.old
                        })
                    })
                        // A root set since the plan that joins a group it evicts ([`fate_head`]):
                        // evicting the rest would leave it naming what the group's head held.
                        || (!split_fates && m.roots.iter().any(|it| {
                            planned_names.binary_search(&it.name.as_str()).is_err()
                                && joins_planned(
                                    &it.name,
                                    |prefix| planned_names.binary_search(&prefix).is_ok(),
                                    |family| planned_families.binary_search(&family).is_ok(),
                                )
                        }))
                } else {
                    false
                };
                // Pre-index segment metadata in `O(S log S)` so candidate verification and filtering
                // avoid `O(C * S)` linear scans under the exclusive flip lock.
                // For `SliceMode::Lossless` merges (`lossless == true`), every non-pointer record in
                // every candidate is preserved intact in the merged copy, so a concurrent commit
                // bumping `seg.touched` (reusing a cached record) does not invalidate the merge —
                // only `(id, generation)` identity must match, and the merged segment inherits
                // `max(candidate.touched)` below. Pruning slices (`lossless == false`) still require
                // exact `(id, generation, touched)` equality so no concurrently reused record is dropped.
                let mut candidates_changed = false;
                let min_live_lease_since = m.leases.iter().filter(|l| is_lease_live(l)).map(|l| l.since).min();
                if !roots_conflict && !evict_conflict && !candidates.is_empty() {
                    let mut own_meta = CapVec::<(u64, u64, u64)>::with_capacity(own_segments.len());
                    for it in own_segments {
                        own_meta.push((it.id, it.generation, if lossless { 0 } else { it.touched }));
                    }
                    own_meta.sort_by_key(|&(id, _, _)| id);
                    let mut cur_local = CapVec::<(u64, u64, u64)>::with_capacity(m.segments.len());
                    for it in &m.segments {
                        // A lease can land after a sweep copied its inputs. Never
                        // publish a pruned copy in place of a now-protected row.
                        let protected = !lossless && self.cfg.liveness == Liveness::Reached
                            && min_live_lease_since.is_some_and(|since| it.generation >= since);
                        if it.local && !protected {
                            cur_local.push((it.id, it.generation, if lossless { 0 } else { it.touched }));
                        }
                    }
                    cur_local.sort_unstable();
                    candidates_changed = candidates.iter().any(|&id| {
                        let lo = own_meta.partition_point(|&(k, _, _)| k < id);
                        match own_meta.get(lo) {
                            Some(&(k, seg_gen, touched)) if k == id => cur_local.binary_search(&(id, seg_gen, touched)).is_err(),
                            Some(_) | None => true,
                        }
                    });
                }
                let digest_collision = seg.as_ref().is_some_and(|output| {
                    m.segments.iter().any(|it| it.id == output.id && it.digest != output.digest)
                });
                if roots_conflict || evict_conflict || candidates_changed || digest_collision {
                    if copy.is_some_and(|id| {
                        m.segments.iter().any(|it| it.id == id && it.local)
                            || m.retired.iter().any(|it| it.id == id && !it.log)
                    }) {
                        *seg = None;
                    }
                    return true;
                }
                if let Some(plan) = evict {
                    let before = m.roots.len();
                    m.root_ghosts.extend_from_slice(ghost_hashes.as_slice());
                    delta.retain_roots(m, |it| planned_names.binary_search(&it.name.as_str()).is_err());
                    if !plan.fifo.is_empty() {
                        let mut fifo_order = CapVec::<(&str, usize)>::with_capacity(plan.fifo.len());
                        for (idx, edit) in plan.fifo.iter().enumerate() {
                            fifo_order.push((edit.name.as_str(), idx));
                        }
                        fifo_order.sort_unstable_by_key(|&(name, idx)| (name, idx));
                        let mut moved = CapVec::<Option<Root>>::with_capacity(plan.fifo.len());
                        moved.extend_from_iter((0..plan.fifo.len()).map(|_| None));
                        let mut kept = Vec::with_capacity_in(m.roots.len(), Global);
                        for mut root in core::mem::take(&mut m.roots) {
                            let hi = fifo_order.partition_point(|&(n, _)| n <= root.name.as_str());
                            let target = hi.checked_sub(1).and_then(|i| fifo_order.get(i))
                                .filter(|(name, _)| *name == root.name.as_str())
                                .and_then(|&(_, idx)| moved.get_mut(idx).zip(plan.fifo.get(idx)));
                            if let Some((slot, edit)) = target.filter(|(slot, _)| slot.is_none()) {
                                root.fifo = edit.new;
                                *slot = Some(root);
                            } else {
                                kept.push(root);
                            }
                        }
                        for root in moved.iter_mut().filter_map(Option::take) {
                            kept.push(root);
                        }
                        m.roots = kept;
                    }
                    stats.evicted_roots = before.saturating_sub(m.roots.len()).saturate::<u32>();
                }
                let mut cand_sorted = CapVec::<u64>::with_capacity(candidates.len());
                cand_sorted.extend_from_slice(candidates);
                cand_sorted.sort_unstable();
                let is_cand = |id: u64| cand_sorted.binary_search(&id).is_ok();
                // The output may also be a noncandidate installed by a concurrent
                // commit. Preserve that row's lease protection and commit order.
                let mut leased_max = None;
                if let Some(output) = seg.as_mut() {
                    // A published copy is still a single row. Preserve its publication
                    // and last touch when moving it to the merged run’s position.
                    if let Some(old) = m.segments.iter().find(|it| it.id == output.id) {
                        if !is_cand(old.id) && old.local && old.sealed && old.digest == output.digest {
                            // Keep the durable inode. Installation below discards the redundant copy.
                            output.sealed = true;
                            output.boot = old.boot;
                        }
                        output.published |= old.published;
                        output.touched = output.touched.max(old.touched);
                        if min_live_lease_since.is_some_and(|since| old.generation >= since) {
                            leased_max = Some(old.generation);
                        }
                    }
                }
                // The copy takes the NEWEST candidate's place: a tiered merge's candidates need not
                // be contiguous, and a row it skipped must stay on its side of every pointer's
                // newest value. The copy holds a pointer only at its newest value (`copy_live`), so
                // no row after the newest candidate holds a newer one, and a skipped row before it
                // stays before it. (At the first candidate's place, a skipped row's older value
                // would move after the copy's newer one and read as the newest.)
                // If another writer installed the exact output locally later, moving it
                // backwards could make an intervening pointer update win. Remote rows
                // do not participate in newest_rows and cannot advance that position.
                let newest = m.segments.iter().rposition(|it| is_cand(it.id) || (it.local && Some(it.id) == copy));
                // A candidate published while the merge ran normally leaves a
                // remote row. If it is the output itself the new row carries its
                // publication bit and must be the only row for that digest.
                let retain_row = |it: &Segment| Some(it.id) != copy && (it.published || !is_cand(it.id));
                let place = newest.map(|at| m.segments.iter().take(at).filter(|it| retain_row(it)).count());
                let max_cand_touched = m.segments.iter().filter(|it| is_cand(it.id)).map(|it| it.touched).max().unwrap_or(0);
                // A published candidate stays named, as not here: a source has it.
                for it in m.segments.iter_mut().filter(|it| it.published && is_cand(it.id) && Some(it.id) != copy) {
                    it.local = false;
                    it.sealed = false;
                    delta.set_segment(*it);
                }
                delta.retain_segments(m, retain_row);
                if let Some(seg) = seg {
                    m.retired.retain(|it| !(it.id == seg.id && !it.log));
                    // When any merged candidate is covered by a live lease in `m`, preserve the
                    // highest leased candidate's generation so the merged copy stays covered by every
                    // active lease and cannot be swept before those leases release or expire.
                    // Otherwise the copy takes the oldest replaced generation so pruning sees its
                    // records' age and no later lease captures it.
                    let mut oldest: Option<u64> = None;
                    for it in own_segments {
                        if !is_cand(it.id) {
                            continue;
                        }
                        oldest = Some(oldest.map_or(it.generation, |o| o.min(it.generation)));
                        if min_live_lease_since.is_some_and(|since| it.generation >= since) {
                            leased_max = Some(leased_max.map_or(it.generation, |l| l.max(it.generation)));
                        }
                    }
                    seg.generation = leased_max.or(oldest).unwrap_or(generation);
                    seg.touched = seg.touched.max(max_cand_touched);
                    m.insert_segment(place.unwrap_or(0).min(m.segments.len()), *seg);
                    delta.set_segment(*seg);
                }
                // The locked check above proved every candidate local, hence
                // disjoint from the retired set. No per-candidate scan is needed.
                for &id in candidates.iter().filter(|id| copy != Some(**id)) {
                    m.retired.push(Retired { id, log: false, since_ns: now_ns, lost: None });
                }
                adopt_orphans(m, orphans);
                false
            }
        };
        // The slice [`Plain::fold_slice`] parked rides this commit's flip.
        let mut folded = if matches!(flip.change, Change::Commit { scope: CommitScope::All, .. }) { self.folding.take() } else { None };
        // Unlinked before the slot lands ([`Plant::UnlinkEarly`]).
        with (alloc = scratch) {
            let mut early = CapVec::<FileName>::new();
            match &mut flip.change {
                Change::Commit { segs, started_ns, roots, .. } => {
                    // Recheck dependencies against the entire locked snapshot.
                    // Only the subsequent mutations target the sparse draft.
                    let draft = &mut m;
                    let m = if sparse { &self.manifest } else { &*draft };
                    let has_root_sets = roots.iter().any(|edit| matches!(edit, RootEdit::Set { renew_only: false, .. }));
                    let live = if roots.iter().any(|edit| matches!(edit,
                        RootEdit::Set { union: Some(_), .. } | RootEdit::Set { renew_only: true, .. } | RootEdit::EnsureFresh { .. }
                    )) {
                        // Projection includes every edited name, including
                        // renewals and union dependencies.
                        live_root_keys(&*draft, now_ns, self.alloc.clone())
                    } else {
                        Map::new(MapOpts { hasher: FixedState, alloc: self.alloc.clone(), capacity: None })
                    };
                    let renew_drops_plant = self.plant() == Plant::RenewDropsEvictedRoot;
                    let missing_relied = !renew_drops_plant
                        && roots.iter().any(|edit| match edit {
                            RootEdit::Set { name, key, renew_only: true, must_match_key, .. }
                            | RootEdit::EnsureFresh { name, key, must_match_key, .. } => {
                                relied_needs_restore(live.get(name.as_str()).copied(), *key, *must_match_key)
                            }
                            RootEdit::Set { renew_only: false, .. } | RootEdit::Access { .. } | RootEdit::Unset(_)
                            | RootEdit::Lease { .. } | RootEdit::Release => false,
                        });
                    let any_relied_present = missing_relied
                        && roots.iter().any(|edit| match edit {
                            RootEdit::Set { name, key, renew_only: true, .. } | RootEdit::EnsureFresh { name, key, .. } => {
                                live.get(name.as_str()) == Some(key)
                            }
                            RootEdit::Set { renew_only: false, .. } | RootEdit::Access { .. } | RootEdit::Unset(_)
                            | RootEdit::Lease { .. } | RootEdit::Release => false,
                        });
                    let should_restore_relied = missing_relied && (has_root_sets || !segs.is_empty() || any_relied_present);
                    let stale_reused_plant = self.plant() == Plant::StalePriorRootsInReused;
                    let mut present_segs = CapVec::<u64>::with_capacity(m.segments.len());
                    // A published remote row is not a local source for a root or a
                    // proof that the bytes of an already-mapped commit still exist.
                    present_segs.extend_from_iter(m.segments.iter().filter(|it| it.local).map(|it| it.id));
                    present_segs.sort_unstable();
                    let roots_changed_under = should_restore_relied
                        || if stale_reused_plant {
                            let check_needed = self.cfg.liveness == Liveness::Reached
                                && self.plant() != Plant::CarrySkipped
                                && !roots.is_empty();
                            if check_needed {
                                let mut cur_names = CapVec::<&str>::with_capacity(m.roots.len());
                                for cur in &m.roots {
                                    cur_names.push(cur.name.as_str());
                                }
                                cur_names.sort_unstable();
                                self.manifest.roots.iter().any(|r| r.live_at(now_ns) && cur_names.binary_search(&r.name.as_str()).is_err())
                                    && self.manifest.segments.iter().any(|s| s.local && present_segs.binary_search(&s.id).is_err())
                            } else {
                                false
                            }
                        } else if same_base {
                            // Only leases crossing the query-to-lock interval
                            // can invalidate a witness on the same snapshot.
                            self.cfg.liveness == Liveness::Reached && has_root_sets
                                && now_ns > self.reused_now_ns
                                && self.root_positions.expiries.range((
                                    core::ops::Bound::Excluded((self.reused_now_ns, usize::MAX)),
                                    core::ops::Bound::Included((now_ns, usize::MAX)),
                                )).next().is_some()
                        } else if self.cfg.liveness == Liveness::Reached && has_root_sets {
                            let mut cur_live = CapVec::<(&str, ContentId)>::with_capacity(m.roots.len());
                            for cur in &m.roots {
                                if cur.live_at(now_ns) {
                                    cur_live.push((cur.name.as_str(), cur.key));
                                }
                            }
                            cur_live.sort_unstable();
                            self.manifest.roots.iter().any(|r| {
                                r.live_at(self.reused_now_ns)
                                    && cur_live.binary_search(&(r.name.as_str(), r.key)).is_err()
                            })
                        } else {
                            false
                        };
                    let unmapped_under = roots_changed_under
                        && !self.eager
                        && self.manifest.segments.iter().any(|s| {
                            s.local
                                && !self.by_id.contains_key(&s.id)
                                && !self.dropped.contains(&s.id)
                                && (!stale_reused_plant || present_segs.binary_search(&s.id).is_err())
                        });
                    let mut extra_touches = CapVec::<u64>::new();
                    let mut still_missing = CapVec::<(u64, ContentId)>::new();
                    if unmapped_under {
                        map_all_retry = true;
                    } else if roots_changed_under {
                        match self.recheck_roots_against_manifest(
                            roots, segs, m, &live, should_restore_relied, &mut extra_touches, &mut still_missing, scratch,
                        ) {
                            Ok(()) => {
                                if stale_reused_plant {
                                    extra_touches.clear();
                                }
                                if self.plant() == Plant::CarrySkipped {
                                    still_missing.clear();
                                }
                            }
                            Err(why) => {
                                extra_touches.clear();
                                still_missing.clear();
                                if matches!(why, StoreError::SweptUnder { .. })
                                    && stage_carry_probe(m, &mut self.carry_probe_segs)
                                {
                                    carry_probe_retry = true;
                                } else {
                                    refused = Some(why);
                                }
                            }
                        }
                    }
                    let union_conflict = roots.iter().any(|edit| {
                        if let RootEdit::Set { name, key, union: Some(u), renew_only: false, .. } = edit {
                            let cur_key = live.get(name.as_str()).copied();
                            cur_key.is_some() && cur_key != u.expected_base && cur_key != Some(*key)
                        } else {
                            false
                        }
                    });
                    drop(live);
                    // A segment covered by this process's own still-live lease in `m` can only have
                    // been replaced by a lossless tiered merge (which keeps 100% of leased segments'
                    // records and preserves lease generation), never swept — unless any segment loss
                    // was recorded in `m.retired`. Skip redundant carry for such segments.
                    let own_live_lease_since = if m.retired.iter().any(|r| !r.log && r.lost.is_some()) {
                        None
                    } else {
                        m.leases
                            .iter()
                            .find(|it| it.holder == own_nonce && (format::unexpired(it.expires_ns, now_ns) || lease_never_expires))
                            .map(|it| it.since)
                    };
                    let mut leased_own_segs = CapVec::<u64>::with_capacity(if own_live_lease_since.is_some() { own_segments.len() } else { 0 });
                    if let Some(since) = own_live_lease_since {
                        for seg in own_segments {
                            if seg.generation >= since {
                                leased_own_segs.push(seg.id);
                            }
                        }
                        leased_own_segs.sort_unstable();
                    }
                    let touch_missing = |id: &u64| -> bool {
                        if present_segs.binary_search(id).is_ok() {
                            return false;
                        }
                        if !leased_own_segs.is_empty() && leased_own_segs.binary_search(id).is_ok() {
                            return false;
                        }
                        true
                    };
                    let own_live_lease_opened_ns = m
                        .leases
                        .iter()
                        .find(|it| it.holder == own_nonce && is_lease_live(it))
                        .map(|it| it.opened_ns);
                    let own_gen = self.manifest.generation;
                    let own_retired = &self.manifest.retired;
                    let slow = now_ns.saturating_sub(*started_ns) > GRACE_NS / 2;
                    // A name not retired at open needs separate retirement and unlink
                    // flips, and a lease spanning this write holds off the unlink.
                    let new_unlink = slow && base_gen != own_gen && base_gen != own_gen.saturating_add(1)
                        && !own_live_lease_opened_ns.is_some_and(|opened| opened <= *started_ns);
                    let commit_too_slow = if self.plant() == Plant::CommitSkipsUnlinkGuard {
                        false
                    } else if self.plant() == Plant::CommitTooSlowBlind {
                        slow
                    } else if !new_unlink && own_retired.is_empty() {
                        false
                    } else {
                        // Only written seg-* names are exposed to orphan collection.
                        // Private stage-* names have independent owner protection.
                        let mut exposed = segs.iter().filter_map(|item| {
                            if !item.written {
                                return None;
                            }
                            let id = match &item.staged {
                                None => item.seg.id,
                                Some(temp) => match parse_leaf(temp.as_str().rsplit('/').next()?) {
                                    Some((id, false)) => id,
                                    Some((_, true)) | None => return None,
                                },
                            };
                            present_segs.binary_search(&id).is_err().then_some(id)
                        });
                        match (exposed.next(), exposed.next()) {
                            (None, None) => false,
                            (None, Some(id)) | (Some(id), None) => {
                                (new_unlink || own_retired.iter().any(|r| !r.log && r.id == id))
                                    && !m.retired.iter().any(|r| !r.log && r.id == id)
                            }
                            (Some(first), Some(second)) => {
                                // Index just this write's names. A name still retired
                                // under the lock cannot have been unlinked by a flip.
                                let mut absent: Map<u64, (), BuildKeyHasher, &A> = Map::new(MapOpts {
                                    hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: Some(segs.len()),
                                });
                                for id in [first, second].into_iter().chain(exposed) {
                                    absent.insert(id, ());
                                }
                                for row in m.retired.iter().filter(|r| !r.log) {
                                    absent.remove(&row.id);
                                }
                                (new_unlink && !absent.is_empty())
                                    || own_retired.iter().any(|r| !r.log && absent.contains_key(&r.id))
                            }
                        }
                    };
                    let needs_materialize = self.plant() != Plant::AlreadyNamedResurrects
                        && segs.iter().any(|item| !item.written && present_segs.binary_search(&item.seg.id).is_err());
                    let mut moved_relied = CapVec::<(Namespace, ContentId, u64)>::new();
                    let releasing = self.released || roots.iter().any(|edit| matches!(edit, RootEdit::Release));
                    if self.plant() != Plant::CarrySkipped {
                        still_missing.extend_from_iter(self.touches.iter().filter(|(id, _)| touch_missing(id)).copied());
                        if !releasing
                            && self.cfg.liveness == Liveness::Reached
                            && !self.relied_segs.is_empty()
                            && self.plant() != Plant::PhaseCommitDropsReliedReads
                        {
                            let mut any_relied_missing = false;
                            for &seg_id in self.relied_segs.iter() {
                                if touch_missing(&seg_id) {
                                    any_relied_missing = true;
                                } else if present_segs.binary_search(&seg_id).is_ok() {
                                    extra_touches.push(seg_id);
                                }
                            }
                            if any_relied_missing {
                                for (&(ns, raw_key), &seg_id) in self.relied_reads.iter() {
                                    if touch_missing(&seg_id) {
                                        let key = ContentId(raw_key);
                                        if self.committed_in_commit.binary_search(&(ns, key)).is_err() {
                                            still_missing.push((seg_id, key));
                                        }
                                    }
                                }
                            }
                        }
                        still_missing.sort_unstable();
                        still_missing.dedup();
                        // Before carrying (or refusing a `ReservedTag::Pointer` record with
                        // `SweptUnder`), check whether another process's compaction slice already
                        // copied the key into a live segment in `m.segments` that we have mapped.
                        if !still_missing.is_empty() && self.plant() != Plant::SkipCarryProbe {
                            // Index only the requested keys. The first verified hit in reverse
                            // manifest order wins, even for keys missing from several originals.
                            let namespace_of = |id: u64| {
                                self.by_id.get(&id).and_then(|&at| self.maps.get(at)).map(|map| map.seg().namespace)
                            };
                            let mut missing_by_ns: Map<Namespace, Map<[u8; 32], (), BuildKeyHasher, &A>, BuildKeyHasher, &A> =
                                Map::new(MapOpts {
                                    hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: Some(reads.len()),
                                });
                            for &ns in reads.iter() {
                                missing_by_ns.insert(ns, Map::new(MapOpts {
                                    hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: None,
                                }));
                            }
                            for &(original, key) in still_missing.iter() {
                                let Some(ns) = namespace_of(original) else { continue };
                                if let Some(missing) = missing_by_ns.get_mut(&ns) {
                                    missing.insert(key.0, ());
                                }
                            }
                            missing_by_ns.retain(|_, missing| !missing.is_empty());
                            let mut copies: Map<(Namespace, [u8; 32]), u64, BuildKeyHasher, &A> = Map::new(MapOpts {
                                hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: None,
                            });
                            for seg in m.segments.iter().rev() {
                                if missing_by_ns.is_empty() {
                                    break;
                                }
                                if !seg.local {
                                    continue;
                                }
                                let ns = seg.namespace;
                                let Some(missing) = missing_by_ns.get_mut(&ns) else { continue };
                                let Some(&at) = self.by_id.get(&seg.id) else { continue };
                                let Some(map) = self.maps.get(at) else { continue };
                                if map.boot() != self.boot || map.seg().namespace != ns {
                                    continue;
                                }
                                let run = map.run();
                                if missing.capacity() < run.len() / ENTRY {
                                    // Sparse requests need only the index pages reached by the probes.
                                    missing.retain(|&raw, _| {
                                        if self.probe(at, &Key(ContentId(raw))).is_none() {
                                            return true;
                                        }
                                        copies.insert((ns, raw), seg.id);
                                        false
                                    });
                                } else {
                                    for row in run.chunks_exact(ENTRY) {
                                        let key = Entry::read(row).key;
                                        if missing.contains_key(&key.0) && self.probe(at, &Key(key)).is_some() {
                                            missing.remove(&key.0);
                                            copies.insert((ns, key.0), seg.id);
                                            if missing.is_empty() {
                                                break;
                                            }
                                        }
                                    }
                                }
                                if missing.is_empty() {
                                    missing_by_ns.remove(&ns);
                                }
                            }
                            extra_touches.reserve(still_missing.len());
                            moved_relied.reserve(still_missing.len());
                            still_missing.retain_mut(|&mut (original, key)| {
                                let Some(ns) = namespace_of(original) else { return true };
                                let Some(&live_id) = copies.get(&(ns, key.0)) else { return true };
                                with (alloc = scratch) {
                                    extra_touches.push(live_id);
                                    moved_relied.push((ns, key, live_id));
                                }
                                false
                            });
                        }
                    }
                    let store_alloc = blaze_own::Erased::new(&self.alloc);
                    let mut moved_any = false;
                    for &(ns, key, live_id) in moved_relied.iter() {
                        if let Some(slot) = self.relied_reads.get_mut(&(ns, key.0)) {
                            *slot = live_id;
                            with (alloc = store_alloc.handle()) { self.relied_segs.push(live_id); }
                            moved_any = true;
                        }
                    }
                    if moved_any {
                        self.relied_segs.sort_unstable();
                        self.relied_segs.dedup();
                    }
                    if refused.is_some() || map_all_retry || carry_probe_retry {
                    } else if commit_too_slow {
                        // A concurrent compaction may have retired and unlinked one of this commit's
                        // segments as an orphan while we held no lease protecting it: do not flip.
                        refused = Some(StoreError::CommitTooSlow { took_s: now_ns.saturating_sub(*started_ns) / 1_000_000_000, grace_s: GRACE_NS / 1_000_000_000 });
                    } else if needs_materialize {
                        // An `already_named` segment was retired and unlinked since this process
                        // opened: never resurrect it into `m.segments` without its bytes on disk!
                        // Unlock and materialize it from `self.maps` via temp+rename, then retry.
                        if self.materialize_rounds >= CARRY_ROUNDS {
                            refused = Some(StoreError::CommitTooSlow {
                                took_s: now_ns.saturating_sub(*started_ns) / 1_000_000_000,
                                grace_s: GRACE_NS / 1_000_000_000,
                            });
                        } else {
                            materialize = true;
                        }
                    } else if let Some(&(segment, key)) = still_missing.first() {
                        // Check if `m.segments` contains newly landed local segments (e.g. a merged
                        // tier segment written by a concurrent compaction slice) that we haven't
                        // mapped yet: map them outside the lock and re-probe before entering `carry()`,
                        // so live records moved by a tier merge (especially `ReservedTag::Pointer`,
                        // which `carry()` must never duplicate) never spuriously fail `SweptUnder`.
                        if stage_carry_probe(m, &mut self.carry_probe_segs) {
                            carry_probe_retry = true;
                        } else if self.carry_rounds >= CARRY_ROUNDS {
                            refused = Some(StoreError::SweptUnder {
                                key, rounds: self.carry_rounds, why: CarryStop::Exhausted { segment },
                            });
                        } else {
                            replace_linear(&mut self.carrying, still_missing).drop_with(scratch);
                            carry = true;
                        }
                    } else if union_conflict {
                        if self.union_rounds >= UNION_ROUNDS || !self.cfg.writes.contains(&Namespace::LOCAL) {
                            refused = Some(StoreError::Stalled { waited_for: "concurrent indexed-root union commit" });
                        } else {
                            union_retry = true;
                        }
                    } else {
                        let m = draft;
                        let folded_base_roots_conflict = folded.as_ref().is_some_and(|s| {
                            !skip_roots_check
                                && !s.candidates.is_empty()
                                && matches!(s.mode, SliceMode::Pruned { plan_now_ns } if roots_may_have_gained_reach(own_roots, &m.roots, plan_now_ns, now_ns, &self.alloc))
                        });
                        // Marked before the slice below: a slice of this process that would drop
                        // a record this commit's roots reuse aborts as another's would. `self.touches`
                        // is sorted by `(seg_id, key)`, so each distinct `seg_id` is marked once;
                        // `extra_touches` covers segments re-attached after a concurrent root change.
                        if !self.touches.is_empty() || !extra_touches.is_empty() {
                            let mut touch_ids = CapVec::<u64>::new();
                            let mut prev_id = None;
                            for &(id, _) in self.touches.iter() {
                                if prev_id != Some(id) {
                                    prev_id = Some(id);
                                    touch_ids.push(id);
                                }
                            }
                            touch_ids.extend_from_slice(&extra_touches);
                            touch_ids.sort_unstable();
                            touch_ids.dedup();
                            if let Some(view) = &mut projection {
                                view.include_touches(&self.manifest, m, &touch_ids);
                            }
                            for it in m.segments.iter_mut() {
                                if touch_ids.binary_search(&it.id).is_ok() {
                                    it.touched = generation;
                                }
                            }
                        }
                        if !segs.is_empty() {
                            // Remove old positions in one pass. Repeated digests move to
                            // their last occurrence so pointer reads see commit order.
                            let mut moved: Map<u64, (usize, Option<Segment>), BuildKeyHasher, &A> = Map::new(MapOpts {
                                hasher: BuildKeyHasher::default(), alloc: &self.alloc, capacity: Some(segs.len()),
                            });
                            for (i, item) in segs.iter().enumerate() {
                                moved.insert(item.seg.id, (i, None));
                            }
                            m.retired.retain(|it| it.log || !moved.contains_key(&it.id));
                            m.retain_segments(|old| {
                                let Some((_, row)) = moved.get_mut(&old.id) else { return true };
                                *row = Some(*old);
                                false
                            });
                            for (i, item) in segs.iter_mut().enumerate() {
                                let seg = &mut item.seg;
                                seg.generation = generation;
                                let Some((last, row)) = moved.get_mut(&seg.id) else {
                                    refused = Some(StoreError::Unfinished { what: "missing commit segment position" });
                                    break;
                                };
                                if let Some(named) = row.as_mut() {
                                    named.generation = generation;
                                    if named.local && named.sealed && named.digest == seg.digest {
                                        if let Some(temp) = item.staged.take() {
                                            flip.files.unused_staged.push(temp);
                                            item.written = false;
                                        }
                                    }
                                    if !named.local || item.written {
                                        // A replacement inode cannot inherit its predecessor's
                                        // seal, even when the immutable bytes are identical.
                                        named.boot = seg.boot;
                                        named.sealed = false;
                                        named.local = true;
                                        delta.set_segment(*named);
                                    }
                                } else {
                                    *row = Some(*seg);
                                    delta.set_segment(*seg);
                                }
                                if *last == i {
                                    let Some(named) = row.take() else {
                                        refused = Some(StoreError::Unfinished { what: "missing final commit segment" });
                                        break;
                                    };
                                    m.push_segment(named);
                                }
                            }
                        }
                        let mut rows = RootRows::new(roots, m, &self.alloc);
                        for edit in roots.iter() {
                            match edit {
                                RootEdit::Set { name, key, life_ns, renew_only: false, union, .. } => {
                                    if union.as_ref().is_some_and(|u| u.fresh) {
                                        if let Some(root) = rows.live_mut(m, name, now_ns).filter(|it| it.key == key.0) {
                                            root.fifo.hit();
                                            continue;
                                        }
                                    }
                                    rows.publish_root(m, &mut delta, &mut projection, name, *key, generation, now_ns, *life_ns);
                                }
                                RootEdit::Set { name, key, life_ns, renew_only: true, must_match_key, .. }
                                | RootEdit::EnsureFresh { name, key, life_ns, must_match_key } => {
                                    let current = rows.live_mut(m, name, now_ns);
                                    if should_restore_relied && relied_needs_restore(
                                        current.as_ref().map(|it| Key(it.key)), *key, *must_match_key,
                                    ) {
                                        rows.publish_root(m, &mut delta, &mut projection, name, *key, generation, now_ns, *life_ns);
                                    } else if let Some(root) = current.filter(|it| it.key == key.0) {
                                        if matches!(edit, RootEdit::Set { .. }) {
                                            root.expires_ns = root.expires_ns.max(format::expires_at(now_ns, *life_ns));
                                            root.generation = generation;
                                        }
                                        root.fifo.hit();
                                    }
                                }
                                RootEdit::Access { name, key, hits } => {
                                    if let Some(root) = rows.live_mut(m, name, now_ns).filter(|it| it.key == key.0) {
                                        for _ in 0..*hits {
                                            root.fifo.hit();
                                        }
                                    }
                                }
                                RootEdit::Unset(name) => {
                                    if let Some(view) = &mut projection {
                                        view.detach(name);
                                    }
                                    if let Some(root) = rows.remove(m, name) {
                                        delta.remove_root(root.key);
                                    }
                                }
                                RootEdit::Lease { since, opened_ns } => {
                                    let holder = self.cfg.nonce;
                                    let since = m.leases.iter().find(|it| it.holder == holder).map_or(*since, |it| it.since.min(*since));
                                    m.leases.retain(|it| it.holder != holder);
                                    m.leases.push(Lease {
                                        holder,
                                        since,
                                        opened_ns: *opened_ns,
                                        expires_ns: format::expires_at(now_ns, LEASE_NS),
                                        boot: self.cfg.boot,
                                        pid: self.pid,
                                    });
                                }
                                RootEdit::Release => m.leases.retain(|it| it.holder != self.cfg.nonce),
                            }
                        }
                        rows.compact(m);
                        if let Some(slice) = folded.as_mut() {
                            if !split_fates {
                                share_fate_expiry(&mut m.roots, &self.alloc);
                            }
                            let folded_revived_conflict = if let (true, SliceMode::Pruned { plan_now_ns }) = (
                                !skip_roots_check && !slice.candidates.is_empty(), slice.mode,
                            ) {
                                let mut set_names = CapVec::<&str>::with_capacity(roots.len());
                                for edit in roots.iter() {
                                    if let RootEdit::Set { name, renew_only: false, .. } = edit {
                                        set_names.push(name.as_str());
                                    }
                                }
                                set_names.sort_unstable();
                                let mut own_live = CapVec::<(&str, ContentId)>::with_capacity(own_roots.len());
                                for old in own_roots {
                                    if old.live_at(plan_now_ns) {
                                        own_live.push((old.name.as_str(), old.key));
                                    }
                                }
                                own_live.sort_unstable();
                                m.roots.iter().any(|cur| {
                                    cur.live_at(now_ns)
                                        && set_names.binary_search(&cur.name.as_str()).is_err()
                                        && own_live.binary_search(&(cur.name.as_str(), cur.key)).is_err()
                                })
                            } else {
                                false
                            };
                            let folded_lossless = matches!(slice.mode, SliceMode::Lossless) && self.plant() != Plant::TieredMergePrunesAndAbortsOnTouch;
                            slice.stats.aborted = apply_slice(m, &mut delta, &mut slice.seg, &slice.candidates, &slice.orphans, slice.evict.as_ref(), folded_base_roots_conflict || folded_revived_conflict, folded_lossless, &mut slice.stats);
                            if slice.stats.aborted && slice.staged.is_some() {
                                // No canonical orphan was created.
                                slice.seg = None;
                            }
                            if !slice.stats.aborted && self.plant() == Plant::UnlinkEarly {
                                let copy = slice.seg.map(|it| it.id);
                                for id in slice.candidates.iter().copied().filter(|id| copy != Some(*id)) {
                                    m.retired.retain(|it| !(it.id == id && !it.log));
                                    early.push(self.segment_file(id));
                                }
                            }
                        }
                    }
                }
                Change::Stamp => {}
                Change::Adopt { segs } => {
                    m.retired.retain(|it| it.log || !adopting.contains_key(&it.id));
                    for (i, named) in m.segments.iter().enumerate() {
                        if let Some(at) = adopting.get_mut(&named.id) {
                            *at = Some(i);
                        }
                    }
                    for (fetched, staged) in segs.iter_mut() {
                        let mut seg = *fetched;
                        let at = adopting.get(&seg.id).copied().flatten();
                        if let Some(named) = at.and_then(|i| m.segments.get_mut(i)) {
                            // The locked name check includes the whole batch. A previous
                            // adoption in this flip is now local with this same digest.
                            if named.local {
                                named.published = true;
                                if let Some(temp) = staged.take() {
                                    flip.files.unused_staged.push(temp);
                                }
                                continue;
                            }
                        }
                        seg.generation = generation;
                        seg.boot = self.cfg.boot;
                        seg.local = true;
                        seg.published = true;
                        seg.sealed = false;
                        if let Some(temp) = staged.take() {
                            flip.files.installing.push((temp, self.segment_file(seg.id)));
                        }
                        match at {
                            Some(i) => m.replace_segment(i, seg),
                            None => {
                                adopting.insert(seg.id, Some(m.segments.len()));
                                m.push_segment(seg);
                            }
                        }
                        delta.set_segment(seg);
                    }
                }
                Change::Publish { ids } => {
                    let mut pub_ids = CapVec::<u64>::with_capacity(ids.len());
                    pub_ids.extend_from_slice(ids);
                    pub_ids.sort_unstable();
                    for seg in m.segments.iter_mut() {
                        if pub_ids.binary_search(&seg.id).is_ok() {
                            seg.published = true;
                        }
                    }
                }
                Change::Seal { ids } => {
                    let mut seal_ids = CapVec::<(u64, u64)>::with_capacity(ids.len());
                    seal_ids.extend_from_slice(ids);
                    seal_ids.sort_unstable();
                    for seg in m.segments.iter_mut() {
                        if seg.local && !seg.sealed && seal_ids.binary_search(&(seg.id, seg.generation)).is_ok() {
                            seg.sealed = true;
                            delta.set_segment(*seg);
                        }
                    }
                }
                Change::Compact { seg, candidates, orphans, evict, mode, stats, .. } => {
                    let roots_conflict = !skip_roots_check
                        && !candidates.is_empty()
                        && matches!(mode, SliceMode::Pruned { plan_now_ns } if roots_may_have_gained_reach(own_roots, &m.roots, *plan_now_ns, now_ns, &self.alloc));
                    let lossless = matches!(mode, SliceMode::Lossless) && self.plant() != Plant::TieredMergePrunesAndAbortsOnTouch;
                    aborted = apply_slice(&mut m, &mut delta, seg, candidates, orphans, evict.as_ref(), roots_conflict, lossless, stats);
                }
            }
            // What expired by the clock this flip passes in, or whose owning PID on this boot was
            // proven dead by [`Plain::reclaim_dead_leases`], goes now: a fate group's members
            // together, at the group's latest expiry ([`share_fate_expiry`]).
            if !payloads_only {
                if self.plant() != Plant::FateSplit {
                    share_fate_expiry(&mut m.roots, &self.alloc);
                }
                delta.retain_roots(&mut m, |it| it.live_at(now_ns));
                let count = m.roots.len() + projection.as_ref().map_or(0, |view| view.hidden_roots);
                let ghosts_most = count.saturating_sub(crate::ceil_ratio(count, 10)).max(1);
                let ghosts_old = m.root_ghosts.len().saturating_sub(ghosts_most);
                drop(m.root_ghosts.drain(..ghosts_old));
                m.leases.retain(is_lease_live);
            }
            if !payloads_only && (refused.is_some() || carry || carry_probe_retry || map_all_retry || union_retry || materialize) {
                // Not flipped: the slice waits for the next commit (or the carry's flip), unchanged.
                self.folding = folded.take();
            }
            if refused.is_some() || aborted || carry || carry_probe_retry || map_all_retry || union_retry || materialize {
                flip.refused = refused;
                flip.aborted = aborted;
                flip.carry = carry;
                flip.carry_probe_retry = carry_probe_retry;
                flip.map_all_retry = map_all_retry;
                flip.union_retry = union_retry;
                flip.materialize = materialize;
                if aborted || union_retry {
                    flip.refreshed = disk;
                }
                self.phase = Phase::Flipping(flip);
                self.unlock(effects);
                return;
            }
            // Marks of losses whose report this process handed to its caller are cleared (rows
            // another process cleared already, or that a commit named again, need nothing); a
            // mark not yet written stays clearable for the flip after the one that writes it.
            if !payloads_only && (!self.clearable.is_empty() || !self.marks.is_empty()) {
                let clearable = self.clearable.as_slice();
                let marks = self.marks.as_slice();
                let clear_mark_at_once = self.plant() == Plant::ClearMarkAtOnce;
                let mut mark_rows = CapVec::<(u64, LostMark, bool)>::with_capacity(marks.len());
                for &(id, mark) in marks {
                    mark_rows.push((id, mark, false));
                }
                // Stable sort + collapse keeps last-writer-wins when duplicate IDs appear in `marks`,
                // while the `bool` flag ensures only the first matching retired row per ID is touched.
                mark_rows.sort_by_key(|&(id, _, _)| id);
                mark_rows.reverse();
                let mut previous = None;
                mark_rows.retain_mut(|row| previous.replace(row.0) != Some(row.0));
                mark_rows.reverse();
                let mut to_clear = CapVec::<(u64, bool)>::with_capacity(clearable.len());
                for &id in clearable {
                    if mark_rows.binary_search_by_key(&id, |&(k, _, _)| k).is_err() {
                        to_clear.push((id, false));
                    }
                }
                to_clear.sort_unstable_by_key(|&(id, _)| id);
                let mut previous = None;
                to_clear.retain_mut(|row| previous.replace(row.0) != Some(row.0));
                for row in m.retired.iter_mut() {
                    if row.log {
                        continue;
                    }
                    if let Ok(idx) = to_clear.binary_search_by_key(&row.id, |&(k, _)| k) {
                        if let Some(flag) = to_clear.get_mut(idx).filter(|flag| !flag.1) {
                            row.lost = None;
                            flag.1 = true;
                        }
                    }
                    if let Ok(idx) = mark_rows.binary_search_by_key(&row.id, |&(k, _, _)| k) {
                        if let Some(mark) = mark_rows.get_mut(idx).filter(|mark| !mark.2) {
                            row.lost = if clear_mark_at_once { None } else { Some(mark.1) };
                            mark.2 = true;
                        }
                    }
                }
            }
            // Files retired past their grace go now: out of the list and unlinked after the slot
            // lands, before another flip can install bytes at the same name.
            // a row marked lost stays until its report is handed, whatever its age.
            //
            // THE UNLINK RULE. A file is unlinked only when no generation a process may still
            // read names it: it left the manifest a grace period ago, and no live lease's holder
            // opened before that (a holder reads the generation it opened on, lazily, for as long
            // as it runs). The one assumption, which the platform gives: a file mapped before its
            // unlink stays readable through its mapping until it is unmapped (POSIX `munmap`; the
            // kernel drops the pages only with the last reference), so a reader that mapped a
            // segment is never hurt by the unlink, and one that has not is held off by the rule.
            let mut removals = CapVec::new();
            if let Some(seg) = folded.as_ref().filter(|slice| slice.stats.aborted).and_then(|slice| slice.seg) {
                // Another writer may already be preparing to publish the same canonical name.
                // Give it the same grace and reader protection as any other orphan.
                retire(&mut m, seg.id, false);
            }
            if let Some(through) = self.session_scan_ns.take().filter(|_| !payloads_only)
                .and_then(|scanned_ns| self.retired_through(m.leases.iter().map(|it| it.opened_ns), now_ns, scanned_ns))
            {
                m.retired.retain(|it| {
                    if it.lost.is_some() || it.since_ns > through {
                        return true;
                    }
                    with (alloc = scratch) {
                        removals.push(if it.log { self.log_file(it.id) } else { self.segment_file(it.id) });
                    }
                    false
                });
            }
            // The log: a new one past its bound, the old one retired.
            //
            // Every segment row goes through `format::Row::new`, the check every later open reads
            // it through: a manifest no open would read is never written. The flip is refused
            // before the log or the slot is touched, and the store stops naming the segment
            // ([`Plain::flipped`]): the command that built it fails, not the next one.
            let most = self.tiers().segment_most();
            let original = disk.as_ref().map_or(&self.manifest, |base| &base.manifest);
            let mut patch = match link.map(|(prev, chain)| match projection {
                Some(view) => view.finish(original, &m, prev, chain),
                None => Ok(ManifestDelta::between(original, &m, prev, chain)),
            }).transpose() {
                Ok(patch) => patch,
                Err(why) => return self.refuse_built(flip, folded, why, effects),
            };
            let encoded = match &patch {
                Some(d) => original.validate_delta(d).and_then(|()| d.encode(most)),
                None => m.encode(most),
            };
            let initial_bytes = match encoded {
                Ok(bytes) => bytes,
                Err(why) => return self.refuse_built(flip, folded, why, effects),
            };
            let estimate = aligned(initial_bytes.len().widen_to::<u64>());
            // A log no generation's manifest was read from may be gone: never appended to.
            let appendable = base.chain.is_some() || self.plant() == Plant::AppendToLostLog;
            let mut rotated_old_log = false;
            let (log, at) = match base.slot {
                Some(slot) if appendable && slot.log_end().saturating_add(estimate) <= self.log_limit() => (slot.log, slot.log_end()),
                Some(_) | None => {
                    let Some(seq) = self.seq.checked_add(1) else {
                        let why = StoreError::Manifest { generation, what: "log sequence exhausted", at: 0 };
                        return self.refuse_built(flip, folded, why, effects);
                    };
                    self.seq = seq;
                    let id = format::id_of(LOG_DOMAIN, &[&self.cfg.nonce.to_le_bytes(), &self.seq.to_le_bytes(), &now_ns.to_le_bytes()]);
                    // Truncate must not overwrite the current checkpoint or reuse a
                    // name a reader still holds or this flip is about to unlink.
                    // The original includes rows already moved to removals.
                    if current_log == Some(id)
                        || original.retired.iter().chain(&m.retired).any(|r| r.log && r.id == id)
                        || (!removals.is_empty() && removals.contains(&self.log_file(id)))
                    {
                        let why = StoreError::Manifest { generation, what: "new log name is already in use", at: 0 };
                        return self.refuse_built(flip, folded, why, effects);
                    }
                    if let Some(old) = base.slot {
                        // A rotation cannot depend on a record in the retired log.
                        if let Some(d) = patch.take().filter(|_| sparse) {
                            m = self.manifest.clone();
                            if let Err(why) = m.apply_delta(d) {
                                return self.refuse_built(flip, folded, why, effects);
                            }
                        }
                        retire(&mut m, old.log, true);
                        rotated_old_log = true;
                    }
                    flip.new_log = true;
                    (id, 0)
                }
            };
            // Reuse the single encoded manifest buffer on the 99.9% non-rotating path; only re-encode
            // when rotating an existing log added a retired log row to `m.retired`.
            let bytes = if rotated_old_log {
                match m.encode(most) {
                    Ok(bytes) => bytes,
                    Err(why) => return self.refuse_built(flip, folded, why, effects),
                }
            } else {
                initial_bytes
            };
            let Ok(manifest_len) = u32::try_from(bytes.len()) else {
                let why = StoreError::Manifest { generation, what: "manifest exceeds slot length", at };
                return self.refuse_built(flip, folded, why, effects);
            };
            if manifest_len > MANIFEST_RECORD_MOST {
                let why = StoreError::Manifest { generation, what: "manifest exceeds the record size limit", at };
                return self.refuse_built(flip, folded, why, effects);
            }
            let slot = Slot { generation, log, manifest_at: at, manifest_len, manifest_crc: crc32c::crc32c(&bytes) };
            flip.log = self.log_file(log);
            flip.fresh = fresh;
            replace_linear(&mut flip.files.removals, removals).drop_with(scratch);
            let staged_ok = same_base && !folded.as_ref().is_some_and(|s| s.stats.aborted);
            if !same_base {
                delta = self.sidecar.reload(&m.segments, &m.roots);
            }
            delta.resolve(&self.sidecar, core::mem::replace(&mut self.pending_root_digests, PendingRoots::new()));
            // Keep the selected prefix intact through completion. A failed optional
            // write must leave private records available and never install its bytes.
            for i in 0..self.pending_sidecar.len() {
                if self.pending_sidecar.get(i).is_some_and(|item| delta.live(&self.sidecar, &item.0)) {
                    if i != flip.live_pending {
                        self.pending_sidecar.swap(i, flip.live_pending);
                        for at in [i, flip.live_pending] {
                            if let Some((digest, _)) = self.pending_sidecar.get(at) {
                                self.pending_sidecar_slots.insert(digest.0, at);
                            }
                        }
                    }
                    flip.live_pending += 1;
                }
            }
            flip.sidecar_delta = delta;
            if let Some((effect, replaced, len)) = self.plan_sidecar_effect(
                flip.live_pending, flip.single_append.take(), base_gen, staged_ok, &flip.sidecar_staged, &flip.sidecar_delta,
            ) {
                flip.sidecar_effect = Some(effect);
                flip.sidecar_written = Some((replaced, len));
            } else {
                flip.sidecar_effect = None;
                flip.sidecar_written = None;
            }
            let chain = patch.as_ref().map_or(Chain { checkpoint: slot, chain_len: 0 }, |d| d.chain);
            let pending = match patch {
                Some(d) if same_base && sparse => PendingManifest::Delta(d),
                Some(_) | None => PendingManifest::Full(m),
            };
            // Serialize directory appends under the BLPD lock before the slot.
            // A torn or ahead-of-head tip is a cache miss.
            if !same_base {
                self.extent_reload.get_or_insert(self.extents.bytes);
            }
            if self.extents.active() || !self.pending_extents.is_empty() || !same_base {
                let checksum = match &pending {
                    PendingManifest::Full(next) => next.segment_set_checksum(),
                    PendingManifest::Delta(d) => self.manifest.delta_segment_checksum(d),
                };
                let additions = self.pending_extents.iter().copied()
                    .filter(|(_, loc)| flip.sidecar_delta.live(&self.sidecar, &loc.segment_digest));
                let file = self.extent_file();
                let tag = self.tag(EXTENT_WRITE, 0);
                flip.extent_effect = Some(if same_base && (self.extents.bytes == 0 || self.extents.checkpoint_due()) {
                    let kept = self.extent_locations().filter(|(_, loc)| flip.sidecar_delta.live(&self.sidecar, &loc.segment_digest));
                    let bytes = match super::extent_frames::try_encode(generation, checksum, kept.chain(additions)) {
                        Ok(bytes) => bytes,
                        Err(why) => return self.refuse_built(flip, folded, why, effects),
                    };
                    self.extents.bytes = bytes.len();
                    Effect::WriteUnsynced { file, bytes, tag }
                } else {
                    let prev = if same_base {
                        let current = (self.manifest.generation, self.manifest.segment_set_checksum());
                        if self.extents.synced_head == Some(current) { Some(current) } else { None }
                    } else {
                        None
                    };
                    let bytes = match super::extent_frames::try_encode_delta(generation, checksum, prev, additions) {
                        Ok(bytes) => bytes,
                        Err(why) => return self.refuse_built(flip, folded, why, effects),
                    };
                    self.extents.bytes = self.extents.bytes.saturating_add(bytes.len());
                    Effect::Append { file, bytes, tag }
                });
            }
            flip.next = Some((slot, chain, pending));
            let first = if flip.new_log {
                flip.manifest_bytes = bytes;
                Effect::Truncate { file: flip.log.share(), len: 0, tag: self.tag(LOG_TRUNCATE, 0) }
            } else {
                Effect::WriteAt { file: flip.log.share(), at, bytes, tag: self.tag(LOG_WRITE, 0) }
            };
            if let Change::Commit { segs, .. } = &mut flip.change {
                flip.files.installing.extend_from_iter(segs.iter_mut().filter_map(|item| {
                    item.staged.take().map(|temp| (temp, item.file.share()))
                }));
            }
            // Both standalone and folded slices pass through apply_slice, which preserves
            // the seal only when the locked manifest already names a durable local copy.
            let copy = match &mut flip.change {
                Change::Compact { seg, staged, .. } => staged.take().map(|temp| (*seg, temp)),
                Change::Commit { .. } => folded.as_mut().and_then(|slice| slice.staged.take().map(|temp| (slice.seg, temp))),
                Change::Stamp | Change::Adopt { .. } | Change::Publish { .. } | Change::Seal { .. } => None,
            };
            if let Some((seg, temp)) = copy {
                match seg {
                    Some(output) if !output.sealed => flip.files.installing.push((temp, self.segment_file(output.id))),
                    Some(_) | None => flip.files.unused_staged.push(temp),
                }
            }
            // Reserve all indices before issuing any irreversible install or slot write.
            let width = early.len().max(flip.files.removals.len()).max(flip.files.installing.len());
            let Some(end) = self.flip_base.checked_add(width.saturate::<u32>()) else {
                return self.refuse_built(flip, folded, StoreError::Other { what: "flip tag space exhausted" }, effects);
            };
            self.flip_end = self.flip_end.max(end);
            flip.deferred = Some(first);
            flip.files.installing.reverse();
            if early.is_empty() {
                if let Err(why) = Self::install_segment_or_write_log(&mut flip, self.tag(INSTALL_SEGMENT, 0), effects) {
                    return self.refuse_built(flip, folded, why, effects);
                }
            } else {
                // The planted bug: what the slice replaced is unlinked first, while the generation
                // on disk names it, and the log waits for the unlinks.
                flip.stage = FlipStage::Early(Outstanding::new(early.len(), self.alloc.clone()));
                early.reverse();
                for (i, file) in core::iter::from_fn(|| early.pop()).enumerate() {
                    effects.push(Effect::Remove { file, tag: self.tag(REMOVE, i.saturate::<u32>()) });
                }
            }
            // The folded slice's outcome, for [`Plain::flipped`].
            if !payloads_only {
                self.folding = folded;
            }
            self.phase = Phase::Flipping(flip);
        }
    }

    fn install_segment_or_write_log(flip: &mut Flip<A>, tag: EffectTag, effects: &mut EffectList) -> Result<(), StoreError> {
        if let Some((from, to)) = flip.files.installing.last() {
            flip.stage = FlipStage::Installing;
            let index = (flip.files.installing.len() - 1).widen_to::<u64>();
            let tag = EffectTag(tag.0.wrapping_add(index));
            effects.push(Effect::RenameUnsynced { from: from.share(), to: to.share(), tag });
        } else {
            flip.stage = if flip.new_log { FlipStage::Truncating } else { FlipStage::WritingLog };
            effects.push(flip.deferred.take().ok_or(StoreError::Unfinished { what: "missing deferred log write" })?);
        }
        Ok(())
    }

    /// Order the extent directory before the full durability flush that
    /// persists newly installed names, including a checkpoint's new inode.
    fn write_extents_or_sync_dir(&mut self, effects: &mut EffectList) {
        let Phase::Flipping(flip) = &mut self.phase else { return self.fail_completion(StoreError::Unfinished { what: "a manifest is being installed" }, effects) };
        if let Some(effect) = flip.extent_effect.take() {
            flip.stage = FlipStage::WritingExtent { append: matches!(effect, Effect::Append { .. }) };
            effects.push(effect);
        } else if flip.durability.flushes_flip() && self.plant() != Plant::SkipDirSync {
            if let Phase::Flipping(flip) = &mut self.phase {
                flip.stage = FlipStage::SyncingDirectory;
            }
            effects.push(Effect::SyncDir { dir: self.cfg.dir.share().into(), tag: self.tag(DIR_SYNC, 0) });
        } else {
            self.write_slot(effects);
        }
    }

    /// The flip's writes to the head, one after another, the slot last. The slot landing is
    /// the commit point: everything else a flip writes (a fresh head's cache tag and its
    /// other slot blanked) is written, and has succeeded, before it, so no write of a flip can
    /// fail once its generation is on disk. A flip that commits and then stops would leave a
    /// durable generation whose news (the losses an open found and retired, a commit's
    /// outcome) dies with the process (seed 875559 of the property tests' former engine: an open's fresh flip retired the
    /// orphans a power cut left, its slot landed beside a failed cache tag write, it stopped,
    /// and the next open found them retired and reported none).
    fn write_slot(&mut self, effects: &mut Vec<Effect>) {
        let Phase::Flipping(flip) = &mut self.phase else { return self.fail_completion(StoreError::Unfinished { what: "head write outside a flip" }, effects) };
        if let Some(sidecar_effect) = flip.sidecar_effect.take() {
            flip.stage = FlipStage::WritingSidecar;
            effects.push(sidecar_effect);
            return;
        }
        if flip.fresh {
            flip.stage = FlipStage::WritingSlot(SlotStep::CacheTag);
            let tag_file = self.name(CACHEDIR_TAG);
            effects.push(Effect::WriteUnsynced { file: tag_file, bytes: CACHEDIR_SIGNATURE.to_vec(), tag: self.tag(SLOT_WRITE, 1) });
        } else {
            self.write_the_slot(effects);
        }
    }

    /// No slot was whole, so the other may hold a torn one: blanked in place (it holds nothing
    /// to lose), so the trace is reported once, at the open that found it.
    fn blank_other_slot(&mut self, effects: &mut Vec<Effect>) {
        let Phase::Flipping(flip) = &mut self.phase else { return self.fail_completion(StoreError::Unfinished { what: "head write outside a flip" }, effects) };
        flip.stage = FlipStage::WritingSlot(SlotStep::Blank);
        let Some(slot) = flip.next.as_ref().map(|next| next.0) else { return self.fail_completion(StoreError::Unfinished { what: "missing built head slot" }, effects) };
        let [even, odd] = SLOT_AT;
        let other = if slot.generation % 2 == 0 { odd } else { even };
        effects.push(Effect::WriteAt { file: self.head.share(), at: other, bytes: vec![0u8; format::SLOT], tag: self.tag(SLOT_WRITE, 2) });
    }

    /// The commit point. Every flip, the first included, writes one 64-byte slot in place in
    /// the head the open made at its full length: inside one sector, never extending or
    /// rewriting the file, so a tear can destroy only the slot being written, never the one
    /// before it. The first flip has no slot before it: a tear of it leaves none whole, and
    /// the next open reads the directory's segments from their footers and reports them.
    fn write_the_slot(&mut self, effects: &mut Vec<Effect>) {
        let Phase::Flipping(flip) = &mut self.phase else { return self.fail_completion(StoreError::Unfinished { what: "head write outside a flip" }, effects) };
        flip.stage = FlipStage::WritingSlot(SlotStep::Publish);
        let Some(slot) = flip.next.as_ref().map(|next| next.0) else { return self.fail_completion(StoreError::Unfinished { what: "missing built head slot" }, effects) };
        let [even, odd] = SLOT_AT;
        let at = if slot.generation % 2 == 0 { even } else { odd };
        effects.push(Effect::WriteAt { file: self.head.share(), at, bytes: slot.encode().to_vec(), tag: self.tag(SLOT_WRITE, 0) });
    }

    /// The flip's writes are done (or it was refused): let go of the lock.
    fn unlock(&mut self, effects: &mut Vec<Effect>) {
        if let Phase::Flipping(flip) = &mut self.phase {
            flip.stage = FlipStage::AwaitingUnlock;
        }
        self.holds_lock = false;
        effects.push(Effect::Unlock { lock: self.tag(LOCK, self.lock_index), tag: self.tag(UNLOCK, 0) });
    }

    /// Retire the now-unreferenced names while still holding the lock. A commit installing
    /// the same digest can then publish its private copy without a pending unlink stealing it.
    fn retire_then_unlock(&mut self, publication: Publication, effects: &mut EffectList) {
        let tags = self.cfg.tags.wrapping_add(u64::from(self.flip_base));
        let Phase::Flipping(flip) = &mut self.phase else { return self.fail_completion(StoreError::Unfinished { what: "retirement follows the slot" }, effects) };
        if flip.durability.flushes_flip() != matches!(publication, Publication::HeadSynced) {
            return self.fail_completion(StoreError::Unfinished { what: "wrong publication fence" }, effects);
        }
        if flip.files.removals.is_empty() {
            self.unlock(effects);
            return;
        }
        flip.stage = FlipStage::Retiring(Outstanding::new(flip.files.removals.len(), self.alloc.clone()));
        for (i, file) in flip.files.removals.iter().enumerate() {
            effects.push(Effect::Remove { file: file.share(), tag: tag_of(tags, RETIRE_FILE, i.saturate::<u32>()) });
        }
    }

    fn refresh_sidecar(&mut self) {
        self.extent_reload.get_or_insert(self.extents.bytes);
        self.extents.position_from(&self.manifest, 0);
        let mut delta = self.sidecar.reload(&self.manifest.segments, &self.manifest.roots);
        delta.resolve(&self.sidecar, PendingRoots::new());
        for digest in delta.retired_segments() {
            self.extents.retire(digest);
        }
        self.sidecar.apply(delta, |id| self.by_id.contains_key(&id));
        self.rebuild_root_positions();
        self.sidecar.bind_generation(self.manifest.generation);
    }

    /// Unlocked: the new generation is this process's. Map what it names.
    fn flipped(&mut self, effects: &mut Vec<Effect>) {
        let Phase::Flipping(flip) = core::mem::replace(&mut self.phase, Phase::Broken) else { return self.fail_completion(StoreError::Unfinished { what: "unlock outside a flip" }, effects) };
        let mut flip = *flip;
        let refused = flip.refused.is_some();
        if refused || flip.aborted {
            let storage = Erased::new(&flip.files.alloc);
            with (alloc = storage.handle()) {
                flip.change.discard_staged(&mut flip.files.unused_staged);
                flip.files.installing.reverse();
                while let Some((from, _)) = flip.files.installing.pop() {
                    flip.files.unused_staged.push(from);
                }
            }
        }
        if let Some(staged) = flip.sidecar_staged {
            effects.push(Effect::Remove { file: staged.file, tag: self.tag(SIDECAR_CLEANUP, 0) });
        }
        flip.files.unused_staged.reverse();
        while let Some(file) = flip.files.unused_staged.pop() {
            // A recoverable refusal keeps the command-private payloads for its next commit.
            if !refused || !self.staged_segments.iter().any(|item| item.temp_file == file) {
                effects.push(self.remove_staged(file));
            }
        }
        if let Some(why) = flip.refused {
            self.keep_private_sidecars();
            let (scope, roots, segs) = match flip.change {
                Change::Commit { scope, roots, segs, .. } => (scope, roots, segs),
                Change::Stamp | Change::Adopt { .. } | Change::Compact { .. } | Change::Publish { .. } | Change::Seal { .. } => {
                    self.fail_completion(why, effects);
                    return;
                }
            };
            // A row no open would read is a bug of this blaze, not of the change: the store
            // stops, so every later ask of this command (its cleanup, its seal) fails with it.
            let stops = matches!(why, StoreError::Row { .. });
            self.commit_refused(scope, why.clone(), roots, segs, effects);
            if stops {
                self.fail_completion(why, effects);
            }
            return;
        }
        if flip.map_all_retry {
            self.retry_commit = Some(flip.change);
            self.map_pending(Then::RetryCommit, effects);
            return;
        }
        if flip.materialize {
            let Change::Commit { scope, segs, started_ns, roots } = flip.change else { return self.fail_completion(StoreError::Unfinished { what: "only a commit materializes" }, effects) };
            self.materialize_already_named(scope, segs, started_ns, roots, effects);
            return;
        }
        if flip.carry {
            let Change::Commit { scope, segs, started_ns, roots } = flip.change else { return self.fail_completion(StoreError::Unfinished { what: "only a commit carries" }, effects) };
            self.carry(scope, segs, started_ns, roots, effects);
            return;
        }
        if flip.carry_probe_retry {
            self.carry_probe_rounds = self.carry_probe_rounds.saturating_add(1);
            self.retry_commit = Some(flip.change);
            self.map_pending(Then::RetryCarryProbe, effects);
            return;
        }
        if flip.union_retry {
            self.union_rounds = self.union_rounds.saturating_add(1);
            if let Some(Base { slot, manifest, chain }) = flip.refreshed {
                self.chain = chain;
                self.slot = slot;
                self.manifest = manifest;
                self.invalidate_reach();
                self.refresh_sidecar();
                self.leased = self.manifest.leases.iter().any(|it| it.holder == self.cfg.nonce);
                self.retain_reclaimed_leases();
            }
            self.retry_commit = Some(flip.change);
            self.map_pending(Then::RetryUnion, effects);
            return;
        }
        if flip.aborted {
            self.pending_extents.clear();
            self.keep_private_sidecars();
            let Change::Compact { seg, mut stats, .. } = flip.change else { return self.fail_completion(StoreError::Unfinished { what: "only a compaction aborts" }, effects) };
            stats.aborted = true;
            let mut refreshed = false;
            if let Some(Base { slot, manifest, chain }) = flip.refreshed {
                self.chain = chain;
                let same_reach = hash_roots(&manifest.roots) == hash_roots(&self.manifest.roots)
                    && hash_leases(&manifest.leases) == hash_leases(&self.manifest.leases)
                    && self.dropped.is_empty();
                self.slot = slot;
                self.manifest = manifest;
                if !same_reach {
                    self.invalidate_reach();
                }
                self.refresh_sidecar();
                self.leased = self.manifest.leases.iter().any(|it| it.holder == self.cfg.nonce);
                self.retain_reclaimed_leases();
                refreshed = true;
            }
            self.sliced = Some(stats);
            if let Some(seg) = seg {
                // The lock is gone. Recheck ownership under the next flip lock before
                // retiring a copy another writer may have published in the meantime.
                let owner = Erased::new(&self.alloc);
                with alloc = owner.handle() { self.orphans.push((seg.id, false)); }
            }
            if refreshed {
                self.map_new(Then::CompactAborted(stats), effects);
            } else {
                self.enter_ready();
            }
            return;
        }
        let Some((slot, chain, manifest)) = flip.next else {
            return self.fail_completion(StoreError::Unasked { op: UNLOCK, index: 0, phase: "before building a flip" }, effects);
        };
        self.direct_extent = None;
        let payloads_only = matches!(flip.change, Change::Commit { scope: CommitScope::PayloadsOnly, .. });
        let late_stage_sync = flip.durability.orders_before_flip() && self.plant() == Plant::FlipBeforeSync;
        let mut released_commit = false;
        let then = match flip.change {
            Change::Commit { scope, segs, roots, .. } => {
                // Pop in publication order and retain the buffer for the next commit.
                self.staged_segments.reverse();
                while let Some(item) = self.staged_segments.pop() {
                    if late_stage_sync {
                        let owner = Erased::new(&self.alloc);
                        with alloc = owner.handle() { self.late_sync.push(item.canonical_file.share()); }
                    }
                    let Some(mapped) = self.maps.get_mut(item.map_idx) else {
                        self.staged_segments.clear();
                        return self.stop(StoreError::Unfinished { what: "missing renamed mapping" });
                    };
                    mapped.renamed(item.canonical_file);
                }
                self.committing.clear();
                self.committing.extend(segs.iter().map(|it| it.seg.id));
                if !self.committed_in_commit.is_empty() {
                    for &(ns, key) in self.committed_in_commit.iter() {
                        self.relied_reads.remove(&(ns, key.0));
                    }
                    self.committed_in_commit.clear();
                }
                released_commit = self.released || roots.iter().any(|edit| matches!(edit, RootEdit::Release));
                if scope == CommitScope::All {
                    if let Some(slice) = self.folding.take() {
                        self.sliced = Some(Sliced { removed: flip.files.removals.len().saturate::<u32>(), segments: if slice.stats.aborted { 0 } else { slice.stats.segments }, ..slice.stats });
                    }
                }
                Then::Commit
            }
            Change::Stamp | Change::Adopt { .. } | Change::Publish { .. } | Change::Seal { .. } => Then::Stamp,
            Change::Compact { mut stats, .. } => {
                stats.removed = flip.files.removals.len().saturate::<u32>();
                Then::Compact(stats)
            }
        };
        let prev_gen = self.manifest.generation;
        let compact_only = matches!(then, Then::Compact(stats) if !stats.aborted)
            && slot.generation == prev_gen.saturating_add(1)
            && self.dropped.is_empty();
        if !payloads_only {
            self.checked.clear();
            self.dropped.clear();
            self.torn_stamp = false;
            self.orphans.clear();
            // An acknowledgment received before its mark was persisted needs a second flip.
            self.marks.sort_unstable_by_key(|&(id, _)| id);
            self.clearable.retain_mut(|id| self.marks.binary_search_by_key(id, |&(marked, _)| marked).is_ok());
            self.marks.clear();
        }
        self.slot = Some(slot);
        self.chain = Some(chain);
        let mut replacements = Vec::new_in(self.alloc.clone());
        let root_start = match manifest {
            PendingManifest::Full(next) => {
                self.manifest = next;
                self.extents.position_from(&self.manifest, 0);
                None
            }
            PendingManifest::Delta(delta) => {
                // A pure append indexes only the new tail. A positional edit
                // can also move the surviving rows after the first edit.
                let start = delta.segments.removed.first().map(|p| p.0).into_iter()
                    .chain(delta.segments.inserted.first().copied())
                    .fold(self.manifest.segments.len(), usize::min);
                // Projection emits replacements in survivor order, then appends.
                // Keep replacement slots even when earlier rows disappear.
                let mut retired = 0;
                for (at, name) in &delta.roots.removed {
                    let Some(&slot) = self.root_positions.names.get(name.as_str()) else {
                        return self.fail_completion(StoreError::Unfinished { what: "missing removed root slot" }, effects);
                    };
                    let Some(root) = self.manifest.roots.get(*at) else {
                        return self.fail_completion(StoreError::Unfinished { what: "missing removed root row" }, effects);
                    };
                    self.count_reach_work();
                    self.root_positions.remove(slot, root, &self.sidecar);
                    let row = *at - retired;
                    if delta.roots.inserted.get(replacements.len()) == Some(&row)
                        && delta.added.roots.get(replacements.len()).is_some_and(|new| new.name == *name)
                    {
                        replacements.push((row, slot));
                    } else {
                        self.retire_root_slot(slot);
                        retired += 1;
                    }
                }
                let root_start = self.manifest.roots.len() - retired;
                if let Err(why) = self.manifest.apply_delta(delta) {
                    self.rebuild_root_positions();
                    return self.fail_completion(why, effects);
                }
                self.extents.position_from(&self.manifest, start);
                // Reclaim sparse slots once the retired half pays for a dense rebuild.
                (self.root_positions.retired_total <= self.manifest.roots.len()).then_some(root_start)
            }
        };
        if !compact_only {
            self.invalidate_reach();
        }
        for digest in flip.sidecar_delta.retired_segments() {
            self.extents.retire(digest);
        }
        for &(key, loc) in self.pending_extents.iter() {
            if self.extents.row(&self.manifest, loc).is_some() && !self.dropped.contains(&loc.segment) {
                self.extents.insert(key, loc, true);
            }
        }
        self.pending_extents.clear();
        if self.extents.repair {
            self.extents.synced_head = None;
        } else if self.extent_reload.is_none() && self.extents.active() {
            self.extents.synced_head = Some((self.manifest.generation, self.manifest.segment_set_checksum()));
        }
        self.sidecar.apply(flip.sidecar_delta, |id| self.by_id.contains_key(&id));
        if let Some(start) = root_start {
            let appended = (start..self.manifest.roots.len()).zip(self.root_positions.live.len()..);
            for (row, slot) in replacements.into_iter().chain(appended) {
                let Some(root) = self.manifest.roots.get(row) else {
                    return self.fail_completion(StoreError::Unfinished { what: "missing installed root row" }, effects);
                };
                self.count_reach_work();
                if slot == self.root_positions.live.len() {
                    // New nodes can span retired predecessors, even on a pure append.
                    let first = slot & (slot + 1);
                    let prior = if self.root_positions.retired_total == 0 {
                        slot - first
                    } else if let Some(count) = self.live_root_span(first, slot) {
                        count
                    } else {
                        return self.fail_completion(StoreError::Unfinished { what: "missing root rank node" }, effects);
                    };
                    self.count_reach_work();
                    self.root_positions.live.push(prior + 1);
                }
                self.root_positions.insert(slot, root, &self.sidecar);
            }
        } else {
            self.rebuild_root_positions();
        }
        self.sidecar.bind_generation(self.manifest.generation);
        if flip.sidecar_written.is_some() && !self.pending_sidecar.is_empty() {
            let staged = Self::staged_digests(self.staged_segments.as_slice());
            with (alloc = SIDECAR_OWNER.handle()) {
                let mut pending = replace_linear(&mut self.pending_sidecar, CapVec::new());
                self.pending_sidecar_slots.clear();
                pending.reverse();
                let mut i = 0;
                while let Some((digest, record)) = pending.pop() {
                    if staged.contains_key(&digest.0) {
                        self.pending_sidecar_slots.insert(digest.0, self.pending_sidecar.len());
                        self.pending_sidecar.push((digest, record));
                    } else if i < flip.live_pending {
                        self.sidecar.insert_owned(record, |id| self.by_id.contains_key(&id));
                    }
                    i += 1;
                }
            }
        } else {
            self.keep_private_sidecars();
        }
        if let Some((replaced, len)) = flip.sidecar_written {
            self.sidecar.note_written(replaced, len);
        }
        self.leased = self.manifest.leases.iter().any(|it| it.holder == self.cfg.nonce);
        self.retain_reclaimed_leases();
        if matches!(then, Then::Commit) {
            if released_commit {
                self.relied_reads.clear();
                self.relied_segs.clear();
            } else if !self.relied_segs.is_empty() {
                self.rebuild_relied_segs();
            }
        }
        // The slot names the log this flip wrote its manifest to.
        if flip.durability.orders_before_flip() && (self.plant() == Plant::FlipBeforeSync || self.plant() == Plant::MergeFlipsBeforeSync) {
            self.late_sync.reverse();
            for i in 0..self.late_sync.len() {
                let Some(file) = self.late_sync.pop() else { break };
                effects.push(Effect::Barrier { file, tag: self.tag(LATE_SYNC, i.saturate::<u32>()) });
            }
        }
        if let Some(why) = flip.retire_error {
            self.stop(why);
            return;
        }
        self.map_new(then, effects);
    }

    /// Splits a refused or aborted commit's root edits back into `roots_pending` and
    /// `roots_relied` so `needs_commit()` keeps exact semantics.
    #[blaze::max_complexity(O(N))]
    fn restore_root_edits(&mut self, roots: impl IntoIterator<Item = RootEdit>) {
        let roots = roots.into_iter();
        let mut pending = Vec::with_capacity_in(roots.size_hint().0, self.alloc.clone());
        let owner = Erased::new(&self.alloc);
        with alloc = owner.handle() {
            let later_count = self.roots_relied.len();
            for edit in roots {
                if matches!(edit, RootEdit::EnsureFresh { .. } | RootEdit::Set { union: Some(PendingUnion { fresh: true, .. }), .. }) {
                    self.roots_relied.push(edit);
                } else {
                    pending.push(edit);
                }
            }
            // Retried dependencies precede any queued during the failed commit.
            self.roots_relied.rotate_left(later_count);
        }
        let later_pending = core::mem::replace(&mut self.roots_pending, pending);
        self.roots_pending.extend(later_pending);
    }

    /// A refused commit's outcome: `why`, its roots and held records kept for the next.
    fn commit_refused(&mut self, scope: CommitScope, why: StoreError, roots: RootEditVec<A>, segs: SegDoneVec<A>, effects: &mut EffectList) {
        // A carry, union or materialization can refuse between flips. At that point
        // these ordered names belong to the retry itself, not to an active flip.
        let folded = if scope == CommitScope::All { self.folding.take().and_then(|slice| slice.staged) } else { None };
        for file in segs.into_iter().filter_map(|item| item.staged).chain(folded) {
            if !self.staged_segments.iter().any(|item| item.temp_file == file) {
                effects.push(self.remove_staged(file));
            }
        }
        self.direct_extent = None;
        self.pending_extents.clear();
        self.pending_root_digests = PendingRoots::new();
        self.committed = Some(Err(why));
        self.committed_in_commit.clear();
        if scope == CommitScope::All {
            self.restore_root_edits(roots);
        }
        self.enter_ready();
        self.sealed_back();
    }

    /// Re-materializes every `already_named` (`written == false`) segment in `segs` onto disk
    /// from its still-valid open mapping in `self.maps`, outside the flip lock, then retries
    /// the commit's flip once every segment has `written == true`.
    fn materialize_already_named(&mut self, scope: CommitScope, segs: SegDoneVec<A>, started_ns: u64, roots: RootEditVec<A>, effects: &mut EffectList) {
        self.materialize_rounds = self.materialize_rounds.saturating_add(1);
        let mut rest: Vec<NextCommit<A>, A> = Vec::with_capacity_in(segs.len(), self.alloc.clone());
        // A retry must preserve the order of the original commit, including the
        // relative order of new and reused pointer segments. Replace rows in place.
        for (slot, item) in segs.iter().enumerate() {
            if item.written {
                continue;
            }
            let map = match self.checked_mapping(&item.seg) {
                Ok(Some(map)) => map,
                Ok(None) => return self.commit_refused(
                    scope,
                    StoreError::Unfinished { what: "materializing an already_named segment whose open mapping is missing" },
                    roots, segs, effects,
                ),
                Err(why) => return self.commit_refused(scope, why, roots, segs, effects),
            };
            rest.push(NextCommit::Materialize { seg: item.seg, file: item.file.share(), map, slot });
        }
        let next_started = if rest.len() == segs.len() { self.now_ns } else { started_ns };
        rest.reverse();
        let Some(first) = rest.pop() else {
            self.start_flip(Change::Commit { scope, segs, started_ns: next_started, roots }, effects);
            return;
        };
        self.write_segment(first, Why::Commit { scope, started_ns: next_started, roots, rest, done: segs, materializing: None }, effects);
    }

    /// One round of a commit carrying forward the records its roots name whose segment a
    /// slice replaced since this process read it (`carrying`, listed by the flip that found
    /// them, which unlocked without flipping): each copied from this process's own mapping of
    /// the retired file (valid: the unlink rule keeps the file while the lease of a holder
    /// that opened before its retirement lives, and a mapping outlives an unlink) with its CRC
    /// as recorded, into its original namespace and lifetime stream without the lock. The flip is
    /// then asked again, naming the commit's segments and it. The records are the commit's
    /// own from then on: no longer reused, so nothing more is checked of them. Counted in
    /// [`Plain::carried`].
    fn carry(&mut self, scope: CommitScope, segs: SegDoneVec<A>, started_ns: u64, mut roots: Vec<RootEdit, A>, effects: &mut Vec<Effect>) {
        self.carry_rounds += 1;
        let mut stream_idx: Map<(u64, u8), usize, BuildKeyHasher, A> = Map::new(MapOpts {
            hasher: BuildKeyHasher::default(),
            alloc: self.alloc.clone(),
            capacity: None,
        });
        let owner = Erased::new(self.alloc.clone());
        with alloc = owner.handle() {
            let mut streams = CapVec::<Batch>::new();
            let mut extents = CapVec::<Batch>::new();
            let carrying = replace_linear(&mut self.carrying, CapVec::new());
            for &(segment, key) in carrying.iter() {
                let rounds = self.carry_rounds;
                let stop = |why| StoreError::SweptUnder { key, rounds, why };
                // A miss in the original mapping cannot be filled from another namespace.
                let found = self.by_id.get(&segment).and_then(|&at| self.probe(at, &Key(key)));
                let Some((at, entry)) = found else {
                    return self.commit_refused(scope, stop(CarryStop::Unmapped { segment }), roots, segs, effects);
                };
                if ReservedTag::Pointer.is(entry.tag) {
                    // A pointer's carried value would read as its newest: not carried.
                    return self.commit_refused(scope, stop(CarryStop::Pointer { segment }), roots, segs, effects);
                }
                let Some(mapped) = self.maps.get(at) else {
                    return self.commit_refused(scope, stop(CarryStop::Unmapped { segment }), roots, segs, effects);
                };
                let namespace = mapped.seg().namespace;
                let temperature = mapped.seg().temperature;
                if !self.cfg.writes.contains(&namespace) {
                    return self.commit_refused(scope, stop(CarryStop::ReadOnly { segment, namespace }), roots, segs, effects);
                }
                if extent_entry(mapped, entry) {
                    // A carried key is a new singleton even when the retired input
                    // held a run. Strip its run padding and recompute its BLPS CRC.
                    let Some(loc) = mapped.checked_extent_location(entry) else {
                        return self.commit_refused(scope, stop(CarryStop::InvalidExtent { segment }), roots, segs, effects);
                    };
                    let Some(record) = record_len(loc.payload_len, false)
                        .and_then(|len| mapped.payload(&entry).get(..len.widen_to::<usize>()))
                    else {
                        return self.commit_refused(scope, stop(CarryStop::InvalidExtent { segment }), roots, segs, effects);
                    };
                    let mut batch = Batch::new(namespace).with_temperature(temperature);
                    if let Err(error) = batch.put(Key(key), entry.tag, record) {
                        return self.commit_refused(scope, error.into_store(entry.tag), roots, segs, effects);
                    }
                    extents.push(batch);
                    continue;
                }
                let stream = (namespace.0, match temperature {
                    format::Temperature::Cold => 0u8,
                    format::Temperature::Warm => 1u8,
                    format::Temperature::Hot => 2u8,
                });
                let idx = match stream_idx.entry(stream) {
                    HashEntry::Occupied(occupied) => *occupied.get(),
                    HashEntry::Vacant(vacant) => {
                        let idx = streams.len();
                        streams.push(Batch::new(namespace).with_temperature(temperature));
                        *vacant.insert(idx)
                    }
                };
                let Some(out) = streams.get_mut(idx) else {
                    return self.commit_refused(scope, StoreError::Unfinished { what: "missing carry stream" }, roots, segs, effects);
                };
                if let Err(error) = out.put_known(&entry, mapped.payload(&entry)) {
                    return self.commit_refused(scope, error.into_store(entry.tag), roots, segs, effects);
                }
            }
            self.touches.retain_mut(|it| carrying.binary_search(it).is_err());
            if !carrying.is_empty()
                && self.cfg.liveness == Liveness::Reached
                && !self.released
                && !roots.iter().any(|edit| matches!(edit, RootEdit::Lease { .. } | RootEdit::Release))
            {
                roots.push(RootEdit::Lease { since: self.opened_generation.saturating_add(1), opened_ns: self.opened_ns });
            }
            self.carried += carrying.len().widen_to::<u64>();
            streams.reverse();
            extents.reverse();
            let batches = core::iter::from_fn(|| streams.pop()).chain(core::iter::from_fn(|| extents.pop()));
            self.write_extra_commit_batches(scope, batches, segs, started_ns, roots, effects);
        }
    }

    fn write_extra_commit_batches(&mut self, scope: CommitScope, batches: impl IntoIterator<Item = Batch>, segs: SegDoneVec<A>, started_ns: u64, roots: RootEditVec<A>, effects: &mut EffectList) {
        let no_split = self.plant() == Plant::CommitNoSplit;
        let mut rest = self.alloc_vec();
        for batch in batches {
            match laid_of_split(batch, self.tiers().segment_most(), no_split, self.alloc.clone()) {
                Ok(laid) => rest.extend(laid.into_iter().map(NextCommit::Laid)),
                Err(why) => return self.commit_refused(scope, why, roots, segs, effects),
            }
        }
        if let Err(why) = self.record_committed_keys(&rest) {
            return self.commit_refused(scope, why, roots, segs, effects);
        }
        rest.reverse();
        let Some(first) = rest.pop() else {
            self.start_flip(Change::Commit { scope, segs, started_ns, roots }, effects);
            return;
        };
        self.write_segment(first, Why::Commit { scope, started_ns, roots, rest, done: segs, materializing: None }, effects);
    }

    /// Refreshes any [`RootEdit::Set`] carrying monotonic [`PendingUnion`] metadata against the
    /// newly adopted on-disk manifest, writes any newly-unioned [`ReservedTag::IndexedRoot`]
    /// records outside the flip lock, refreshes `self.touches`, and retries the flip.
    fn retry_union_commit<P: Par>(
        &mut self,
        segs: SegDoneVec<A>,
        started_ns: u64,
        mut roots: RootEditVec<A>,
        par: &P,
        effects: &mut EffectList,
    ) {
        let mut out = Batch::new(Namespace::LOCAL);
        let now_ns = self.now_ns;
        for edit in roots.iter_mut() {
            let RootEdit::Set { name, key, union: Some(u), renew_only: false, .. } = edit else { continue };
            let cur_key = self.named_row(name).filter(|root| root.live_at(now_ns)).map(|root| Key(root.key));
            if cur_key.is_none() || cur_key == u.expected_base || cur_key == Some(*key) {
                continue;
            }
            with (alloc = SIDECAR_OWNER.handle()) {
                let mut merged = CapVec::with_capacity(u.added.len().saturating_add(16));
                merged.extend_from_slice(&u.added);
                if let Some(ck) = cur_key {
                    if let Some(got) = self.get_mapped_in(&[Namespace::LOCAL], &ck) {
                        if reach_of(got.tag) != TagReach::Indexes {
                            let tag = got.tag;
                            merged.free();
                            return self.commit_refused(CommitScope::All, StoreError::NotAnIndex { root: ck.0, key: ck.0, tag }, roots, segs, effects);
                        }
                        for chunk in got.bytes.chunks_exact(32) {
                            if let Some(&raw) = crate::prefix::<32>(chunk) {
                                merged.push(Key(ContentId(raw)));
                            }
                        }
                    } else if self.plant() == Plant::PoisonOnDanglingRoot {
                        merged.free();
                        return self.commit_refused(CommitScope::All, StoreError::RootGone { generation: self.manifest.generation, key: ck.0 }, roots, segs, effects);
                    }
                }
                let bytes = sorted_keys(&merged);
                merged.free();
                let count = (bytes.len() / 32).widen_to::<u64>();
                let most = ROOT_INDEXES_MOST.widen_to::<u64>();
                if count > most {
                    return self.commit_refused(CommitScope::All, StoreError::IndexOver { keys: count, most }, roots, segs, effects);
                }
                let new_key = Key(ContentId::of(INDEXED_ROOT_DOMAIN, &bytes));
                let tag = ReservedTag::IndexedRoot.tag();
                if self.get_mapped_in(&[Namespace::LOCAL], &new_key).is_none() && out.entries.iter().all(|e| e.key != new_key.0) {
                    if let Err(err) = out.put(new_key, tag, &bytes) {
                        return self.commit_refused(CommitScope::All, err.into_store(tag), roots, segs, effects);
                    }
                    if let Some(held) = self.sealed.iter_mut().find(|h| h.batch.namespace == Namespace::LOCAL) {
                        if let Err(err) = held.put(new_key, tag, &bytes) {
                            return self.commit_refused(CommitScope::All, err.into_store(tag), roots, segs, effects);
                        }
                    } else {
                        let mut held = Held::new(Namespace::LOCAL);
                        if let Err(err) = held.put(new_key, tag, &bytes) {
                            return self.commit_refused(CommitScope::All, err.into_store(tag), roots, segs, effects);
                        }
                        let storage = Erased::new(&self.alloc);
                        with (alloc = storage.handle()) { self.sealed.push(held); }
                    }
                }
                *key = new_key;
                u.expected_base = cur_key;
                u.fresh = false;
            }
        }
        if self.cfg.liveness == Liveness::Reached {
            self.reused_now_ns = now_ns;
            with (alloc = SIDECAR_OWNER.handle()) {
                let mut sidecars = CapVec::new();
                match self.reused_par(&roots, now_ns, par, &mut sidecars) {
                    Ok(touches) => {
                        replace_linear(&mut self.touches, touches).drop_with_fn(&self.alloc, drop);
                        sidecars.reverse();
                        while let Some((digest, rec)) = sidecars.pop() {
                            self.record_pending_sidecar(digest, rec);
                        }
                    }
                    Err(why) => return self.commit_refused(CommitScope::All, why, roots, segs, effects),
                }
            }
        }
        self.stage_commit_root_sidecars(&roots, &[&out], &[], par);
        if out.is_empty() {
            self.start_flip(Change::Commit { scope: CommitScope::All, segs, started_ns, roots }, effects);
            return;
        }
        self.write_extra_commit_batches(CommitScope::All, [out], segs, started_ns, roots, effects);
    }

    /// Records this process's commits carried forward, ever ([`CARRY_ROUNDS`]): the store's
    /// count of commits that met a slice landing under them and lost nothing.
    pub fn carried(&self) -> u64 {
        self.carried
    }

    /// Rounds the current (or most recent) commit re-materialized an unlinked `already_named`
    /// segment from `Plain::maps` ([`Plain::materialize_already_named`]).
    pub fn materialize_rounds(&self) -> u32 {
        self.materialize_rounds
    }

    /// A refused commit's held records are held again, for the next.
    fn sealed_back(&mut self) {
        for old in &self.sealed {
            let Some(held) = self.held.iter_mut().find(|it| it.batch.namespace == old.batch.namespace) else {
                let namespace = old.batch.namespace;
                return self.stop(StoreError::NotWritable { namespace });
            };
            for entry in &old.batch.entries {
                let key = Key(entry.key);
                if held.at.contains_key(&key) {
                    continue;
                }
                let index = held.batch.entries.len();
                if let Err(err) = held.batch.put_known(entry, old.batch.payload(entry)) {
                    let why = err.into_store(entry.tag);
                    return self.stop(why);
                }
                held.at.insert(key, index);
            }
        }
        self.sealed.clear();
    }

    // ---- adopting a generation ----

    /// Maps each segment of this process's manifest it has not mapped; then what `then` says.
    fn map_new(&mut self, then: Then, effects: &mut Vec<Effect>) {
        // Lazy until whole: no unrelated prior-boot row is mapped before a probe or Sidecar match
        // reaches it (probe.rs). On `Then::Commit` we still map ONLY the segment(s) this commit
        // just wrote (`self.committing`, same boot = O(1), 0 BLAKE3) so `At::Held` lookups and
        // `open_files` stay valid without touching unrelated prior-boot segments.
        if then == Then::Commit && !self.committing.is_empty() {
            // Resolve the published rows once for accounting and lazy mapping. An
            // incomplete position index may miss a row, so scan once in that case.
            let mut rows = self.alloc_vec();
            rows.extend(self.committing.iter().filter_map(|&id| self.extents.named_row(&self.manifest, id)));
            if rows.len() == self.committing.len() {
                rows.sort_unstable();
                rows.dedup();
            } else {
                rows.clear();
                let mut ids = self.committing.clone();
                ids.sort_unstable();
                rows.extend(self.manifest.segments.iter().enumerate()
                    .filter_map(|(i, seg)| ids.binary_search(&seg.id).is_ok().then_some(i)));
            }
            if !self.eager {
                if let Err(why) = self.map_requests.reserve(rows.len()) {
                    return self.fail_completion(why, effects);
                }
            }
            for i in rows {
                let Some(&seg) = self.manifest.segments.get(i) else { return self.fail_completion(StoreError::Unfinished { what: "missing mapping row" }, effects) };
                let mapped = match self.checked_mapping(&seg) {
                    Ok(mapped) => mapped,
                    Err(why) => return self.fail_completion(why, effects),
                };
                self.written_here = self.written_here.saturating_add(seg.file_len());
                self.segments_here = self.segments_here.saturating_add(1);
                if !self.eager && seg.local && mapped.is_none() && !self.dropped.contains(&seg.id) {
                    self.queue_map(i, seg.id, effects);
                }
            }
            if !self.map_requests.live.is_empty() {
                self.await_maps(then);
                return;
            }
        }
        if !self.eager && !(then == Then::Open && self.plant() == Plant::MapsAllAtOpen) {
            self.mapped(then, effects);
            return;
        }
        self.map_pending(then, effects);
    }

    fn mapping_rows(&self, carry_probe: bool) -> &[Segment] {
        if carry_probe { self.carry_probe_segs.as_slice() } else { self.manifest.segments.as_slice() }
    }

    /// Retries can reuse deferred mappings. A carry probe indexes the refreshed delta
    /// instead of the current manifest, including when the map completes.
    fn map_pending(&mut self, then: Then, effects: &mut Vec<Effect>) {
        let carry_probe = then == Then::RetryCarryProbe;
        let retry = matches!(then, Then::RetryCommit | Then::RetryCarryProbe | Then::RetryUnion);
        if retry {
            // RetryUnion can have adopted a different generation. Do not count
            // a parked mapping that order_view would discard after this pass.
            self.prune_unchecked();
        }
        let needs_map = |store: &Self, seg: &Segment| {
            seg.local && !store.by_id.contains_key(&seg.id) && !store.dropped.contains(&seg.id)
                && !(retry && !carry_probe && store.unchecked.contains_key(&seg.id))
        };
        let rows = self.mapping_rows(carry_probe);
        let len = rows.len();
        let mut to_map = 0usize;
        let mut sealed_to_map = 0usize;
        for seg in rows {
            if seg.local {
                if let Err(why) = self.checked_mapping(seg) {
                    return self.fail_completion(why, effects);
                }
            }
            if needs_map(self, seg) {
                to_map += 1;
                if self.boot.proof(seg) == ProofKind::Sealed {
                    sealed_to_map += 1;
                }
            }
        }
        if to_map == 0 {
            self.mapped(then, effects);
            return;
        }
        if let Err(why) = self.map_requests.reserve(to_map) {
            return self.fail_completion(why, effects);
        }
        self.reserve_maps(to_map, sealed_to_map, effects);
        // Issuing a request leaves mapping eligibility unchanged.
        for row in 0..len {
            let Some(&seg) = self.mapping_rows(carry_probe).get(row) else { return self.fail_completion(StoreError::Unfinished { what: "missing pending mapping row" }, effects) };
            if needs_map(self, &seg) {
                self.queue_map(row, seg.id, effects);
            }
        }
        self.await_maps(then);
    }

    /// All ways of proving a map, including a deferred first hit, make it
    /// eligible for sidecar backfill at the same point.
    fn register_map(&mut self, proved: Verified) -> usize {
        let at = self.maps.len();
        let seg = proved.seg();
        self.by_id.insert(seg.id, at);
        self.sidecar.mapped(&seg.digest);
        let storage = Erased::new(&self.alloc);
        with (alloc = storage.handle()) { self.maps.push(proved); }
        at
    }

    /// Count the same full verification for eager, parked and privately staged maps.
    fn check_map_par<P: Par>(&mut self, it: Unverified, par: &P) -> Result<Verified, (Segment, FileName, StoreError)> {
        let id = it.seg().id;
        let mut checks = self.checks.get();
        let result = Verified::check_par(it, self.boot, &mut checks, par, &self.alloc);
        self.checks.set(checks);
        let storage = Erased::new(&self.alloc);
        with (alloc = storage.handle()) { self.checked_ids.push(id); }
        result
    }

    /// A row proof checks framing and index. Other maps need a full check before use.
    fn on_map_par<P: Par>(&mut self, row: usize, index: u32, done: Done, par: &P) -> Result<(), StoreError> {
        let is_carry_probe = matches!(self.phase, Phase::Mapping { then: Then::RetryCarryProbe, .. });
        let seg = self.mapping_rows(is_carry_probe).get(row).copied()
            .ok_or(StoreError::Unasked { op: MAP, index, phase: "mapping a segment" })?;
        let slot = if self.parks() { 0 } else { row };
        let file = self
            .pending_map_files
            .get_mut(slot)
            .and_then(Option::take)
            .unwrap_or_else(|| self.segment_file(seg.id));
        let generation = self.manifest.generation;
        let kind = self.boot.proof(&seg);
        // Both request tables admit only a mapping or an I/O failure.
        let Done::Mapped(map) = done else {
            if is_carry_probe {
                // A newly landed segment in `m.segments` was rotated again before we mapped it;
                // the retried flip will re-read `m` and observe its successor.
                return Ok(());
            }
            // A segment this boot's generation names that cannot be mapped: something
            // outside blaze removed it.
            let why = self.cfg.io(MAPPING, &file, &done).unwrap_or(StoreError::Unasked { op: MAP, index, phase: "mapping a segment" });
            if kind != ProofKind::Recorded {
                // Decided once every map is in, by whether the directory still holds it.
                let storage = Erased::new(&self.alloc);
                with (alloc = storage.handle()) { self.unopened.push((seg, file, why)); }
                return Ok(());
            }
            return Err(why);
        };
        let unverified = Unverified::new(seg, file, map);
        let proved = match Verified::from_row(unverified, self.boot) {
            Err(why @ StoreError::Layout { .. }) if kind == ProofKind::Sealed => {
                Err((seg, self.segment_file(seg.id), why))
            }
            Err(why) => return Err(why),
            Ok(Ok(proved)) => Ok(proved),
            Ok(Err(it)) if kind == ProofKind::Recorded => {
                return Err(StoreError::Changed { segment: seg.id, generation, len: it.len(), named: seg.file_len() });
            }
            Ok(Err(it)) if kind == ProofKind::Sealed => {
                let why = it.length_error(kind);
                Err((seg, it.into_file(), why))
            }
            // A probe's map: length checked and parked; the full check waits for its first hit.
            Ok(Err(unverified)) if self.parks() => return self.park(unverified),
            #[cfg(test)]
            Ok(Err(unverified)) if self.plant() == Plant::TrustBoot => Ok(self.trust_for_a_plant(unverified)),
            Ok(Err(unverified)) => self.check_map_par(unverified, par),
        };
        let proved = match proved {
            Ok(proved) => proved,
            Err((seg, file, what)) => {
                let why = format!("it was written in an earlier boot and did not survive its end whole ({what}): a power cut before the kernel wrote it back; its records are dropped");
                self.lose(seg, file, LostKind::NotWhole, why);
                return Ok(());
            }
        };
        match kind {
            ProofKind::Recorded => {}
            ProofKind::Check => {
                self.checked.insert(seg.id);
                self.report.checked += 1;
            }
            ProofKind::Sealed => {
                let storage = Erased::new(&self.alloc);
                with (alloc = storage.handle()) { self.sealed_ids.push(seg.id); }
                self.report.sealed += 1;
            }
        }
        // No page of it is touched here (store-next.md): a repeat with nothing changed reads
        // the index pages its lookups probe and no other, and a segment no lookup reaches is
        // never read from the disk.
        self.register_map(proved);
        Ok(())
    }

    #[cfg(test)]
    fn trust_for_a_plant(&self, it: Unverified) -> Verified {
        Verified::unchecked_for_a_plant(it, self.boot)
    }

    /// A segment its generation names, lost: dropped from the next generation, reported with
    /// `why` (the open's own words, with what it saw), and marked as `kind` in the row that
    /// retires it (a later open's report of the mark says [`LostMark::why`]).
    fn lose(&mut self, seg: Segment, file: FileName, kind: LostKind, why: String) {
        self.dropped.insert(seg.id);
        self.invalidate_reach();
        let owner = Erased::new(&self.alloc);
        with alloc = owner.handle() {
            self.marks.push((seg.id, LostMark { kind, records: Some(seg.count) }));
            self.unreported.push(seg.id);
        }
        self.report.lost.push(Lost { file, segment: Some(seg.id), records: Some(u64::from(seg.count)), why });
    }

    /// A segment named by no generation, found at an open's fallback: reported, and marked in
    /// the row its next flip retires it with.
    fn lose_orphan(&mut self, file: FileName, id: u64, records: Option<u32>) {
        let owner = Erased::new(&self.alloc);
        with alloc = owner.handle() {
            self.marks.push((id, LostMark { kind: LostKind::Orphan, records }));
            self.unreported.push(id);
        }
        self.report.lost.push(Lost { file, segment: Some(id), records: records.map(u64::from), why: lost_orphan() });
    }

    /// The open's report was handed to its caller (for [`super::Driven`], its open returning
    /// with [`Plain::report`] holding the losses): from now on the marks it reported may go,
    /// at the next flip this process makes (a commit's or a compaction's own, or
    /// [`Plain::acknowledge`]'s). Until then a crash or a failure anywhere leaves them for the
    /// next open, which reports them again: a loss is reported at least once, never zero
    /// times, and more than once only across a crash or a failure between its report and the
    /// flip that clears it.
    #[blaze::max_complexity(O(N log N))]
    pub fn handed(&mut self) {
        if self.unreported.is_empty() {
            return;
        }
        let owner = Erased::new(&self.alloc);
        with alloc = owner.handle() { self.clearable.extend_from_slice(&self.unreported); }
        self.unreported.clear();
        self.clearable.sort_unstable();
        self.clearable.dedup();
    }

    /// For a process that makes no flip of its own: one flip that clears the marks its handed
    /// report named. `false` when there is none to clear or the store is not ready.
    pub fn acknowledge(&mut self, effects: &mut Vec<Effect>) -> bool {
        if !self.ready() || self.clearable.is_empty() {
            return false;
        }
        self.start_flip(Change::Stamp, effects);
        true
    }

    /// Adds `needle` to what names this machine ([`PlainConfig::machine`]); an empty one is
    /// not added (it would be found everywhere). Copied into the store's allocator.
    pub fn machine(&mut self, needle: &[u8]) {
        self.cfg.machine.insert(needle);
    }

    /// Where this machine's first path occurs in `bytes`, when it does ([`machine_in`]).
    fn machine_at(&self, bytes: &[u8]) -> Option<(u64, u32)> {
        machine_in(&self.cfg.machine, bytes)
    }

    /// What names this machine ([`PlainConfig::machine`] and [`Plain::machine`]'s).
    pub(crate) fn needles(&self) -> &MachineNeedles<A> {
        &self.cfg.machine
    }

    /// The exit tail sealed (store-next.md), asked by a command after it answered, as
    /// [`Plain::compact`] is: one barrier ([`Effect::Barrier`]: `F_BARRIERFSYNC` on macOS,
    /// `fdatasync` on Linux) on each segment this boot wrote or fetched and no generation
    /// names sealed, then a flip that seals the ones still named so. No wait is on the edit
    /// path: the commit before it took no sync, and a power cut before this flip lands leaves
    /// them unsealed, checked whole at the next boot's open as before. `false`: nothing to
    /// seal, or the store is busy.
    pub fn seal(&mut self, effects: &mut Vec<Effect>) -> bool {
        if !self.ready() {
            return false;
        }
        // Every logical row must fit in the pending request table.
        if self.manifest.segments.len().saturating_sub(1) > u32::MAX.widen_to::<usize>() {
            self.stop(StoreError::Other { what: "sealing row exceeds tag space" });
            return false;
        }
        let mut ids = self.alloc_vec();
        let skip_barrier = self.plant() == Plant::SealBeforeBarrier;
        let mut backfill = false;
        for row in 0..self.manifest.segments.len() {
            let Some(&seg) = self.manifest.segments.get(row) else {
                self.stop(StoreError::Unfinished { what: "missing sealing row" });
                return false;
            };
            if !seg.local || self.dropped.contains(&seg.id) {
                continue;
            }
            let index = row.saturate::<u32>();
            if seg.sealed {
                if self.sidecar.has_sealed(&seg) && self.sidecar.raw_record_digest(&seg.digest).is_some() {
                    continue;
                }
                backfill = true;
            } else {
                if !self.can_seal(&seg) {
                    continue;
                }
                ids.push((seg.id, seg.generation));
            }
            if !self.by_id.contains_key(&seg.id) {
                let tag = match self.segment_requests.issue(self.cfg.tags, SEAL_MAP, index) {
                    Ok(tag) => tag,
                    Err(why) => {
                        self.fail_completion(why, effects);
                        return true;
                    }
                };
                self.queue_tagged_map(row, seg.id, tag, effects);
            }
            if seg.sealed || skip_barrier {
                continue;
            }
            let op = if seg.published { SEAL_SYNC } else { BARRIER };
            let tag = match self.segment_requests.issue(self.cfg.tags, op, index) {
                Ok(tag) => tag,
                Err(why) => {
                    self.fail_completion(why, effects);
                    return true;
                }
            };
            let file = self.segment_file(seg.id);
            // A fetched segment is written whole with no sync (`Effect::WriteUnsynced`, by
            // `Driven::fetch_missing`), which a power cut may undo until a sync covers it: a
            // barrier orders writes, not a name's replacement, so a published row (fetched or
            // pushed: few, and off the edit path) is synced.
            if seg.published {
                self.put_path.syncs += 1;
            } else {
                self.put_path.barriers += 1;
            }
            effects.push(if seg.published { Effect::Sync { file, tag } } else { Effect::Barrier { file, tag } });
        }
        if ids.is_empty() && !backfill && !self.pending_stamps() {
            return false;
        }
        if self.segment_requests.live.is_empty() {
            self.finish_sealing(ids, effects);
        } else {
            self.phase = Phase::Sealing { ids };
        }
        true
    }

    fn finish_sealing(&mut self, ids: Vec<(u64, u64), A>, effects: &mut EffectList) {
        for &(id, _) in &ids {
            let Some(mapped) = self.by_id.get(&id).and_then(|&at| self.maps.get(at)) else {
                self.stop(StoreError::Lost {
                    segment: id,
                    generation: self.manifest.generation,
                    what: "a segment being sealed is no longer mapped",
                });
                return;
            };
            let seg = *mapped.seg();
            if !self.sidecar.has_sealed(&seg) {
                let record = SidecarBuilder::build_sealed_from_run(mapped.run(), &seg.digest);
                self.record_pending_sidecar(seg.digest, record);
            }
        }
        self.start_flip(Change::Seal { ids }, effects);
    }

    /// The sealed segments of an earlier boot this boot has not walked yet: what the
    /// background pass has left ([`Plain::scrub_next`]), oldest generation first.
    pub fn unscrubbed(&self) -> Vec<u64, A> {
        let storage = Erased::new(self.alloc.clone());
        with (alloc = storage.handle()) {
            let mut left = CapVec::<&Segment>::new();
            // Walked whole or lost by this process, its flip not landed yet: not walked again.
            let pending = |id: u64| self.checked.contains(&id) || self.dropped.contains(&id);
            left.extend_from_iter(self.manifest.segments.iter().filter(|it| {
                self.boot.proof(it) == ProofKind::Sealed && self.by_id.contains_key(&it.id)
                    && !pending(it.id) && !self.scrubbed_here.contains(&it.digest)
            }));
            left.sort_unstable_by_key(|it| (it.generation, it.id));
            let mut out = Vec::with_capacity_in(left.len(), self.alloc.clone());
            out.extend(left.iter().map(|it| it.id));
            out
        }
    }

    /// One slice of the background pass (store-next.md, "the bound"): run after the answer by
    /// the helper a command leaves, never before it. A sealed segment is proved at a boot's
    /// open with no byte read; this walks each once a boot, at most `budget` bytes a slice
    /// (at least one record), checking every record's CRC-32C as [`Plain::scrub`] does. A
    /// segment walked whole is recorded for this boot (its row's boot, by a flip: the same
    /// record as the open's check), so no later slice of this boot, in this process or
    /// another, walks it again. A segment with a record that fails is lost by name and retired
    /// by a flip, exactly as the open's whole check loses one: the next lookup misses, and the
    /// record is rebuilt or fetched. Nothing blocks: the walk reads the mapping, and the flip
    /// is the store's ordinary one. `None`: nothing left this boot, or the store is busy.
    pub fn scrub_next(&mut self, budget: u64, effects: &mut Vec<Effect>) -> Option<Scrubbed> {
        if !self.ready() {
            return None;
        }
        let left = self.unscrubbed();
        let at = match self.scrubbing {
            // The segment this process was in, still left and still that row.
            Some(at) if left.contains(&at.id) && self.manifest.segments.iter().any(|it| it.id == at.id && it.generation == at.generation) => at,
            Some(_) | None => {
                let id = *left.first()?;
                let generation = self.manifest.segments.iter().find(|it| it.id == id).map_or(0, |it| it.generation);
                ScrubAt { id, generation, next: 0 }
            }
        };
        let map = *self.by_id.get(&at.id)?;
        let mut corrupt = None;
        let mapped = self.maps.get(map)?;
        let (next, bytes) = mapped.scrub_from(at.next, budget, |row| {
            if corrupt.is_none() {
                corrupt = Some(row);
            }
        });
        let count = mapped.seg().count.widen_to::<usize>();
        let seg = *mapped.seg();
        if let Some(rot) = corrupt {
            self.scrubbing = None;
            let why = format!("a sealed segment's record rotted on the disk after its seal ({}): found by this boot's background pass; its records are dropped", rot.what);
            let file = self.segment_file(at.id);
            self.lose(seg, file, LostKind::NotWhole, why);
            // Out of every lookup now, before its flip lands (`lose` marks it dropped, which
            // every probe skips): no lookup is served from it again. The mapping stays
            // (mappings live as long as the process), so a reader holding its bytes keeps them.
            self.start_flip(Change::Stamp, effects);
            return Some(Scrubbed { segment: at.id, bytes, done: true, rot: Some(rot) });
        }
        if next >= count {
            self.scrubbing = None;
            if self.cfg.boot == 0 {
                self.scrubbed_here.insert(seg.digest);
                return Some(Scrubbed { segment: at.id, bytes, done: true, rot: None });
            }
            self.checked.insert(at.id);
            self.start_flip(Change::Stamp, effects);
            return Some(Scrubbed { segment: at.id, bytes, done: true, rot: None });
        }
        self.scrubbing = Some(ScrubAt { next, ..at });
        if self.plant() == Plant::ScrubMarkedEarly {
            self.checked.insert(at.id);
            self.start_flip(Change::Stamp, effects);
        }
        Some(Scrubbed { segment: at.id, bytes, done: false, rot: None })
    }

    pub(super) fn mapped(&mut self, then: Then, effects: &mut EffectList) {
        self.mapped_par(then, &Serial, effects);
    }

    pub(super) fn mapped_par<P: Par>(&mut self, then: Then, par: &P, effects: &mut EffectList) {
        self.pending_map_files.clear();
        if then != Then::Probe || !self.dropped.is_empty() {
            self.order_view();
        }
        match then {
            Then::Commit => {
                let segments = core::mem::replace(&mut self.committing, Vec::new_in(self.alloc.clone()));
                self.committed = Some(Ok(Committed { generation: self.manifest.generation, segments }));
                self.sealed.clear();
            }
            Then::Compact(mut stats) => {
                let retired_ready = self.has_unlinkable_retired(self.now_ns);
                if retired_ready || !self.eager {
                    // The next slice will map and inspect its own candidates.
                    stats.more = true;
                } else {
                    let over = self.over_budget();
                    let next_evict = if !self.manifest.roots.is_empty() {
                        if let Err(why) = self.ensure_reach(self.now_ns, over) {
                            return self.stop(why);
                        }
                        self.reach_cache.as_ref().and_then(|cache| self.evict_from_reach(cache).2)
                    } else {
                        None
                    };
                    if next_evict.is_some() {
                        stats.more = true;
                    } else {
                        let storage = Erased::new(self.alloc.clone());
                        with (alloc = storage.handle()) {
                            let (next, _) = match self.cfg.liveness {
                                Liveness::Everything => self.plan(),
                                Liveness::Reached => match self.plan_reached(self.now_ns, over) {
                                    Ok(plan) => plan,
                                    Err(why) => return self.stop(why),
                                },
                            };
                            stats.more = !next.is_empty();
                        }
                    }
                }
                self.sliced = Some(stats);
            }
            Then::CompactAborted(stats) => {
                self.sliced = Some(stats);
            }
            Then::Targeted => {
                if let Some(work) = self.planning_compact.take() {
                    let storage = Erased::new(self.alloc.clone());
                    with (alloc = storage.handle()) {
                        self.plan_compact(work, effects);
                    }
                    return;
                }
            }
            Then::Open | Then::Stamp | Then::Probe => {}
            Then::All => {
                self.all_mapped_par(par);
            }
            Then::RetryCommit => {
                self.all_mapped_par(par);
                if let Some(change) = self.retry_commit.take() {
                    self.start_flip(change, effects);
                    return;
                }
            }
            Then::RetryCarryProbe => {
                // The stale-base retry has dropped the lock and mapped all candidates.
                // Record the verdict by immutable digest before trying the flip again.
                if let Some((key, loc)) = self.direct_extent {
                    for seg in self.carry_probe_segs.iter() {
                        let Some(&at) = self.by_id.get(&seg.id) else { continue };
                        let Some(mapped) = self.maps.get(at) else { return self.fail_completion(StoreError::Unfinished { what: "missing carry probe mapping" }, effects) };
                        if mapped.seg().digest != seg.digest {
                            continue;
                        }
                        let Some((_, entry)) = self.probe(at, &key) else { continue };
                        let agrees = mapped.checked_extent_location(entry).is_some_and(|other| {
                            other.spec == loc.spec && other.checked_lend(mapped.bytes(), mapped.proof(Generation(seg.generation)))
                                .is_some_and(|lend| lend.verify_bytes())
                        });
                        self.direct_checks.insert(seg.digest.0, agrees);
                    }
                }
                self.carry_probe_segs.clear();
                if let Some(change) = self.retry_commit.take() {
                    self.start_flip(change, effects);
                    return;
                }
            }
            Then::RetryUnion => {
                self.all_mapped_par(par);
                if let Some(Change::Commit { segs, started_ns, roots, .. }) = self.retry_commit.take() {
                    self.retry_union_commit(segs, started_ns, roots, par, effects);
                    return;
                }
            }
        }
        if then == Then::Open && self.pending_stamps() {
            self.start_flip(Change::Stamp, effects);
            return;
        }
        self.enter_ready();
    }

    // ---- completions ----

    /// Takes one of this store's completions; `now_ns` is the wall clock as the driver reads it
    /// (the simulation's own in tests).
    pub fn complete(&mut self, completion: Completion, now_ns: u64, effects: &mut Vec<Effect>) {
        self.complete_with_par(completion, now_ns, &[], &[], &Serial, effects);
    }

    /// Parallel twin of [`Plain::complete`]: verifies large earlier-boot segments through `par`.
    pub fn complete_par<P: Par>(&mut self, completion: Completion, now_ns: u64, par: &P, effects: &mut EffectList) {
        self.complete_with_par(completion, now_ns, &[], &[], par, effects);
    }

    /// [`Plain::complete_par`] with the external commit `batches` and `records` kept alive by the
    /// driver across a streamed commit ([`Plain::commit_records`]).
    pub(super) fn complete_with_par<P: Par>(
        &mut self,
        completion: Completion,
        now_ns: u64,
        batches: &[&Batch],
        records: &[LentRecord<'_>],
        par: &P,
        effects: &mut EffectList,
    ) {
        let relative = completion.tag.0.wrapping_sub(self.cfg.tags);
        let [a, b, c, d, op, _, _, _] = relative.to_le_bytes();
        let raw = u32::from_le_bytes([a, b, c, d]);
        let index = if flip_op(op) { raw.wrapping_sub(self.flip_base) } else { raw };
        if !self.owns(completion.tag) {
            if self.broken.is_none() {
                let why = StoreError::Unasked { op, index, phase: self.what() };
                self.reject_completion(why, effects);
            }
            return;
        }
        self.now_ns = now_ns;
        if op == LATE_SYNC || op == SIDECAR_CLEANUP {
            return;
        }
        if self.broken.is_some() {
            if self.drain_segment(op, raw, &completion.done, effects) {
                return;
            }
            let Some(flip) = &mut self.flip_parked else { return };
            if !flip.accepts(op, index, &completion.done) {
                return;
            }
            if let FlipStage::Early(pending) | FlipStage::Retiring(pending) = &mut flip.stage {
                if !pending.consume(index) || pending.left != 0 {
                    return;
                }
            }
            // A lock grant can race rejection. An already issued unlock, by
            // contrast, cleared holds_lock when submitted and cannot repeat.
            if op == LOCK && matches!(completion.done, Done::Locked) {
                self.lock_index = index;
                self.holds_lock = true;
            }
            self.cleanup_failure(effects);
            return;
        }
        let done = completion.done;
        if let Phase::Flipping(flip) = &self.phase {
            if !flip.accepts(op, index, &done) {
                return self.reject_completion(StoreError::Unasked { op, index, phase: self.what() }, effects);
            }
        }
        let index = if matches!(op, SEG_TRUNCATE | SEG_PIECE | SEG_RENAME | SEG_UNWRITE | SEG_SYNC
            | FOOTER_READ | STAGE_MAP | STAGE_BARRIER | SEAL_MAP | SEAL_SYNC | BARRIER) {
            let Some(logical) = self.segment_requests.consume(op, raw, &done) else {
                return self.reject_completion(StoreError::Unasked { op, index, phase: self.what() }, effects);
            };
            logical
        } else {
            index
        };
        let outcome: Result<(), StoreError> = match (op, &self.phase) {
            (SIDECAR_MAP, _) if self.sidecar_loading && index == 0 && matches!(&done, Done::Mapped(..) | Done::Failed(..)) => {
                self.complete_sidecar_map(done, now_ns, effects)
            }
            (HEAD_READ, Phase::ReadHead(_)) => self.complete_head_read(index, &done, now_ns, effects),
            (MANIFEST_READ, Phase::ReadManifest { .. }) => self.complete_manifest_read(index, &done, now_ns, effects),
            (HEAD_MAKE, Phase::MakeHead(step)) => self.complete_head_make(*step, index, &done, effects),
            (LIST, Phase::CheckLog { .. }) => self.complete_check_log(index, &done, now_ns, effects),
            (LIST, Phase::Orphans) | (FOOTER_READ, Phase::ReadingFooters) => self.complete_orphans(op, index, &done, effects),
            (MAP, Phase::Mapping { .. }) => self.complete_map_segment(raw, done, par, effects),
            (LIST, Phase::CheckMaps { .. }) => self.complete_check_maps(index, &done, par, effects),
            (SEAL_MAP | SEAL_SYNC | BARRIER, Phase::Sealing { .. }) => self.complete_sealing(op, index, done, par, effects),
            (LIST, Phase::Listing(expected)) if raw == *expected => self.complete_listing(index, done, now_ns, effects),
            (SEG_TRUNCATE | SEG_PIECE, Phase::Writing(_, _)) => self.complete_segment_write(op, index, &done, batches, records, par, effects),
            (SEG_RENAME, Phase::Renaming { .. })
            | (SEG_UNWRITE, Phase::Unwriting { .. })
            | (SEG_SYNC, Phase::SyncingSegment(_, _)) => self.complete_segment_finish(op, index, &done, par, effects),
            (STAGE_MAP, Phase::MappingStaged(..)) => self.complete_staged_map(done, par, effects),
            (STAGE_BARRIER, Phase::OrderingStaged { .. }) => self.complete_staged_barrier(index, &done, effects),
            (REMOVE | SIDECAR_STAGE | LOCK | LOCK_WAIT, Phase::Flipping(..)) => {
                self.complete_flip_acquire(op, index, &done, effects)
            }
            (INSTALL_SEGMENT | LOG_TRUNCATE | LOG_WRITE | LOG_SYNC | DIR_SYNC | SIDECAR_WRITE | SIDECAR_BARRIER, Phase::Flipping(flip)) if flip.next.is_some() => {
                self.complete_flip_log(op, index, &done, effects)
            }
            (EXTENT_WRITE, Phase::Flipping(flip)) if flip.next.is_some() => {
                let written = matches!((index, &done), (0, Done::Written | Done::Appended) | (1, Done::Ordered));
                self.extents.repair = !written;
                if written && index == 0 && (flip.durability.orders_before_flip() || matches!(flip.change, Change::Seal { .. })) {
                    self.put_path.barriers += 1;
                    if let Phase::Flipping(flip) = &mut self.phase {
                        flip.stage = FlipStage::OrderingExtent;
                    }
                    effects.push(Effect::Barrier { file: self.extent_file(), tag: self.tag(EXTENT_WRITE, 1) });
                } else {
                    if !written {
                        self.report.sidecar_write_failed = self.report.sidecar_write_failed.saturating_add(1);
                    }
                    self.write_extents_or_sync_dir(effects);
                }
                Ok(())
            }
            (SLOT_WRITE | HEAD_SYNC | RETIRE_FILE | UNLOCK, Phase::Flipping(flip)) if op == UNLOCK || flip.next.is_some() => {
                self.complete_flip_slot(op, index, &done, effects)
            }
            (_, Phase::New) | (_, Phase::ReadHead(..)) | (_, Phase::ReadManifest { .. }) | (_, Phase::CheckLog { .. })
            | (_, Phase::LoadingSidecar) | (_, Phase::MakeHead(_)) | (_, Phase::Orphans) | (_, Phase::ReadingFooters) | (_, Phase::Listing(_))
            | (_, Phase::Mapping { .. }) | (_, Phase::CheckMaps { .. }) | (_, Phase::Ready) | (_, Phase::Writing(..))
            | (_, Phase::Renaming { .. }) | (_, Phase::Unwriting { .. }) | (_, Phase::SyncingSegment(..))
            | (_, Phase::MappingStaged(..)) | (_, Phase::OrderingStaged { .. }) | (_, Phase::Flipping(..))
            | (_, Phase::Sealing { .. }) | (_, Phase::Broken) => Err(StoreError::Unasked { op, index, phase: self.what() }),
        };
        if let Err(why) = outcome {
            self.fail_completion(why, effects);
        }
    }

    #[inline(never)]
    fn complete_sidecar_map(&mut self, done: Done, now_ns: u64, effects: &mut EffectList) -> Result<(), StoreError> {
        self.sidecar_loading = false;
        if let Done::Mapped(map) = done {
            self.sidecar.set_mapping(map);
        }
        if let Some(parked) = self.open_parked.take() {
            return self.resolved(Ctx::Open, parked.base, false, parked.fell_back, now_ns, effects);
        }
        Ok(())
    }

    #[inline(never)]
    fn complete_head_read(&mut self, index: u32, done: &Done, now_ns: u64, effects: &mut EffectList) -> Result<(), StoreError> {
        let Phase::ReadHead(ctx) = &self.phase else {
            return Err(StoreError::Unasked { op: HEAD_READ, index, phase: self.what() });
        };
        let ctx = *ctx;
        if index != u32::from(ctx == Ctx::Open && self.head_made) {
            // The first read already triggered creation. Discard its replay
            // without consuming the post-creation read still in flight.
            if index == 0 {
                return Ok(());
            }
            return Err(StoreError::Unasked { op: HEAD_READ, index, phase: self.what() });
        }
        let Done::Read(bytes) = done else {
            return Err(self.cfg.io("reading the head", &self.head, done).unwrap_or(StoreError::Unasked {
                op: HEAD_READ,
                index,
                phase: "reading the head",
            }));
        };
        let (committed, torn) = match format::read_head(bytes) {
            HeadRead::Refused(why) => return Err(why),
            HeadRead::Version { found, .. } => {
                // A store of the previous layout (rule 26): refused by name, never read as
                // empty; there is no migration, the store is rebuilt from what made it.
                return Err(StoreError::Format { what: format::HEAD_SLOT, found, wanted: FORMAT });
            }
            HeadRead::Fresh { torn } => (None, torn),
            HeadRead::Committed(newest, older, torn) => (Some((newest, older)), torn),
        };
        if bytes.len() < HEAD_LEN {
            // A plain head (or nothing) short of its length: made at its full length
            // and synced before anything else is written, so no flip ever extends or
            // rewrites it. The cut extends with zeros and never touches a byte there.
            if ctx == Ctx::Flip || self.head_made {
                return Err(StoreError::Head {
                    what: format::HEAD_CUT,
                    at: bytes.len().widen_to::<u64>(),
                });
            }
            self.head_made = true;
            // The trace a cut head holds is kept: the zeros the cut adds are not one.
            self.head_torn = torn;
            // THE FOLDERS FIRST (the module's "Durable names"): the cache directory tag
            // written durably, which makes the store's folder and every folder above it
            // that is missing, each one's name synced into its parent (blaze-core
            // `Effect::Write`, `make_parent_durably`), before anything else is made in
            // it. The head is made after, so its Truncate makes no folder.
            let tag_file = self.name(CACHEDIR_TAG);
            let tag_bytes = CACHEDIR_SIGNATURE.to_vec();
            let tag = self.tag(HEAD_MAKE, 0);
            effects.push(Effect::Write { file: tag_file, bytes: tag_bytes, tag });
            self.phase = Phase::MakeHead(MakeHeadStep::CacheTag);
            return Ok(());
        }
        let torn = torn.or(self.head_torn.take());
        if let Some(at) = torn.filter(|_| ctx == Ctx::Open) {
            self.torn_stamp = true;
            self.report.lost.push(Lost {
                file: self.head.share(),
                segment: None,
                records: None,
                why: format!("its slot {at} is torn: a flip a power cut cut short; what no whole generation names is read from the segments' own footers and reported"),
            });
        }
        match committed {
            // No whole slot: at an open, what the directory holds is read from the
            // files' own footers and reported (nothing, for a store never written).
            None => self.resolved(ctx, Base { slot: None, chain: None, manifest: Manifest::default() }, true, ctx == Ctx::Open, now_ns, effects),
            Some((newest, older)) => {
                if ctx == Ctx::Flip
                    && ((self.plant() == Plant::StaleBase && self.slot.is_some()) || Some(newest) == self.slot)
                {
                    // Nothing flipped since this process last read: its manifest is the base.
                    self.build_current(now_ns, effects);
                    return Ok(());
                }
                // A torn slot beside it: a newer flip was cut, and the segments it
                // named are found and reported by the directory's look.
                self.read_manifest(ctx, [Some(newest), older], 0, ctx == Ctx::Open && torn.is_some(), effects)
            }
        }
    }

    #[inline(never)]
    fn complete_manifest_read(&mut self, index: u32, done: &Done, now_ns: u64, effects: &mut EffectList) -> Result<(), StoreError> {
        let Phase::ReadManifest { ctx, slots, at, fell_back, replay } = &self.phase else {
            return Err(StoreError::Unasked { op: MANIFEST_READ, index, phase: self.what() });
        };
        let (ctx, slots, at, fell_back) = (*ctx, *slots, *at, *fell_back);
        // Two slots, each with a possible second read to replay its delta chain.
        if index != at.saturate::<u32>() * 2 + u32::from(replay.is_some()) {
            return Err(StoreError::Unasked { op: MANIFEST_READ, index, phase: self.what() });
        }
        let Some(slot) = slots.get(at).and_then(|s| *s) else {
            return Err(StoreError::Unasked { op: MANIFEST_READ, index, phase: "reading a manifest" });
        };
        let log = self.log_file(slot.log);
        let bytes = match done {
            Done::Read(bytes) => bytes,
            done => {
                // Whether the log is there decides what the failure means: one the
                // directory still holds failed to read (an error); one a power cut took
                // is the same as torn.
                let Some(why) = self.cfg.io("reading a manifest", &log, done) else {
                    return Err(StoreError::Unasked { op: MANIFEST_READ, index, phase: "reading a manifest" });
                };
                effects.push(Effect::List { dir: self.cfg.dir.share().into(), tag: self.tag(LIST, LIST_CHECK_LOG + at.saturate::<u32>()) });
                self.phase = Phase::CheckLog { ctx, slots, at, why };
                return Ok(());
            }
        };
        let most = self.tiers().segment_most();
        let (manifest, chain) = match manifest_read(bytes, slot, *replay, most)? {
            None => return self.manifest_torn(ctx, slots, at, now_ns, effects),
            Some(PendingManifest::Full(manifest)) => (manifest, replay.unwrap_or(Chain { checkpoint: slot, chain_len: 0 })),
            Some(PendingManifest::Delta(delta)) => {
                let chain = delta.chain;
                if self.slot != Some(delta.prev) || self.manifest.generation != delta.prev.generation || self.chain.is_none() {
                    // The last record need not have its trailing alignment padding on disk.
                    let (start, len) = replay_range(slot, chain).ok_or(StoreError::Manifest { generation: slot.generation, what: "invalid replay range", at: slot.manifest_at })?;
                    effects.push(Effect::Read { file: log, at: start, len, tag: self.tag(MANIFEST_READ, at.saturate::<u32>() * 2 + 1) });
                    self.phase = Phase::ReadManifest { ctx, slots, at, fell_back, replay: Some(chain) };
                    return Ok(());
                }
                if self.chain != Some(Chain { checkpoint: chain.checkpoint, chain_len: chain.chain_len - 1 }) {
                    return self.manifest_torn(ctx, slots, at, now_ns, effects);
                }
                // A foreign tip belongs to the draft. Even an append-only rebase can
                // still refuse, leaving the reader on its original generation.
                let mut view = self.manifest.clone();
                if view.apply_delta(delta).is_err() {
                    return self.manifest_torn(ctx, slots, at, now_ns, effects);
                }
                (view, chain)
            }
        };
        if ctx == Ctx::Open {
            self.report.whole = Some(manifest.generation);
        }
        self.resolved(ctx, Base { slot: Some(slot), chain: Some(chain), manifest }, false, fell_back, now_ns, effects)
    }

    #[inline(never)]
    fn complete_head_make(&mut self, step: MakeHeadStep, index: u32, done: &Done, effects: &mut EffectList) -> Result<(), StoreError> {
        let tag_file = self.name(CACHEDIR_TAG);
        let (expected, success, doing, file) = match step {
            MakeHeadStep::CacheTag => (0, DoneKind::Written, "writing the cache directory tag, which makes the store's folders durably", &tag_file),
            MakeHeadStep::Truncate => (1, DoneKind::Truncated, "making the head at its length", &self.head),
            MakeHeadStep::Barrier => (2, DoneKind::Ordered, "ordering the new head", &self.head),
            MakeHeadStep::SyncDir => (3, DoneKind::Synced, "syncing the store's directory after making the head", &self.cfg.dir),
        };
        if index != expected || (done.kind() != success && !matches!(done, Done::Failed(..))) {
            return Err(StoreError::Unasked { op: HEAD_MAKE, index, phase: doing });
        }
        if let Some(why) = self.cfg.io(doing, file, done) {
            return Err(why);
        }
        match step {
            MakeHeadStep::CacheTag => {
                // The folders are durable: the head now, a Truncate that keeps what a cut
                // head holds and extends it with zeros (never a whole-file write: another
                // process may have made the head and flipped since this one read it short,
                // and a Truncate to the length it has is no change).
                effects.push(Effect::Truncate {
                    file: self.head.share(),
                    len: HEAD_LEN.widen_to::<u64>(),
                    tag: self.tag(HEAD_MAKE, 1),
                });
                self.phase = Phase::MakeHead(MakeHeadStep::Truncate);
            }
            MakeHeadStep::Truncate => {
                // Ordered before `SyncDir` below, which flushes the barriered head bytes and
                // its directory entry together in one hardware sync instead of two.
                effects.push(Effect::Barrier { file: self.head.share(), tag: self.tag(HEAD_MAKE, 2) });
                self.phase = Phase::MakeHead(MakeHeadStep::Barrier);
            }
            MakeHeadStep::Barrier => {
                // And its name with it: a power cut never keeps a segment's name and loses
                // the head's.
                effects.push(Effect::SyncDir { dir: self.cfg.dir.share().into(), tag: self.tag(HEAD_MAKE, 3) });
                self.phase = Phase::MakeHead(MakeHeadStep::SyncDir);
            }
            MakeHeadStep::SyncDir => {
                self.phase = Phase::ReadHead(Ctx::Open);
                effects.push(Effect::ReadAll { file: self.head.share(), tag: self.tag(HEAD_READ, 1) });
            }
        }
        Ok(())
    }

    #[inline(never)]
    fn complete_check_log(&mut self, index: u32, done: &Done, now_ns: u64, effects: &mut EffectList) -> Result<(), StoreError> {
        let phase_name = self.what();
        if !matches!(&self.phase, Phase::CheckLog { at, .. } if index == LIST_CHECK_LOG + (*at).saturate::<u32>()) {
            return Err(StoreError::Unasked { op: LIST, index, phase: phase_name });
        }
        let Phase::CheckLog { ctx, slots, at, why } = core::mem::replace(&mut self.phase, Phase::Broken) else {
            return Err(StoreError::Unasked { op: LIST, index, phase: phase_name });
        };
        let Done::Listed(listed) = done else {
            return Err(self.cfg.io("listing", &self.cfg.dir, done).unwrap_or(StoreError::Unasked { op: LIST, index, phase: "listing" }));
        };
        let Some(slot) = slots.get(at).and_then(|s| *s) else {
            return Err(StoreError::Unasked { op: LIST, index, phase: "listing" });
        };
        let log = self.log_file(slot.log);
        let leaf = log.as_str().rsplit('/').next().unwrap_or(log.as_str());
        if listed.iter().any(|(name, _)| name.as_str().rsplit('/').next() == Some(leaf)) {
            return Err(why);
        }
        self.manifest_torn(ctx, slots, at, now_ns, effects)
    }

    #[inline(never)]
    fn complete_orphans(&mut self, op: u8, index: u32, done: &Done, effects: &mut EffectList) -> Result<(), StoreError> {
        match op {
            LIST => {
                if index != LIST_ORPHANS {
                    return Err(StoreError::Unasked { op, index, phase: self.what() });
                }
                let Done::Listed(listed) = done else {
                    return Err(self.cfg.io("listing", &self.cfg.dir, done).unwrap_or(StoreError::Unasked { op: LIST, index, phase: "listing" }));
                };
                let footer_len = FOOTER.widen_to::<u64>();
                self.listed.clear();
                let scratch = Erased::new(self.alloc.clone());
                with alloc = scratch.handle() {
                    let known = self.known_files();
                    for (name, meta) in listed {
                        let leaf = name.as_str().rsplit('/').next().unwrap_or(name.as_str());
                        let Some((id, log)) = parse_leaf(leaf) else { continue };
                        if known.binary_search(&(id, log)).is_ok() {
                            continue;
                        }
                        self.orphans.push((id, log));
                        if log {
                            continue;
                        }
                        let file = self.segment_file(id);
                        if meta.len < footer_len {
                            self.lose_orphan(file, id, None);
                            continue;
                        }
                        let row = self.listed.len().narrow::<u32>().map_err(|_| StoreError::Other { what: "orphan row exceeds tag space" })?;
                        let tag = self.segment_requests.issue(self.cfg.tags, FOOTER_READ, row)?;
                        effects.push(Effect::Read { file: file.share(), at: meta.len - footer_len, len: FOOTER, tag });
                        self.listed.push((file, id));
                    }
                }
                if self.segment_requests.live.is_empty() {
                    self.map_new(Then::Open, effects);
                } else {
                    self.phase = Phase::ReadingFooters;
                }
                Ok(())
            }
            FOOTER_READ => {
                let Some((file, id)) = self.listed.get(index.widen_to::<usize>()) else {
                    return Err(StoreError::Unasked { op: FOOTER_READ, index, phase: "reading orphan footer" });
                };
                let id = *id;
                let file = file.share();
                // A failed read still identifies the orphan, without a record count.
                let records = if let Done::Read(bytes) = done { format::footer_count(bytes) } else { None };
                self.lose_orphan(file, id, records);
                if self.segment_requests.live.is_empty() {
                    self.map_new(Then::Open, effects);
                }
                Ok(())
            }
            _ => Err(StoreError::Unasked { op, index, phase: self.what() }),
        }
    }

    #[inline(never)]
    fn complete_map_segment<P: Par>(&mut self, index: u32, done: Done, par: &P, effects: &mut EffectList) -> Result<(), StoreError> {
        let phase_name = self.what();
        let Phase::Mapping { left, then } = &mut self.phase else {
            return Err(StoreError::Unasked { op: MAP, index, phase: phase_name });
        };
        let row = self.map_requests.consume_map(index, &done)
            .ok_or(StoreError::Unasked { op: MAP, index, phase: phase_name })?;
        let remaining = self.map_requests.live.len();
        if (*left).widen_to::<usize>() != remaining.saturating_add(1) {
            return Err(StoreError::Unfinished { what: "mapping request count mismatch" });
        }
        *left = remaining.saturate::<u32>();
        let then = *then;
        self.on_map_par(row, index, done, par)?;
        if remaining == 0 {
            if self.unopened.is_empty() {
                self.mapped_par(then, par, effects);
            } else {
                effects.push(Effect::List { dir: self.cfg.dir.share().into(), tag: self.tag(LIST, LIST_CHECK_MAPS) });
                self.phase = Phase::CheckMaps { then };
            }
        }
        Ok(())
    }

    #[inline(never)]
    fn complete_check_maps<P: Par>(&mut self, index: u32, done: &Done, par: &P, effects: &mut EffectList) -> Result<(), StoreError> {
        if index != LIST_CHECK_MAPS {
            return Err(StoreError::Unasked { op: LIST, index, phase: self.what() });
        }
        let Phase::CheckMaps { then } = &self.phase else {
            return Err(StoreError::Unasked { op: LIST, index, phase: self.what() });
        };
        let then = *then;
        let Done::Listed(listed) = done else {
            return Err(self.cfg.io("listing", &self.cfg.dir, done).unwrap_or(StoreError::Unasked { op: LIST, index, phase: "listing" }));
        };
        let generation = self.manifest.generation;
        let storage = Erased::new(self.alloc.clone());
        with (alloc = storage.handle()) {
            let mut present = CapVec::with_capacity(listed.len());
            present.extend_from_iter(listed.iter().map(|(name, _)| name.as_str().rsplit('/').next().unwrap_or(name.as_str())));
            present.sort_unstable();
            let mut unopened = replace_linear(&mut self.unopened, CapVec::new());
            unopened.reverse();
            while let Some((seg, file, why)) = unopened.pop() {
                let leaf = file.as_str().rsplit('/').next().unwrap_or(file.as_str());
                if present.binary_search(&leaf).is_ok() {
                    // Here, and its map failed: the failure, by name, never a loss.
                    return Err(why);
                }
                let why = format!("generation {generation} names it, written in an earlier boot, and it is gone: a power cut before the kernel wrote its directory entry back; its records are dropped");
                self.lose(seg, file, LostKind::Gone, why);
            }
            self.mapped_par(then, par, effects);
            Ok(())
        }
    }

    #[inline(never)]
    fn complete_sealing<P: Par>(&mut self, op: u8, index: u32, done: Done, par: &P, effects: &mut EffectList) -> Result<(), StoreError> {
        let unasked = || StoreError::Unasked { op, index, phase: "sealing" };
        let seg = self.manifest.segments.get(index.widen_to::<usize>()).ok_or_else(unasked)?;
        if op == SEAL_MAP {
            // An already sealed segment is being mapped only to fill in optional acceleration.
            if !seg.sealed || matches!(done, Done::Mapped(_)) {
                self.on_map_par(index.widen_to::<usize>(), index, done, par)?;
            } else if let Some(file) = self.pending_map_files.get_mut(index.widen_to::<usize>()) {
                *file = None;
            }
        } else {
            if !seg.local || seg.sealed || !self.can_seal(seg) || self.dropped.contains(&seg.id) {
                return Err(unasked());
            }
            if let Some(why) = self.cfg.io("ordering a segment before the flip that seals it", &self.segment_file(seg.id), &done) {
                return Err(why);
            }
        }
        if self.segment_requests.live.is_empty() {
            let Phase::Sealing { ids } = core::mem::replace(&mut self.phase, Phase::Broken) else {
                return Err(unasked());
            };
            self.finish_sealing(ids, effects);
        }
        Ok(())
    }

    #[inline(never)]
    fn complete_listing(&mut self, index: u32, done: Done, now_ns: u64, effects: &mut EffectList) -> Result<(), StoreError> {
        let Done::Listed(listed) = done else {
            return Err(self.cfg.io("listing", &self.cfg.dir, &done).unwrap_or(StoreError::Unasked { op: LIST, index, phase: "listing" }));
        };
        self.listed_compact(listed, now_ns, effects);
        Ok(())
    }

    #[inline(never)]
    fn complete_segment_write<P: Par>(
        &mut self,
        op: u8,
        index: u32,
        done: &Done,
        batches: &[&Batch],
        records: &[LentRecord<'_>],
        par: &P,
        effects: &mut EffectList,
    ) -> Result<(), StoreError> {
        match op {
            SEG_TRUNCATE => {
                let phase_name = self.what();
                let empty_pieces = self.alloc_vec();
                let Phase::Writing(writing, _) = &mut self.phase else {
                    return Err(StoreError::Unasked { op, index, phase: phase_name });
                };
                if let Some(why) = self.cfg.io("making a segment", &writing.file, done) {
                    return Err(why);
                }
                if !matches!(done, Done::Truncated) || index != 0 || writing.left != 0 {
                    return Err(StoreError::Unasked { op, index, phase: phase_name });
                }
                let pieces = core::mem::replace(&mut writing.pieces, empty_pieces);
                writing.left = pieces.len().saturate::<u32>();
                let file = writing.file.share();
                for (i, (at, bytes)) in pieces.into_iter().enumerate() {
                    effects.push(Effect::WriteAt {
                        file: file.share(),
                        at,
                        bytes,
                        tag: self.segment_requests.issue(self.cfg.tags, SEG_PIECE, i.saturate::<u32>())?,
                    });
                }
                // A streamed copy's, streamed commit's, or map-copy's first chunks, behind its header.
                self.stream_on_par(par, effects)?;
                self.commit_stream_on_par(batches, records, par, effects)?;
                self.map_copy_on(effects)
            }
            SEG_PIECE => {
                let phase_name = self.what();
                let Phase::Writing(writing, _) = &mut self.phase else {
                    return Err(StoreError::Unasked { op, index, phase: phase_name });
                };
                if let Some(why) = self.cfg.io("writing a segment", &writing.file, done) {
                    return Err(why);
                }
                let unasked = || StoreError::Unasked { op, index, phase: phase_name };
                if !matches!(done, Done::Written) {
                    return Err(unasked());
                }
                writing.left = writing.left.checked_sub(1).ok_or_else(unasked)?;
                if let Some(stream) = &mut writing.stream {
                    if index == FOOTER_PIECE {
                        if stream.sealed.is_none() {
                            return Err(unasked());
                        }
                    } else if index >= INDEX_PIECE {
                        if !stream.index_flying || index - INDEX_PIECE != stream.index_asked {
                            return Err(unasked());
                        }
                        stream.index_flying = false;
                    } else if index != 0 {
                        if index > stream.asked {
                            return Err(unasked());
                        }
                        stream.flying = stream.flying.checked_sub(1).ok_or_else(unasked)?;
                    }
                }
                if let Some(commit) = &mut writing.commit {
                    if index == FOOTER_PIECE {
                        if commit.leg != CommitLeg::Done {
                            return Err(unasked());
                        }
                    } else if index >= INDEX_PIECE {
                        if !commit.index_flying || index - INDEX_PIECE != commit.index_asked {
                            return Err(unasked());
                        }
                        commit.index_flying = false;
                    } else if index != 0 {
                        if index > commit.asked {
                            return Err(unasked());
                        }
                        commit.flying = commit.flying.checked_sub(1).ok_or_else(unasked)?;
                    }
                }
                if let Some(copy) = &mut writing.map_copy {
                    if index == 0 || index > copy.asked {
                        return Err(unasked());
                    }
                    copy.flying = copy.flying.checked_sub(1).ok_or_else(unasked)?;
                }
                // A streamed copy's, streamed commit's, or map-copy's next chunk, as one completes.
                self.stream_on_par(par, effects)?;
                self.commit_stream_on_par(batches, records, par, effects)?;
                self.map_copy_on(effects)?;
                let Phase::Writing(writing, _) = &self.phase else {
                    return Err(StoreError::Unasked { op, index, phase: self.what() });
                };
                if !self.segment_requests.live.is_empty() {
                    return Ok(());
                }
                if writing.left != 0 {
                    return Err(unasked());
                }
                if writing.stream.as_ref().is_some_and(|s| s.sealed.is_none() || s.flying != 0 || s.index_flying)
                    || writing.commit.as_ref().is_some_and(|c| c.leg != CommitLeg::Done || c.flying != 0 || c.index_flying)
                    || writing.map_copy.as_ref().is_some_and(|c| c.at != c.len || c.flying != 0)
                {
                    return Err(unasked());
                }
                let phase_name = self.what();
                let Phase::Writing(writing, why) = core::mem::replace(&mut self.phase, Phase::Broken) else {
                    return Err(StoreError::Unasked { op, index, phase: phase_name });
                };
                if writing.stream.is_some() {
                    // A copy, under its temporary name: named by its digest now.
                    self.named_copy(*writing, *why, par, effects);
                } else {
                    self.segment_done_par(*writing, *why, par, effects);
                }
                Ok(())
            }
            _ => Err(StoreError::Unasked { op, index, phase: self.what() }),
        }
    }

    #[inline(never)]
    fn complete_segment_finish<P: Par>(
        &mut self,
        op: u8,
        index: u32,
        done: &Done,
        par: &P,
        effects: &mut EffectList,
    ) -> Result<(), StoreError> {
        match op {
            SEG_RENAME => {
                let Phase::Renaming { synced, .. } = &self.phase else {
                    return Err(StoreError::Unasked { op, index, phase: self.what() });
                };
                if let Some(why) = self.cfg.io("renaming a segment to its digest's name", &synced.writing().file, done) {
                    return Err(why);
                }
                let phase_name = self.what();
                let Phase::Renaming { synced, why, .. } = core::mem::replace(&mut self.phase, Phase::Broken) else {
                    return Err(StoreError::Unasked { op, index, phase: phase_name });
                };
                self.segment_written_par(*synced, *why, par, effects);
                Ok(())
            }
            SEG_UNWRITE => {
                let Phase::Unwriting { temp, .. } = &self.phase else {
                    return Err(StoreError::Unasked { op, index, phase: self.what() });
                };
                if let Some(why) = self.cfg.io("removing a merge's copy whose bytes are named already", temp, done) {
                    return Err(why);
                }
                let phase_name = self.what();
                let Phase::Unwriting { writing, why, .. } = core::mem::replace(&mut self.phase, Phase::Broken) else {
                    return Err(StoreError::Unasked { op, index, phase: phase_name });
                };
                if let Why::Compact { candidates, mode, stats } = &*why {
                    if candidates.contains(&writing.seg.id) {
                        let empty_orphans = self.alloc_vec();
                        let orphans = core::mem::replace(&mut self.orphans_for_compact, empty_orphans);
                        if !orphans.is_empty() {
                            let empty_ids = self.alloc_vec();
                            self.slice_ready(None, empty_ids, orphans, None, *mode, Sliced { segments: 0, ..*stats }, effects);
                            return Ok(());
                        }
                        // The slice would write back what it read: nothing to do.
                        self.fold_asked = false;
                        self.sliced = Some(Sliced { segments: 0, ..*stats });
                        self.enter_ready();
                        return Ok(());
                    }
                }
                // These bytes are here already, under this name: flipped without writing them.
                // They are a named segment's, proved as its row is (synced before the flip that
                // named them, when durable): nothing of them was written under it, so no sync
                // is owed.
                self.segment_written_par(Synced::already_named(*writing)?, *why, par, effects);
                Ok(())
            }
            SEG_SYNC => {
                let Phase::SyncingSegment(writing, _) = &self.phase else {
                    return Err(StoreError::Unasked { op, index, phase: self.what() });
                };
                if let Some(why) = self.cfg.io("ordering a segment", &writing.file, done) {
                    return Err(why);
                }
                if !matches!(done, Done::Ordered) {
                    return Err(StoreError::Unasked { op: SEG_SYNC, index, phase: "ordering a segment" });
                }
                let phase_name = self.what();
                let Phase::SyncingSegment(writing, why) = core::mem::replace(&mut self.phase, Phase::Broken) else {
                    return Err(StoreError::Unasked { op, index, phase: phase_name });
                };
                self.segment_synced_par(Synced::by_sync(*writing), *why, par, effects);
                Ok(())
            }
            _ => Err(StoreError::Unasked { op, index, phase: self.what() }),
        }
    }

    #[inline(never)]
    fn complete_flip_acquire(&mut self, op: u8, index: u32, done: &Done, effects: &mut EffectList) -> Result<(), StoreError> {
        match op {
            REMOVE => {
                let phase_name = self.what();
                let install = self.tag(INSTALL_SEGMENT, 0);
                let Phase::Flipping(flip) = &mut self.phase else {
                    return Err(StoreError::Unasked { op, index, phase: phase_name });
                };
                let FlipStage::Early(pending) = &mut flip.stage else {
                    return Err(StoreError::Unasked { op, index, phase: phase_name });
                };
                if !pending.consume(index) {
                    return Err(StoreError::Unasked { op, index, phase: phase_name });
                }
                if pending.left == 0 {
                    Self::install_segment_or_write_log(flip, install, effects)?;
                }
                Ok(())
            }
            SIDECAR_STAGE => {
                // `sidecar` is a rebuildable acceleration sidecar: staging failure outside the lock
                // never aborts the flip; fall through to acquiring `flip` with `sidecar_staged = None`,
                // the loss counted in the report (`Report::sidecar_stage_failed`).
                let phase_name = self.what();
                let Phase::Flipping(flip) = &mut self.phase else {
                    return Err(StoreError::Unasked { op, index, phase: phase_name });
                };
                flip.stage = FlipStage::Locking;
                let failed = !matches!(done, Done::Written);
                let temp = if failed { flip.sidecar_staged.take() } else { None };
                if failed {
                    self.report.sidecar_stage_failed = self.report.sidecar_stage_failed.saturating_add(1);
                }
                if let Some(temp) = temp {
                    effects.push(Effect::Remove { file: temp.file, tag: self.tag(SIDECAR_CLEANUP, 0) });
                }
                effects.push(Effect::Lock { file: self.flip.share(), mode: LockMode::Exclusive, tag: self.tag(LOCK, 0) });
                Ok(())
            }
            LOCK => match done {
                Done::Locked => {
                    self.lock_index = index;
                    self.holds_lock = true;
                    self.phase_ctx_read_head(effects);
                    Ok(())
                }
                Done::Contended => {
                    let phase_name = self.what();
                    let Phase::Flipping(flip) = &mut self.phase else {
                        return Err(StoreError::Unasked { op, index, phase: phase_name });
                    };
                    // This flip's earlier asks, then this one's step ([`lock_step`]).
                    let earlier = flip.waits;
                    flip.waits = flip.waits.checked_add(1).ok_or(StoreError::Other { what: "flip retries exhausted" })?;
                    let end = self.flip_base.checked_add(flip.waits).and_then(|last| last.checked_add(1))
                        .ok_or(StoreError::Other { what: "flip tag space exhausted" })?;
                    self.flip_end = self.flip_end.max(end);
                    flip.stage = FlipStage::Waiting;
                    let nonce = self.cfg.nonce;
                    if flip.waited_ns >= LOCK_WAIT_MOST_NS {
                        // Another process held it past the bound, and a flip holds it for
                        // milliseconds: it is stuck.
                        const _: () = assert!(LOCK_WAIT_MOST_NS == 60_000_000_000, "the text below says 60 s");
                        return Err(StoreError::Stalled { waited_for: "the flip lock, which another process held for 60 s" });
                    }
                    let step = self.cfg.lock_step.step_ns(nonce, earlier);
                    flip.waited_ns = flip.waited_ns.saturating_add(step);
                    self.lock_waited.asks = self.lock_waited.asks.saturating_add(1);
                    self.lock_waited.ns = self.lock_waited.ns.saturating_add(step);
                    let wait = flip.waits;
                    effects.push(Effect::Timer { after: Duration::from_nanos(step), tag: self.tag(LOCK_WAIT, wait) });
                    Ok(())
                }
                done => Err(self.cfg.io("taking the flip lock", &self.flip, done).unwrap_or(StoreError::Unasked {
                    op: LOCK,
                    index,
                    phase: "taking the flip lock",
                })),
            },
            LOCK_WAIT => {
                if !matches!(done, Done::Fired) {
                    return Err(self.cfg.io("waiting for the flip lock", &self.flip, done)
                        .unwrap_or(StoreError::Unasked { op, index, phase: self.what() }));
                }
                if let Phase::Flipping(flip) = &mut self.phase {
                    flip.stage = FlipStage::Locking;
                }
                effects.push(Effect::Lock { file: self.flip.share(), mode: LockMode::Exclusive, tag: self.tag(LOCK, index) });
                Ok(())
            }
            _ => Err(StoreError::Unasked { op, index, phase: self.what() }),
        }
    }

    #[inline(never)]
    fn complete_flip_log(&mut self, op: u8, index: u32, done: &Done, effects: &mut EffectList) -> Result<(), StoreError> {
        match op {
            INSTALL_SEGMENT => {
                let tag = self.tag(INSTALL_SEGMENT, 0);
                let phase_name = self.what();
                let Phase::Flipping(flip) = &mut self.phase else {
                    return Err(StoreError::Unasked { op, index, phase: phase_name });
                };
                let Some((from, _)) = flip.files.installing.last() else {
                    return Err(StoreError::Unasked { op, index, phase: "installing a staged segment" });
                };
                if let Some(why) = self.cfg.io("installing a staged segment", from, done) {
                    return Err(why);
                }
                if !matches!(done, Done::Renamed) {
                    return Err(StoreError::Unasked { op, index, phase: "installing a staged segment" });
                }
                // Only private payloads have maps before publication. flipped() updates
                // their known map indices together after the slot lands.
                flip.files.installing.pop().ok_or(StoreError::Unfinished { what: "unexpected rename completion" })?;
                Self::install_segment_or_write_log(flip, tag, effects)?;
                Ok(())
            }
            LOG_TRUNCATE => {
                let phase_name = self.what();
                let Phase::Flipping(flip) = &mut self.phase else {
                    return Err(StoreError::Unasked { op, index, phase: phase_name });
                };
                if let Some(why) = self.cfg.io("making a manifest log", &flip.log, done) {
                    return Err(why);
                }
                flip.stage = FlipStage::WritingLog;
                let bytes = core::mem::take(&mut flip.manifest_bytes);
                let log = flip.log.share();
                effects.push(Effect::WriteAt { file: log, at: 0, bytes, tag: self.tag(LOG_WRITE, 0) });
                Ok(())
            }
            LOG_WRITE => {
                let Phase::Flipping(flip) = &self.phase else {
                    return Err(StoreError::Unasked { op, index, phase: self.what() });
                };
                if let Some(why) = self.cfg.io("writing a manifest", &flip.log, done) {
                    return Err(why);
                }
                if flip.durability.orders_before_flip() {
                    let log = flip.log.share();
                    self.put_path.barriers += 1;
                    if let Phase::Flipping(flip) = &mut self.phase {
                        flip.stage = FlipStage::OrderingLog;
                    }
                    effects.push(Effect::Barrier { file: log, tag: self.tag(LOG_SYNC, 0) });
                } else {
                    self.write_extents_or_sync_dir(effects);
                }
                Ok(())
            }
            LOG_SYNC => {
                let Phase::Flipping(flip) = &self.phase else {
                    return Err(StoreError::Unasked { op, index, phase: self.what() });
                };
                if let Some(why) = self.cfg.io("ordering a manifest log", &flip.log, done) {
                    return Err(why);
                }
                if !matches!(done, Done::Ordered) {
                    return Err(StoreError::Unasked { op: LOG_SYNC, index, phase: "ordering a manifest log" });
                }
                self.write_extents_or_sync_dir(effects);
                Ok(())
            }
            DIR_SYNC => {
                if let Some(why) = self.cfg.io("syncing the store's directory", &self.cfg.dir, done) {
                    return Err(why);
                }
                self.write_slot(effects);
                Ok(())
            }
            SIDECAR_WRITE => {
                // `sidecar` is a rebuildable acceleration sidecar: an I/O error renaming or
                // appending to it never aborts the generation flip, but we clear `sidecar_written`
                // so `SidecarIndex::mapped_bytes` is only updated when the write actually succeeded.
                // When `RenameUnsynced` succeeded (`Done::Renamed`), the temp file was atomically
                // consumed so clear `sidecar_staged`; otherwise leave `sidecar_staged` so `flipped()`
                // removes the unused temp file after unlock.
                let phase_name = self.what();
                let Phase::Flipping(flip) = &mut self.phase else {
                    return Err(StoreError::Unasked { op, index, phase: phase_name });
                };
                // The stage gate checked the exact append/rename success kind.
                let expected = matches!(done, Done::Renamed | Done::Appended);
                if matches!(done, Done::Renamed) {
                    flip.sidecar_staged = None;
                } else if !expected {
                    if flip.sidecar_written.is_some_and(|(replaced, _)| !replaced) {
                        self.sidecar.note_failed_append();
                    }
                    flip.sidecar_written = None;
                    self.report.sidecar_write_failed = self.report.sidecar_write_failed.saturating_add(1);
                }
                if expected
                    && matches!(flip.change, Change::Seal { .. })
                    && self.plant() != Plant::SealBeforeBarrier
                {
                    self.put_path.barriers += 1;
                    if let Phase::Flipping(flip) = &mut self.phase {
                        flip.stage = FlipStage::OrderingSidecar;
                    }
                    effects.push(Effect::Barrier { file: self.sidecar_file.share(), tag: self.tag(SIDECAR_BARRIER, 0) });
                    return Ok(());
                }
                self.write_slot(effects);
                Ok(())
            }
            SIDECAR_BARRIER => {
                if !matches!(done, Done::Ordered) {
                    if let Phase::Flipping(flip) = &mut self.phase {
                        if let Some((replaced, len)) = flip.sidecar_written.take() {
                            // The file write completed, but a later seal must retry persistence.
                            self.sidecar.note_written(replaced, len);
                        }
                    }
                    self.report.sidecar_write_failed = self.report.sidecar_write_failed.saturating_add(1);
                }
                self.write_slot(effects);
                Ok(())
            }
            _ => Err(StoreError::Unasked { op, index, phase: self.what() }),
        }
    }

    #[inline(never)]
    fn complete_flip_slot(&mut self, op: u8, index: u32, done: &Done, effects: &mut EffectList) -> Result<(), StoreError> {
        match op {
            SLOT_WRITE => {
                // One write at a time, the slot last ([`Plain::write_slot`]): a failure here
                // stops the store with nothing of this flip in flight under the lock, and
                // before the slot, with nothing of it committed.
                let what = match index {
                    1 => "writing the cache directory tag beside the head",
                    2 => "blanking the head's other slot",
                    _ => "writing the head",
                };
                let file = if index == 1 { self.name(CACHEDIR_TAG) } else { self.head.share() };
                if let Some(why) = self.cfg.io(what, &file, done) {
                    return Err(why);
                }
                match index {
                    1 => {
                        self.blank_other_slot(effects);
                        return Ok(());
                    }
                    2 => {
                        self.write_the_slot(effects);
                        return Ok(());
                    }
                    _ => {}
                }
                let Phase::Flipping(flip) = &mut self.phase else {
                    return Err(StoreError::Unasked { op, index, phase: self.what() });
                };
                if flip.durability.flushes_flip() {
                    flip.stage = FlipStage::AwaitingHeadSync;
                    effects.push(Effect::Sync { file: self.head.share(), tag: self.tag(HEAD_SYNC, 0) });
                } else {
                    self.retire_then_unlock(Publication::NonDurable, effects);
                }
                Ok(())
            }
            HEAD_SYNC => {
                if let Some(why) = self.cfg.io("syncing the head", &self.head, done) {
                    return Err(why);
                }
                self.retire_then_unlock(Publication::HeadSynced, effects);
                Ok(())
            }
            RETIRE_FILE => {
                let phase_name = self.what();
                let Phase::Flipping(flip) = &mut self.phase else {
                    return Err(StoreError::Unasked { op, index, phase: phase_name });
                };
                let Some(file) = flip.files.removals.get(index.widen_to::<usize>()) else {
                    return Err(StoreError::Unasked { op, index, phase: "unlinking a retired file" });
                };
                let FlipStage::Retiring(pending) = &mut flip.stage else {
                    return Err(StoreError::Unasked { op, index, phase: phase_name });
                };
                if !pending.consume(index) {
                    return Err(StoreError::Unasked { op, index, phase: "unlinking a retired file" });
                }
                if flip.retire_error.is_none() {
                    flip.retire_error = self.cfg.io("unlinking a file retired past its grace period", file, done);
                }
                if pending.left == 0 {
                    self.unlock(effects);
                }
                Ok(())
            }
            UNLOCK => {
                if let Some(why) = self.cfg.io("letting go of the flip lock", &self.flip, done) {
                    return Err(why);
                }
                self.flipped(effects);
                Ok(())
            }
            _ => Err(StoreError::Unasked { op, index, phase: self.what() }),
        }
    }

    /// Rejection consumes no issued operation. Keep the exact stage, including
    /// its success kind and outstanding indices, but disable all forward steps.
    fn reject_completion(&mut self, why: StoreError, effects: &mut EffectList) {
        if matches!(self.phase, Phase::Flipping(..)) {
            if let Phase::Flipping(flip) = core::mem::replace(&mut self.phase, Phase::Broken) {
                self.flip_parked = Some(flip);
            }
            self.stop(why);
        } else {
            self.fail_completion(why, effects);
        }
    }

    /// Preserve private files until every genuine request has settled. A
    /// barrier may recreate a file, so even failure cleanup must wait.
    fn drain_segment(&mut self, op: u8, raw: u32, done: &Done, effects: &mut EffectList) -> bool {
        if self.draining_segment.is_none() {
            return false;
        }
        let consumed = if op == MAP {
            self.map_requests.consume_map(raw, done).is_some()
        } else {
            self.segment_requests.consume(op, raw, done).is_some()
        };
        if consumed && self.map_requests.live.is_empty() && self.segment_requests.live.is_empty() {
            if let Some(phase) = self.draining_segment.take() {
                self.phase = *phase;
                self.cleanup_failure(effects);
                self.phase = Phase::Broken;
            }
        }
        true
    }

    #[inline(never)]
    fn fail_completion(&mut self, why: StoreError, effects: &mut EffectList) {
        if !self.map_requests.live.is_empty() || !self.segment_requests.live.is_empty() {
            self.draining_segment = Some(Box::new_in(core::mem::replace(&mut self.phase, Phase::Broken), self.alloc.clone()));
            return self.stop(why);
        }
        self.cleanup_failure(effects);
        self.stop(why);
    }

    #[inline(never)]
    fn cleanup_failure(&mut self, effects: &mut EffectList) {
        let cleanup = self.tag(SIDECAR_CLEANUP, 1);
        let storage = Erased::new(&self.alloc);
        with (alloc = storage.handle()) {
            let mut unused = CapVec::new();
            if let Phase::Renaming { temp, .. } | Phase::Unwriting { temp, .. } = &self.phase {
                unused.push(temp.share());
            }
            if let Phase::Writing(writing, _) | Phase::SyncingSegment(writing, _)
                | Phase::MappingStaged(writing, _) | Phase::Unwriting { writing, .. } = &self.phase
            {
                if writing.rename_to.is_some() || writing.stream.is_some() {
                    unused.push(writing.file.share());
                }
            }
            if let Phase::Writing(_, why) | Phase::SyncingSegment(_, why) | Phase::MappingStaged(_, why)
                | Phase::Unwriting { why, .. } | Phase::Renaming { why, .. } = &mut self.phase
            {
                if let Why::Commit { done, .. } = why.as_mut() {
                    unused.extend_from_iter(done.iter_mut().filter_map(|item| item.staged.take()));
                }
            }
            if let Phase::OrderingStaged { change, .. } = &mut self.phase {
                change.discard_staged(&mut unused);
            }
            if let Some(mut change) = self.retry_commit.take() {
                change.discard_staged(&mut unused);
            }
            unused.extend_from_iter(self.folding.take().and_then(|slice| slice.staged));
            let active = if let Phase::Flipping(flip) = &mut self.phase { Some(flip) } else { None };
            for flip in active.into_iter().chain(self.flip_parked.as_mut()) {
                flip.change.discard_staged(&mut unused);
                while let Some(file) = flip.files.unused_staged.pop() {
                    unused.push(file);
                }
                while let Some((from, _)) = flip.files.installing.pop() {
                    unused.push(from);
                }
                unused.extend_from_iter(flip.sidecar_staged.take().map(|staged| staged.file));
            }
            // A private payload can also be in the change or the installation queue.
            while let Some(item) = self.staged_segments.pop() {
                unused.push(item.temp_file);
            }
            unused.sort_unstable_by(|a, b| a.as_str().cmp(b.as_str()));
            unused.dedup_with(drop);
            unused.reverse();
            effects.reserve(unused.len());
            while let Some(file) = unused.pop() {
                effects.push(Effect::Remove { file, tag: cleanup });
            }
        }
        self.pending_sidecar.clear();
        self.pending_sidecar_slots.clear();
        self.pending_root_digests = PendingRoots::new();
        self.late_sync.clear();
        self.flip_parked = None;
        if self.holds_lock {
            self.unlock(effects);
        }
    }

    /// The flip lock is held: the head is read again, under it.
    fn phase_ctx_read_head(&mut self, effects: &mut Vec<Effect>) {
        let Phase::Flipping(flip) = core::mem::replace(&mut self.phase, Phase::Broken) else { return self.fail_completion(StoreError::Unfinished { what: "head read outside a flip" }, effects) };
        self.flip_parked = Some(flip);
        self.phase = Phase::ReadHead(Ctx::Flip);
        effects.push(Effect::ReadAll { file: self.head.share(), tag: self.tag(HEAD_READ, 0) });
    }

    fn read_manifest(&mut self, ctx: Ctx, slots: [Option<Slot>; 2], at: usize, fell_back: bool, effects: &mut Vec<Effect>) -> Result<(), StoreError> {
        let slot = slots.get(at).copied().flatten().ok_or(StoreError::Unfinished { what: "missing manifest slot" })?;
        if slot.manifest_len > MANIFEST_RECORD_MOST {
            return Err(StoreError::Manifest {
                generation: slot.generation, what: "manifest exceeds the record size limit", at: slot.manifest_at,
            });
        }
        effects.push(Effect::Read { file: self.log_file(slot.log), at: slot.manifest_at, len: slot.manifest_len.widen_to::<usize>(), tag: self.tag(MANIFEST_READ, at.saturate::<u32>() * 2) });
        self.phase = Phase::ReadManifest { ctx, slots, at, fell_back, replay: None };
        Ok(())
    }

    /// The selected slot’s manifest is not whole (torn, cut short, or its log gone): said by name at
    /// an open, then the older slot's generation is read, or, with none, nothing survived.
    fn manifest_torn(&mut self, ctx: Ctx, slots: [Option<Slot>; 2], at: usize, now_ns: u64, effects: &mut Vec<Effect>) -> Result<(), StoreError> {
        let slot = slots.get(at).copied().flatten().ok_or(StoreError::Unfinished { what: "missing manifest slot" })?;
        if ctx == Ctx::Open {
            // Reported once: the next flip writes a generation past it, whose manifest is whole,
            // so no later open reads this one again.
            self.torn_stamp = true;
            self.report.lost.push(Lost {
                file: self.log_file(slot.log),
                segment: None,
                records: None,
                why: format!("generation {}'s manifest at {} is not whole: a power cut before the kernel wrote it back; the generation before is read", slot.generation, slot.manifest_at),
            });
        }
        if at == 0 && slots.last().is_some_and(Option::is_some) {
            return self.read_manifest(ctx, slots, 1, true, effects);
        }
        // Neither generation survived: everything is lost, said by name below, and the next
        // generation follows the newest number so its slot is right.
        let newest = slots.first().copied().flatten().ok_or(StoreError::Unfinished { what: "missing newest manifest slot" })?;
        let mut manifest = Manifest::default();
        manifest.generation = newest.generation;
        // The newest slot's number is followed; its log, which gave nothing back, is not.
        self.resolved(ctx, Base { slot: Some(newest), chain: None, manifest }, false, true, now_ns, effects)
    }

    /// A generation to read (at the open) or to build on (under the lock).
    fn resolved(&mut self, ctx: Ctx, base: Base, fresh: bool, fell_back: bool, now_ns: u64, effects: &mut Vec<Effect>) -> Result<(), StoreError> {
        match ctx {
            Ctx::Open => {
                if self.sidecar_loading {
                    self.open_parked = Some(OpenParked { base, fell_back });
                    self.phase = Phase::LoadingSidecar;
                    return Ok(());
                }
                self.slot = base.slot;
                self.chain = base.chain;
                self.manifest = base.manifest;
                self.extents.position_from(&self.manifest, 0);
                self.invalidate_reach();
                self.opened_ns = now_ns;
                self.opened_generation = self.manifest.generation;
                self.sidecar.index_manifest(&self.manifest.segments, &self.manifest.roots);
                self.rebuild_root_positions();
                // Rows retired as lost and not yet reported to a caller who got the report
                // (whoever wrote them: this open's process before a crash, or another): this
                // open reports them, and clears them only after its own report is handed.
                let storage = Erased::new(&self.alloc);
                for row in self.manifest.retired.iter().filter(|it| !it.log) {
                    let Some(mark) = row.lost else { continue };
                    self.report.lost.push(Lost { file: self.segment_file(row.id), segment: Some(row.id), records: mark.records.map(u64::from), why: mark.why() });
                    // handed() sorts and deduplicates the complete set of marks.
                    with (alloc = storage.handle()) { self.unreported.push(row.id); }
                }
                if fell_back {
                    self.phase = Phase::Orphans;
                    effects.push(Effect::List { dir: self.cfg.dir.share().into(), tag: self.tag(LIST, LIST_ORPHANS) });
                } else {
                    self.map_new(Then::Open, effects);
                }
            }
            Ctx::Flip => {
                let flip = self.flip_parked.take().ok_or(StoreError::Unfinished { what: "missing parked flip" })?;
                // Only an open that reported the torn manifest can repair it. A live
                // writer rebasing on an older slot would silently reuse a generation
                // and drop every intervening commit, including its own mapped rows.
                let generation = base.manifest.generation;
                if generation < self.manifest.generation
                    || (generation == self.manifest.generation && base.slot != self.slot)
                    || (fell_back && (!self.torn_stamp || base.slot != self.slot || base.chain != self.chain))
                {
                    let why = StoreError::Manifest {
                        generation,
                        what: "head regressed or manifest recovery required under the flip lock",
                        at: base.slot.map_or(0, |slot| slot.manifest_at),
                    };
                    self.refuse_built(flip, None, why, effects);
                    return Ok(());
                }
                self.phase = Phase::Flipping(flip);
                self.build(base, false, fresh, now_ns, effects);
            }
        }
        Ok(())
    }

    /// A segment is written (and synced, when durable): a commit's next is written, or, with
    /// none left, the flip names them all.
    fn segment_written_par<P: Par>(&mut self, synced: Synced<A>, why: Why<A>, par: &P, effects: &mut EffectList) {
        if let Some((next, why)) = self.finish_segment(synced, why, effects) {
            self.write_segment_par(next, why, par, effects);
        }
    }

    fn finish_segment(&mut self, synced: Synced<A>, why: Why<A>, effects: &mut EffectList) -> Option<(NextCommit<A>, Why<A>)> {
        let (writing, written) = synced.into_ready();
        match why {
            Why::Commit { scope, started_ns, roots, mut rest, mut done, materializing } => {
                let (file, staged) = match writing.rename_to {
                    Some(canonical) => (canonical, Some(writing.file)),
                    None => (writing.file, None),
                };
                let ready = ReadySegment { seg: writing.seg, file, written, staged };
                if let Some(slot) = materializing {
                    let Some(target) = done.get_mut(slot) else {
                        self.stop(StoreError::Unfinished { what: "missing materialization slot" });
                        return None;
                    };
                    *target = ready;
                } else {
                    done.push(ready);
                }
                if let Some(next) = rest.pop() {
                    return Some((next, Why::Commit { scope, started_ns, roots, rest, done, materializing: None }));
                }
                if scope == CommitScope::StagePayloads {
                    let mut segments = self.alloc_vec();
                    segments.extend(done.iter().map(|item| item.seg.id));
                    self.committed = Some(Ok(Committed { generation: self.manifest.generation, segments }));
                    self.sealed.clear();
                    self.enter_ready();
                } else {
                    self.publish_staged(scope, done, started_ns, roots, effects);
                }
            }
            Why::Compact { candidates, mode, stats } => {
                let empty_orphans = self.alloc_vec();
                let orphans = core::mem::replace(&mut self.orphans_for_compact, empty_orphans);
                let staged = writing.rename_to.map(|_| writing.file);
                self.slice_ready(Some((writing.seg, staged)), candidates, orphans, None, mode, stats, effects);
            }
        }
        None
    }

    fn complete_staged_map<P: Par>(&mut self, done: Done, par: &P, effects: &mut EffectList) -> Result<(), StoreError> {
        let Phase::MappingStaged(writing, _) = &self.phase else {
            return Err(StoreError::Unfinished { what: "unexpected staged map completion" });
        };
        let Done::Mapped(map) = done else {
            return Err(self.cfg.io("mapping a staged segment", &writing.file, &done).unwrap_or(StoreError::Unasked {
                op: STAGE_MAP, index: 0, phase: "mapping a staged segment",
            }));
        };
        let seg = writing.seg;
        let unverified = Unverified::new(seg, writing.file.share(), map);
        let mapped = match Verified::from_row(unverified, self.boot)? {
            Ok(mapped) => mapped,
            Err(it) if self.boot.proof(&seg) == ProofKind::Check => {
                self.check_map_par(it, par).map_err(|(_, _, why)| why)?
            }
            Err(it) => return Err(StoreError::Changed {
                segment: seg.id, generation: self.manifest.generation, len: it.len(), named: seg.file_len(),
            }),
        };
        let Phase::MappingStaged(mut writing, why) = core::mem::replace(&mut self.phase, Phase::Broken) else { return Err(StoreError::Unfinished { what: "unexpected staging phase" }) };
        let canonical_file = writing.rename_to.take().ok_or(StoreError::Unfinished { what: "missing canonical segment name" })?;
        writing.pieces.clear();
        writing.stream = None;
        writing.commit = None;
        writing.map_copy = None;
        let map_idx = self.register_map(mapped);
        let storage = Erased::new(&self.alloc);
        with (alloc = storage.handle()) { self.staged_segments.push(StagedSegment { seg, temp_file: writing.file.share(), canonical_file, map_idx }); }
        self.segment_written_par(Synced::already_named(*writing)?, *why, par, effects);
        Ok(())
    }

    fn complete_staged_barrier(&mut self, index: u32, done: &Done, effects: &mut EffectList) -> Result<(), StoreError> {
        let Some(staged) = self.staged_segments.get(index.widen_to::<usize>()) else {
            return Err(StoreError::Unasked {
                op: STAGE_BARRIER,
                index,
                phase: "ordering a staged segment",
            });
        };
        if let Some(why) = self.cfg.io("ordering a staged segment", &staged.temp_file, done) {
            return Err(why);
        }
        if self.segment_requests.live.is_empty() {
            let Phase::OrderingStaged { change } = core::mem::replace(&mut self.phase, Phase::Broken) else {
                return Err(StoreError::Unfinished { what: "unexpected staging phase" });
            };
            self.start_flip(*change, effects);
        }
        Ok(())
    }
}

/// A batch of copied records (a carry's or a union retry's) laid out into one or more sorted
/// segments each at most `most` bytes: when the batch fits in a single segment, reuses
/// `out.bytes` with zero extra copy; when it exceeds `most`, deterministically partitions sorted
/// records across segments so carry commits never hit the 4 GiB segment cap.
fn same_stream(left: &Segment, right: &Segment) -> bool {
    left.namespace == right.namespace && left.temperature == right.temperature
}

fn laid_of_split<A: Allocator + Clone>(mut out: Batch, most: u64, no_split: bool, owner: A) -> Result<LaidVec<A>, StoreError> {
    let namespace = out.namespace;
    let temperature = out.temperature.unwrap_or(format::Temperature::Warm);
    let mut entries = core::mem::take(&mut out.entries);
    let mut laid = Vec::new_in(owner.clone());
    if entries.is_empty() {
        return Ok(laid);
    }
    let header_u64 = HEADER.widen_to::<u64>();
    let entry_u64 = ENTRY.widen_to::<u64>();
    let footer_u64 = FOOTER.widen_to::<u64>();
    let single_seg_index_at = header_u64.saturating_add(out.bytes.len().widen_to::<u64>());
    let single_seg_len = single_seg_index_at.saturating_add(entries.len().widen_to::<u64>().saturating_mul(entry_u64).saturating_add(footer_u64));
    if single_seg_len <= most {
        for entry in entries.iter_mut() {
            entry.at += header_u64;
        }
        let run = format::sorted_run(&mut entries)?;
        let mut pieces = Vec::with_capacity_in(1, owner);
        pieces.push((header_u64, out.bytes));
        laid.push(Laid { pieces, index_at: single_seg_index_at, run, namespace, temperature });
        return Ok(laid);
    }
    if no_split {
        return Err(StoreError::Shape { namespace, why: RowRefused::TooLong { len: single_seg_len, most } });
    }
    entries.sort_unstable_by(|a, b| a.key.cmp(&b.key));
    let storage = Erased::new(&owner);
    with (alloc = storage.handle()) {
        let mut chunk_entries = CapVec::<Entry>::new();
        let mut chunk_bytes: Vec<u8> = Vec::new_in(Global);
        let mut payload_bytes = 0u64;
        let flush = |chunk_entries: &mut CapVec<Entry>, chunk_bytes: Vec<u8>, payload_bytes: u64, laid: &mut LaidVec<A>| -> Result<(), StoreError> {
            let index_at = header_u64.saturating_add(payload_bytes);
            let len = index_at.saturating_add(chunk_entries.len().widen_to::<u64>().saturating_mul(entry_u64).saturating_add(footer_u64));
            if len > most {
                return Err(StoreError::Shape { namespace, why: RowRefused::TooLong { len, most } });
            }
            let run = format::sorted_run(chunk_entries)?;
            chunk_entries.clear();
            let mut pieces = Vec::with_capacity_in(1, owner.clone());
            pieces.push((header_u64, chunk_bytes));
            laid.push(Laid { pieces, index_at, run, namespace, temperature });
            Ok(())
        };
        for mut entry in entries {
            let rec_len = u64::from(entry.len);
            let padded_rec = aligned(rec_len);
            let single_len = header_u64.saturating_add(padded_rec).saturating_add(entry_u64).saturating_add(footer_u64);
            if single_len > most {
                return Err(StoreError::Shape { namespace, why: RowRefused::TooLong { len: single_len, most } });
            }
            if !chunk_entries.is_empty() {
                let next_payload = payload_bytes.saturating_add(padded_rec);
                let next_count = chunk_entries.len().saturating_add(1).widen_to::<u64>();
                let next_len = header_u64.saturating_add(next_payload).saturating_add(next_count.saturating_mul(entry_u64)).saturating_add(footer_u64);
                if header_u64.saturating_add(payload_bytes).saturating_add(rec_len) > OFFSET_MOST || next_len > most || chunk_entries.len() == u32::MAX.widen_to::<usize>() {
                    let done_bytes = core::mem::replace(&mut chunk_bytes, Vec::new_in(Global));
                    flush(&mut chunk_entries, done_bytes, payload_bytes, &mut laid)?;
                    payload_bytes = 0;
                }
            }
            let Ok(src_from) = usize::try_from(entry.at) else {
                return Err(StoreError::Unfinished { what: "batch offset exceeds address space" });
            };
            let payload = out.bytes.get(src_from..).and_then(|tail| tail.get(..entry.len.widen_to::<usize>()))
                .ok_or(StoreError::Unfinished { what: "batch record exceeds payload" })?;
            let at = header_u64.saturating_add(payload_bytes);
            chunk_bytes.extend_from_slice(payload);
            let pad_len = padded_rec.saturating_sub(rec_len).saturate::<usize>();
            if pad_len > 0 {
                chunk_bytes.resize(chunk_bytes.len().saturating_add(pad_len), 0);
            }
            entry.at = at;
            payload_bytes = payload_bytes.saturating_add(padded_rec);
            chunk_entries.push(entry);
        }
        if !chunk_entries.is_empty() {
            flush(&mut chunk_entries, chunk_bytes, payload_bytes, &mut laid)?;
        }
    }
    Ok(laid)
}

/// Whether `bytes` (length a multiple of 32) holds strictly ascending, unique 32-byte keys.
fn is_strictly_sorted_keys(bytes: &[u8]) -> bool {
    let mut chunks = bytes.chunks_exact(32);
    let Some(mut prev) = chunks.next() else {
        return true;
    };
    for cur in chunks {
        if prev >= cur {
            return false;
        }
        prev = cur;
    }
    true
}

/// `keys` sorted and each once, as the 32-byte array a root's or an index's record holds: in
/// `alloc`, scratch of the one put that copies it into its batch.
fn sorted_keys(keys: &[Key]) -> CapVec<u8> using alloc: blaze_own::Alloc<'_> {
    let mut bytes = CapVec::with_capacity(keys.len().saturating_mul(32));
    let mut strictly_sorted = true;
    let mut prev: Option<&[u8; 32]> = None;
    for key in keys {
        if prev.is_some_and(|last| *last >= key.0.0) {
            strictly_sorted = false;
        }
        prev = Some(&key.0.0);
        bytes.extend_from_slice(&key.0.0);
    }
    if strictly_sorted {
        return bytes;
    }
    let chunks: &mut [[u8; 32]] = blaze_own::pod::must_cast_slice_mut(&mut bytes);
    chunks.sort_unstable();
    let mut kept = 0usize;
    for i in 0..chunks.len() {
        let Some(&cur) = chunks.get(i) else { break };
        let dup = kept > 0 && chunks.get(kept - 1).is_some_and(|prev| *prev == cur);
        if !dup {
            if let Some(dst) = chunks.get_mut(kept) {
                *dst = cur;
                kept += 1;
            }
        }
    }
    bytes.truncate(kept * 32);
    bytes
}

/// Decode a tip or its requested replay, exactly as at open. A torn record permits
/// recovery from the other slot. A refused checkpoint or segment cap is fatal.
fn manifest_read(bytes: &[u8], slot: Slot, replay: Option<Chain>, most: u64) -> Result<Option<PendingManifest>, StoreError> {
    let decoded = if let Some(chain) = replay {
        replay_chain(bytes, slot, chain, most).map(PendingManifest::Full)
    } else if bytes.len() != slot.manifest_len.widen_to::<usize>() || crc32c::crc32c(bytes) != slot.manifest_crc {
        return Ok(None);
    } else if bytes.starts_with(&format::DELTA_MAGIC) {
        ManifestDelta::decode(bytes, slot, most).map(PendingManifest::Delta)
    } else {
        Ok(PendingManifest::Full(Manifest::decode_checkpoint(bytes, slot, most)?))
    };
    match decoded {
        Ok(PendingManifest::Full(manifest)) if manifest.generation != slot.generation => Ok(None),
        Ok(PendingManifest::Delta(_)) if slot.log_end() > LOG_MOST => Ok(None),
        Ok(record) => Ok(Some(record)),
        Err(why @ StoreError::Row { why: RowRefused::TooLong { .. }, .. }) => Err(why),
        Err(StoreError::Manifest { .. } | StoreError::Format { .. } | StoreError::Row { .. }) => Ok(None),
        Err(why) => Err(why),
    }
}

/// Through the tip, excluding alignment padding that need not have landed.
fn replay_range(slot: Slot, chain: Chain) -> Option<(u64, usize)> {
    let start = chain.checkpoint.manifest_at;
    let span = slot.manifest_at.checked_sub(start)?.checked_add(u64::from(slot.manifest_len))?;
    let Ok(len) = usize::try_from(span) else { return None };
    (len <= (usize::MAX >> 1)).then_some((start, len))
}

/// Read a range of a manifest log. A missing log or a short read returns a short
/// slice (possibly empty). An IO refusal returns `None` and stops inspection.
pub trait ManifestReader {
    fn read(&mut self, log: u64, at: u64, len: usize) -> Option<&[u8]>;
}

/// The newest whole generation, if any, and whether a slot or its manifest was torn.
pub struct HeadInspection {
    pub committed: Option<ManifestSummary>,
    pub recovered: bool,
}

/// The committed log and the segment files named by its replayed manifest.
pub struct ManifestSummary {
    pub generation: u64,
    pub log: u64,
    manifest: Manifest,
}

impl ManifestSummary {
    /// All segment rows, including remote-only rows.
    pub fn segment_count(&self) -> usize {
        self.manifest.segments.len()
    }

    /// Local files only. A remote-only row can have a retired local copy.
    pub fn active_segments(&self) -> impl Iterator<Item = u64> + '_ {
        self.manifest.segments.iter().filter(|s| s.local).map(|s| s.id)
    }

    pub fn retired_segments(&self) -> impl Iterator<Item = u64> + '_ {
        self.manifest.retired.iter().filter(|r| !r.log).map(|r| r.id)
    }
}

/// Inspect both head slots without opening or repairing the store. As on open, try
/// the older generation only if the newest was torn. Refuse foreign layouts, IO
/// failures and committed heads for which neither generation survived.
pub fn inspect_head(head: &[u8], reader: &mut impl ManifestReader) -> Option<HeadInspection> {
    let (newest, older, torn) = match format::read_head(head) {
        HeadRead::Fresh { torn } => return Some(HeadInspection { committed: None, recovered: torn.is_some() }),
        HeadRead::Committed(newest, older, torn) => (newest, older, torn),
        HeadRead::Version { .. } | HeadRead::Refused(_) => return None,
    };
    let mut recovered = torn.is_some();
    for slot in [Some(newest), older].into_iter().flatten() {
        if slot.manifest_len > MANIFEST_RECORD_MOST {
            return None;
        }
        let mut replay = None;
        loop {
            let (at, len) = match replay {
                None => (slot.manifest_at, slot.manifest_len.widen_to::<usize>()),
                Some(chain) => replay_range(slot, chain)?,
            };
            let bytes = reader.read(slot.log, at, len)?;
            // A refused record stops inspection. Only a torn record permits recovery.
            let Ok(record) = manifest_read(bytes, slot, replay, SEGMENT_MOST) else { return None };
            match record {
                None => break,
                Some(PendingManifest::Delta(delta)) => replay = Some(delta.chain),
                Some(PendingManifest::Full(manifest)) => {
                    let committed = Some(ManifestSummary { generation: manifest.generation, log: slot.log, manifest });
                    return Some(HeadInspection { committed, recovered });
                }
            }
        }
        recovered = true;
    }
    None
}

/// Check each record against its child's link, including the head a second
/// time. The log may have changed between the two reads.
fn replay_chain(bytes: &[u8], mut slot: Slot, chain: Chain, most: u64) -> Result<Manifest, StoreError> {
    let start = chain.checkpoint.manifest_at;
    let record = |link: Slot| {
        let bad = || StoreError::Manifest { generation: link.generation, what: "torn manifest chain", at: link.manifest_at };
        let Ok(at) = usize::try_from(link.manifest_at.checked_sub(start).ok_or_else(bad)?) else {
            return Err(StoreError::Manifest {
                generation: link.generation,
                what: "manifest chain offset exceeds address space",
                at: link.manifest_at,
            });
        };
        let row = bytes.get(at..).and_then(|tail| tail.get(..link.manifest_len.widen_to::<usize>())).ok_or_else(bad)?;
        if crc32c::crc32c(row) != link.manifest_crc {
            return Err(bad());
        }
        Ok(row)
    };
    if !(1..=DELTA_CHAIN_MAX).contains(&chain.chain_len) {
        return Err(StoreError::Manifest { generation: slot.generation, what: "invalid manifest chain length", at: slot.manifest_at });
    }
    let mut pending = Vec::with_capacity_in(usize::from(chain.chain_len), Global);
    for depth in (1..=chain.chain_len).rev() {
        let delta = ManifestDelta::decode(record(slot)?, slot, most)?;
        if delta.chain.checkpoint != chain.checkpoint || delta.chain.chain_len != depth {
            return Err(StoreError::Manifest { generation: slot.generation, what: "broken manifest chain", at: slot.manifest_at });
        }
        slot = delta.prev;
        pending.push(delta);
    }
    if slot != chain.checkpoint {
        return Err(StoreError::Manifest { generation: slot.generation, what: "wrong checkpoint", at: slot.manifest_at });
    }
    let mut manifest = Manifest::decode_checkpoint(record(slot)?, slot, most)?;
    for delta in pending.into_iter().rev() {
        manifest.apply_delta(delta)?;
    }
    Ok(manifest)
}

/// The ordinary flip edits just the rows it can change. Keep original
/// positions for FIFO updates and distinguish a reinsert from a renewal.
struct Projection<A: Allocator> {
    segment_rows: Option<Vec<usize, A>>,
    retired: bool,
    commit: bool,
    hidden_roots: usize,
    selected: Vec<usize, A>,
    detached: blaze_own::BTreeSet<blaze_own::String<A>, A>,
    ghosts: bool,
}

impl<A: Allocator + Clone> Projection<A> {
    fn prepare(
        store: &Plain<A>, draft: &mut Manifest, change: &Change<A>, now_ns: u64, payloads_only: bool,
    ) -> Result<Self, StoreError> {
        let base = &store.manifest;
        let sparse_segments = store.orphans.is_empty() && store.folding.is_none();
        let mut retired = !sparse_segments || store.session_scan_ns.is_some()
            || !store.clearable.is_empty() || !store.marks.is_empty();
        let mut changed = blaze_own::BTreeSet::new_in(&store.alloc);
        let mut ghosts = false;
        let commit = matches!(change, Change::Commit { .. });
        let segment_rows = if sparse_segments {
            let mut ids = blaze_own::BTreeSet::new_in(&store.alloc);
            match change {
                Change::Commit { segs, .. } => ids.extend(segs.iter().map(|item| item.seg.id)),
                Change::Publish { ids: published } => ids.extend(published.iter().copied()),
                Change::Seal { ids: sealed } => ids.extend(sealed.iter().map(|&(id, _)| id)),
                Change::Adopt { segs } => ids.extend(segs.iter().map(|(seg, _)| seg.id)),
                Change::Stamp => {}
                Change::Compact { .. } => return Err(StoreError::Unfinished { what: "compaction needs a checkpoint" }),
            }
            if matches!(change, Change::Commit { .. } | Change::Adopt { .. }) {
                retired |= base.retired.iter().any(|r| !r.log && ids.contains(&r.id));
            }
            let mut rows = Vec::new_in(store.alloc.clone());
            if payloads_only && ids.len() == 1 && store.extents.covers(base) {
                if let Some(i) = store.extents.named_row(base, *ids.first().ok_or(StoreError::Unfinished { what: "missing projected segment id" })?) {
                    rows.push(i);
                    draft.push_segment(*base.segments.get(i).ok_or(StoreError::Unfinished { what: "missing projected segment" })?);
                }
            } else {
                for (i, seg) in base.segments.iter().enumerate() {
                    let stamp = !payloads_only && store.checked.contains(&seg.id)
                        && seg.boot != store.cfg.boot && store.plant() != Plant::ForgetCheck;
                    if ids.contains(&seg.id) || stamp {
                        rows.push(i);
                        draft.push_segment(*seg);
                    }
                }
            }
            Some(rows)
        } else {
            // A folded slice needs candidate order, an orphan scan all live ids.
            draft.copy_segments_from(base);
            None
        };
        if let Change::Commit { roots, .. } = change {
            for edit in roots {
                let name = match edit {
                    RootEdit::Set { name, .. } | RootEdit::EnsureFresh { name, .. } => {
                        ghosts = true;
                        name
                    }
                    RootEdit::Access { name, .. } | RootEdit::Unset(name) => name,
                    RootEdit::Lease { .. } | RootEdit::Release => continue,
                };
                changed.insert(name.as_str());
            }
        }

        if !payloads_only {
            for &(_, at) in store.root_positions.expiries.range(..=(now_ns, usize::MAX)) {
                store.count_reach_units(2);
                let root = store.root_row(at).and_then(|row| base.roots.get(row))
                    .ok_or(StoreError::Unfinished { what: "missing expiring root" })?;
                changed.insert(root.name.as_str());
            }
        }
        let mut selected = Vec::new_in(store.alloc.clone());
        if !changed.is_empty() {
            // Include both old and potentially new fate heads. Only an actual
            // root can join siblings through a dotted prefix. In particular,
            // changing jit.A does not copy the names under jit.B.
            let mut prefixes = blaze_own::BTreeSet::new_in(&store.alloc);
            let mut groups = blaze_own::BTreeSet::new_in(&store.alloc);
            for &name in &changed {
                let family = answer_family_prefix(name).unwrap_or(name);
                groups.insert(family);
                for (at, _) in family.match_indices('.') {
                    if at != 0 {
                        prefixes.insert(family.get(..at).ok_or(StoreError::Unfinished { what: "invalid family boundary" })?);
                    }
                }
            }
            for prefix in prefixes {
                if store.root_position(prefix).is_some() {
                    groups.insert(prefix);
                }
            }
            // A member is either the head itself or begins with "head.".
            // The final fate check also handles nested answer/reach families.
            groups.extend(changed.iter().copied());
            let head = |prefix: &str| groups.contains(prefix);
            let mut positions = blaze_own::BTreeSet::new_in(&store.alloc);
            for &name in &groups {
                if let Some(at) = store.root_position(name) {
                    positions.insert(at);
                }
                let mut prefix = blaze_own::String::from_str_in(name, &store.alloc);
                prefix.push('.');
                let bounds = (core::ops::Bound::Included(prefix.as_str()), core::ops::Bound::Unbounded);
                for (member, &at) in store.root_positions.dotted.range::<str, _>(bounds) {
                    store.count_reach_work();
                    if !member.starts_with(prefix.as_str()) {
                        break;
                    }
                    positions.insert(store.root_row(at).ok_or(StoreError::Unfinished { what: "missing dotted root" })?);
                }
            }
            for i in positions {
                store.count_reach_work();
                let r = base.roots.get(i).ok_or(StoreError::Unfinished { what: "missing projected root" })?;
                if changed.contains(r.name.as_str()) || head(fate_head(&r.name, head)) {
                    selected.push(i);
                    draft.roots.push(r.clone());
                }
            }
        }
        ghosts |= !draft.roots.is_empty();
        if ghosts {
            draft.root_ghosts.extend_from_slice(&base.root_ghosts);
        }
        draft.leases.extend_from_slice(&base.leases);
        if retired {
            draft.retired.extend_from_slice(&base.retired);
        }
        Ok(Self {
            segment_rows, retired, commit, selected, hidden_roots: base.roots.len() - draft.roots.len(),
            detached: blaze_own::BTreeSet::new_in(store.alloc.clone()), ghosts,
        })
    }

    fn detach(&mut self, name: &str) {
        let alloc = self.detached.allocator().clone();
        self.detached.insert(blaze_own::String::from_str_in(name, alloc));
    }

    fn include_touches(&mut self, base: &Manifest, draft: &mut Manifest, ids: &[u64]) {
        let Some(rows) = &mut self.segment_rows else { return };
        let selected = rows.len();
        for (i, seg) in base.segments.iter().enumerate() {
            if ids.binary_search(&seg.id).is_ok() && rows.get(..selected).is_some_and(|subset| subset.binary_search(&i).is_err()) {
                rows.push(i);
                draft.push_segment(*seg);
            }
        }
        rows.sort_unstable();
    }

    fn finish(self, base: &Manifest, draft: &Manifest, prev: Slot, chain: Chain) -> Result<ManifestDelta, StoreError> {
        use format::Edits;

        let mut d = ManifestDelta::new(prev, chain);
        if let Some(rows) = self.segment_rows {
            // Committing an existing digest moves it to the tail. All other
            // edits (seal, publish, touch, adopt) retain the old position.
            let mut remaining = blaze_own::BTreeMap::new_in(self.detached.allocator());
            remaining.extend(draft.segments.iter().map(|s| (s.id, s)));
            let mut moved = 0;
            for at in rows {
                let old = base.segments.get(at).ok_or(StoreError::Unfinished { what: "missing base segment" })?;
                let seg = *remaining.get(&old.id).ok_or(StoreError::Unfinished { what: "missing projected segment" })?;
                if self.commit && seg.generation == draft.generation {
                    moved += 1;
                } else {
                    remaining.remove(&old.id);
                    if seg == old {
                        continue;
                    }
                    d.segments.inserted.push(at - moved);
                    d.added.push_segment(*seg);
                }
                d.segments.removed.push((at, old.id));
            }
            for &seg in &draft.segments {
                if remaining.contains_key(&seg.id) {
                    d.push_segment(seg);
                }
            }
        } else {
            d.segments = Edits::between(&base.segments, &draft.segments, &mut d.added.segments, |s| s.id, |s| s.id);
        }
        d.leases = Edits::between(&base.leases, &draft.leases, &mut d.added.leases, |l| l.holder, |l| l.holder);
        if self.retired {
            d.retired = Edits::between(&base.retired, &draft.retired, &mut d.added.retired, |r| (r.id, r.log), |r| (r.id, r.log));
        }
        if self.ghosts {
            d.ghosts = Edits::between(&base.root_ghosts, &draft.root_ghosts, &mut d.added.root_ghosts, |g| *g, |g| *g);
        }
        let mut after = blaze_own::BTreeMap::new_in(self.detached.allocator());
        after.extend(draft.roots.iter().enumerate().map(|(i, r)| (r.name.as_str(), i)));
        let mut removed = 0;
        for at in self.selected {
            let old = base.roots.get(at).ok_or(StoreError::Unfinished { what: "missing base root" })?;
            let next = if self.detached.contains(old.name.as_str()) { None } else { after.remove(old.name.as_str()) };
            if let Some(i) = next {
                let root = draft.roots.get(i).ok_or(StoreError::Unfinished { what: "missing projected root" })?;
                if root == old {
                    continue;
                }
                d.roots.inserted.push(at - removed);
                d.added.roots.push(root.clone());
            } else {
                removed += 1;
            }
            d.roots.removed.push((at, old.name.clone()));
        }
        for root in &draft.roots {
            if after.contains_key(root.name.as_str()) {
                d.roots.inserted.push(format::APPEND);
                d.added.roots.push(root.clone());
            }
        }
        Ok(d)
    }
}

fn root_ghost(name: &str) -> ContentId {
    let mut hash = blaze_ids::Hasher::new("blaze plain root ghost 1");
    hash.update(name.as_bytes());
    hash.finish()
}

impl SidecarDelta {
    fn retain_roots(&mut self, manifest: &mut Manifest, keep: impl Fn(&Root) -> bool) {
        manifest.roots.retain(|root| {
            let kept = keep(root);
            if !kept {
                self.remove_root(root.key);
            }
            kept
        });
    }

    fn retain_segments(&mut self, manifest: &mut Manifest, mut keep: impl FnMut(&Segment) -> bool) {
        manifest.retain_segments(|seg| {
            let kept = keep(seg);
            if !kept && seg.local {
                self.remove_segment(seg.digest);
            }
            kept
        });
    }
}

/// Borrow names from the edits so appending to the draft never invalidates the index.
/// A removed row stays in place until all edits have observed their predecessors.
struct RootRows<'a, A: Allocator> {
    slots: Map<&'a str, Option<usize>, FixedState, A>,
    // Counts of available and consumed occurrences, in FIFO order.
    ghosts: Map<[u8; 32], (usize, usize), BuildKeyHasher, A>,
    removed: usize,
}

impl<'a, A: Allocator + Clone> RootRows<'a, A> {
    fn new(edits: &'a [RootEdit], manifest: &Manifest, alloc: A) -> Self {
        let mut slots = Map::new(MapOpts { hasher: FixedState, alloc: alloc.clone(), capacity: Some(edits.len()) });
        for edit in edits {
            let name = match edit {
                RootEdit::Set { name, .. } | RootEdit::EnsureFresh { name, .. }
                | RootEdit::Access { name, .. } | RootEdit::Unset(name) => name,
                RootEdit::Lease { .. } | RootEdit::Release => continue,
            };
            slots.insert(name.as_str(), None);
        }
        if !slots.is_empty() {
            for (at, root) in manifest.roots.iter().enumerate() {
                if let Some(slot) = slots.get_mut(root.name.as_str()) {
                    *slot = Some(at);
                }
            }
        }
        Self {
            slots,
            ghosts: Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None }),
            removed: 0,
        }
    }

    fn live_mut<'m>(&self, manifest: &'m mut Manifest, name: &str, now_ns: u64) -> Option<&'m mut Root> {
        let at = self.slots.get(name).copied().flatten()?;
        manifest.roots.get_mut(at).filter(|root| root.live_at(now_ns))
    }

    fn remove<'m>(&mut self, manifest: &'m Manifest, name: &str) -> Option<&'m Root> {
        let at = self.slots.get_mut(name)?.take()?;
        self.removed += 1;
        manifest.roots.get(at)
    }

    fn publish_root<B: Allocator + Clone>(
        &mut self,
        manifest: &mut Manifest,
        delta: &mut SidecarDelta,
        projection: &mut Option<Projection<B>>,
        name: &'a str,
        key: Key,
        generation: u64,
        now_ns: u64,
        life_ns: u64,
    ) {
        let expires_ns = format::expires_at(now_ns, life_ns);
        if let Some(root) = self.live_mut(manifest, name, now_ns) {
            if root.key != key.0 {
                delta.remove_root(root.key);
                delta.add_root(key.0);
                root.key = key.0;
            }
            root.expires_ns = expires_ns;
            root.generation = generation;
            root.fifo.hit();
            return;
        }
        if let Some(old) = self.remove(manifest, name) {
            if let Some(view) = projection {
                view.detach(name);
            }
            delta.remove_root(old.key);
        }
        if self.ghosts.is_empty() && !manifest.root_ghosts.is_empty() {
            for ghost in &manifest.root_ghosts {
                self.ghosts.entry(ghost.0).or_insert((0, 0)).0 += 1;
            }
        }
        let mut fifo = RootFifo::default();
        if let Some((available, consumed)) = self.ghosts.get_mut(&root_ghost(name).0) {
            if *available > 0 {
                *available -= 1;
                *consumed += 1;
                fifo = RootFifo::main(0);
            }
        }
        delta.add_root(key.0);
        self.slots.insert(name, Some(manifest.roots.len()));
        manifest.roots.push(Root { name: name.to_owned(), key: key.0, generation, expires_ns, fifo });
    }

    fn compact(mut self, manifest: &mut Manifest) {
        if self.removed != 0 {
            let mut at = 0;
            manifest.roots.retain(|root| {
                let keep = self.slots.get(root.name.as_str()).is_none_or(|slot| *slot == Some(at));
                at += 1;
                keep
            });
        }
        if !self.ghosts.is_empty() {
            manifest.root_ghosts.retain(|ghost| {
                if let Some((_, consumed)) = self.ghosts.get_mut(&ghost.0) {
                    if *consumed > 0 {
                        *consumed -= 1;
                        return false;
                    }
                }
                true
            });
        }
    }
}

fn lost_orphan() -> String {
    LostMark { kind: LostKind::Orphan, records: None }.why()
}

/// Formats `id` as 16 lowercase hex ASCII bytes into `dst` with zero allocations.
fn write_hex_u64(id: u64, dst: &mut [u8; 16]) {
    const fn hex(n: u8) -> u8 {
        if n < 10 { b'0' + n } else { b'a' + (n - 10) }
    }
    for (chunk, byte) in dst.chunks_exact_mut(2).zip(id.to_be_bytes()) {
        if let [hi, lo] = chunk {
            *hi = hex(byte >> 4);
            *lo = hex(byte & 0x0f);
        }
    }
}

/// Whether `cur_roots` contains any root live at `flip_now_ns` that was NOT already live with the
/// exact same `(name, key)` in `own_roots` at `plan_now_ns` (meaning `cur_roots` may reference
/// records that a pruning slice planned from `own_roots` judged dead and omitted).
#[blaze::max_complexity(O(N log N))]
fn roots_may_have_gained_reach<A: Allocator>(
    own_roots: &[Root],
    cur_roots: &[Root],
    plan_now_ns: u64,
    flip_now_ns: u64,
    alloc: &A,
) -> bool {
    let storage = Erased::new(alloc);
    with (alloc = storage.handle()) {
        let mut own_live = CapVec::with_capacity(own_roots.len());
        for old in own_roots {
            if old.live_at(plan_now_ns) {
                own_live.push((old.name.as_str(), old.key));
            }
        }
        own_live.sort_unstable();
        cur_roots.iter().any(|cur| {
            cur.live_at(flip_now_ns)
                && own_live.binary_search(&(cur.name.as_str(), cur.key)).is_err()
        })
    }
}

/// Content fingerprint of `roots` for [`ReachCache`] validity checks.
fn hash_roots(roots: &[Root]) -> ContentId {
    let mut h = blaze_ids::Hasher::new("blaze plain reach roots 1");
    h.update(&roots.len().widen_to::<u64>().to_le_bytes());
    for root in roots {
        h.update(&root.name.len().widen_to::<u64>().to_le_bytes());
        h.update(root.name.as_bytes());
        h.update(&root.key.0);
        h.update(&root.generation.to_le_bytes());
        h.update(&root.expires_ns.to_le_bytes());
        h.update(&[root.fifo.bits()]);
    }
    h.finish()
}

/// Content fingerprint of `leases` for [`ReachCache`] validity checks.
fn hash_leases(leases: &[Lease]) -> ContentId {
    let mut h = blaze_ids::Hasher::new("blaze plain reach leases 1");
    h.update(&leases.len().widen_to::<u64>().to_le_bytes());
    for lease in leases {
        h.update(&lease.holder.to_le_bytes());
        h.update(&lease.since.to_le_bytes());
        h.update(&lease.opened_ns.to_le_bytes());
        h.update(&lease.expires_ns.to_le_bytes());
        h.update(&lease.boot.to_le_bytes());
        h.update(&lease.pid.to_le_bytes());
    }
    h.finish()
}

#[cfg(test)]
mod d3_gc_tests {
    use core::time::Duration;

    use blaze_core::sim::{Faults, Sim};
    use blaze_core::wait::Deadline;
    use blaze_core::{Driver, FileName};
    use blaze_ids::ContentId;
    use blaze_keyed::kind::{Namespace, Tag};
    use blaze_mem::Frame;

    use super::{
        DEFAULT_MAX_STORE_BYTES, LARGE_SEGMENT_SWEEP_MIN_BYTES, Liveness, LockStep, Plain, PlainConfig,
        Plant, ROOT_LIFE_NS, TAGS, TOOL_BASE_KEEP_MOST, should_sweep_under_budget, tool_base_prefix,
    };
    use crate::{Key, must_ok, must_some};
    use crate::plain::settings::Settings;
    use crate::plain::test_root;

    const TEST_TAG: Tag = Tag(1);
    const HOUR: Duration = Duration::from_secs(3600);

    #[test]
    fn default_budget_and_large_segment_sweep_threshold() {
        assert_eq!(DEFAULT_MAX_STORE_BYTES, 12 << 30);
        assert_eq!(LARGE_SEGMENT_SWEEP_MIN_BYTES, 64 << 20);
        assert_eq!(TOOL_BASE_KEEP_MOST, 2);

        // 2.75 GiB segment with 935 MiB dead (~33.2% dead, ~66.8% live) MUST compact under budget.
        let seg_2_75g = (2u64 << 30) + (768u64 << 20);
        let dead_935m = 935u64 << 20;
        assert!(should_sweep_under_budget(seg_2_75g - dead_935m, seg_2_75g));

        // Exact 64 MiB boundary: 25% dead (75% live) does not sweep; >25% dead sweeps.
        let exact_64m = 64u64 << 20;
        let live_75pct = 48u64 << 20;
        assert!(!should_sweep_under_budget(live_75pct, exact_64m));
        assert!(should_sweep_under_budget(live_75pct - 1, exact_64m));

        // Below 64 MiB: keeps >50% dead threshold (40% dead does not sweep; >50% dead sweeps).
        let seg_32m = 32u64 << 20;
        assert!(!should_sweep_under_budget(seg_32m * 3 / 5, seg_32m));
        assert!(should_sweep_under_budget(seg_32m / 2 - 1, seg_32m));
    }

    #[test]
    fn tool_base_prefix_parses_only_four_segment_tool_base_roots() {
        assert_eq!(
            tool_base_prefix("tool-base.0123456789abcdef.aarch64-apple-darwin.fedcba9876543210"),
            Some("tool-base.0123456789abcdef.aarch64-apple-darwin")
        );
        assert_eq!(
            tool_base_prefix("tool-base.aaaaaaaaaaaaaaaa.aarch64-unknown-linux-gnu.0000000000000001"),
            Some("tool-base.aaaaaaaaaaaaaaaa.aarch64-unknown-linux-gnu")
        );
        assert_eq!(tool_base_prefix("tool.active"), None);
        assert_eq!(tool_base_prefix("ans.0"), None);
        assert_eq!(tool_base_prefix("tool-base.only"), None);
        assert_eq!(tool_base_prefix("tool-base.a.b"), None);
        assert_eq!(tool_base_prefix("tool-base.a.b."), None);
        assert_eq!(tool_base_prefix("tool-base..triple.tools"), None);
        assert_eq!(tool_base_prefix("tool-base.a.b.c.d"), None);
    }

    fn key(n: u32) -> Key {
        Key(ContentId::of("plain d3 tool-base test key", &n.to_le_bytes()))
    }

    fn settle(sim: &mut Sim, store: &mut Plain<&Frame>, effects: &mut super::EffectList) {
        let mut done = core::default::Default::default();
        let mut settled = false;
        for _ in 0..100_000u32 {
            if !effects.is_empty() {
                sim.submit(effects);
            }
            if store.ready() && effects.is_empty() && sim.in_flight() == 0 {
                settled = true;
                break;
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
                settled = true;
                break;
            }
        }
        assert!(settled, "store did not settle (phase: {})", store.what());
    }

    fn config(n: u64, cap_bytes: u64, trusted_writer: bool, root: &Frame) -> PlainConfig<&Frame> {
        let settings = Settings { trusted_writer, ..Settings::default() };
        PlainConfig {
            dir: must_some(FileName::new("plain"), "dir"),
            tags: (n + 1) * TAGS,
            cap_bytes,
            boot: 1,
            nonce: 9000 + n,
            durable: false,
            machine: PlainConfig::empty_machine(root),
            writes: settings.writes(root),
            reads: settings.reads(root),
            liveness: Liveness::Reached,
            lock_step: LockStep::Backoff,
        }
    }

    fn open_store<'f>(sim: &mut Sim, n: u64, cap_bytes: u64, root: &'f Frame) -> Plain<&'f Frame> {
        let mut store = Plain::planted(config(n, cap_bytes, false, root), root, Plant::None);
        let mut effects = core::default::Default::default();
        store.open_whole(&mut effects);
        settle(sim, &mut store, &mut effects);
        assert!(store.broken().is_none(), "open failed: {:?}", store.broken());
        store.handed();
        store
    }

    #[test]
    fn permanent_roots_remain_reachable_at_the_clock_limit() {
        let root = test_root();
        let mut sim = Sim::new(405, Faults::default());
        let mut store = open_store(&mut sim, 1, 1 << 20, &root);
        let leaf = key(1);
        must_ok(store.put(leaf, Namespace::LOCAL, TEST_TAG, b"keep"), "put");
        let permanent = must_ok(store.root("permanent", &[leaf]), "permanent root");
        must_ok(store.root_for("finite", &[leaf], u64::MAX - 1), "finite root");
        store.release_lease();
        let mut effects = core::default::Default::default();
        must_ok(store.commit(&[], sim.wall_ns(), &mut effects), "commit starts");
        settle(&mut sim, &mut store, &mut effects);
        assert!(matches!(store.take_committed(), Some(Ok(_))));

        store.now_ns = u64::MAX;
        assert_eq!(store.root_named("permanent"), Some(permanent));
        assert_eq!(store.root_named("finite"), None);
        let plan = must_ok(store.plan_gc(u64::MAX), "plan GC at the clock limit");
        assert_eq!(plan.expired_roots, 1);
        assert!(plan.live_bytes > 0);
        assert!(store.has_reach(u64::MAX, true));
        assert!(!store.has_reach(u64::MAX - 2, true));
        assert_eq!(store.renew_root("permanent", super::NEVER, u64::MAX), super::Renewed::Fresh(permanent));
        assert_eq!(super::format::expires_at(u64::MAX - 2, super::LEASE_NS), u64::MAX - 1);
    }

    #[test]
    fn materializing_a_reused_row_preserves_mixed_commit_order() {
        let root = test_root();
        let mut sim = Sim::new(405, Faults::default());
        let mut store = open_store(&mut sim, 1, 1 << 20, &root);
        let mut effects = super::EffectList::new();
        for n in 1..=2 {
            must_ok(store.put(key(n), Namespace::LOCAL, TEST_TAG, b"row"), "put");
            must_ok(store.commit(&[], sim.wall_ns(), &mut effects), "commit");
            settle(&mut sim, &mut store, &mut effects);
            assert!(matches!(store.take_committed(), Some(Ok(_))));
        }
        let mut rows = store.alloc_vec();
        for (i, &seg) in store.manifest.segments.iter().enumerate() {
            rows.push(super::ReadySegment {
                seg, file: store.segment_file(seg.id), written: i == 1, staged: None,
            });
        }
        assert_eq!(rows.len(), 2);
        let order = [rows[0].seg.id, rows[1].seg.id];
        store.materialize_already_named(super::CommitScope::All, rows, sim.wall_ns(), store.alloc_vec(), &mut effects);
        settle(&mut sim, &mut store, &mut effects);
        let committed = must_ok(must_some(store.take_committed(), "commit completed"), "commit accepted");
        assert_eq!(committed.segments.as_slice(), &order);
        assert!(store.manifest.segments.iter().map(|s| s.id).eq(order));
    }

    #[test]
    fn superseded_tool_base_roots_prune_past_two_per_prefix_under_budget() {
        let root = test_root();
        let mut sim = Sim::new(404, Faults::default());
        const CAP: u64 = 1 << 20; // 1 MiB: store stays far under budget.
        let mut proc_id = 1u64;

        let shared_key = key(99);
        let shared_payload = [0x5au8; 512];

        let mut write_root = |sim: &mut Sim, name: &str, id: u32| {
            sim.advance(HOUR);
            let mut s = open_store(sim, proc_id, CAP, &root);
            proc_id += 1;
            let k = key(id);
            let mut body = [0u8; 512];
            body[0] = id.to_le_bytes()[0];
            if s.get(&shared_key).is_none() {
                must_ok(s.put(shared_key, Namespace::LOCAL, TEST_TAG, &shared_payload), "put shared");
            }
            must_ok(s.put(k, Namespace::LOCAL, TEST_TAG, &body), "put");
            must_ok(s.root_for(name, &[shared_key, k], ROOT_LIFE_NS), "root");
            s.release_lease();
            let mut effects = core::default::Default::default();
            let wall = sim.wall_ns();
            must_ok(s.commit(&[], wall, &mut effects), "commit starts");
            settle(sim, &mut s, &mut effects);
            assert!(matches!(s.take_committed(), Some(Ok(_))), "commit ok");
        };

        let tb0 = "tool-base.aaaa1111bbbb2222.aarch64-apple-darwin.0000000000000000";
        let tb1 = "tool-base.aaaa1111bbbb2222.aarch64-apple-darwin.0000000000000001";
        let tb2 = "tool-base.aaaa1111bbbb2222.aarch64-apple-darwin.0000000000000002";
        let tb3 = "tool-base.aaaa1111bbbb2222.aarch64-apple-darwin.0000000000000003";
        let other = "tool-base.cccc3333dddd4444.aarch64-apple-darwin.0000000000000001";
        write_root(&mut sim, tb0, 1);
        write_root(&mut sim, tb1, 2);
        write_root(&mut sim, tb2, 3);
        write_root(&mut sim, tb3, 4);
        write_root(&mut sim, other, 5);
        write_root(&mut sim, "ans.0", 6);

        let mut gc = open_store(&mut sim, 99, CAP, &root);
        assert!(!gc.over_budget(), "test store must be under budget");
        let plan = must_ok(gc.plan_gc(sim.wall_ns()), "plan_gc");
        assert_eq!(plan.evict_roots, 2, "dry-run must plan pruning 2 superseded tool-base roots: {plan:?}");

        let mut effects = core::default::Default::default();
        let mut evicted_total = 0u32;
        for _ in 0..8u32 {
            assert!(gc.compact(&mut effects), "compact starts");
            settle(&mut sim, &mut gc, &mut effects);
            assert!(gc.broken().is_none(), "compact broke: {:?}", gc.broken());
            let sliced = must_some(gc.take_sliced(), "sliced");
            evicted_total += sliced.evicted_roots;
            if !sliced.more || sliced.aborted || (sliced.segments == 0 && sliced.evicted_roots == 0 && sliced.removed == 0) {
                break;
            }
        }
        assert_eq!(evicted_total, 2, "must prune exactly the 2 oldest superseded tool-base roots");
        assert!(gc.root_named(tb0).is_none(), "oldest superseded tb0 pruned");
        assert!(gc.root_named(tb1).is_none(), "second oldest superseded tb1 pruned");
        assert!(gc.root_named(tb2).is_some(), "second newest tb2 kept");
        assert!(gc.root_named(tb3).is_some(), "newest tb3 kept");
        assert!(gc.root_named(other).is_some(), "other prefix root kept");
        assert!(gc.root_named("ans.0").is_some(), "regular answer root kept");
        assert_eq!(must_some(gc.get(&shared_key), "shared record intact").bytes, shared_payload.as_slice());
        assert!(gc.get(&key(3)).is_some() && gc.get(&key(4)).is_some() && gc.get(&key(5)).is_some() && gc.get(&key(6)).is_some());

        // Control: add a 3rd root under `aaaa...` (`tb4`), renew/touch `tb2` (now the oldest of the 3),
        // and verify the touched root is protected and NOT pruned!
        let tb4 = "tool-base.aaaa1111bbbb2222.aarch64-apple-darwin.0000000000000004";
        write_root(&mut sim, tb4, 7);
        let mut gc2 = open_store(&mut sim, 100, CAP, &root);
        assert!(gc2.renew_root(tb2, ROOT_LIFE_NS, sim.wall_ns()).is_live());
        let plan2 = must_ok(gc2.plan_gc(sim.wall_ns()), "plan_gc 2");
        assert_eq!(plan2.evict_roots, 0, "touched oldest tool-base root must remain protected");
    }

    #[test]
    #[cfg(target_pointer_width = "64")]
    fn lent_entry_length_is_checked_before_narrowing() {
        use super::{LentRecord, StoreError};

        let k = key(7);
        let max = must_ok(usize::try_from(u32::MAX), "u32 fits usize");
        assert_eq!(LentRecord::checked_len(TEST_TAG, k, max), Ok(u32::MAX));
        assert_eq!(
            LentRecord::checked_len(TEST_TAG, k, max + 1),
            Err(StoreError::TooLong { tag: TEST_TAG, key: k.0, len: 1u64 << 32 }),
        );
    }

    #[test]
    fn sequential_root_repair_survives_cleanup_with_or_without_listing() {
        for list in [false, true] {
            let root = test_root();
            let mut sim = Sim::new(4847, Faults::default());
            let mut effects = super::EffectList::new();
            const CAP: u64 = 1 << 20;
            let shared = key(99);
            let mut original = None;
            // Reuse the same answer twice, replace it twice, then restore the first.
            for (step, version) in (0u64..).zip([1, 1, 2, 3, 3, 1]) {
                let id = 3 * step + 1;
                if list {
                    let mut listing = open_store(&mut sim, id, CAP, &root);
                    must_ok(listing.put(shared, Namespace::LOCAL, TEST_TAG, b"shared"), "list");
                    must_ok(listing.root("listing", &[shared]), "listing root");
                    listing.release_lease();
                    must_ok(listing.commit(&[], sim.wall_ns(), &mut effects), "list commit");
                    settle(&mut sim, &mut listing, &mut effects);
                    must_ok(must_some(listing.take_committed(), "listing outcome"), "listing published");
                }
                let mut store = open_store(&mut sim, id + 1, CAP, &root);
                let leaf = key(version);
                let payload = version.to_le_bytes();
                must_ok(store.put(shared, Namespace::LOCAL, TEST_TAG, b"shared"), "shared");
                must_ok(store.put(leaf, Namespace::LOCAL, TEST_TAG, &payload), "answer");
                let answer = must_ok(store.root("answer", &[shared, leaf]), "answer root");
                if version == 1 {
                    assert_eq!(*original.get_or_insert(answer), answer);
                }
                assert!(must_ok(store.fold_slice(&mut effects), "start cleanup"));
                settle(&mut sim, &mut store, &mut effects);
                store.release_lease();
                must_ok(store.commit(&[], sim.wall_ns(), &mut effects), "answer commit");
                settle(&mut sim, &mut store, &mut effects);
                must_ok(must_some(store.take_committed(), "answer outcome"), "answer published");
                drop(store);

                let reader = open_store(&mut sim, id + 2, CAP, &root);
                assert_eq!(reader.root_named("answer"), Some(answer));
                assert_eq!(must_some(reader.get(&shared), "shared record").bytes, b"shared");
                assert_eq!(must_some(reader.get(&leaf), "answer record").bytes, payload.as_slice());
            }
        }
    }

    #[test]
    fn swept_read_only_public_key_cannot_be_satisfied_by_a_live_local_copy() {
        let root = test_root();
        let mut sim = Sim::new(504, Faults::default());
        let mut effects = super::EffectList::new();
        let leaf = key(1);
        let mut seed = Plain::new(config(1, 1 << 20, true, &root), &root);
        seed.open_whole(&mut effects);
        settle(&mut sim, &mut seed, &mut effects);
        seed.release_lease();
        must_ok(seed.put(leaf, Namespace::PUBLIC, TEST_TAG, b"leaf"), "public put");
        must_ok(seed.commit(&[], sim.wall_ns(), &mut effects), "public commit");
        settle(&mut sim, &mut seed, &mut effects);
        must_ok(must_some(seed.take_committed(), "public outcome"), "published");
        let id = seed.named_rows()[0].id;

        // The second writer's lease covers only the newer LOCAL segment.
        let mut local = open_store(&mut sim, 2, 1 << 20, &root);
        must_ok(local.put(leaf, Namespace::LOCAL, TEST_TAG, b"leaf"), "local put");
        must_ok(local.commit(&[], sim.wall_ns(), &mut effects), "local commit");
        settle(&mut sim, &mut local, &mut effects);
        must_ok(must_some(local.take_committed(), "local outcome"), "published");

        let mut writer = open_store(&mut sim, 3, 1 << 20, &root);
        for ns in [Namespace::PUBLIC, Namespace::LOCAL] {
            let (at, entry) = must_some(writer.find_in(&[ns], &leaf), "mapped copy");
            writer.note_relied_mapped(at, leaf.0, entry.tag);
        }
        assert_eq!(writer.relied_reads.len(), 2);
        let mut gc = open_store(&mut sim, 4, 1 << 20, &root);
        assert!(gc.compact(&mut effects));
        settle(&mut sim, &mut gc, &mut effects);
        assert!(!must_some(gc.take_sliced(), "sweep").aborted);
        assert_eq!(gc.named_rows().len(), 1);
        assert_eq!(gc.named_rows()[0].namespace, Namespace::LOCAL);

        must_ok(writer.put(key(2), Namespace::LOCAL, TEST_TAG, b"next"), "phase put");
        must_ok(writer.commit(&[], sim.wall_ns(), &mut effects), "attempt carry");
        settle(&mut sim, &mut writer, &mut effects);
        assert!(matches!(
            writer.take_committed(),
            Some(Err(super::StoreError::SweptUnder { key, rounds: 1, why: super::CarryStop::ReadOnly { segment, namespace: Namespace::PUBLIC } })) if key == leaf.0 && segment == id
        ));
    }

    #[test]
    fn lazy_root_commit_carries_swept_public_leaf_in_its_original_stream() {
        use super::{Batch, CommitRootMap, Serial, format::Temperature};

        for indexed in [false, true] {
            let root = test_root();
            let mut sim = Sim::new(503, Faults::default());
            let mut effects = super::EffectList::new();
            let mut seed = Plain::new(config(1, 1 << 20, true, &root), &root);
            seed.open_whole(&mut effects);
            settle(&mut sim, &mut seed, &mut effects);
            let leaf = key(1);
            let mut batch = Batch::new(Namespace::PUBLIC).with_temperature(Temperature::Hot);
            must_ok(batch.put(leaf, TEST_TAG, b"leaf"), "put leaf");
            must_ok(batch.put(key(2), TEST_TAG, b"dead"), "put dead sibling");
            seed.release_lease();
            must_ok(seed.commit(&[&batch], sim.wall_ns(), &mut effects), "seed commit");
            settle(&mut sim, &mut seed, &mut effects);
            must_ok(must_some(seed.take_committed(), "seed outcome"), "seed published");
            let id = seed.named_rows()[0].id;

            let mut writer = Plain::new(config(2, 1 << 20, true, &root), &root);
            writer.open(&mut effects);
            settle(&mut sim, &mut writer, &mut effects);
            if indexed {
                let index = must_ok(writer.index(&[leaf]), "index");
                must_ok(writer.root_through("new", &[index], ROOT_LIFE_NS), "indexed root");
            } else {
                must_ok(writer.root("new", &[leaf]), "direct root");
            }
            assert!(writer.find_in(&writer.cfg.reads, &leaf).is_none());
            assert_eq!(writer.map_for_commit_roots(sim.wall_ns(), &mut effects), Ok(CommitRootMap::Mapped));
            settle(&mut sim, &mut writer, &mut effects);
            assert_eq!(writer.map_for_commit_roots(sim.wall_ns(), &mut effects), Ok(CommitRootMap::Ready));
            with (alloc = super::SIDECAR_OWNER.handle()) {
                let mut sidecars = super::CapVec::new();
                let owner = super::Erased::new(&writer.alloc);
                with alloc = owner.handle() {
                    let reused = must_ok(writer.reused_par(&writer.roots_pending, sim.wall_ns(), &Serial, &mut sidecars), "reused keys");
                    assert!(reused.contains(&(id, leaf.0)));
                }
            }

            let mut local_only = open_store(&mut sim, 5, 1 << 20, &root);
            must_ok(local_only.root("local-only", &[leaf]), "root using a read-only namespace");
            let mut gc = open_store(&mut sim, 3, 1 << 20, &root);
            assert!(gc.compact(&mut effects));
            settle(&mut sim, &mut gc, &mut effects);
            assert!(!must_some(gc.take_sliced(), "sweep").aborted);
            assert!(gc.named_rows().is_empty(), "unrooted public segment swept");

            must_ok(local_only.commit(&[], sim.wall_ns(), &mut effects), "attempt carry");
            settle(&mut sim, &mut local_only, &mut effects);
            assert!(matches!(
                local_only.take_committed(),
                Some(Err(super::StoreError::SweptUnder { key, rounds: 1, why: super::CarryStop::ReadOnly { segment, namespace: Namespace::PUBLIC } })) if key == leaf.0 && segment == id
            ));

            // The duplicate put is skipped against the stale mapping, so only carry can save it.
            let mut duplicate = Batch::new(Namespace::PUBLIC);
            must_ok(duplicate.put(leaf, TEST_TAG, b"leaf"), "duplicate");
            must_ok(writer.commit(&[&duplicate], sim.wall_ns(), &mut effects), "commit");
            assert_eq!(writer.relied_reads.get(&(Namespace::PUBLIC, leaf.0.0)), Some(&id));
            settle(&mut sim, &mut writer, &mut effects);
            must_ok(must_some(writer.take_committed(), "outcome"), "carried commit");
            assert_eq!(writer.carried(), 1);

            let reader = open_store(&mut sim, 4, 1 << 20, &root);
            assert!(reader.root_named("new").is_some());
            assert!(reader.get_in(&[Namespace::LOCAL], &leaf).is_none());
            assert_eq!(must_some(reader.get_in(&[Namespace::PUBLIC], &leaf), "public leaf").bytes, b"leaf");
            let public = must_some(reader.named_rows().iter().find(|row| row.namespace == Namespace::PUBLIC), "public segment");
            assert_eq!(public.temperature, Temperature::Hot);
            assert_eq!(public.count, 1);
        }
    }
}
