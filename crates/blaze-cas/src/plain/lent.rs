//! [`Lent`]: the command's one append-only owner of every byte a get lends (drive.md, "The
//! store under the command"; home decided by the coordinator 2026-11-16: blaze-cas,
//! beside the guarantee the lend rests on).
//!
//! It owns the plain store ([`Driven`], whose segment mappings are never unmapped while it is
//! open) and an arena of this command's own puts: a LIST of chunks, each made at its capacity
//! and never pushed past it, so no chunk's buffer is ever moved or freed while the `Lent`
//! lives (never one growing buffer). A get returns [`Lend<'l>`], whose bytes borrow the `Lent`
//! (`'l` is a borrow of `&self`): a later get that maps more segments, a put that adds a
//! chunk, a commit, a seal or a compaction may run while a reader keeps the bytes of an
//! earlier get, and nothing outlives the `Lent` by construction. No caller casts a lifetime.
//!
//! Not `Sync`: the command's main thread uses it. Pool tasks read through the lock-free
//! handle after [`Lent::map_all`] (probe.rs, "WHO CALLS WHAT").
//!
//! The `&mut Driven` is never handed out: a caller that could replace the store could drop its
//! mappings under a lend. Each store operation the command needs is a method here.

use core::cell::RefCell;
use core::fmt;
use core::alloc::Allocator;

use blaze_core::Driver;
use blaze_hash::{BuildKeyHasher, Map, MapOpts};
use blaze_ids::{ContentId, crc32c};
use blaze_int::Int;
use blaze_keyed::kind::{Namespace, ReservedTag, Tag};
use blaze_keyed::store::{Holder, Put, StoreError, TwoValues};
use blaze_mem::Kept;
use blaze_own::{AllocFailure, Arc, DropWith, Erased, cap::Vec as CapVec, replace_linear};

use super::arena::{Arena, ArenaCaps, ArenaMemError, ArenaView, RunEntry, Visibility};
use super::core::{CommitDurability, CommitScope, Committed, GcPlan, LentRecord, Named, POINTER_LEN, PidCheck, Probes, PutPath, ReadProbeHit, Renewed, Report, Sliced};
use super::driven::{Driven, HeadIdentity};
use super::extent::{AdmittedExtent, ExtentError, ExtentLend, ExtentSpec};
use super::format::record_crc;
use super::par::{Par, Serial};
use crate::Key;

/// One arena chunk's blocks (1 MiB); a larger record gets a chunk of its own size.
const CHUNK_BLOCKS: usize = 1 << 16;

/// Why a [`Lent`] refused, by name (rule 19).
#[derive(Clone, Debug)]
// An error of this type is propagated, matched by variant, or given to bstd::error::ignored (errors-must-be-handled.md).
#[blaze::must_handle]
pub enum LentError {
    /// The plain store stopped while `doing`: its own typed error.
    Store { doing: &'static str, why: StoreError },
    /// Two values under one key (rule 21): the key misses an input of its value. The store's one
    /// shape ([`TwoValues`]: the held record, this command's own put or a committed one, and the
    /// refused put, each by kind and length, and their first differing byte: `None` when the
    /// bytes are equal and the kind or namespace is not), and each side's namespace.
    TwoValues { two: TwoValues, namespace: Namespace, held_namespace: Namespace },
    /// The arena's allocator refused a record of this many bytes.
    Arena { bytes: usize },
    /// The arena or its metadata could not take `wanted` more of
    /// `what`: a reservation used up, or memory the kernel would not commit.
    ArenaReserve { what: &'static str, wanted: usize, why: Option<ArenaMemError> },
    /// A namespace this store does not write (a trusted builder's).
    NotWritable { namespace: Namespace },
    /// A pointer met where a record was asked, or a record where a pointer was: a pointer is
    /// written by [`Lent::point`] and read by [`Lent::pointed`] alone.
    PointerTag { key: Key },
    /// [`Lent::point`] to a target this store does not hold: a pointer is put after its target.
    PointsAtNothing { name: Key, target: Key },
    /// The pointer `name` names a target the store no longer holds (compaction let it go over
    /// the cap): typed, never a guess at another.
    TargetGone { name: Key, target: Key },
    /// The pointer's target is a record of another tag than the one asked.
    TargetTag { name: Key, target: Key, want: Tag, found: Tag },
    /// A pointer record whose payload is not one key.
    PointerForm { name: Key, len: usize },
}

impl fmt::Display for LentError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LentError::Store { doing, why } => write!(f, "the plain store stopped while {doing}: {why}"),
            LentError::TwoValues { two, namespace, held_namespace } => {
                write!(f, "{two} (held in namespace {}, put in namespace {})", held_namespace.0, namespace.0)?;
                match two.differs_at {
                    Some(_) => Ok(()),
                    None => f.write_str(", bytes equal"),
                }
            }
            LentError::Arena { bytes } => write!(f, "this command's records could not take {bytes} more bytes: the allocator refused"),
            LentError::ArenaReserve { what, wanted, why } => {
                write!(f, "this command's arena could not take {wanted} more {what}")?;
                match why {
                    Some(error) => write!(f, ": {error}"),
                    None => f.write_str(" (a reservation used up)"),
                }
            }
            LentError::NotWritable { namespace } => write!(f, "namespace {} is a trusted builder's; this machine writes only its own", namespace.0),
            LentError::PointerTag { key } => write!(f, "{:?}: a pointer met as a record, or a record as a pointer (a pointer is written by point and read by pointed alone)", key.0),
            LentError::PointsAtNothing { name, target } => write!(f, "pointer {:?}: its target {:?} is not in the store (a pointer is put after its target)", name.0, target.0),
            LentError::TargetGone { name, target } => write!(f, "pointer {:?}: its target {:?} is no longer in the store", name.0, target.0),
            LentError::TargetTag { name, target, want, found } => write!(f, "pointer {:?}: its target {:?} is a record of tag {} where tag {} was asked", name.0, target.0, found.0, want.0),
            LentError::PointerForm { name, len } => write!(f, "pointer {:?}: its record holds {len} bytes, not one 32-byte key", name.0),
        }
    }
}

impl core::error::Error for LentError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::ArenaReserve { why: Some(why), .. } => Some(why),
            Self::Store { .. } | Self::TwoValues { .. } | Self::Arena { .. }
            | Self::ArenaReserve { why: None, .. } | Self::NotWritable { .. }
            | Self::PointerTag { .. } | Self::PointsAtNothing { .. } | Self::TargetGone { .. }
            | Self::TargetTag { .. } | Self::PointerForm { .. } => None,
        }
    }
}

fn allocation(why: AllocFailure) -> LentError {
    let wanted = match why {
        AllocFailure::CapacityOverflow { additional, .. } => additional,
        AllocFailure::Refused { layout, .. } => layout.size(),
    };
    LentError::ArenaReserve { what: why.what(), wanted, why: Some(ArenaMemError::Allocation(why)) }
}

fn arena_index(what: &'static str, index: usize) -> Result<u32, LentError> {
    match u32::try_from(index) {
        Ok(index) => Ok(index),
        Err(_) => Err(LentError::ArenaReserve { what, wanted: index, why: None }),
    }
}

fn missing(what: &'static str) -> LentError {
    stopped(what)(StoreError::Other { what: "missing backing storage or metadata" })
}

fn stopped(doing: &'static str) -> impl FnOnce(StoreError) -> LentError {
    move |why| LentError::Store { doing, why }
}

/// Whether a command a test's power cut ([`Lent::cut`]) may have stopped reached its end: `Ok`
/// is `true`; the cut's own refusal, a run ended without an outcome (`StoreError::Unfinished`
/// under [`LentError::Store`], driven.rs `Driven::run`), is `false`; any other error is given
/// back, the caller's to fail on. Matched by variant where `.is_ok()` dropped every error alike,
/// so a refusal the cut did not cause read as "the cut stopped it".
#[cfg(test)]
pub(crate) fn reached_or_cut<T>(got: Result<T, LentError>) -> Result<bool, LentError> {
    match got {
        Ok(_) => Ok(true),
        Err(LentError::Store { why: StoreError::Unfinished { .. }, .. }) => Ok(false),
        Err(other) => Err(other),
    }
}

/// The record a key holds when a put of other bytes meets it.
struct Held<'b> {
    namespace: Namespace,
    tag: Tag,
    bytes: &'b [u8],
    own: bool,
}

impl Held<'_> {
    fn against(&self, key: &Key, namespace: Namespace, tag: Tag, parts: &[&[u8]]) -> LentError {
        let holder = if self.own { Holder::ThisProcess } else { Holder::Committed };
        let two = two_values_parts(key, holder, self.tag, self.bytes, tag, parts);
        LentError::TwoValues { two, namespace, held_namespace: self.namespace }
    }
}

/// Both lengths and the first differing byte, without joining a multipart value.
pub(crate) fn two_values(key: &Key, held: Holder, held_tag: Tag, held_bytes: &[u8], tag: Tag, bytes: &[u8]) -> TwoValues {
    two_values_parts(key, held, held_tag, held_bytes, tag, &[bytes])
}

fn two_values_parts(key: &Key, held: Holder, held_tag: Tag, held_bytes: &[u8], tag: Tag, parts: &[&[u8]]) -> TwoValues {
    TwoValues {
        key: key.0,
        tag,
        len: parts.iter().try_fold(0u64, |len, part| len.checked_add(part.len().widen_to::<u64>())),
        held_tag,
        held_len: held_bytes.len().widen_to::<u64>(),
        held,
        differs_at: first_difference_parts(held_bytes, parts).map(|at| at.widen_to::<u64>()),
    }
}

/// The offset of the first byte where `a` and `b` differ: the shorter's length when one is a
/// prefix of the other, `None` when they are equal.
pub fn first_difference(a: &[u8], b: &[u8]) -> Option<usize> {
    match a.iter().zip(b).position(|(x, y)| x != y) {
        Some(at) => Some(at),
        None if a.len() == b.len() => None,
        None => Some(a.len().min(b.len())),
    }
}

/// Whether `bytes` are the concatenation of `parts`, read in place.
fn parts_equal(bytes: &[u8], parts: &[&[u8]]) -> bool {
    let mut rest = bytes;
    for part in parts {
        let Some(tail) = rest.strip_prefix(*part) else { return false };
        rest = tail;
    }
    rest.is_empty()
}

/// The offset of the first byte where `a` and the concatenation of `parts` differ.
fn first_difference_parts(a: &[u8], parts: &[&[u8]]) -> Option<usize> {
    let mut offset = 0usize;
    let mut rest = a;
    for part in parts {
        let (head, tail) = rest.split_at(rest.len().min(part.len()));
        if let Some(at) = first_difference(head, part) {
            return Some(offset + at);
        }
        offset += part.len();
        rest = tail;
    }
    if rest.is_empty() { None } else { Some(offset) }
}

/// A record lent in place for `'l`, a borrow of the [`Lent`].
#[derive(Clone, Copy, Debug)]
pub struct Lend<'l> {
    pub tag: Tag,
    pub namespace: Namespace,
    pub bytes: &'l [u8],
    /// This command's own put (from the arena), not a committed record.
    pub own: bool,
    /// An own put in the shared arena (`Visibility::InArena`, arena.rs): the one copy every
    /// reader reads, in place for `'l` as a segment's bytes are.
    pub shared: bool,
}

impl<'l> Lend<'l> {
    /// The record as bytes of a segment's mapping, or of the shared arena, for a reader that
    /// reads them where they lie for `'l` (blaze-cli engine_records.rs): refused when it is this
    /// command's own put in the private arena (`Visibility::AfterCommit`'s copy, which a get
    /// keeps in the heap to the `Lent`'s end) or when it does not start at a multiple of
    /// [`ALIGN`](blaze_keyed::store::ALIGN), which the layout gives every record (core.rs
    /// `lay_out`, format.rs `check_segment`) and the shared arena every put (a block boundary).
    /// Never a copy in its place (rule 3).
    pub fn in_place(self) -> Result<Aligned16<'l>, NotInPlace> {
        if self.own && !self.shared {
            return Err(NotInPlace::Arena { len: self.bytes.len() });
        }
        Aligned16::new(self.bytes).map_err(NotInPlace::Misaligned)
    }
}

/// Answer of [`Lent::get_committed`]: a committed segment borrow, an uncommitted arena record
/// (caller reads through a [`super::Snapshot`] so the arena frees on commit), or absent.
#[derive(Clone, Copy, Debug)]
pub enum CommittedLend<'l> {
    Found(Lend<'l>),
    InArena,
    Absent,
}

/// The alignment every record of a segment starts at, and every section a reader cuts at a
/// multiple of it inside one (blaze-drive record.rs `PAYLOAD_ALIGN`, blaze-cli names/sections.rs).
const ALIGN_BYTES: usize = blaze_format::ALIGN;

/// Bytes that start at a multiple of sixteen (rule 76: the property the store gives, said by a
/// type): a reader whose views read words in place takes one, so a misaligned slice is refused
/// where it is made, once, and never copied to an aligned place behind the reader's back. An
/// empty slice is aligned: no byte of it is read.
#[derive(Clone, Copy, Debug)]
pub struct Aligned16<'a>(&'a [u8]);

/// Bytes refused as [`Aligned16`]: how far past a multiple of sixteen they start, and their length.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Misaligned {
    pub by: usize,
    pub len: usize,
}

impl fmt::Display for Misaligned {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} bytes that start {} past a multiple of {ALIGN_BYTES} (rule 76: read in place only when aligned)", self.len, self.by)
    }
}

impl core::error::Error for Misaligned {}

/// Why a record is not lent as bytes of a mapping ([`Lend::in_place`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NotInPlace {
    /// This command's own put: the arena's copy in the heap, not yet committed.
    Arena { len: usize },
    Misaligned(Misaligned),
}

impl fmt::Display for NotInPlace {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NotInPlace::Arena { len } => write!(f, "a record of {len} bytes read from this command's arena, not from a segment's mapping (rule 51: read in place after its commit)"),
            NotInPlace::Misaligned(why) => write!(f, "a record of a segment: {why}"),
        }
    }
}

impl core::error::Error for NotInPlace {}

impl<'a> Aligned16<'a> {
    /// `bytes`, when they start at a multiple of sixteen.
    pub fn new(bytes: &'a [u8]) -> Result<Aligned16<'a>, Misaligned> {
        let by = bytes.as_ptr().addr() % ALIGN_BYTES;
        if by != 0 && !bytes.is_empty() {
            return Err(Misaligned { by, len: bytes.len() });
        }
        Ok(Aligned16(bytes))
    }

    /// `bytes[at..at + len]`, when `at` is a multiple of sixteen and the range is inside;
    /// `None` past the end. A cut at another place is [`Misaligned`] (`Ok(None)` never hides it).
    pub fn cut(self, at: usize, len: usize) -> Result<Option<Aligned16<'a>>, Misaligned> {
        let Some(part) = at.checked_add(len).and_then(|end| self.0.get(at..end)) else { return Ok(None) };
        Aligned16::new(part).map(Some)
    }

    pub fn bytes(self) -> &'a [u8] {
        self.0
    }

    pub fn len(self) -> usize {
        self.0.len()
    }

    pub fn is_empty(self) -> bool {
        self.0.is_empty()
    }
}

/// What the lends of one command did, for `--stats`.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct LentCounts {
    pub gets: u64,
    pub from_puts: u64,
    pub from_segments: u64,
    pub misses: u64,
    pub puts: u64,
    /// A put of a key already held with equal bytes: nothing kept.
    pub puts_same: u64,
    /// Bytes copied into the arena (each put's, rounded to its blocks), ever.
    pub arena_bytes: u64,
    /// Puts and points copied into the arena: each one a copy of its bytes in this process's
    /// heap (rule 51's measure; blaze-cli engine_store.rs `Ledger`).
    pub copied: u64,
    /// Live arena bytes and pinned copies of uncommitted store records, rounded to blocks.
    pub held_bytes: u64,
    /// Chunks freed by commits.
    pub freed_chunks: u32,
    pub chunks: u32,
    /// Records a commit carried forward because a cleanup slice swept their segment under it
    /// (`Plain::carried`): work kept, not refused.
    pub carried: u64,
    /// Both arena modes now lend directly to layout, so this stays zero.
    pub batch_bytes: u64,
    /// [`Lent::commit`]s, and the wall nanoseconds the calling thread spent in them.
    pub commits: u32,
    pub commit_ns: u64,
}

/// THE PUT PATH'S TALLY (rule 16: measured before it is changed; rule 67, its floor): what one
/// command's puts cost from the arena to a mapped segment, each number counted where its step
/// runs. The floor this is held against: `arena_bytes` once (the one copy, worker's bytes into
/// the arena), `batch_bytes` and `laid_bytes` 0 (no copy out of the arena: the layout is the
/// arena's slices, written by a vectored write), no commit on the command thread before the
/// answer, one segment and one barrier a namespace a command. `put - before` of two tallies is
/// the stretch between ([`PutTally::since`]).
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct PutTally {
    /// Records copied into the arena (puts and points), and their bytes rounded to blocks.
    pub copied: u64,
    pub arena_bytes: u64,
    /// Bytes copied out of the arena into the commits' batches.
    pub batch_bytes: u64,
    /// Commits, and the wall nanoseconds the committing thread spent in them.
    pub commits: u32,
    pub commit_ns: u64,
    /// The disk side, from the plain store ([`PutPath`]).
    pub disk: PutPath,
}

impl PutTally {
    /// What happened after `before` was taken: each count less `before`'s.
    pub fn since(self, before: PutTally) -> PutTally {
        let d = |a: u64, b: u64| a.saturating_sub(b);
        let n = |a: u32, b: u32| a.saturating_sub(b);
        let (now, was) = (self.disk, before.disk);
        PutTally {
            copied: d(self.copied, before.copied),
            arena_bytes: d(self.arena_bytes, before.arena_bytes),
            batch_bytes: d(self.batch_bytes, before.batch_bytes),
            commits: n(self.commits, before.commits),
            commit_ns: d(self.commit_ns, before.commit_ns),
            disk: PutPath {
                laid_commits: n(now.laid_commits, was.laid_commits),
                laid_bytes: d(now.laid_bytes, was.laid_bytes),
                digested_bytes: d(now.digested_bytes, was.digested_bytes),
                segments_written: n(now.segments_written, was.segments_written),
                merged_bytes: d(now.merged_bytes, was.merged_bytes),
                barriers: n(now.barriers, was.barriers),
                syncs: n(now.syncs, was.syncs),
                root_probes: d(now.root_probes, was.root_probes),
            },
        }
    }
}

impl fmt::Display for PutTally {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let disk = &self.disk;
        write!(
            f,
            "{} records copied into the arena ({} bytes); {} commits, {:.3} ms in them; copied out {} bytes to batches, {} to layouts; digested {} bytes; {} segments written, {} bytes merged; {} barriers, {} syncs; {} root names looked for",
            self.copied,
            self.arena_bytes,
            self.commits,
            core::time::Duration::from_nanos(self.commit_ns).as_secs_f64() * 1e3,
            self.batch_bytes,
            disk.laid_bytes,
            disk.digested_bytes,
            disk.segments_written,
            disk.merged_bytes,
            disk.barriers,
            disk.syncs,
            disk.root_probes,
        )
    }
}

/// The planted bug of `lent_tests` (an arena that moves what it lent); outside tests, none.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum LentPlant {
    None,
    /// Move the active buffer after a lend, keeping the old allocation pinned.
    #[cfg(test)]
    OneBuffer,
    /// The commit flips the roots in a commit of their own BEFORE the records' (root_commit_tests:
    /// a cut between the two leaves a root naming records no generation holds).
    #[cfg(test)]
    RootFirst,
    /// The commit makes the pointers durable in a commit of their own BEFORE the records they
    /// name (pointer_tests: a cut between the two leaves a pointer to a target no generation
    /// holds).
    #[cfg(test)]
    PointerFirst,
    /// Account for lent chunks as freed while keeping their allocations alive for readers.
    #[cfg(test)]
    FreesLent,
    /// The commit leaves the keys of a chunk a get lent from in `puts`, as it did until
    /// 2026-11-18: a later get of any key of that chunk is answered from the arena, which a
    /// reader in place refuses (aligned_tests: the key beside the one lent shows it).
    #[cfg(test)]
    KeepsLentKeys,
    /// The shared arena refuses a put at the first slab's capacity instead of rotating.
    #[cfg(test)]
    SingleSlab,
}

/// Sixteen bytes at sixteen-byte alignment: a put's payload starts as a segment's does.
#[derive(Clone, Copy)]
#[repr(C, align(16))]
struct Block([u8; 16]);

struct KeptChunk {
    blocks: CapVec<Block>,
    /// Still included in held_bytes. FreesLent counts the free at commit.
    accounted: bool,
}

/// Where an own put's bytes lie.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Place {
    /// In the private arena's chunk of this index (`Visibility::AfterCommit`).
    Chunk(u32),
    /// In a slab of the current shared arena (`PutBuffers::shared`, `Visibility::InArena`), with its record's
    /// CRC (`format::record_crc`), made at the put while its parts were in cache: the commit's
    /// layout takes it and reads the bytes once, to copy them (core.rs `LentRecord`).
    Shared { slab: u32, crc: u32 },
}

#[derive(Clone, Copy)]
struct PutAt {
    place: Place,
    /// In blocks, from the start of its chunk or of the shared arena.
    block: u32,
    len: u32,
    tag: Tag,
    namespace: Namespace,
    refresh: bool,
    /// Its place in `PutBuffers::order`: a repoint keeps its slot until a snapshot seals it or a
    /// commit writes it.
    order: usize,
}

struct Inner<D: Driver, A: Allocator + Clone> {
    store: Driven<D, A>,
    puts: Map<[u8; 32], PutAt, BuildKeyHasher, A>,
    committed: usize,
    uncommitted_bytes: u64,
    counts: LentCounts,
    /// The prefix of `order` already sealed in a snapshot.
    sealed: usize,
    buffers: PutBuffers<A>,
}

/// Separate ownership lets `Lent::into_store` move the driver out while freeing every
/// remaining chunk and slab. All growth and teardown use this single allocator.
struct PutBuffers<A: Allocator> {
    alloc: Erased<A>,
    /// Each chunk made at its capacity and never pushed past it: its buffer never moves.
    chunks: CapVec<CapVec<Block>>,
    /// Each chunk's: whether a get lent bytes of it. A chunk that lent is kept to the `Lent`'s
    /// end and takes no more puts; one that lent nothing is freed by the commit that writes its
    /// puts ([`Lent::commit`]), so no put's bytes stay in the heap past their commit (rule 51).
    lent: CapVec<bool>,
    /// The puts in the order they came: a commit lays out the current slots in
    /// `order[committed..]`. A repoint can supersede an earlier slot.
    order: CapVec<[u8; 32]>,
    /// `Visibility::InArena`: slabs in creation order, with the last one accepting puts.
    shared: CapVec<Arc<Arena, Kept>>,
    /// Whether a get lent from the slab at the same index.
    shared_lent: CapVec<bool>,
    /// Per slab, puts since its last run. This bounds run entries even when pointers change.
    shared_pending: CapVec<usize>,
    /// Arenas a get lent from, retained across commits until exclusive
    /// reclamation between requests or until this `Lent` drops.
    kept_arenas: CapVec<Arc<Arena, Kept>>,
    /// Lent private chunks and copies from growable batches. Only the outer vector grows.
    kept_held: CapVec<KeptChunk>,
}

impl<A: Allocator> Drop for PutBuffers<A> {
    fn drop(&mut self) {
        let alloc = self.alloc.handle();
        replace_linear(&mut self.chunks, CapVec::new()).drop_with_alloc_elems(alloc);
        replace_linear(&mut self.kept_held, CapVec::new()).drop_with_fn(alloc, |held| held.blocks.drop_with(alloc));
        with alloc = alloc {
            self.lent.clear_and_free();
            self.order.clear_and_free();
            self.shared.clear_and_free();
            self.shared_lent.clear_and_free();
            self.shared_pending.clear_and_free();
            self.kept_arenas.clear_and_free();
        }
    }
}

impl PutAt {
    /// Borrow the payload independently of the store that will commit it.
    fn bytes<'a>(&self, chunks: &'a [CapVec<Block>], shared: &'a [Arc<Arena, Kept>]) -> Result<&'a [u8], LentError> {
        match self.place {
            Place::Chunk(chunk) => chunks.get(chunk.widen_to::<usize>())
                .and_then(|blocks| blocks.get(self.block.widen_to::<usize>()..))
                .and_then(|blocks| block_bytes(blocks, self.len.widen_to::<usize>())),
            Place::Shared { slab, .. } => shared.get(slab.widen_to::<usize>())
                .and_then(|arena| arena.bytes(u32::MAX, self.block, self.len)),
        }.ok_or_else(|| missing("reading a published put"))
    }
}

/// The command's one owner of every byte a get lends: see the module's docs.
pub struct Lent<D: Driver, A: Allocator + Clone> {
    inner: RefCell<Inner<D, A>>,
    alloc: A,
    plant: LentPlant,
    /// Where readers find this command's own puts (arena.rs, the put path's seam).
    visibility: Visibility,
    arena_caps: ArenaCaps,
}

/// Extend a slice's borrow from the temporary RefCell guard to the owner.
///
/// # Safety
///
/// The slice must stay live and immutable for the owner borrow. It lies in a segment mapping held by
/// the [`Driven`] inside a [`Lent`], or in one of that `Lent`'s arena chunks. The store never
/// unmaps a segment while it is open; a retired file may be unlinked and its mapping stands.
/// A chunk is never moved (made at its capacity, pushed only within it), and a chunk any lend
/// was made from survives the commit. [`Lent::get`], the one place arena bytes
/// are lent beyond a call, marks the chunk (`PutBuffers::lent`) before it lends, and a commit frees
/// only an unmarked chunk (whose bytes no reference outlives: every other read of a chunk, a
/// put's compare, a commit's layout, a pointer's decode, ends inside its call), and takes every
/// key out of `Inner::puts`, so no later get reaches a freed chunk. Or the slice lies in
/// that `Lent`'s current shared arena (arena.rs: `AppendVec`s, whose reservations never move
/// and whose published slots are never written again): a get that lends from it marks it
/// (`PutBuffers::shared_lent`) and the commit that drops it moves it into `PutBuffers::kept_arenas`
/// instead. Finally, a store batch may move or be freed on commit, so its bytes are lent
/// only from immutable copies in `PutBuffers::kept_held`. The caller borrows the `Lent` for
/// `'l`, preventing both drop and [`Lent::reclaim_between_requests`] (which needs
/// `&mut self`) throughout the lend. Mappings are read-only and each block is written
/// once, before its first lend.
unsafe fn lend<'l, D: Driver, A: Allocator + Clone>(_: &'l Lent<D, A>, bytes: &[u8]) -> &'l [u8] {
    // SAFETY: preserve the slice's provenance and length. The caller guarantees
    // its backing allocation remains readable and unchanged for the owner borrow.
    unsafe { &*core::ptr::from_ref(bytes) }
}

/// The first `len` bytes of `blocks`, as plain bytes.
fn block_bytes(blocks: &[Block], len: usize) -> Option<&[u8]> {
    if len > core::mem::size_of_val(blocks) { return None }
    // SAFETY: repr(C, align(16)) Block contains exactly 16 initialized bytes
    // without padding. The slice bounds the byte count within one allocation,
    // and its non-null pointer is aligned for u8 even for an empty borrow.
    Some(unsafe { core::slice::from_raw_parts(blocks.as_ptr().cast::<u8>(), len) })
}

impl<D: Driver, A: Allocator + Clone> Lent<D, A> {
    /// The owner over an opened store (lazy: [`Driven::with`]); the arena in `alloc`.
    pub fn new(store: Driven<D, A>, alloc: A) -> Lent<D, A> {
        Lent::planted(store, alloc, LentPlant::None)
    }

    /// [`Lent::new`] with its put path's [`Visibility`] chosen (the seam; arena.rs).
    pub fn with_visibility(store: Driven<D, A>, alloc: A, visibility: Visibility) -> Lent<D, A> {
        Lent::planted_in(store, alloc, LentPlant::None, visibility)
    }

    pub(crate) fn planted(store: Driven<D, A>, alloc: A, plant: LentPlant) -> Lent<D, A> {
        Lent::planted_in(store, alloc, plant, Visibility::AfterCommit)
    }

    pub(crate) fn planted_in(store: Driven<D, A>, alloc: A, plant: LentPlant, visibility: Visibility) -> Lent<D, A> {
        let inner = Inner {
            store,
            puts: Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: alloc.clone(), capacity: None }),
            committed: 0,
            uncommitted_bytes: 0,
            counts: LentCounts::default(),
            sealed: 0,
            buffers: PutBuffers {
                alloc: Erased::new(alloc.clone()),
                chunks: CapVec::new(),
                lent: CapVec::new(),
                order: CapVec::new(),
                shared: CapVec::new(),
                shared_lent: CapVec::new(),
                shared_pending: CapVec::new(),
                kept_arenas: CapVec::new(),
                kept_held: CapVec::new(),
            },
        };
        Lent { inner: RefCell::new(inner), alloc, plant, visibility, arena_caps: ArenaCaps::DEFAULT }
    }

    #[cfg(test)]
    pub(crate) fn with_arena_caps(mut self, caps: ArenaCaps) -> Self {
        self.arena_caps = caps;
        self
    }

    /// Where readers find this command's own puts.
    pub fn visibility(&self) -> Visibility {
        self.visibility
    }

    /// The store's driver's wall clock (rule 75: the clock the command handed the store; the
    /// simulation's under a test), for a caller's checkpoint by age.
    pub fn wall_ns(&self) -> u64 {
        self.inner.borrow_mut().store.driver().wall_ns()
    }

    /// Publish a mapped payload without committing pending roots. As with
    /// Driven, callers must flush any staged segments before admission.
    pub fn admit_extent(&self, ns: Namespace, spec: ExtentSpec, bytes: &[u8]) -> Result<AdmittedExtent, ExtentError> {
        let mut inner = self.inner.borrow_mut();
        // Driven checks committed records, but cannot see a conflicting arena put.
        if inner.puts.contains_key(&spec.key()?.0.0) {
            return Err(ExtentError::Conflict);
        }
        inner.store.admit_extent(ns, spec, bytes)
    }

    /// Borrow a committed extent from its proved read-only mapping. Private arena
    /// puts have no segment proof and cannot supply an extent.
    pub fn get_extent(&self, key: Key) -> Result<Option<ExtentLend<'_>>, ExtentError> {
        let mut inner = self.inner.borrow_mut();
        let inner = &mut *inner;
        inner.counts.gets += 1;
        let Some(found) = inner.store.get_extent(key)? else {
            inner.counts.misses += 1;
            return Ok(None);
        };
        inner.counts.from_segments += 1;
        // SAFETY: Driven lends only from immutable segment mappings. The store
        // keeps them until this Lent drops, including after retirement and unlink.
        let bytes = unsafe { lend(self, found.bytes) };
        found.reborrow(bytes).map(Some)
    }

    /// A non-lending lookup against committed segments alone ([`Lent::get_committed`]).
    /// Never marks an uncommitted arena chunk or shared arena as lent.
    pub fn get_committed(&self, key: &Key) -> Result<CommittedLend<'_>, LentError> {
        let mut inner = self.inner.borrow_mut();
        let inner = &mut *inner;
        inner.counts.gets += 1;
        if let Some(at) = inner.puts.get(&key.0.0).copied() {
            if at.tag == ReservedTag::Pointer.tag() {
                return Err(LentError::PointerTag { key: *key });
            }
            return Ok(CommittedLend::InArena);
        }
        let Some(found) = inner.store.get(key).map_err(stopped("reading a committed record"))? else {
            inner.counts.misses += 1;
            return Ok(CommittedLend::Absent);
        };
        let got = inner.store.got(found);
        if got.tag == ReservedTag::Pointer.tag() {
            return Err(LentError::PointerTag { key: *key });
        }
        if inner.store.core().placed(found).is_none() {
            return Ok(CommittedLend::InArena);
        }
        let (tag, namespace) = (got.tag, got.namespace);
        inner.counts.from_segments += 1;
        // SAFETY: `placed(found)` proved this is a segment mapping held by `inner.store`, which stays
        // mapped for the life of this `Lent` (`lend`'s contract).
        let bytes = unsafe { lend(self, got.bytes) };
        Ok(CommittedLend::Found(Lend { tag, namespace, bytes, own: false, shared: false }))
    }

    /// The tag of the record under `key`, without lending its bytes: inspects uncommitted puts
    /// first, else committed segments. Never sets `shared_lent` or pins an arena chunk.
    pub fn tag_of(&self, key: &Key) -> Result<Option<Tag>, LentError> {
        let mut inner = self.inner.borrow_mut();
        let inner = &mut *inner;
        if let Some(at) = inner.puts.get(&key.0.0).copied() {
            if at.tag == ReservedTag::Pointer.tag() {
                return Err(LentError::PointerTag { key: *key });
            }
            return Ok(Some(at.tag));
        }
        let Some(found) = inner.store.get(key).map_err(stopped("inspecting a record's tag"))? else {
            return Ok(None);
        };
        let got = inner.store.got(found);
        if got.tag == ReservedTag::Pointer.tag() {
            return Err(LentError::PointerTag { key: *key });
        }
        Ok(Some(got.tag))
    }

    /// Reads the bytes under `key` inside `f` without lending them past this call, so an
    /// uncommitted put never pins its arena chunk or shared arena.
    pub fn with_bytes<R>(&self, key: &Key, f: impl FnOnce(Tag, Namespace, &[u8]) -> R) -> Result<Option<R>, LentError> {
        let mut inner = self.inner.borrow_mut();
        let inner = &mut *inner;
        inner.counts.gets += 1;
        if let Some(at) = inner.puts.get(&key.0.0).copied() {
            if at.tag == ReservedTag::Pointer.tag() {
                return Err(LentError::PointerTag { key: *key });
            }
            inner.counts.from_puts += 1;
            let kept = at.bytes(&inner.buffers.chunks, &inner.buffers.shared)?;
            return Ok(Some(f(at.tag, at.namespace, kept)));
        }
        let Some(found) = inner.store.get(key).map_err(stopped("reading a record into a buffer"))? else {
            inner.counts.misses += 1;
            return Ok(None);
        };
        let got = inner.store.got(found);
        if got.tag == ReservedTag::Pointer.tag() {
            return Err(LentError::PointerTag { key: *key });
        }
        inner.counts.from_segments += 1;
        Ok(Some(f(got.tag, got.namespace, got.bytes)))
    }

    /// Number of shared arenas pinned past commit because a `Lent::get` borrowed from them.
    pub fn kept_arenas(&self) -> usize {
        self.inner.borrow().buffers.kept_arenas.len()
    }

    #[cfg(test)]
    pub(crate) fn shared_slabs(&self) -> usize {
        self.inner.borrow().buffers.shared.len()
    }

    /// The record under `key`, for the life of this borrow: this command's own put while it
    /// is not yet committed (from the arena: not in place), else the committed record of the
    /// first namespace read that holds it (a segment mapped at its first probe, `Driven::get`),
    /// in place. `None`: absent.
    pub fn get(&self, key: &Key) -> Result<Option<Lend<'_>>, LentError> {
        self.get_hinted(key, None)
    }

    /// Opens root `name` with its manifest generation as a probe hint and counts a hit
    /// toward S3-FIFO at the next commit.
    pub fn get_root(&self, name: &str) -> Result<Option<Lend<'_>>, LentError> {
        let target = self.inner.borrow().store.core().root_target(name);
        let Some((key, generation)) = target else {
            return Ok(None);
        };
        let found = self.get_hinted(&key, Some(generation))?;
        if found.is_some() {
            self.inner.borrow_mut().store.core_mut().note_root_hit(name, key);
        }
        Ok(found)
    }

    fn get_hinted(&self, key: &Key, hint_gen: Option<u64>) -> Result<Option<Lend<'_>>, LentError> {
        let mut inner = self.inner.borrow_mut();
        let inner = &mut *inner;
        inner.counts.gets += 1;
        if let Some(at) = inner.puts.get(&key.0.0).copied() {
            if at.tag == ReservedTag::Pointer.tag() {
                return Err(LentError::PointerTag { key: *key });
            }
            let bytes = at.bytes(&inner.buffers.chunks, &inner.buffers.shared)?;
            inner.counts.from_puts += 1;
            // Marked before the lend: this chunk, or this shared arena, is kept to the `Lent`'s
            // end (`lend`'s contract).
            let flag = match at.place {
                Place::Chunk(chunk) => inner.buffers.lent.get_mut(chunk.widen_to::<usize>()),
                Place::Shared { slab, .. } => inner.buffers.shared_lent.get_mut(slab.widen_to::<usize>()),
            }.ok_or_else(|| missing("pinning a lent record"))?;
            *flag = true;
            let shared = matches!(at.place, Place::Shared { .. });
            // SAFETY: the flag pins this initialized chunk or shared slab across
            // commits. Further puts leave the published bytes untouched for &self.
            let bytes = unsafe { lend(self, bytes) };
            return Ok(Some(Lend { tag: at.tag, namespace: at.namespace, bytes, own: true, shared }));
        }
        let Some(found) = inner.store.get_hinted(key, hint_gen).map_err(stopped("reading a record"))? else {
            inner.counts.misses += 1;
            return Ok(None);
        };
        let got = inner.store.got(found);
        if got.tag == ReservedTag::Pointer.tag() {
            // Found in the largest-first order, which may be an older value of it.
            return Err(LentError::PointerTag { key: *key });
        }
        let (len, tag, namespace) = (got.bytes.len(), got.tag, got.namespace);
        if inner.store.core().placed(found).is_none() {
            let bytes: &[u8] = if len == 0 {
                &[]
            } else {
                let need = crate::ceil_ratio(len, 16);
                with alloc = inner.buffers.alloc.handle() {
                    inner.buffers.kept_held.try_reserve(1).map_err(allocation)?;
                    let mut copy = CapVec::<Block>::new();
                    copy.try_reserve_exact(need).map_err(allocation)?;
                    for part in got.bytes.chunks(16) {
                        let mut block = Block([0; 16]);
                        block.0.get_mut(..part.len()).ok_or_else(|| missing("copying a held block"))?.copy_from_slice(part);
                        copy.push(block);
                    }
                    inner.buffers.kept_held.push(KeptChunk { blocks: copy, accounted: true });
                }
                inner.counts.held_bytes += need.widen_to::<u64>() * 16;
                let copy = inner.buffers.kept_held.last().and_then(|held| block_bytes(&held.blocks, len))
                    .ok_or_else(|| missing("reading a held copy"))?;
                // SAFETY: these initialized blocks never change or move. Growing kept_held
                // moves only chunk metadata, and commits leave every buffer alive for &self.
                unsafe { lend(self, copy) }
            };
            inner.counts.from_puts += 1;
            return Ok(Some(Lend { tag, namespace, bytes, own: true, shared: false }));
        }
        inner.counts.from_segments += 1;
        // SAFETY: `placed(found)` proved the bytes are in a segment mapping that
        // `inner.store` retains for the life of this `Lent`.
        let bytes = unsafe { lend(self, got.bytes) };
        Ok(Some(Lend { tag, namespace, bytes, own: false, shared: false }))
    }

    /// Whether `key` is held with exactly `bytes`, in any namespace: this command's own put,
    /// else the committed record (the store is asked as a get asks it). A comparison alone: it
    /// lends nothing, so it keeps no arena chunk past its commit. A [`Lent::get`] of an own put
    /// does (`lend`'s contract): its whole chunk stays allocated to the `Lent`'s end, though
    /// after the commit every key of it is read from its segment like any other. So "is this
    /// record here already" is asked here, never by a get (blaze-cli plain_place.rs
    /// `put_record`; aligned_tests.rs shows both).
    pub fn holds(&self, key: &Key, bytes: &[u8]) -> Result<bool, LentError> {
        let mut inner = self.inner.borrow_mut();
        let inner = &mut *inner;
        if let Some(at) = inner.puts.get(&key.0.0).copied() {
            if at.tag == ReservedTag::Pointer.tag() {
                return Err(LentError::PointerTag { key: *key });
            }
            let kept = at.bytes(&inner.buffers.chunks, &inner.buffers.shared)?;
            return Ok(kept == bytes);
        }
        let Some(found) = inner.store.get(key).map_err(stopped("checking whether a record is held"))? else {
            return Ok(false);
        };
        let got = inner.store.got(found);
        if got.tag == ReservedTag::Pointer.tag() {
            return Err(LentError::PointerTag { key: *key });
        }
        Ok(got.bytes == bytes)
    }

    /// `bytes` under `key` in `namespace`, copied once into the arena; written by the next
    /// commit. A key held with equal bytes is left as it is (rule 25); with other bytes it is
    /// refused (rule 21). The store is asked too (it maps at a first probe, as a get does).
    pub fn put(&self, key: &Key, namespace: Namespace, tag: Tag, bytes: &[u8]) -> Result<Put, LentError> {
        self.put_parts(key, namespace, tag, &[bytes])
    }

    /// [`Lent::put`] of the concatenation of `parts`, never joined first: each part copied
    /// once, in order, into the arena (a record's head and its payload, blaze-cli
    /// engine_store.rs). Refusals also compare the parts in place.
    pub fn put_parts(&self, key: &Key, namespace: Namespace, tag: Tag, parts: &[&[u8]]) -> Result<Put, LentError> {
        self.stage_parts(key, namespace, tag, parts, false)
    }

    /// Publishes an immutable record under this command's lease. An equal committed record
    /// can be collected before the command publishes its roots, so stage these bytes even
    /// when a previous generation holds them.
    pub fn refresh_parts(&self, key: &Key, namespace: Namespace, tag: Tag, parts: &[&[u8]]) -> Result<Put, LentError> {
        self.stage_parts(key, namespace, tag, parts, true)
    }

    fn stage_parts(&self, key: &Key, namespace: Namespace, tag: Tag, parts: &[&[u8]], refresh: bool) -> Result<Put, LentError> {
        let mut inner = self.inner.borrow_mut();
        let inner = &mut *inner;
        if !inner.store.core().writes().contains(&namespace) {
            return Err(LentError::NotWritable { namespace });
        }
        if tag == ReservedTag::Pointer.tag() {
            return Err(LentError::PointerTag { key: *key });
        }
        inner.counts.puts += 1;
        if let Some(at) = inner.puts.get(&key.0.0).copied() {
            let kept = at.bytes(&inner.buffers.chunks, &inner.buffers.shared)?;
            if parts_equal(kept, parts) && at.namespace == namespace && at.tag == tag {
                if refresh && !at.refresh {
                    inner.puts.insert(key.0.0, PutAt { refresh, ..at });
                }
                inner.counts.puts_same += 1;
                return Ok(Put::Same);
            }
            let held = Held { namespace: at.namespace, tag: at.tag, bytes: kept, own: true };
            return Err(held.against(key, namespace, tag, parts));
        }
        if let Some(found) = inner.store.get(key).map_err(stopped("checking a put against the store"))? {
            let got = inner.store.got(found);
            if !parts_equal(got.bytes, parts) || got.tag != tag {
                let held = Held { namespace: got.namespace, tag: got.tag, bytes: got.bytes, own: false };
                return Err(held.against(key, namespace, tag, parts));
            }
            if !refresh {
                inner.counts.puts_same += 1;
                return Ok(Put::Same);
            }
        }
        let (place, block, len) = self.copy_in_with_crc(inner, key, tag, parts, None)?;
        let at = PutAt { place, block, len, tag, namespace, refresh, order: inner.buffers.order.len() };
        inner.puts.insert(key.0.0, at);
        with alloc = inner.buffers.alloc.handle() { inner.buffers.order.push(key.0.0); }
        inner.uncommitted_bytes += u64::from(len);
        Ok(Put::Written)
    }

    /// Batched pre-CRC'd twin of [`Lent::put_parts`] for one `namespace`: takes worker-computed
    /// `(Key, Tag, &[u8], crc)` items (verified against [`record_crc`] before staging), skips
    /// committed-segment probing completely when the store has zero committed segments, or probes
    /// mapped segments in parallel through `par` when committed segments exist, preserving exact
    /// `TwoValues` conflict detection (Rule 21) and durable insertion order (Rule 43).
    ///
    /// Returns `Ok(items.len())` on success, or `Err((fail_idx, err))` naming the exact failing
    /// index.
    pub fn put_batch_with_crc<P: Par>(
        &self,
        namespace: Namespace,
        items: &[(Key, Tag, &[u8], u32)],
        par: &P,
    ) -> Result<usize, (usize, LentError)> {
        if items.is_empty() {
            return Ok(0);
        }
        let mut inner = self.inner.borrow_mut();
        let inner = &mut *inner;
        if let Some(why) = inner.store.core().broken() {
            return Err((0, stopped("checking a put batch against the store")(why.clone())));
        }
        if !inner.store.core().writes().contains(&namespace) {
            return Err((0, LentError::NotWritable { namespace }));
        }
        for (idx, &(key, tag, bytes, crc)) in items.iter().enumerate() {
            if tag == ReservedTag::Pointer.tag() {
                return Err((idx, LentError::PointerTag { key }));
            }
            if crc != record_crc(&key.0, tag, bytes) {
                return Err((idx, stopped("checking a put batch")(StoreError::Checksum { tag, key: key.0 })));
            }
        }
        let empty_store = inner.store.core().is_empty_for_reads();
        let scratch = Erased::new(&self.alloc);
        with alloc = scratch.handle() {
            let par_hits = if !empty_store && inner.store.core().whole() && items.len() >= 32 && par.workers() > 1 {
                let mut keys = CapVec::new();
                keys.try_reserve_exact(items.len()).map_err(|why| (0, allocation(why)))?;
                keys.extend_from_iter(items.iter().map(|row| row.0));
                match inner.store.core().probe_reads_batch_par(&keys, par) {
                    Ok(hits) => hits,
                    Err(why) => return Err((0, stopped("probing committed segments for a put batch")(why))),
                }
            } else {
                CapVec::new()
            };
            inner.puts.try_reserve(items.len()).map_err(|why| (0, allocation(why)))?;
            with alloc = inner.buffers.alloc.handle() { inner.buffers.order.try_reserve(items.len()) }
                .map_err(|why| (0, allocation(why)))?;
            for (idx, &(key, tag, bytes, crc)) in items.iter().enumerate() {
                inner.counts.puts += 1;
                if let Some(at) = inner.puts.get(&key.0.0).copied() {
                    let kept = at.bytes(&inner.buffers.chunks, &inner.buffers.shared).map_err(|why| (idx, why))?;
                    if kept == bytes && at.namespace == namespace && at.tag == tag {
                        inner.counts.puts_same += 1;
                        continue;
                    }
                    let held = Held { namespace: at.namespace, tag: at.tag, bytes: kept, own: true };
                    return Err((idx, held.against(&key, namespace, tag, &[bytes])));
                }
                if !empty_store {
                    if let Some(hit) = par_hits.get(idx) {
                        match *hit {
                            None => {}
                            Some(ReadProbeHit::Held(ns)) => {
                                if let Some(got) = inner.store.core().held_get(ns, &key) {
                                    if got.bytes == bytes && got.tag == tag {
                                        inner.counts.puts_same += 1;
                                        continue;
                                    }
                                    let held = Held { namespace: got.namespace, tag: got.tag, bytes: got.bytes, own: false };
                                    return Err((idx, held.against(&key, namespace, tag, &[bytes])));
                                }
                            }
                            Some(ReadProbeHit::Mapped(map_idx, entry)) => {
                                let mapped = inner.store.core().try_mapped_at(map_idx)
                                    .ok_or_else(|| (idx, missing("reading a mapped batch hit")))?;
                                let kept = mapped.payload(&entry);
                                if entry.tag == tag && entry.len.widen_to::<usize>() == bytes.len() && entry.crc == crc && kept == bytes {
                                    inner.store.core_mut().note_relied_mapped(map_idx, key.0, entry.tag);
                                    inner.counts.puts_same += 1;
                                    continue;
                                }
                                let held = Held { namespace: mapped.seg().namespace, tag: entry.tag, bytes: kept, own: false };
                                return Err((idx, held.against(&key, namespace, tag, &[bytes])));
                            }
                        }
                    } else if let Some(found) = inner
                        .store
                        .get(&key)
                        .map_err(|why| (idx, stopped("checking a put against the store")(why)))?
                    {
                        let got = inner.store.got(found);
                        if got.bytes == bytes && got.tag == tag {
                            inner.counts.puts_same += 1;
                            continue;
                        }
                        let held = Held { namespace: got.namespace, tag: got.tag, bytes: got.bytes, own: false };
                        return Err((idx, held.against(&key, namespace, tag, &[bytes])));
                    }
                }
                let (place, block, len) = self
                    .copy_in_with_crc(inner, &key, tag, &[bytes], Some(crc))
                    .map_err(|err| (idx, err))?;
                let at = PutAt { place, block, len, tag, namespace, refresh: false, order: inner.buffers.order.len() };
                inner.puts.insert(key.0.0, at);
                with alloc = inner.buffers.alloc.handle() { inner.buffers.order.push(key.0.0); }
                inner.uncommitted_bytes += bytes.len().widen_to::<u64>();
            }
            Ok(items.len())
        }
    }

    /// The concatenation of `parts` copied into the arena, within a chunk's capacity (`lend`'s
    /// contract), with room reserved for one more put and its place in the order:
    /// `(place, block, len)`. Under `Visibility::InArena`, into the shared arena (made at the
    /// first put after a commit), whole, with one publish (arena.rs `Arena::append`).
    fn copy_in_with_crc(
        &self,
        inner: &mut Inner<D, A>,
        key: &Key,
        tag: Tag,
        parts: &[&[u8]],
        pre_crc: Option<u32>,
    ) -> Result<(Place, u32, u32), LentError> {
        // Parts may alias each other. Check the combined length before sizing
        // either arena, so a wrapped sum cannot under-reserve a borrowed chunk.
        let total = parts.iter().try_fold(0usize, |len, part| len.checked_add(part.len()))
            .ok_or_else(|| LentError::Arena { bytes: usize::MAX })?;
        let Ok(len) = u32::try_from(total) else {
            return Err(stopped("sizing a put")(
                StoreError::TooLong { tag, key: key.0, len: total.widen_to::<u64>() },
            ));
        };
        let need = crate::ceil_ratio(total, 16).max(1);
        if let Visibility::InArena { shared } = self.visibility {
            // The CRC at the put (rule 77): taken from the worker when precomputed while bytes
            // were hot in L1/L2 cache, else computed over the parts as they are copied in, so the
            // commit reads the record once (its layout's copy) and never computes it again.
            let crc = match pre_crc {
                Some(crc) => crc,
                None => parts.iter().fold(record_crc(&key.0, tag, &[]), |crc, part| crc32c::extend(crc, part)),
            };
            inner.puts.try_reserve(1).map_err(allocation)?;
            with alloc = inner.buffers.alloc.handle() { inner.buffers.order.try_reserve(1) }.map_err(allocation)?;
            let fits = inner.buffers.shared.last().zip(inner.buffers.shared_pending.last())
                .is_some_and(|(arena, pending)| arena.can_fit_put(need, *pending));
            #[cfg(test)]
            let single_slab = self.plant == LentPlant::SingleSlab;
            #[cfg(not(test))]
            let single_slab = false;
            let (slab, block) = if inner.buffers.shared.is_empty() || (!fits && !single_slab) {
                let caps = ArenaCaps {
                    blocks: self.arena_caps.blocks.max(need),
                    records: self.arena_caps.records.max(1),
                    runs: self.arena_caps.runs.max(1),
                };
                let slab = arena_index("shared arena slabs", inner.buffers.shared.len())?;
                let arena = Arena::with_caps(caps)?;
                let arena = Arc::try_new_in(arena, shared).map_err(|refused| allocation(refused.why))?;
                with alloc = inner.buffers.alloc.handle() { inner.buffers.shared.try_reserve(1) }.map_err(allocation)?;
                with alloc = inner.buffers.alloc.handle() { inner.buffers.shared_lent.try_reserve(1) }.map_err(allocation)?;
                with alloc = inner.buffers.alloc.handle() { inner.buffers.shared_pending.try_reserve(1) }.map_err(allocation)?;
                // Every current slab could become lent before the next commit.
                with alloc = inner.buffers.alloc.handle() { inner.buffers.kept_arenas.try_reserve(inner.buffers.shared.len() + 1) }.map_err(allocation)?;
                let block = arena.append(parts, total)?;
                with alloc = inner.buffers.alloc.handle() {
                    inner.buffers.shared.push(arena);
                    inner.buffers.shared_lent.push(false);
                    inner.buffers.shared_pending.push(0);
                }
                inner.counts.chunks = inner.counts.chunks.saturating_add(1);
                (slab, block)
            } else if !fits {
                return Err(LentError::ArenaReserve { what: "puts in a single shared slab", wanted: 1, why: None });
            } else {
                let last = inner.buffers.shared.len().checked_sub(1).ok_or_else(|| missing("locating a shared slab"))?;
                let slab = arena_index("shared arena slabs", last)?;
                let block = inner.buffers.shared.last().ok_or_else(|| missing("appending to a shared slab"))?.append(parts, total)?;
                (slab, block)
            };
            *inner.buffers.shared_pending.get_mut(slab.widen_to::<usize>()).ok_or_else(|| missing("counting pending puts"))? += 1;
            inner.counts.arena_bytes = inner.counts.arena_bytes.saturating_add(need.widen_to::<u64>() * 16);
            inner.counts.held_bytes += need.widen_to::<u64>() * 16;
            inner.counts.copied += 1;
            return Ok((Place::Shared { slab, crc }, block, len));
        }
        #[cfg(test)]
        let one_buffer = self.plant == LentPlant::OneBuffer;
        #[cfg(not(test))]
        let one_buffer = false;
        let chunk_at = if one_buffer {
            if inner.buffers.chunks.is_empty() {
                with alloc = inner.buffers.alloc.handle() { inner.buffers.chunks.try_reserve(1) }.map_err(allocation)?;
                with alloc = inner.buffers.alloc.handle() { inner.buffers.lent.try_reserve(1) }.map_err(allocation)?;
                with alloc = inner.buffers.alloc.handle() {
                    inner.buffers.chunks.push(CapVec::new());
                    inner.buffers.lent.push(false);
                }
            }
            // The plant moves the lookup address. Preserve the old allocation
            // for any outstanding slice, even when a test keeps using it.
            let first = inner.buffers.chunks.get_mut_at(0).ok_or_else(|| missing("growing the first chunk"))?;
            let lent = inner.buffers.lent.first_mut().ok_or_else(|| missing("checking the first lend flag"))?;
            if *lent {
                with alloc = inner.buffers.alloc.handle() { inner.buffers.kept_held.try_reserve(1) }.map_err(allocation)?;
                let replacement = with alloc = inner.buffers.alloc.handle() {
                    match CapVec::try_from_slice(first.as_slice()) {
                        Ok(copy) => copy,
                        Err(why) => return Err(allocation(why)),
                    }
                };
                let old = replace_linear(first, replacement);
                with alloc = inner.buffers.alloc.handle() { inner.buffers.kept_held.push(KeptChunk { blocks: old, accounted: true }); }
                inner.counts.held_bytes += first.len().widen_to::<u64>() * 16;
                *lent = false;
            }
            with alloc = inner.buffers.alloc.handle() { first.try_reserve(need) }.map_err(allocation)?;
            0
        } else {
            // A chunk that lent takes no more puts: they would be kept with it.
            let fits = inner.buffers.chunks.last().is_some_and(|chunk| chunk.capacity() - chunk.len() >= need) && inner.buffers.lent.last() == Some(&false);
            if !fits {
                with alloc = inner.buffers.alloc.handle() { inner.buffers.chunks.try_reserve(1) }.map_err(allocation)?;
                with alloc = inner.buffers.alloc.handle() { inner.buffers.lent.try_reserve(1) }.map_err(allocation)?;
                with alloc = inner.buffers.alloc.handle() {
                    let mut chunk = CapVec::new();
                    chunk.try_reserve_exact(need.max(CHUNK_BLOCKS)).map_err(allocation)?;
                    inner.buffers.chunks.push(chunk);
                    inner.buffers.lent.push(false);
                }
                inner.counts.chunks = inner.counts.chunks.saturating_add(1);
            }
            inner.buffers.chunks.len().checked_sub(1).ok_or_else(|| missing("locating a private chunk"))?
        };
        inner.puts.try_reserve(1).map_err(allocation)?;
        with alloc = inner.buffers.alloc.handle() { inner.buffers.order.try_reserve(1) }.map_err(allocation)?;
        let index = arena_index("private arena chunks", chunk_at)?;
        let chunk = inner.buffers.chunks.get_mut_at(chunk_at).ok_or_else(|| missing("opening a private chunk"))?;
        let block = arena_index("private arena blocks", chunk.len())?;
        // Within the capacity reserved above: the buffer does not move (`lend`'s contract). A
        // block may take the end of one part and the start of the next.
        let mut one = Block([0; 16]);
        let mut fill = 0usize;
        for part in parts {
            let mut rest: &[u8] = part;
            while !rest.is_empty() {
                let take = (16 - fill).min(rest.len());
                let (head, tail) = rest.split_at(take);
                one.0.get_mut(fill..fill + take).ok_or_else(|| missing("copying a private block"))?.copy_from_slice(head);
                fill += take;
                rest = tail;
                if fill == 16 {
                    with alloc = inner.buffers.alloc.handle() { chunk.push(one); }
                    one = Block([0; 16]);
                    fill = 0;
                }
            }
        }
        if fill > 0 || total == 0 {
            with alloc = inner.buffers.alloc.handle() { chunk.push(one); }
        }
        inner.counts.arena_bytes = inner.counts.arena_bytes.saturating_add(need.widen_to::<u64>() * 16);
        inner.counts.held_bytes += need.widen_to::<u64>() * 16;
        inner.counts.copied += 1;
        Ok((Place::Chunk(index), block, len))
    }

    /// The pointer `name` set to `target`, a record this store holds under `tag` (this
    /// command's own put, or committed): written by the next commit, the SAME commit as the
    /// records put before it, so no generation names a pointer whose target it lacks (a commit
    /// made between the target's put and this one carries the target alone). Pointing a name
    /// again replaces its value: the newest commit's wins ([`Lent::pointed`]). A name this
    /// command already pointed at `target`, not yet committed, is [`Put::Same`]; every other
    /// point is written, so of two processes the later commit wins.
    pub fn point(&self, tag: Tag, name: &Key, target: &Key) -> Result<Put, LentError> {
        match self.tag_of(target)? {
            None => return Err(LentError::PointsAtNothing { name: *name, target: *target }),
            Some(found) if found != tag => return Err(LentError::TargetTag { name: *name, target: *target, want: tag, found }),
            Some(_) => {}
        }
        let now = self.newest_target(name)?;
        let mut inner = self.inner.borrow_mut();
        let inner = &mut *inner;
        inner.counts.puts += 1;
        let pending = inner.puts.get(&name.0.0).map(|was| was.order).filter(|&at| at >= inner.committed);
        // Only a value not yet committed is known to be the newest: a committed one (this
        // process's or read from the store) may be older than another process's commit since,
        // so pointing at it again is written, and this commit's row makes it the newest.
        if pending.is_some() && now == Some(*target) {
            inner.counts.puts_same += 1;
            return Ok(Put::Same);
        }
        // A sealed run still refers to the previous bytes. Give the repoint a slot
        // beyond the watermark so the next run will index its new bytes.
        let kept = pending.filter(|&at| at >= inner.sealed);
        let (place, block, len) = self.copy_in_with_crc(inner, name, ReservedTag::Pointer.tag(), &[&target.0.0], None)?;
        let order = kept.unwrap_or(inner.buffers.order.len());
        inner.puts.insert(name.0.0, PutAt { place, block, len, tag: ReservedTag::Pointer.tag(), namespace: Namespace::LOCAL, refresh: false, order });
        if kept.is_none() {
            with alloc = inner.buffers.alloc.handle() { inner.buffers.order.push(name.0.0); }
        }
        inner.uncommitted_bytes += POINTER_LEN.widen_to::<u64>();
        Ok(Put::Written)
    }

    /// The target the pointer `name` names, held under `tag`: `None` when no pointer of that
    /// name was ever committed (or put by this command). Its value is this command's own last
    /// [`Lent::point`], else the one in the newest committed row holding the name
    /// ([`Driven::newest`]). A target the store no longer holds is
    /// [`LentError::TargetGone`]; one of another tag [`LentError::TargetTag`].
    pub fn pointed(&self, tag: Tag, name: &Key) -> Result<Option<Key>, LentError> {
        let Some(target) = self.newest_target(name)? else { return Ok(None) };
        match self.tag_of(&target)? {
            None => Err(LentError::TargetGone { name: *name, target }),
            Some(found) if found != tag => Err(LentError::TargetTag { name: *name, target, want: tag, found }),
            Some(_) => Ok(Some(target)),
        }
    }

    /// The pointer `name`'s newest value, its target unchecked.
    fn newest_target(&self, name: &Key) -> Result<Option<Key>, LentError> {
        let mut inner = self.inner.borrow_mut();
        let inner = &mut *inner;
        let decode = |bytes: &[u8]| -> Result<Key, LentError> {
            let Ok(key) = <[u8; POINTER_LEN]>::try_from(bytes) else {
                return Err(LentError::PointerForm { name: *name, len: bytes.len() });
            };
            Ok(Key(ContentId(key)))
        };
        if let Some(at) = inner.puts.get(&name.0.0).copied() {
            if at.tag != ReservedTag::Pointer.tag() {
                return Err(LentError::PointerTag { key: *name });
            }
            // Not committed yet: newer than any row. A committed one is read from the rows,
            // where another process's later commit may stand after it.
            if at.order >= inner.committed {
                return decode(at.bytes(&inner.buffers.chunks, &inner.buffers.shared)?).map(Some);
            }
        }
        let Some(found) = inner.store.newest(name).map_err(stopped("reading a pointer"))? else { return Ok(None) };
        let got = inner.store.got(found);
        if got.tag != ReservedTag::Pointer.tag() {
            return Err(LentError::PointerTag { key: *name });
        }
        decode(got.bytes).map(Some)
    }

    /// The allocator the caller handed this `Lent` (its arena's): what a caller's scratch about
    /// this store is made in, so nothing about it reaches for another heap.
    pub fn alloc(&self) -> &A {
        &self.alloc
    }

    /// Bytes put and not yet committed: the caller commits between tasks past its bound.
    pub fn uncommitted_bytes(&self) -> u64 {
        self.inner.borrow().uncommitted_bytes
    }

    /// Keeps `keys` under the root `name` from the next commit on (`Driven::root`): a running
    /// program's records, a checkout's leaf table and its last answer for each request shape.
    pub fn root(&self, name: &str, keys: &[Key]) -> Result<Key, LentError> {
        self.root_for(name, keys, super::format::NEVER)
    }

    /// The roots the generation this store holds names: `(name, record key)`.
    pub fn roots(&self) -> Vec<(String, Key), A> {
        self.inner.borrow().store.core().roots()
    }

    /// Whether the current manifest names a root called `name`, without allocating.
    pub fn has_root(&self, name: &str) -> bool {
        self.inner.borrow().store.core().root_target(name).is_some()
    }

    /// Whether any root edits or fresh-shortcut relied roots are currently staged for the next
    /// commit transaction ([`Plain::has_pending_roots`]).
    pub fn has_pending_roots(&self) -> bool {
        self.inner.borrow().store.has_pending_roots()
    }

    /// What is not yet committed, one segment per namespace, one flip (a whole store: the
    /// commit maps what is left first). From then on every put so far is read from its segment,
    /// in place; every arena chunk no get lent from is freed, and what a get lent stays lent
    /// (`lend`'s contract: its chunk is kept, holding no key).
    pub fn commit(&self) -> Result<Committed<A>, LentError> {
        self.commit_par(&Serial)
    }

    /// Parallel twin of [`Lent::commit`]: runs `TwoValues` verification, BLAKE3 segment sealing,
    /// Ribbon construction, and targeted prior-boot segment checks through `par`.
    pub fn commit_par<P: Par>(&self, par: &P) -> Result<Committed<A>, LentError> {
        self.commit_scoped_par(CommitScope::All, par)
    }

    /// Flushes the pending payloads to immutable segments under the command's lease.
    /// Staged root edits and cleanup stay pending for the final commit.
    pub fn flush_payloads_par<P: Par>(&self, par: &P) -> Result<Committed<A>, LentError> {
        self.commit_scoped_par(CommitScope::PayloadsOnly, par)
    }

    /// Moves pending arena payloads into command-private mapped segments. A later commit
    /// publishes them, while this command can already read them from their mappings.
    pub fn stage_payloads_par<P: Par>(&self, par: &P) -> Result<Committed<A>, LentError> {
        self.commit_scoped_par(CommitScope::StagePayloads, par)
    }

    /// Number of this command's mapped segments awaiting publication.
    pub fn staged_segments_len(&self) -> usize {
        self.inner.borrow().store.core().staged_segments_len()
    }

    /// Total bytes of this command's mapped segments awaiting publication.
    pub fn staged_bytes(&self) -> u64 {
        self.inner.borrow().store.core().staged_bytes()
    }

    fn commit_scoped_par<P: Par>(&self, scope: CommitScope, par: &P) -> Result<Committed<A>, LentError> {
        let mut inner = self.inner.borrow_mut();
        let inner = &mut *inner;
        #[cfg(test)]
        if self.plant == LentPlant::RootFirst {
            inner.store.commit_with_par(&[], par).map_err(stopped("committing the roots first (planted)"))?;
        }
        let upto = inner.buffers.order.len();
        if self.plant == LentPlant::None
            && inner.committed == upto
            && (scope == CommitScope::PayloadsOnly || !inner.store.core().needs_commit())
        {
            let committed = inner.store.commit_scoped_par(scope, &[], &[], par).map_err(stopped("committing nothing"))?;
            inner.counts.commits = inner.counts.commits.saturating_add(1);
            return Ok(committed);
        }
        // The measure (rule 16): the calling thread's time in the commit, from its layout to its
        // flip and the new segment's map (the driver's wall clock: the simulation's in a test).
        let began = inner.store.driver().wall_ns();
        // Check all ownership metadata before publication so a failed lookup cannot drop a lend.
        if inner.buffers.chunks.len() != inner.buffers.lent.len() || inner.buffers.shared.len() != inner.buffers.shared_lent.len()
            || inner.buffers.shared.len() != inner.buffers.shared_pending.len()
        {
            return Err(missing("matching backing stores to lend flags"));
        }
        // Reserve before publication so retaining outstanding lends cannot fail afterwards.
        #[cfg(test)]
        let keep_lent_keys = self.plant == LentPlant::KeepsLentKeys;
        #[cfg(not(test))]
        let keep_lent_keys = false;
        if !keep_lent_keys {
            let keep = inner.buffers.lent.iter().filter(|lent| **lent).count();
            with alloc = inner.buffers.alloc.handle() { inner.buffers.kept_held.try_reserve(keep) }.map_err(allocation)?;
        }
        // Both visibilities lend directly to layout, so batch_bytes stays zero.
        let committed = self.commit_pending_par(inner, upto, scope, par)?;
        inner.committed = upto;
        inner.uncommitted_bytes = 0;
        inner.counts.commits = inner.counts.commits.saturating_add(1);
        inner.counts.commit_ns = inner.counts.commit_ns.saturating_add(inner.store.driver().wall_ns().saturating_sub(began));
        // Every put is in a segment now and is read from its mapping from here on: EVERY key
        // leaves `puts`, so a later get reads the segment in place whichever chunk held the put.
        // (Until 2026-11-18 the keys of a chunk that lent stayed: one get of an own put before
        // the commit, and every record put beside it was answered from the arena, refused in
        // place, to the `Lent`'s end. The first `blaze run` in a fresh home ended so.) Each
        // chunk no get lent from is freed; a chunk that lent stays to the `Lent`'s end, holding
        // no key: its lends are read until then (`lend`'s contract), and nothing new reaches it.
        #[cfg(test)]
        let free_lent = self.plant == LentPlant::FreesLent;
        #[cfg(not(test))]
        let free_lent = false;
        let Inner { buffers, puts, counts, sealed, .. } = inner;
        let PutBuffers { alloc, chunks, lent, shared, shared_lent, shared_pending, kept_arenas, kept_held, order } = buffers;
        let alloc = alloc.handle();
        // The lengths were checked before publication. Borrow one linear chunk at a time.
        let mut index = 0;
        while let (Some(chunk), Some(&was_lent)) = (chunks.get_mut_at(index), lent.get(index)) {
            if (!was_lent || free_lent) && chunk.capacity() > 0 {
                counts.held_bytes = counts.held_bytes.saturating_sub(chunk.len().widen_to::<u64>() * 16);
                counts.freed_chunks = counts.freed_chunks.saturating_add(1);
                // FreesLent simulates premature release in the counters only.
                if !was_lent {
                    with alloc = alloc { chunk.clear_and_free(); }
                }
            }
            index += 1;
        }
        // The next put starts a fresh chain. A slab lives on in each snapshot that holds it
        // and to the `Lent`'s end if a get lent from it (room reserved when it was made).
        // (`LentPlant::FreesLent` is the private arena's control alone: a shared arena that lent
        // is always kept, as its drop would free what a lend still reads.)
        shared.reverse();
        shared_lent.reverse();
        while let Some(arena) = shared.pop() {
            if shared_lent.pop() != Some(false) {
                with alloc = alloc { kept_arenas.push(arena); }
            } else {
                counts.held_bytes = counts.held_bytes.saturating_sub(u64::from(arena.blocks()) * 16);
                counts.freed_chunks = counts.freed_chunks.saturating_add(1);
            }
        }
        shared_pending.clear();
        *sealed = upto;
        puts.retain(|_, at| match at.place {
            Place::Chunk(chunk) => keep_lent_keys && chunks.get(chunk.widen_to::<usize>()).is_some_and(|c| c.capacity() > 0),
            Place::Shared { .. } => false,
        });
        if !keep_lent_keys {
            // Move only headers. No later commit needs to walk past old lends or
            // retain the order of records that already have a mapped home.
            // Pop each pair separately so the remaining owners and flags stay in sync.
            while let Some(chunk) = chunks.pop() {
                if lent.pop() != Some(false) {
                    with alloc = alloc { kept_held.push(KeptChunk { blocks: chunk, accounted: !free_lent }); }
                } else {
                    chunk.drop_with(alloc);
                }
            }
            order.clear();
            inner.committed = 0;
            *sealed = 0;
        }
        Ok(committed)
    }

    /// Preserve put order, skipping superseded pointers. Shared puts already have their CRC.
    fn commit_pending_par<P: Par>(&self, inner: &mut Inner<D, A>, upto: usize, scope: CommitScope, par: &P) -> Result<Committed<A>, LentError> {
        let Inner { store, buffers, puts, committed, .. } = inner;
        let PutBuffers { chunks, shared, order, alloc, .. } = buffers;
        let from = (*committed).min(upto);
        with alloc = alloc.handle() {
            let mut records = CapVec::<LentRecord<'_>>::new();
            records.try_reserve_exact(upto - from).map_err(allocation)?;
            let pending = order.get(from..upto).ok_or_else(|| missing("reading the pending put order"))?;
            for (i, key) in pending.iter().enumerate() {
                let Some(at) = puts.get(key).filter(|at| at.order == from + i) else { continue };
                let key = Key(ContentId(*key));
                let bytes = at.bytes(chunks, shared)?;
                let crc = match at.place {
                    Place::Chunk(_) => record_crc(&key.0, at.tag, bytes),
                    Place::Shared { crc, .. } => crc,
                };
                records.push(LentRecord { key, tag: at.tag, namespace: at.namespace, crc, bytes, refresh: at.refresh });
            }
            #[cfg(test)]
            if self.plant == LentPlant::PointerFirst && records.iter().any(|it| it.tag == ReservedTag::Pointer.tag()) {
                // The planted bug: the pointers laid apart, for a commit before their targets'.
                let mut first = CapVec::new();
                first.try_reserve_exact(records.len()).map_err(allocation)?;
                first.extend_from_iter(records.iter().filter(|it| it.tag == ReservedTag::Pointer.tag()).copied());
                records.retain_mut(|it| it.tag != ReservedTag::Pointer.tag());
                store.commit_records_par(&[], &first, par).map_err(stopped("committing the pointers first (planted)"))?;
            }
            store.commit_scoped_par(scope, &[], &records, par).map_err(stopped("committing"))
        }
    }

    /// `Visibility::InArena`: seal a run per slab from the puts since the last take and
    /// return the view a snapshot takes of every slab. `None`: no slab (no put since the last
    /// commit, or `Visibility::AfterCommit`). Older snapshots keep their sealed pointer
    /// entries, and a new run indexes the most recent repoint.
    pub(super) fn seal_run(&self) -> Result<Option<ArenaView>, LentError> {
        let mut inner = self.inner.borrow_mut();
        let inner = &mut *inner;
        let Visibility::InArena { shared } = self.visibility else { return Ok(None) };
        if inner.buffers.shared.is_empty() {
            return Ok(None);
        }
        let from = inner.sealed.max(inner.committed);
        with alloc = inner.buffers.alloc.handle() {
            let count = inner.buffers.order.len().saturating_sub(from);
            let mut entries = CapVec::<RunEntry>::new();
            entries.try_reserve_exact(count).map_err(allocation)?;
            for (i, key) in inner.buffers.order.iter().enumerate().skip(from) {
                let Some(at) = inner.puts.get(key).filter(|at| at.order == i) else { continue };
                if let Place::Shared { slab, .. } = at.place {
                    if *inner.buffers.shared_pending.get(slab.widen_to::<usize>()).ok_or_else(|| missing("checking pending puts"))? != 0 {
                        entries.push(RunEntry { slab, key: *key, block: at.block, len: at.len, tag: at.tag, namespace: at.namespace });
                    }
                }
            }
            entries.sort_unstable_by(|a, b| a.slab.cmp(&b.slab).then_with(|| a.key.cmp(&b.key)));
            // Finish slabs in creation order. On failure each successful slab is already closed
            // to puts and skipped by a retry, with the newest slab still pending.
            let mut rest = entries.as_slice();
            while let Some(first) = rest.first() {
                let slab = first.slab.widen_to::<usize>();
                let count = rest.iter().take_while(|entry| entry.slab == first.slab).count();
                let (run, tail) = rest.split_at(count);
                let pending = inner.buffers.shared_pending.get_mut(slab).ok_or_else(|| missing("closing pending puts"))?;
                inner.buffers.shared.get(slab).ok_or_else(|| missing("sealing a shared slab"))?.seal(run)?;
                *pending = 0;
                rest = tail;
            }
            // A slab with only superseded pointers can have pending puts but no run entries.
            inner.buffers.shared_pending.fill(0);
            inner.sealed = inner.buffers.order.len();
            ArenaView::of_slabs(&inner.buffers.shared, shared)
        }
    }

    /// Every segment mapped and every parked one checked (probe.rs): restricted to explicit
    /// maintenance, scrub, GC, and whole-store audit paths (never CLI/JIT boot; Rule 16, Rule 54).
    pub fn map_all_for_maintenance(&self) -> Result<(), LentError> {
        self.map_all_par_for_maintenance(&Serial)
    }

    /// Sets the lifetime stream for subsequently committed records.
    pub fn set_temperature(&self, temperature: super::Temperature) {
        self.inner.borrow_mut().store.set_temperature(temperature);
    }

    /// Parallel twin of [`Lent::map_all_for_maintenance`]: verifies large earlier-boot segments through `par`.
    pub fn map_all_par_for_maintenance<P: Par>(&self, par: &P) -> Result<(), LentError> {
        self.inner.borrow_mut().store.map_all_par_for_maintenance(par).map_err(stopped("mapping every segment named"))
    }

    /// After the answer: the exit tail sealed (`Driven::seal`). Whether a flip was made.
    pub fn seal(&self) -> Result<bool, LentError> {
        self.inner.borrow_mut().store.seal().map_err(stopped("sealing the exit tail"))
    }

    /// Foreground exit-tail seal at the calling thread's current priority (`Driven::seal_foreground`).
    pub fn seal_foreground(&self) -> Result<bool, LentError> {
        self.inner.borrow_mut().store.seal_foreground().map_err(stopped("sealing the exit tail"))
    }

    /// After the answer: at most `slices` compaction slices (`Driven::compact`).
    pub fn compact(&self, slices: u32) -> Result<Vec<Sliced, A>, LentError> {
        self.inner.borrow_mut().store.compact(slices).map_err(stopped("compacting"))
    }

    /// Parallel twin of [`Lent::compact`]: runs compaction streaming BLAKE3 hashing and parked
    /// segment verification through `par` (`Driven::compact_par`).
    pub fn compact_par<P: Par>(&self, slices: u32, par: &P) -> Result<Vec<Sliced, A>, LentError> {
        self.inner.borrow_mut().store.compact_par(slices, par).map_err(stopped("compacting"))
    }

    /// Foreground compaction at the calling thread's current priority (`Driven::compact_foreground`).
    pub fn compact_foreground(&self, slices: u32) -> Result<Vec<Sliced, A>, LentError> {
        self.inner.borrow_mut().store.compact_foreground(slices).map_err(stopped("compacting"))
    }

    /// Parallel twin of [`Lent::compact_foreground`]: runs compaction streaming BLAKE3 hashing and
    /// parked segment verification through `par` (`Driven::compact_foreground_par`).
    pub fn compact_foreground_par<P: Par>(&self, slices: u32, par: &P) -> Result<Vec<Sliced, A>, LentError> {
        self.inner.borrow_mut().store.compact_foreground_par(slices, par).map_err(stopped("compacting"))
    }

    /// After the answer, before its commit: one cleanup slice written with no lock, which the
    /// next [`Lent::commit`]'s flip names (`Driven::fold_slice`). Whether one is parked.
    pub fn fold_slice(&self) -> Result<bool, LentError> {
        self.inner.borrow_mut().store.fold_slice().map_err(stopped("writing a cleanup slice"))
    }

    /// The last slice's outcome, once: a folded one's after the commit that named it.
    pub fn take_sliced(&self) -> Option<Sliced> {
        self.inner.borrow_mut().store.take_sliced()
    }

    /// After the answer's commit, whose flip named the cleanup's first slice (`first`, its
    /// outcome): more slices, each folded and named by a commit of nothing else, while
    /// `Plain::cleanup_goes_on` says so (the last was a tiered merge that replaced something, or in sweep mode a merge is due next after a sweep or after a first slice the lease left empty, at most
    /// `CLEANUP_SLICES_MOST`, the bytes read under this process's work budget). The slices
    /// summed (`Sliced::and`) and how many replaced something.
    pub fn clean_on(&self, first: Option<Sliced>) -> Result<(Option<Sliced>, u32), LentError> {
        self.clean_on_par(first, &Serial)
    }

    /// Parallel twin of [`Lent::clean_on`]: commits each folded cleanup slice through `par`.
    pub fn clean_on_par<P: Par>(&self, first: Option<Sliced>, par: &P) -> Result<(Option<Sliced>, u32), LentError> {
        let Some(mut so_far) = first else { return Ok((None, 0)) };
        let (mut last, mut slices) = (so_far, u32::from(so_far.segments > 0 && !so_far.aborted));
        while self.inner.borrow().store.core().cleanup_goes_on(&so_far, slices, &last) {
            if !self.fold_slice()? {
                break;
            }
            self.commit_par(par)?;
            let Some(next) = self.take_sliced() else { break };
            slices += u32::from(next.segments > 0 && !next.aborted);
            so_far = so_far.and(next);
            last = next;
        }
        Ok((Some(so_far), slices))
    }

    /// [`Lent::root`], kept for `life_ns` from the commit that sets it (`Plain::root_for`).
    pub fn root_for(&self, name: &str, keys: &[Key], life_ns: u64) -> Result<Key, LentError> {
        let mut inner = self.inner.borrow_mut();
        let Inner { store, puts, .. } = &mut *inner;
        // This command's puts are in its arena, not yet the store's: D200's set-time guard
        // takes them as put (`Driven::root_names_held`).
        store.root_for_owned(name, keys, life_ns, &|key| puts.get(&key.0.0).is_some()).map_err(stopped("setting a root"))
    }

    /// An index of `keys` for the next commit (`Plain::index`): its key, which an indexed root
    /// names ([`Lent::root_through`]).
    pub fn index(&self, keys: &[Key]) -> Result<Key, LentError> {
        self.inner.borrow_mut().store.index(keys).map_err(stopped("putting an index"))
    }

    /// The root `name` naming the indexes `indexes` from the next commit on, for `life_ns`
    /// (`Plain::root_through`): reach keeps each index and every key it holds.
    pub fn root_through(&self, name: &str, indexes: &[Key], life_ns: u64) -> Result<Key, LentError> {
        let mut inner = self.inner.borrow_mut();
        let Inner { store, puts, .. } = &mut *inner;
        store.root_through_owned(name, indexes, life_ns, &|key| puts.get(&key.0.0).is_some()).map_err(stopped("setting an indexed root"))
    }

    /// Monotonic union twin of [`Lent::root_through`] (`Plain::root_through_union`): atomically
    /// preserves indexes added concurrently to `name` by other processes before this commit flips.
    pub fn root_through_union(&self, name: &str, union: super::core::IndexedRootUnion<'_>, life_ns: u64) -> Result<Key, LentError> {
        let mut inner = self.inner.borrow_mut();
        let Inner { store, puts, .. } = &mut *inner;
        store
            .root_through_union_owned(name, union, life_ns, &|key| puts.get(&key.0.0).is_some())
            .map_err(stopped("setting an indexed root union"))
    }

    /// Provides optional probe-order hints to `Plain::reused` (`Plain::hint_replaced_indexes`).
    pub fn hint_replaced_indexes(&self, indexes: &[Key]) {
        self.inner.borrow_mut().store.hint_replaced_indexes(indexes);
    }

    /// An index of `keys` filed beside the record `owner` (`Plain::index_beside`).
    pub fn index_beside(&self, owner: Key, keys: &[Key]) -> Result<Key, LentError> {
        self.inner.borrow_mut().store.index_beside(owner, keys).map_err(stopped("putting an index beside a record"))
    }

    /// Pre-sorted, pre-hashed, pre-CRC'd twin of [`Lent::index_beside`] (`Plain::index_beside_presorted`).
    pub fn index_beside_presorted(&self, owner_beside: Key, bytes: &[u8], crc: u32) -> Result<Key, LentError> {
        self.inner
            .borrow_mut()
            .store
            .index_beside_presorted(owner_beside, bytes, crc)
            .map_err(stopped("putting a pre-sorted index beside a record"))
    }

    /// Batched twin of [`Lent::index_beside_presorted`] (`Plain::index_beside_presorted_batch_par`).
    pub fn index_beside_presorted_batch_par<P: Par>(&self, items: &[(Key, &[u8], u32)], par: &P) -> Result<(), LentError> {
        self.inner
            .borrow_mut()
            .store
            .index_beside_presorted_batch_par(items, par)
            .map_err(stopped("putting a batch of pre-sorted indexes beside records"))
    }

    /// Every root the generation this store holds names, with its expiry (wall ns): the
    /// command's cleanup line counts the unexpired ones (`Plain::roots_expiring`).
    pub fn roots_expiring(&self) -> Vec<(String, Key, u64), A> {
        self.inner.borrow().store.core().roots_expiring()
    }

    /// The leases the generation this store holds names, `(holder, expires wall ns)`
    /// (`Plain::leases`).
    pub fn leases(&self) -> Vec<(u64, u64), A> {
        self.inner.borrow().store.core().leases()
    }

    /// Number of active leases named by the current manifest, without allocating.
    pub fn leases_len(&self) -> usize {
        self.inner.borrow().store.core().leases_len()
    }

    /// Overrides the commit durability policy on the underlying plain store.
    pub fn set_commit_durability(&self, durability: CommitDurability) {
        self.inner.borrow_mut().store.set_commit_durability(durability);
    }

    /// Records this process's OS PID (`0` when unknown/simulated) for committed leases.
    pub fn set_pid(&self, pid: u32) {
        self.inner.borrow_mut().store.set_pid(pid);
    }

    /// Supplies the PID probe used by GC for other processes' private staged files.
    pub fn set_staged_owner_check(&self, check: &'static (dyn PidCheck + Sync)) {
        self.inner.borrow_mut().store.set_staged_owner_check(check);
    }

    /// See [`super::core::Plain::set_external_reader_since`] for the GC scan contract.
    pub fn set_external_reader_since(&self, since_ns: Option<u64>, scanned_ns: u64) {
        self.inner.borrow_mut().store.set_external_reader_since(since_ns, scanned_ns);
    }

    /// Marks whether this process holds an active on-disk session lease acquired before open.
    pub fn set_session_pinned(&self, pinned: bool) {
        self.inner.borrow_mut().store.set_session_pinned(pinned);
    }

    /// Probes same-boot leases via `check` and marks provably dead-PID leases for immediate GC
    /// reclamation ([`super::core::Plain::reclaim_dead_leases`]).
    pub fn reclaim_dead_leases(&self, check: &dyn PidCheck) -> u32 {
        self.inner.borrow_mut().store.reclaim_dead_leases(check)
    }

    /// Whether [`Lent::commit`] has any arena puts, staged segments, pending roots, open stamps,
    /// or a folded slice to publish.
    pub fn needs_commit(&self) -> bool {
        let inner = self.inner.borrow();
        inner.committed < inner.buffers.order.len() || inner.store.core().needs_commit()
    }

    /// Whether [`Lent::seal`] has any unsealed segments of this boot or pending open stamps.
    pub fn needs_seal(&self) -> bool {
        self.inner.borrow().store.core().needs_seal()
    }

    /// Whether any live local segment is unmapped, parked-unchecked, or unsealed
    /// (`Plain::has_unmapped_or_unsealed_segments`).
    pub fn has_unmapped_or_unsealed_segments(&self) -> bool {
        self.inner.borrow().store.has_unmapped_or_unsealed_segments()
    }

    /// Records this process's commits carried forward (`Plain::carried`).
    pub fn carried(&self) -> u64 {
        self.inner.borrow().store.core().carried()
    }

    /// The record the root `name` names unexpired (`Plain::root_named`).
    pub fn root_named(&self, name: &str) -> Option<Key> {
        self.inner.borrow().store.core().root_named(name)
    }

    /// O(1) lease renewal for an already-live root `name` ([`Plain::renew_root`]): refreshes the
    /// lease without reading, probing, sorting, or hashing the keys it holds.
    pub fn renew_root(&self, name: &str, life_ns: u64) -> Renewed {
        self.inner.borrow_mut().store.renew_root(name, life_ns)
    }

    /// O(1) lease renewal AND exact-key reliance for an already-live sibling root `name`
    /// ([`Plain::rely_root`]): restores this process's open-time key atomically if concurrent GC
    /// evicted it or a concurrent writer replaced it while this commit publishes dependent roots.
    pub fn rely_root(&self, name: &str, life_ns: u64) -> Renewed {
        self.inner.borrow_mut().store.rely_root(name, life_ns)
    }

    /// O(segments + roots + retired) check of whether compaction or GC housekeeping is due at
    /// `now_ns` ([`Plain::needs_housekeeping`]).
    pub fn needs_housekeeping(&self, now_ns: u64) -> bool {
        self.inner.borrow().store.needs_housekeeping(now_ns)
    }

    /// Read-only inspection of what a GC pass would reclaim now ([`Driven::plan_gc`]).
    pub fn plan_gc(&self) -> Result<GcPlan, LentError> {
        self.inner.borrow_mut().store.plan_gc().map_err(stopped("planning gc"))
    }

    /// Whether total committed segment bytes exceed the high watermark of a finite budget.
    pub fn over_budget(&self) -> bool {
        self.inner.borrow().store.over_budget()
    }

    /// Total committed segment bytes.
    pub fn total_bytes(&self) -> u64 {
        self.inner.borrow().store.total_bytes()
    }

    /// Configured store byte budget (`u64::MAX` = unlimited).
    pub fn cap_bytes(&self) -> u64 {
        self.inner.borrow().store.cap_bytes()
    }

    /// Overrides the store byte budget for this handle (`u64::MAX` = unlimited).
    pub fn set_cap(&self, cap_bytes: u64) {
        self.inner.borrow_mut().store.set_cap(cap_bytes);
    }

    /// The roots this process set and the keys they name (`Plain::named`).
    pub fn named(&self) -> Named {
        self.inner.borrow().store.core().named()
    }

    /// This command's lease let go of at the next commit: its answer roots its records
    /// (`Plain::release_lease`).
    pub fn release_lease(&self) {
        self.inner.borrow_mut().store.release_lease()
    }

    /// Drops a named root at the next commit (`Plain::unroot`).
    pub fn unroot(&self, name: &str) {
        self.inner.borrow_mut().store.unroot(name)
    }

    /// Re-enables automatic lease acquisition for the next request after [`Lent::release_lease`]
    /// (`Plain::rearm_lease`), so a resident daemon holds zero leases while idle yet acquires
    /// fresh lease protection on the next multi-phase request.
    pub fn rearm_lease(&self) {
        self.inner.borrow_mut().store.rearm_lease()
    }

    /// The generation this open store holds (`Plain::generation`).
    pub fn generation(&self) -> u64 {
        self.inner.borrow().store.core().generation()
    }

    /// Reads the reset-safe [`HeadIdentity`] of `head` on disk (`Driven::head_identity_on_disk`,
    /// bounded to `HEAD_LEN + 1` bytes plus path-based `Stat` `(dev, ino)`).
    pub fn head_identity_on_disk(&self) -> Result<Option<HeadIdentity>, LentError> {
        self.inner.borrow_mut().store.head_identity_on_disk().map_err(stopped("reading the head identity"))
    }

    /// Reads only the fixed head file on disk (`Driven::head_generation_on_disk`, zero segment
    /// opens or mmaps) and returns the committed generation on disk.
    pub fn head_generation_on_disk(&self) -> Result<u64, LentError> {
        self.inner.borrow_mut().store.head_generation_on_disk().map_err(stopped("reading the head generation"))
    }

    /// Reclaims arenas and lent private chunks held past commit once all [`Lend`] borrows have
    /// ended (proven statically by `&mut self`) and no uncommitted puts remain. Mapped segments
    /// stay open and warm inside the underlying store. Shared arenas still retained by a live
    /// [`Snapshot`] are kept until their last owner drops so `held_bytes` stays accurate.
    pub fn reclaim_between_requests(&mut self) -> usize {
        let inner = self.inner.get_mut();
        if inner.uncommitted_bytes > 0 || inner.committed < inner.buffers.order.len() || !inner.puts.is_empty() {
            return 0;
        }
        let alloc = inner.buffers.alloc.handle();
        let mut reclaimed = 0usize;
        let mut i = 0usize;
        while i < inner.buffers.kept_arenas.len() {
            let arena = inner.buffers.kept_arenas.remove_swap(i);
            match Arc::try_unwrap(arena) {
                Ok(owned) => {
                    inner.counts.held_bytes = inner.counts.held_bytes.saturating_sub(u64::from(owned.blocks()) * 16);
                    inner.counts.freed_chunks = inner.counts.freed_chunks.saturating_add(1);
                    reclaimed += 1;
                }
                Err(shared) => {
                    with alloc = alloc { inner.buffers.kept_arenas.push(shared); }
                    let last = inner.buffers.kept_arenas.len() - 1;
                    inner.buffers.kept_arenas.swap(i, last);
                    i += 1;
                }
            }
        }
        // Keep the parallel metadata aligned even if dropping a slab unwinds.
        while let Some(arena) = inner.buffers.shared.pop() {
            inner.buffers.shared_lent.truncate(inner.buffers.shared.len());
            inner.buffers.shared_pending.truncate(inner.buffers.shared.len());
            match Arc::try_unwrap(arena) {
                Ok(owned) => {
                    inner.counts.held_bytes = inner.counts.held_bytes.saturating_sub(u64::from(owned.blocks()) * 16);
                    inner.counts.freed_chunks = inner.counts.freed_chunks.saturating_add(1);
                    reclaimed += 1;
                }
                Err(shared) => with alloc = alloc { inner.buffers.kept_arenas.push(shared); },
            }
        }
        if inner.buffers.kept_arenas.capacity() > 16 && inner.buffers.kept_arenas.len() <= 16 {
            // Preserve the live snapshot owners and release the oversized metadata block.
            let kept = &mut inner.buffers.kept_arenas;
            with alloc = alloc {
                let mut compact = CapVec::with_capacity(kept.len());
                while let Some(arena) = kept.pop() {
                    compact.push(arena);
                }
                compact.reverse();
                replace_linear(kept, compact).drop_with(alloc);
            }
        }
        while let Some(chunk) = inner.buffers.kept_held.pop() {
            if chunk.accounted {
                let bytes = chunk.blocks.len().widen_to::<u64>().saturating_mul(16);
                inner.counts.held_bytes = inner.counts.held_bytes.saturating_sub(bytes);
                inner.counts.freed_chunks = inner.counts.freed_chunks.saturating_add(1);
            }
            chunk.blocks.drop_with(alloc);
            reclaimed += 1;
        }
        if inner.buffers.kept_held.capacity() > 16 {
            with alloc = alloc { inner.buffers.kept_held.clear_and_free(); }
        }
        while let Some(chunk) = inner.buffers.chunks.pop() {
            inner.buffers.lent.truncate(inner.buffers.chunks.len());
            if chunk.capacity() > 0 {
                let bytes = chunk.len().widen_to::<u64>().saturating_mul(16);
                inner.counts.held_bytes = inner.counts.held_bytes.saturating_sub(bytes);
                inner.counts.freed_chunks = inner.counts.freed_chunks.saturating_add(1);
                reclaimed += 1;
            }
            chunk.drop_with(alloc);
        }
        if inner.buffers.chunks.capacity() > 16 {
            with alloc = alloc { inner.buffers.chunks.clear_and_free(); }
            with alloc = alloc { inner.buffers.lent.clear_and_free(); }
        }
        inner.buffers.order.clear();
        if inner.buffers.order.capacity() > 1024 {
            with alloc = alloc { inner.buffers.order.clear_and_free(); }
        }
        inner.committed = 0;
        inner.sealed = 0;
        reclaimed
    }

    /// Adds what names this machine to the scan of every put into a shared namespace.
    pub fn machine(&self, paths: &[&std::path::Path]) {
        self.inner.borrow_mut().store.machine(paths);
    }

    /// [`Lent::machine`] of paths as their bytes (each spelling the caller knows): the form
    /// that names no Rust std `Path`; `machine` goes once its caller (blaze-cli
    /// `store/plain_place.rs`) is ported.
    pub fn machine_spelled(&self, spellings: &[&[u8]]) {
        self.inner.borrow_mut().store.machine_spelled(spellings);
    }

    /// `(segments mapped, segments named)`: `--stats` "segments mapped N of M named".
    pub fn mapped_of_named(&self) -> (u32, u32) {
        self.inner.borrow().store.core().mapped_of_named()
    }

    /// The most segments the generation may name once cleanup has run (`Plain::named_most`):
    /// what [`Lent::mapped_of_named`]'s named count is held against.
    pub fn named_most(&self) -> u32 {
        self.inner.borrow().store.core().named_most()
    }

    /// Probes per get: `--stats` "probes per get (mean, most)".
    pub fn probes(&self) -> Probes {
        self.inner.borrow().store.core().probes()
    }

    pub fn counts(&self) -> LentCounts {
        let inner = self.inner.borrow();
        LentCounts { carried: inner.store.core().carried(), ..inner.counts }
    }

    /// The put path's tally so far ([`PutTally`]): this `Lent`'s copies and commits, and the
    /// plain store's disk side.
    pub fn put_tally(&self) -> PutTally {
        let inner = self.inner.borrow();
        let counts = &inner.counts;
        PutTally { copied: counts.copied, arena_bytes: counts.arena_bytes, batch_bytes: counts.batch_bytes, commits: counts.commits, commit_ns: counts.commit_ns, disk: inner.store.core().put_path() }
    }

    /// The open's report (and losses found at first probes since), for the profile.
    pub fn report_with<T>(&self, read: impl FnOnce(&Report) -> T) -> T {
        read(self.inner.borrow().store.report())
    }

    /// The store lent to `read` by shared reference for the call alone: what a snapshot
    /// (snapshot.rs, `Lent::snapshot_in`) is taken from. Never `&mut`: `read` cannot replace the
    /// store or drop a mapping (the module's docs), and nothing it gets outlives the call.
    pub(crate) fn store_with<T>(&self, read: impl FnOnce(&Driven<D, A>) -> T) -> T {
        read(&self.inner.borrow().store)
    }

    /// A test's power cut on the store inside (`Driven::cut`).
    #[cfg(test)]
    pub(crate) fn cut(&self, at: Option<super::driven::Cut>) {
        self.inner.borrow_mut().store.cut(at);
    }

    /// The store back, every lend ended (by value: no borrow of `self` is alive).
    pub fn into_store(self) -> Driven<D, A> {
        self.inner.into_inner().store
    }
}

#[cfg(test)]
#[path = "lent_tests.rs"]
mod tests;

#[cfg(test)]
mod held_tests {
    use std::path::Path;

    use blaze_core::sim::{Faults, Sim};
    use blaze_mem::Frame;

    use super::{CommittedLend, ContentId, Driven, Key, Lent, Namespace, ReservedTag, Tag};
    use crate::plain::{root_commit_tests::durable_local, test_root};
    use crate::{must_ok, must_some};

    fn with_held_leaf(frame: &Frame) -> (Lent<Sim, &Frame>, Key) {
        let sim = Sim::new(722, Faults::default());
        let mut store = must_ok(Driven::with(sim, Path::new("/sim"), durable_local(1, 722, frame), frame), "open");
        let leaf = Key(ContentId::of("held leaf", b"value"));
        must_ok(store.put(leaf, Namespace::LOCAL, Tag(1), b"value"), "put before Lent");
        (Lent::new(store, frame), leaf)
    }

    #[test]
    fn committed_lends_require_a_segment_mapping() {
        let frame = test_root();
        let (lent, leaf) = with_held_leaf(&frame);
        let index = must_ok(lent.index(&[leaf]), "index");
        let root = must_ok(lent.root("held", &[leaf]), "root");
        for key in [leaf, index, root] {
            assert!(matches!(must_ok(lent.get_committed(&key), "probe batch"), CommittedLend::InArena));
        }
        assert_eq!(lent.counts().held_bytes, 0);
        must_ok(lent.commit(), "commit");
        for key in [leaf, index, root] {
            let CommittedLend::Found(record) = must_ok(lent.get_committed(&key), "probe segment") else {
                panic!("missing committed record {key:?}");
            };
            assert!(!record.own);
            assert_eq!(record.bytes, if key == leaf { &b"value"[..] } else { &leaf.0.0[..] });
        }
    }

    #[test]
    fn held_lends_survive_batch_growth_and_commit() {
        let frame = test_root();
        let (mut lent, leaf) = with_held_leaf(&frame);
        let index = must_ok(lent.index(&[leaf]), "index");
        let root = must_ok(lent.root("held", &[leaf]), "root");
        let empty = must_ok(lent.index(&[]), "empty index");
        let value = must_some(must_ok(lent.get(&leaf), "get"), "held leaf");
        let indexed = must_some(must_ok(lent.get(&index), "get"), "held index");
        let rooted = must_some(must_ok(lent.get(&root), "get"), "held root");
        let zero = must_some(must_ok(lent.get(&empty), "get"), "empty index");
        for record in [value, indexed, rooted, zero] {
            assert!(record.own && !record.shared);
            assert_eq!(record.namespace, Namespace::LOCAL);
        }
        assert_eq!(indexed.tag, ReservedTag::Index.tag());
        assert_eq!(rooted.tag, ReservedTag::Root.tag());
        assert_eq!(lent.counts().from_puts, 4);
        assert_eq!(lent.counts().held_bytes, 80);
        let check = || {
            assert_eq!(value.bytes, b"value");
            assert_eq!(indexed.bytes, &leaf.0.0[..]);
            assert_eq!(rooted.bytes, &leaf.0.0[..]);
            assert!(zero.bytes.is_empty());
        };
        check();
        for n in 0..512u32 {
            let key = Key(ContentId::of("held growth", &n.to_le_bytes()));
            let next = must_ok(lent.index(&[key]), "grow the batch");
            let record = must_some(must_ok(lent.get(&next), "get"), "grow the pinned list");
            assert_eq!(record.bytes, &key.0.0[..]);
        }
        check();
        must_ok(lent.commit(), "free the batch");
        check();
        let before = lent.counts();
        assert_eq!(lent.reclaim_between_requests(), 515);
        assert_eq!(lent.counts().freed_chunks, before.freed_chunks + 515);
        assert_eq!(lent.counts().held_bytes, 0);
        assert_eq!(lent.reclaim_between_requests(), 0);
    }
}
