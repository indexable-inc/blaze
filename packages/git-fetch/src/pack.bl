// adapted from makepad/relax (MIT), libs/relax/base/src/git/unpack.rs
//! A packfile (version 2 or 3) indexed in place and read one object at a time.
//!
//! [`Index::new_in`] borrows the pack's bytes and checks its trailer, then walks it twice:
//!
//! 1. Every entry in order: its header, its base (an offset delta's must be an entry's exact
//!    start), and its payload inflated into one reused buffer to learn where the next entry
//!    starts and how large it is. A whole object's id is its bytes' SHA-1, computed there.
//! 2. Offset deltas follow their parents depth first. Reference deltas take the
//!    shallowest matching base. Each chain starts from resident bytes, a cached
//!    base or a whole object, and the result determines the object's id.
//!
//! So every object's id is computed from its bytes before any lookup can find it: an id the
//! server only states (a reference delta's base) names nothing until an object hashes to it.
//! What is kept is a row per object (offset, kind, size, id, base: [`Index::row_bytes`] each)
//! and a base cache bounded in bytes ([`Limits::most_cache`]); no object is held once read.
//!
//! [`Index::read`] then inflates one object straight into the caller's slice (a whole object)
//! or resolves its chain through the cache (a delta), and checks the bytes hash to the object's
//! id before handing them over: a read is a second computation of the same bytes, and the id
//! binds them.
//!
//! From Relax: the entry header's size varint, the offset delta's base distance
//! (`((back + 1) << 7) | low`), the delta opcodes (a copy's size 0 meaning `0x10000`) and
//! resolving dependencies. Changed here: everything is bounded (objects, each object's size, the
//! total, the delta depth, the cache, inflate's ratio), nothing is held but the rows and the
//! cache, and an offset delta's base must be an entry's exact start.

#![blaze::sans_io]

use core::{alloc::Allocator, fmt};

use blaze_deflate::ZlibInto;
use blaze_own::{
    Alloc, AllocFailure, Erased, Int, LinearGuard, Vec, cap, swap_linear,
    blaze_int::idx,
    planted::{NoPlant, Planted},
};

use crate::{
    oid::{Kind, Oid, oid_of},
    plant::GitFetchPlant,
};

/// How much a pack may hold, and the cache that reads it: every field is the caller's choice,
/// [`Limits::SHIPPED`] the values a real repository is read under (D165: a simulation draws
/// each down to its smallest legal value).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Limits {
    /// The most entries of one pack.
    pub most_objects: u32,
    /// The most bytes of one object or one delta, inflated.
    pub most_object: u64,
    /// The most bytes of all objects, resolved.
    pub most_total: u64,
    /// The most deltas on one object's chain.
    pub most_depth: u16,
    /// The most bytes of resolved bases kept to read deltas against (an object larger is not
    /// kept). The index's own memory is its rows, three buffers of the largest object read, and
    /// this.
    pub most_cache: u64,
}

impl Limits {
    /// For real repositories: at most 2,000,000 objects, one of at most 512 MiB, 2 GiB of them
    /// in all, delta chains at most 4096 deep, read through a base cache of at most 32 MiB
    /// (blaze-fetch's `Limits::REAL` names the same values).
    pub const SHIPPED: Limits = Limits {
        most_objects: 2_000_000,
        most_object: 512 << 20,
        most_total: 2 << 30,
        most_depth: 4096,
        most_cache: 32 << 20,
    };
}

/// Why a pack was refused.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PackWhy {
    /// Shorter than a header and a trailer.
    Short,
    Magic,
    Version { version: u32 },
    /// The trailer is not the SHA-1 of what precedes it: corrupted in transit.
    Checksum,
    ObjectsOver { count: u32, most: u32 },
    /// The entry count cannot fit, or an entry header is truncated or too large.
    Header,
    Type { number: u8 },
    ObjectOver { size: u64, most: u64 },
    TotalOver { most: u64 },
    Inflate(blaze_deflate::Error),
    /// An entry inflated to other than the size its header says.
    Size { declared: u64, got: u64 },
    /// An offset delta's base is not the start of an earlier entry.
    BaseOffset { back: u64 },
    Delta(DeltaWhy),
    /// A reference delta's base is not in the pack (a thin pack, never asked for).
    MissingBase { base: Oid },
    DepthOver { most: u16 },
    /// Bytes between the last entry and the trailer.
    Trailing { extra: u64 },
    /// An object read again whose bytes do not hash to the id it was indexed under.
    Id { want: Oid },
    Alloc(AllocFailure),
}

/// Why a delta did not apply.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DeltaWhy {
    Truncated,
    /// The delta's base size is not its base's.
    BaseSize { declared: u64, base: u64 },
    /// A copy reaches past its base.
    CopyPast { end: u64, base: u64 },
    /// Opcode 0, reserved.
    Reserved,
    /// The result is not the size the delta declares.
    Result { declared: u64, got: u64 },
}

/// A refused pack: the entry (its index and its offset in the pack) and why.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PackError {
    pub entry: Option<u32>,
    pub at: u64,
    pub why: PackWhy,
}

impl fmt::Display for PackError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.entry {
            Some(entry) => write!(f, "pack entry {entry} at byte {}: ", self.at)?,
            None => write!(f, "pack at byte {}: ", self.at)?,
        }
        match self.why {
            PackWhy::Short => f.write_str("shorter than a pack's header and trailer"),
            PackWhy::Magic => f.write_str("no `PACK` signature"),
            PackWhy::Version { version } => write!(f, "version {version}, not 2 or 3"),
            PackWhy::Checksum => f.write_str("the trailer is not the SHA-1 of the pack"),
            PackWhy::ObjectsOver { count, most } => write!(f, "{count} objects, past the most allowed, {most}"),
            PackWhy::Header if self.entry.is_none() && self.at == 8 => f.write_str("entry count cannot fit in the pack"),
            PackWhy::Header => f.write_str("an entry header cut short or too large"),
            PackWhy::Type { number } => write!(f, "entry type {number}, no object or delta"),
            PackWhy::ObjectOver { size, most } => write!(f, "an object of {size} bytes, past the most allowed, {most}"),
            PackWhy::TotalOver { most } => write!(f, "objects past the most bytes allowed, {most}"),
            PackWhy::Inflate(e) => write!(f, "{e}"),
            PackWhy::Size { declared, got } => write!(f, "inflated to {got} bytes, not the {declared} its header says"),
            PackWhy::BaseOffset { back } => write!(f, "an offset delta {back} bytes back, at no earlier entry"),
            PackWhy::Delta(why) => write!(f, "a delta that does not apply: {why:?}"),
            PackWhy::MissingBase { base } => write!(f, "a delta's base {base} is not in the pack"),
            PackWhy::DepthOver { most } => write!(f, "a delta chain longer than the most allowed, {most}"),
            PackWhy::Trailing { extra } => write!(f, "{extra} bytes after the last entry"),
            PackWhy::Id { want } => write!(f, "read again, its bytes do not hash to its id {want}"),
            PackWhy::Alloc(e) => write!(f, "{e}"),
        }
    }
}

impl core::error::Error for PackError {}

/// No base yet: a whole object's, or a reference delta's before its base is found.
const NO_BASE: u32 = u32::MAX;

#[derive(Clone, Copy)]
enum Base {
    Whole,
    /// An offset delta: its base entry is known from the start.
    Ofs,
    /// A reference delta: its base is the entry that hashes to this id, once one does.
    Ref(Oid),
}

/// One entry of the pack: where it is, and once resolved, what it is.
#[derive(Clone, Copy)]
struct Entry {
    /// The entry's header.
    at: u64,
    /// Its zlib stream.
    data: usize,
    /// Its payload inflated: the object's bytes, or the delta's.
    raw: u64,
    base: Base,
    /// The base entry's index ([`NO_BASE`] for a whole object, or a reference delta not yet
    /// resolved).
    base_at: u32,
    /// The object's size: a whole object's payload, a delta's declared result.
    size: u64,
    /// Once resolved: its kind and its id, computed from its bytes.
    kind: Option<Kind>,
    oid: Oid,
    depth: u16,
}

/// An object the index holds: where, of what kind, how large, and its id.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Found {
    /// Its entry's index: what [`Index::read`] takes.
    pub at: u32,
    pub kind: Kind,
    pub size: u64,
    pub oid: Oid,
}

/// How the base cache did: a read of a delta starts from a cached base (a hit) or inflates
/// its chain's whole object from the pack again (a miss).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct CacheStats {
    pub hits: u64,
    pub misses: u64,
    /// The most bytes the cache held at once.
    pub held_most: u64,
    /// Bytes inflated from the pack after indexing began, deltas and bases again included.
    pub inflated: u64,
}

/// The most bases cached at once: the cache is searched in turn.
const SLOTS: usize = 64;

struct Slot {
    entry: u32,
    used: u64,
    bytes: cap::Vec<u8>,
}

/// A pack indexed in place, as shipped: no plant (see the module).
pub type Index<'p, A> = PlantedIndex<'p, A, NoPlant>;

/// A pack indexed in place, its plant seam the type parameter `P` (D165, rule 78): [`Index`]
/// (`P = NoPlant`) where it ships, a [`GitFetchPlant`] under a control. See the module.
pub struct PlantedIndex<'p, A: Allocator + Clone, P: Planted<GitFetchPlant>> {
    /// The planted bug, if any: asked where each would be.
    plant: P,
    /// The pack without its trailer.
    pack: &'p [u8],
    limits: Limits,
    entries: cap::Vec<Entry>,
    /// Worklist links during resolution, then entry indices sorted by id.
    by_oid: cap::Vec<u32>,
    slots: cap::Vec<Slot>,
    held: u64,
    tick: u64,
    stats: CacheStats,
    /// A chain being resolved, and three buffers: the object so far, the next, a delta.
    chain: cap::Vec<u32>,
    now: cap::Vec<u8>,
    next: cap::Vec<u8>,
    delta: cap::Vec<u8>,
    alloc: Erased<A>,
}

impl<A: Allocator + Clone, P: Planted<GitFetchPlant>> Drop for PlantedIndex<'_, A, P> {
    fn drop(&mut self) {
        with alloc = self.alloc.handle() {
            while let Some(slot) = self.slots.pop() {
                slot.bytes.free();
            }
            self.slots.clear_and_free();
            self.now.clear_and_free();
            self.next.clear_and_free();
            self.delta.clear_and_free();
            self.chain.clear_and_free();
            self.by_oid.clear_and_free();
            self.entries.clear_and_free();
        }
    }
}

impl<'p, A: Allocator + Clone> PlantedIndex<'p, A, NoPlant> {
    /// The index of the pack that is all of `pack`, under `limits`.
    pub fn new_in(pack: &'p [u8], limits: Limits, alloc: A) -> Result<Index<'p, A>, PackError> {
        PlantedIndex::new_planted(pack, limits, alloc, NoPlant)
    }
}

impl<'p, A: Allocator + Clone, P: Planted<GitFetchPlant>> PlantedIndex<'p, A, P> {
    /// [`Index::new_in`] with its plant seam: `plant` is [`NoPlant`] where it ships and a
    /// [`GitFetchPlant`] under a control (D165).
    pub fn new_planted(pack: &'p [u8], limits: Limits, alloc: A, plant: P) -> Result<PlantedIndex<'p, A, P>, PackError> {
        let fail = |at: u64, entry: Option<u32>, why| PackError { entry, at, why };
        if pack.len() < 32 {
            return Err(fail(0, None, PackWhy::Short));
        }
        if &pack[..4] != b"PACK" {
            return Err(fail(0, None, PackWhy::Magic));
        }
        let version = be32(&pack[4..8]);
        if version != 2 && version != 3 {
            return Err(fail(4, None, PackWhy::Version { version }));
        }
        let end = pack.len() - 20;
        if blaze_sha1::digest(&pack[..end]) != pack[end..] && !plant.has(GitFetchPlant::TrailerUnchecked) {
            return Err(fail(end.widen_to::<u64>(), None, PackWhy::Checksum));
        }
        let count = be32(&pack[8..12]);
        if count > limits.most_objects {
            return Err(fail(8, None, PackWhy::ObjectsOver { count, most: limits.most_objects }));
        }
        // Every entry needs a header and a zlib wrapper, even for empty output.
        let rows = idx(count);
        if rows > (end - 12) / 7 {
            return Err(fail(8, None, PackWhy::Header));
        }
        // On any early return, run the index's Drop while it still owns its allocator.
        let mut guard = LinearGuard::new(PlantedIndex {
            plant,
            pack: &pack[..end],
            limits,
            entries: cap::Vec::new(),
            by_oid: cap::Vec::new(),
            slots: cap::Vec::new(),
            held: 0,
            tick: 0,
            stats: CacheStats::default(),
            chain: cap::Vec::new(),
            now: cap::Vec::new(),
            next: cap::Vec::new(),
            delta: cap::Vec::new(),
            alloc: Erased::new(alloc),
        }, core::mem::drop);
        let index = &mut *guard;
        with alloc = index.alloc.handle() {
            index.entries.try_reserve_exact(rows).map_err(|e| fail(8, None, PackWhy::Alloc(e)))?;
        }
        let total = index.walk(count)?;
        index.resolve_all(total)?;
        index.stats.inflated = 0;
        Ok(LinearGuard::dismiss(guard))
    }

    /// Pass 1: every entry's header, base and payload size; a whole object's id. Returns the
    /// bytes of whole objects.
    fn walk(&mut self, count: u32) -> Result<u64, PackError> {
        let pack = self.pack;
        let limits = self.limits;
        let mut pos = 12usize;
        let mut total = 0u64;
        for index in 0..count {
            let at = pos.widen_to::<u64>();
            let refuse = |why| PackError { entry: Some(index), at, why };
            let (number, raw) = entry_header(pack, &mut pos).ok_or(refuse(PackWhy::Header))?;
            if raw > limits.most_object {
                return Err(refuse(PackWhy::ObjectOver { size: raw, most: limits.most_object }));
            }
            let (base, base_at) = match number {
                6 => {
                    let back = ofs_back(pack, &mut pos).ok_or(refuse(PackWhy::Header))?;
                    let base_at = at.checked_sub(back).filter(|_| back > 0).ok_or(refuse(PackWhy::BaseOffset { back }))?;
                    let Ok(row) = self.entries.binary_search_by_key(&base_at, |e| e.at) else {
                        return Err(refuse(PackWhy::BaseOffset { back }));
                    };
                    let Ok(row) = u32::try_from(row) else {
                        return Err(refuse(PackWhy::BaseOffset { back }));
                    };
                    (Base::Ofs, row)
                }
                7 => {
                    let id = pack.get(pos..pos + 20).ok_or(refuse(PackWhy::Header))?;
                    pos += 20;
                    let mut oid = [0u8; 20];
                    oid.copy_from_slice(id);
                    (Base::Ref(Oid(oid)), NO_BASE)
                }
                n => {
                    Kind::of_pack(n).ok_or(refuse(PackWhy::Type { number: n }))?;
                    (Base::Whole, NO_BASE)
                }
            };
            let used = with alloc = self.alloc.handle() {
                inflate(pack, pos, raw, &mut self.now).map_err(refuse)?
            };
            let (kind, size, oid) = match base {
                Base::Whole => {
                    let kind = Kind::of_pack(number).expect("checked above");
                    total = total.checked_add(raw).ok_or(refuse(PackWhy::TotalOver { most: limits.most_total }))?;
                    if total > limits.most_total {
                        return Err(refuse(PackWhy::TotalOver { most: limits.most_total }));
                    }
                    (Some(kind), raw, oid_of(kind, &self.now))
                }
                Base::Ofs | Base::Ref(_) => {
                    let mut p = 0;
                    delta_size(&self.now, &mut p).map_err(refuse)?;
                    let size = delta_size(&self.now, &mut p).map_err(refuse)?;
                    if size > limits.most_object {
                        return Err(refuse(PackWhy::ObjectOver { size, most: limits.most_object }));
                    }
                    (None, size, Oid([0; 20]))
                }
            };
            let entry = Entry { at, data: pos, raw, base, base_at, size, kind, oid, depth: 0 };
            with alloc = self.alloc.handle() {
                self.entries.try_push(entry).map_err(|refused| refuse(PackWhy::Alloc(refused.why)))?;
            }
            pos += used;
        }
        if pos != pack.len() {
            let extra = (pack.len() - pos).widen_to::<u64>();
            return Err(PackError { entry: None, at: pos.widen_to::<u64>(), why: PackWhy::Trailing { extra } });
        }
        Ok(total)
    }

    /// Pass 2: follow offset edges depth first while the parent is resident. Wake
    /// reference groups in increasing depth so the shortest duplicate wins.
    fn resolve_all(&mut self, mut total: u64) -> Result<(), PackError> {
        if self.entries.is_empty() {
            return Ok(());
        }
        let limits = self.limits;
        let fail = |e| PackError { entry: None, at: 0, why: PackWhy::Alloc(e) };
        // The worklists must outlive mutable borrows of the entire index in resolve().
        let scratch: Erased<A> = Erased::new(self.alloc.inner().clone());
        let mut waiting = crate::scratch::<u32>(scratch.handle());
        // Each row belongs to at most one list at a time. Reuse its by_oid slot
        // as a next link until it leaves the depth buckets for the last time.
        let mut heads = crate::scratch::<u32>(scratch.handle());
        with alloc = self.alloc.handle() {
            self.by_oid.try_resize(self.entries.len(), NO_BASE).map_err(fail)?;
        }
        with alloc = scratch.handle() {
            heads.try_push(NO_BASE).map_err(|r| fail(r.why))?;
            for (row, entry) in self.entries.iter().enumerate() {
                let Ok(at) = u32::try_from(row) else {
                    return Err(PackError { entry: None, at: 8, why: PackWhy::Header });
                };
                if entry.kind.is_some() {
                    self.by_oid[row] = heads[0];
                    heads[0] = at;
                } else {
                    waiting.try_push(at).map_err(|r| fail(r.why))?;
                }
            }
        }
        let key = |entry: Entry| match entry.base {
            Base::Ofs => (None, entry.base_at),
            Base::Ref(id) => (Some(id), 0),
            Base::Whole => unreachable!("whole objects start resolved"),
        };
        waiting.sort_unstable_by_key(|&i| key(self.entries[idx(i)]));
        // Push a group onto the stack. Each group is fully drained before
        // looking up another REF base, so its first row marks duplicates.
        let schedule = |pack: &mut Self, base: u32, target: (Option<Oid>, u32), mut pending: u32| {
            let first = waiting.partition_point(|&i| key(pack.entries[idx(i)]) < target);
            for &index in &waiting[first..] {
                let entry = pack.entries[idx(index)];
                if key(entry) != target || entry.kind.is_some() {
                    break;
                }
                pack.entries[idx(index)].base_at = base;
                pack.by_oid[idx(index)] = pending;
                pending = index;
            }
            pending
        };
        // Even with no cache, a linear chain can consume the previous result in place.
        let mut resident = None;
        let mut depth = 0usize;
        while depth < heads.len() {
            while heads[depth] != NO_BASE {
                let root = heads[depth];
                heads[depth] = self.by_oid[idx(root)];
                self.by_oid[idx(root)] = root;
                let oid = self.entries[idx(root)].oid;
                let mut pending = schedule(self, root, (Some(oid), 0), NO_BASE);
                // Push whole objects' OFS children above the REF group. For
                // deltas we already pushed those children at resolution time.
                if depth == 0 {
                    pending = schedule(self, root, (None, root), pending);
                }
                while pending != NO_BASE {
                    let index = pending;
                    pending = self.by_oid[idx(index)];
                    let entry = self.entries[idx(index)];
                    let parent = self.entries[idx(entry.base_at)];
                    let refuse = |why| PackError { entry: Some(index), at: entry.at, why };
                    if parent.depth >= limits.most_depth {
                        return Err(refuse(PackWhy::DepthOver { most: limits.most_depth }));
                    }
                    if entry.size > limits.most_total - total {
                        return Err(refuse(PackWhy::TotalOver { most: limits.most_total }));
                    }
                    total += entry.size;
                    self.resolve(index, resident).map_err(refuse)?;
                    resident = Some(index);
                    let kind = parent.kind.expect("resolved queue member");
                    let row = &mut self.entries[idx(index)];
                    row.kind = Some(kind);
                    row.oid = oid_of(kind, &self.now);
                    row.depth = parent.depth + 1;
                    let bucket = usize::from(row.depth);
                    if bucket == heads.len() {
                        with alloc = scratch.handle() {
                            heads.try_push(NO_BASE).map_err(|r| fail(r.why))?;
                        }
                    }
                    self.by_oid[idx(index)] = heads[bucket];
                    heads[bucket] = index;
                    pending = schedule(self, index, (None, index), pending);
                }
            }
            depth += 1;
        }
        // OFS edges point strictly backward. Any unresolved component must
        // contain an unresolved REF edge, including a cycle.
        for &index in waiting.iter() {
            let row = self.entries[idx(index)];
            if let (None, Base::Ref(base)) = (row.kind, row.base) {
                return Err(PackError { entry: Some(index), at: row.at, why: PackWhy::MissingBase { base } });
            }
        }
        let entries = &self.entries;
        self.by_oid.sort_unstable_by_key(|&at| entries[idx(at)].oid);
        Ok(())
    }

    /// The object `at` resolved into `self.now`: its chain walked back to a cached base or a
    /// whole object, then each delta applied forward, each result kept in the cache.
    fn resolve(&mut self, at: u32, resident: Option<u32>) -> Result<(), PackWhy> {
        self.chain.clear();
        let mut cur = at;
        loop {
            if resident == Some(cur) {
                break;
            }
            if let Some(slot) = self.cached(cur) {
                self.now.clear();
                with alloc = self.alloc.handle() {
                    self.now.try_extend_from_slice(&self.slots[slot].bytes).map_err(PackWhy::Alloc)?;
                }
                self.stats.hits += 1;
                break;
            }
            let entry = self.entries[idx(cur)];
            if let Base::Whole = entry.base {
                with alloc = self.alloc.handle() {
                    inflate(self.pack, entry.data, entry.raw, &mut self.now)?;
                }
                self.stats.inflated += entry.raw;
                self.stats.misses += 1;
                if !self.chain.is_empty() {
                    self.keep(cur)?;
                }
                break;
            }
            if self.chain.len() >= usize::from(self.limits.most_depth) {
                return Err(PackWhy::DepthOver { most: self.limits.most_depth });
            }
            with alloc = self.alloc.handle() {
                self.chain.try_push(cur).map_err(|refused| PackWhy::Alloc(refused.why))?;
            }
            cur = entry.base_at;
        }
        for step in (0..self.chain.len()).rev() {
            let delta_at = self.chain[step];
            let entry = self.entries[idx(delta_at)];
            let handle = self.alloc.handle();
            with alloc = handle {
                inflate(self.pack, entry.data, entry.raw, &mut self.delta)?;
            }
            self.stats.inflated += entry.raw;
            self.next.clear();
            let next = &mut self.next;
            apply(&self.now, &self.delta, self.limits.most_object, self.plant, |chunk| {
                with alloc = handle { next.try_extend_from_slice(chunk) }
            })?;
            swap_linear(&mut self.now, &mut self.next);
            self.keep(delta_at)?;
        }
        Ok(())
    }

    /// The cache slot holding `entry`, marked used.
    fn cached(&mut self, entry: u32) -> Option<usize> {
        let slot = self.slots.iter().position(|slot| slot.entry == entry)?;
        self.tick += 1;
        self.slots[slot].used = self.tick;
        Some(slot)
    }

    /// `self.now`, the resolved bytes of `entry`, kept as a base: the least recently used
    /// bases go first to make room; one past the cache's bound is not kept.
    fn keep(&mut self, entry: u32) -> Result<(), PackWhy> {
        let len = self.now.len().widen_to::<u64>();
        if len > self.limits.most_cache || self.cached(entry).is_some() {
            return Ok(());
        }
        while self.slots.len() >= SLOTS || self.held > self.limits.most_cache - len {
            let (oldest, _) =
                self.slots.iter().enumerate().min_by_key(|(_, slot)| slot.used).expect("a full cache has a slot");
            let gone = self.slots.remove_swap(oldest);
            self.held -= gone.bytes.len().widen_to::<u64>();
            with alloc = self.alloc.handle() {
                gone.bytes.free();
            }
        }
        with alloc = self.alloc.handle() {
            // Reserve the slot first so no fallible operation can strand its bytes.
            self.slots.try_reserve(1).map_err(PackWhy::Alloc)?;
            let used = self.tick + 1;
            let bytes = cap::Vec::try_from_slice(self.now.as_slice()).map_err(PackWhy::Alloc)?;
            self.slots.push(Slot { entry, used, bytes });
            self.tick = used;
        }
        self.held += len;
        self.stats.held_most = self.stats.held_most.max(self.held);
        Ok(())
    }

    fn find_at(&self, oid: &Oid) -> Option<u32> {
        let entries = &self.entries;
        match self.by_oid.binary_search_by_key(oid, |&at| entries[idx(at)].oid) {
            Ok(found) => Some(self.by_oid[found]),
            // A planted lookup that takes the entry where the id would be: an object accepted
            // without its id matching.
            Err(near) if self.plant.has(GitFetchPlant::NearestId) && near < self.by_oid.len() => Some(self.by_oid[near]),
            Err(_) => None,
        }
    }

    /// The plant this index was made with: the tree walk asks it too.
    pub fn plant(&self) -> P {
        self.plant
    }

    /// The object `oid`, if an object of the pack hashes to it.
    pub fn find(&self, oid: &Oid) -> Option<Found> {
        self.find_at(oid).map(|at| self.found(at))
    }

    fn found(&self, at: u32) -> Found {
        let entry = self.entries[idx(at)];
        Found { at, kind: entry.kind.expect("only resolved entries are indexed"), size: entry.size, oid: entry.oid }
    }

    /// Every object, in pack order.
    pub fn objects(&self) -> impl Iterator<Item = Found> + '_ {
        let count = u32::try_from(self.entries.len()).expect("walk inserts one entry per u32 pack row");
        (0..count).map(|at| self.found(at))
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Bytes the index keeps per object.
    pub const fn row_bytes() -> usize {
        size_of::<Entry>() + size_of::<u32>()
    }

    pub fn stats(&self) -> CacheStats {
        self.stats
    }

    /// The object `found` (from [`Index::find`]) into `out`, which must be its size: a whole
    /// object inflated straight into it, a delta resolved through the cache. Its bytes are
    /// checked to hash to its id before this returns.
    pub fn read(&mut self, found: Found, out: &mut [u8]) -> Result<(), PackError> {
        let entry = self.checked_entry(found)?;
        let refuse = |why| PackError { entry: Some(found.at), at: entry.at, why };
        let got = out.len().widen_to::<u64>();
        if got != entry.size {
            return Err(refuse(PackWhy::Size { declared: entry.size, got }));
        }
        match (entry.base, self.cached(found.at)) {
            (Base::Whole | Base::Ofs | Base::Ref(_), Some(slot)) => {
                // The requested object itself is resident. Skip the chain scratch buffer.
                out.copy_from_slice(&self.slots[slot].bytes);
                self.stats.hits += 1;
            }
            (Base::Whole, None) => {
                inflate_into(&self.pack[entry.data..], out).map_err(refuse)?;
                self.stats.inflated += entry.raw;
            }
            (Base::Ofs | Base::Ref(_), None) => {
                self.resolve(found.at, None).map_err(refuse)?;
                out.copy_from_slice(&self.now);
            }
        }
        let kind = entry.kind.expect("only resolved entries are found");
        if oid_of(kind, out) != entry.oid {
            return Err(refuse(PackWhy::Id { want: entry.oid }));
        }
        Ok(())
    }

    /// Found is public and may belong to another index. Validate before reserving or writing.
    fn checked_entry(&self, found: Found) -> Result<Entry, PackError> {
        let refuse = |at| PackError { entry: Some(found.at), at, why: PackWhy::Id { want: found.oid } };
        let index = idx(found.at);
        let row = *self.entries.get(index).ok_or_else(|| refuse(0))?;
        if row.oid != found.oid || row.kind != Some(found.kind) || row.size != found.size {
            return Err(refuse(row.at));
        }
        Ok(row)
    }

    /// The object `found` into `out`, cleared first: for a tree or a commit, read whole.
    pub fn read_vec<B: Allocator>(&mut self, found: Found, out: &mut Vec<u8, B>) -> Result<(), PackError> {
        out.clear();
        let entry = self.checked_entry(found)?;
        let refuse = |why| PackError { entry: Some(found.at), at: entry.at, why };
        let size = object_len(found.size).map_err(refuse)?;
        out.try_reserve_exact(size).map_err(|e| refuse(PackWhy::Alloc(e)))?;
        out.resize(size, 0);
        let result = self.read(found, out.as_mut_slice());
        if result.is_err() {
            out.clear();
        }
        result
    }
}

fn object_len(size: u64) -> Result<usize, PackWhy> {
    match usize::try_from(size) {
        Ok(len) => Ok(len),
        Err(_) => Err(PackWhy::ObjectOver { size, most: usize::MAX.widen_to::<u64>() }),
    }
}

/// Validate the declared size before either caller allocates an output buffer.
pub(crate) fn inflated_len(input: &[u8], raw: u64) -> Result<usize, PackWhy> {
    if raw > input.len().widen_to::<u64>().saturating_mul(blaze_deflate::MAX_RATIO) {
        return Err(PackWhy::Header);
    }
    object_len(raw)
}

/// Inflate the stream beginning at `data` and return the compressed length.
pub(crate) fn inflate(pack: &[u8], data: usize, raw: u64, out: &mut cap::Vec<u8>) -> Result<usize, PackWhy>
using alloc: Alloc<'_> {
    out.clear();
    let input = pack.get(data..).ok_or(PackWhy::Header)?;
    let size = inflated_len(input, raw)?;
    out.try_resize(size, 0).map_err(PackWhy::Alloc)?;
    let result = inflate_into(input, out.as_mut_slice());
    if result.is_err() {
        out.clear();
    }
    result
}

/// The zlib stream at the start of `input` inflated into all of `out`, no byte more or fewer:
/// returns the stream's length.
pub(crate) fn inflate_into(input: &[u8], out: &mut [u8]) -> Result<usize, PackWhy> {
    let declared = out.len().widen_to::<u64>();
    let bound = blaze_deflate::Limits { most_out: declared, most_ratio: blaze_deflate::MAX_RATIO, most_header: 0 };
    let mut zlib = ZlibInto::new(bound);
    let fed = zlib.feed(input, out).map_err(PackWhy::Inflate)?;
    if !fed.done {
        zlib.finish().map_err(PackWhy::Inflate)?;
    }
    if zlib.written() != declared {
        return Err(PackWhy::Size { declared, got: zlib.written() });
    }
    let Ok(used) = usize::try_from(zlib.stream_len()) else {
        return Err(PackWhy::Header);
    };
    if used == 0 || used > input.len() {
        return Err(PackWhy::Header);
    }
    Ok(used)
}

fn be32(bytes: &[u8]) -> u32 {
    u32::from_be_bytes([bytes[0], bytes[1], bytes[2], bytes[3]])
}

/// An entry's type and inflated size.
pub(crate) fn entry_header(pack: &[u8], pos: &mut usize) -> Option<(u8, u64)> {
    let mut byte = *pack.get(*pos)?;
    *pos += 1;
    let number = (byte >> 4) & 7;
    let mut size = u64::from(byte & 15);
    let mut shift = 4u32;
    while byte & 0x80 != 0 {
        byte = *pack.get(*pos)?;
        *pos += 1;
        if shift >= 64 || u64::from(byte & 0x7f) > (u64::MAX >> shift) {
            return None;
        }
        size |= u64::from(byte & 0x7f) << shift;
        shift += 7;
    }
    Some((number, size))
}

/// An offset delta's distance back to its base.
pub(crate) fn ofs_back(pack: &[u8], pos: &mut usize) -> Option<u64> {
    let mut byte = *pack.get(*pos)?;
    *pos += 1;
    let mut back = u64::from(byte & 0x7f);
    while byte & 0x80 != 0 {
        byte = *pack.get(*pos)?;
        *pos += 1;
        back = back.checked_add(1)?.checked_mul(128)? | u64::from(byte & 0x7f);
    }
    Some(back)
}

/// A delta's size varint: unsigned LEB128 (blaze-leb128, the one home). The entry header's size
/// and the offset delta's distance above are git's own forms, not LEB128.
fn delta_size(delta: &[u8], pos: &mut usize) -> Result<u64, PackWhy> {
    // DeltaWhy has one malformed-varint diagnosis. Keep the wire error stable
    // for both incomplete and overlong headers.
    use blaze_leb128::LebError;
    blaze_leb128::read_u64(delta, pos).map_err(|why| match why {
        LebError::Truncated | LebError::Overflow | LebError::NotShortest { .. } | LebError::PlaceTooSmall { .. } => {
            PackWhy::Delta(DeltaWhy::Truncated)
        }
    })
}

/// Apply `delta` to `base`, emitting only chunks within the declared size.
pub(crate) fn apply(
    base: &[u8],
    delta: &[u8],
    most: u64,
    plant: impl Planted<GitFetchPlant>,
    mut emit: impl FnMut(&[u8]) -> Result<(), AllocFailure>,
) -> Result<(), PackWhy> {
    let delta_why = PackWhy::Delta;
    let mut pos = 0;
    let declared = delta_size(delta, &mut pos)?;
    let base_len = base.len().widen_to::<u64>();
    if declared != base_len {
        return Err(delta_why(DeltaWhy::BaseSize { declared, base: base_len }));
    }
    let size = delta_size(delta, &mut pos)?;
    if size > most {
        return Err(PackWhy::ObjectOver { size, most });
    }
    // Grow only as validated instructions emit bytes.
    let max_len = isize::MAX.cast_unsigned().widen_to::<u64>();
    if size > max_len {
        return Err(PackWhy::ObjectOver { size, most: max_len });
    }
    let byte = |pos: &mut usize| -> Result<u64, PackWhy> {
        let b = *delta.get(*pos).ok_or(delta_why(DeltaWhy::Truncated))?;
        *pos += 1;
        Ok(u64::from(b))
    };
    let mut got = 0u64;
    while pos < delta.len() {
        let op = delta[pos];
        pos += 1;
        let chunk = if op & 0x80 != 0 {
            let mut offset = 0u64;
            let mut len = 0u64;
            for i in 0..4 {
                if op & (1 << i) != 0 {
                    offset |= byte(&mut pos)? << (8 * i);
                }
            }
            for i in 0..3 {
                if op & (0x10 << i) != 0 {
                    len |= byte(&mut pos)? << (8 * i);
                }
            }
            if len == 0 {
                len = 0x10000;
            }
            if plant.has(GitFetchPlant::CopyOffsetOffByOne) && offset > 0 && offset + len < base_len {
                offset += 1;
            }
            let end = offset + len;
            if end > base_len {
                return Err(delta_why(DeltaWhy::CopyPast { end, base: base_len }));
            }
            &base[object_len(offset)?..object_len(end)?]
        } else if op > 0 {
            let insert = delta.get(pos..pos + usize::from(op)).ok_or(delta_why(DeltaWhy::Truncated))?;
            pos += usize::from(op);
            insert
        } else {
            return Err(delta_why(DeltaWhy::Reserved));
        };
        got += chunk.len().widen_to::<u64>();
        if got > size {
            return Err(delta_why(DeltaWhy::Result { declared: size, got }));
        }
        emit(chunk).map_err(PackWhy::Alloc)?;
    }
    if got != size {
        return Err(delta_why(DeltaWhy::Result { declared: size, got }));
    }
    Ok(())
}
