//! The reverse index as one request changes it: which rows read a cell (engine.rs invariant 4;
//! overlay.rs shadowing rule 3: the last answer's readers, less those this request dropped, plus
//! those it added). One seam, [`ReaderIndex`], a type parameter of the engine (rule 78), with two
//! strategies held equal decision for decision by readers_sim.rs:
//!
//! - [`Paired`], the engine's: every write `(cell, reader) -> reads` appended to one column and
//!   sorted once when a question follows writes ([`Runs`]): a handful of columns a request,
//!   whatever it reads. A cell's readers are found by halving, `O(log n)` a run.
//! - [`Mapped`], the index as it was: a map of cells, each to its own map of readers. Every cell
//!   read is a map of its own, and every map a node at least: the live-heap log of a 700-crate
//!   workspace 303 s into its Heads stage held 465 MB in 414,531 blocks under `Engine::merge`, the
//!   writes of this map among them, growing with every task merged. Kept as the reference the
//!   differential test drives beside the new one, and as the measure it is held to.
//!
//! # The floor (rule 67)
//!
//! An edge is two ids, the cell and the reader: [`FLOOR_BYTES_PER_EDGE`]. [`Paired`] holds one
//! entry an edge plus its newest-write flag and, in the tail, its place (the sort's scratch); its
//! allocations a phase are a constant (the seal's run and a merge or two), never one a read.
//! [`IndexCost`] says both, and readers_sim.rs prints the ratios.

use core::cmp::Ordering;
use core::mem::size_of;

use blaze_drive::cells::Cell;
use blaze_drive::key::{Kind, Name};
use blaze_hash::{DigestKey, DigestState, Map, MapOpts, fold_part};
use blaze_own::{Alloc, BTreeMap, SharedAlloc, Vec};

use crate::engine::{CellId, Plant, SMap, SVec};

/// The bytes an edge needs at the least: a cell and a reader, as the engine names them.
pub const FLOOR_BYTES_PER_EDGE: usize = size_of::<(CellId, Name)>();

/// The bytes one interned edge occupies in a sealed run: `cell: u32` plus `(reader << 1) | bit`.
pub const COMPACT_EDGE_BYTES: usize = size_of::<CompactEdge>();

/// Maximum unique interned reader index that fits in 31 bits alongside the `reads` flag bit.
const MAX_READER_ID: u32 = u32::MAX >> 1;

/// Tail buffer capacity retained after a seal (bytes): larger tails are released back to the
/// allocator so a heavy phase does not pin idle scratch for the rest of the request.
const TAIL_RETAIN_BYTES: usize = 64 * 1024;

#[inline(always)]
const fn kind_u8(kind: Kind) -> u8 {
    match kind {
        Kind::Units => 1,
        Kind::UnitGraph => 2,
        Kind::Fetch => 3,
        Kind::FileItems => 4,
        Kind::ModuleScope => 5,
        Kind::Group => 6,
        Kind::Expansion => 7,
        Kind::Signature => 8,
        Kind::ImplBucket => 9,
        Kind::BodyCheck => 10,
        Kind::Code => 11,
        Kind::Test => 12,
        Kind::CrateScope => 13,
        Kind::MacroModule => 14,
        Kind::Surface => 15,
        Kind::Owners => 16,
        Kind::Script => 17,
        Kind::Links => 18,
        Kind::Native => 19,
        Kind::Given => 20,
        Kind::Lint => 21,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct NameKey(pub(crate) Name);

impl DigestKey for NameKey {
    #[inline(always)]
    fn digest_word(&self) -> u64 {
        // A crate prefix can be shared. Mix each word before the next XOR
        // so even identical adjacent words cannot cancel each other.
        let (words, _) = self.0.subject.0.as_chunks::<8>();
        let mut hash = u64::from(kind_u8(self.0.kind));
        for &word in words {
            hash = fold_part(hash, u64::from_le_bytes(word));
        }
        hash
    }
}

/// The derived Ord of Name and CellId compares these fixed-width fields in order.
pub(crate) fn name_order(name: Name) -> (u8, [u8; 32]) {
    (kind_u8(name.kind), name.subject.0)
}

/// Skip already canonical columns. Bound the comparison sort to small lists,
/// then use fixed-width radix passes regardless of common subject prefixes.
pub(crate) fn canonicalize<T: Ord, K: blaze_sort::RadixKey>(
    values: &mut [T],
    alloc: Alloc<'_>,
    key: impl Fn(&T) -> K,
) {
    if values.is_sorted() {
        return;
    }
    if values.len() < 1024 {
        values.sort_unstable();
    } else if let Err(error) = blaze_sort::sort_by_key_in(alloc, values, key) {
        panic!("blaze-engine: ordering a reader batch: {error}");
    }
}

pub(crate) fn dedup_sorted_copy<T: Copy + Eq>(vec: &mut blaze_own::cap::Vec<T>) {
    let len = vec.len();
    if len <= 1 {
        return;
    }
    let slice = vec.as_mut_slice();
    let mut write = 1usize;
    for read in 1..len {
        if slice[read] != slice[write - 1] {
            slice[write] = slice[read];
            write += 1;
        }
    }
    vec.truncate(write);
}

/// Apply sorted, unique writes to sorted, unique readers. Make room at the
/// front only for additions. The write cursor can never pass unread input.
/// The caller supplies resize so the same merge runs on shared and capability vectors.
pub(crate) fn merge_readers<B: core::ops::DerefMut<Target = [Name]>>(
    base: &mut B,
    edits: impl Iterator<Item = (Name, bool)> + Clone,
    resize: impl Fn(&mut B, usize, Name),
) {
    let mut edits = edits.peekable();
    let Some(&(first, _)) = edits.peek() else { return };
    let extra = edits.clone().filter(|&(_, add)| add).count();
    let len = base.len();
    if extra != 0 {
        resize(base, len + extra, first);
        base.copy_within(..len, extra);
    }
    let mut read = extra;
    let mut write = 0;
    for (reader, add) in edits {
        while read < base.len() && base[read] < reader {
            base[write] = base[read];
            write += 1;
            read += 1;
        }
        if base.get(read) == Some(&reader) {
            read += 1;
        }
        if add {
            base[write] = reader;
            write += 1;
        }
    }
    let remaining = base.len() - read;
    base.copy_within(read.., write);
    resize(base, write + remaining, first);
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct CompactCell {
    of: u32,
    cell: Cell,
}

impl DigestKey for CompactCell {
    #[inline(always)]
    fn digest_word(&self) -> u64 {
        let (chunks, _) = self.cell.0.as_chunks::<8>();
        let owner = fold_part(0, u64::from(self.of));
        let low = fold_part(owner, u64::from_le_bytes(chunks[0]));
        fold_part(low, u64::from_le_bytes(chunks[1]))
    }
}

/// One sealed compact edge: 8 bytes packed as `u64` = `(cell_u32 << 32) | (reader_u31 << 1) | reads_bit`.
///
/// Storing the packed `u64` directly makes `CompactEdge` a built-in `blaze_sort::RadixKey`
/// (`BYTES = 8`, 1-to-1 order-preserving bijection onto `(cell, reader, reads)`) so
/// `Paired::finish` runs `O(E)` LSD radix sort via `blaze_sort::sort_in` under `#![forbid(unsafe_code)]`.
type CompactEdge = u64;

#[inline(always)]
fn edge_pack(cell: u32, reader: u32, reads: bool) -> CompactEdge {
    debug_assert!(reader <= MAX_READER_ID);
    (u64::from(cell) << 32) | (u64::from(reader) << 1) | if reads { 1 } else { 0 }
}

#[inline(always)]
const fn edge_cell(edge: CompactEdge) -> u32 {
    let [_, _, _, _, h0, h1, h2, h3] = edge.to_le_bytes();
    u32::from_le_bytes([h0, h1, h2, h3])
}

#[inline(always)]
const fn edge_reader(edge: CompactEdge) -> u32 {
    let [l0, l1, l2, l3, _, _, _, _] = edge.to_le_bytes();
    u32::from_le_bytes([l0, l1, l2, l3]) >> 1
}

#[inline(always)]
const fn edge_reads(edge: CompactEdge) -> bool {
    (edge & 1) != 0
}

#[inline(always)]
const fn edge_pair_key(edge: CompactEdge) -> u64 {
    edge >> 1
}

/// One unsealed write in the tail: 12 bytes packed as `(u32, u32, u32)` = `(w0, w1, w2)` whose
/// built-in `blaze_sort::RadixKey` 96-bit big-endian image `(w0 << 64) | (w1 << 32) | w2`
/// encodes `(cell: u32, reader_id: u31, place: u32, reads: u1)`:
/// - `w0` = `cell` (bits 95..=64)
/// - `w1` = `(reader_id << 1) | (place >> 31)` (bits 63..=32)
/// - `w2` = `(place << 1) | u32::from(reads)` (bits 31..=0)
///
/// This is a 1-to-1 order-preserving bijection for all `cell: u32`, `reader_id <= MAX_READER_ID`,
/// `place: u32`, and `reads: bool`, strictly preserving `(pair_key, place)` order so
/// `Paired::seal` runs `O(T)` LSD radix sort via `blaze_sort::sort_in` under `#![forbid(unsafe_code)]`.
type TailEdge = (u32, u32, u32);

#[inline(always)]
const fn tail_pack(cell: u32, reader: u32, reads: bool, place: u32) -> TailEdge {
    debug_assert!(reader <= MAX_READER_ID);
    let w0 = cell;
    let w1 = (reader << 1) | (place >> 31);
    let w2 = (place << 1) | if reads { 1 } else { 0 };
    (w0, w1, w2)
}

#[inline(always)]
fn tail_pair_key(edge: TailEdge) -> u64 {
    (u64::from(edge.0) << 31) | u64::from(edge.1 >> 1)
}

#[inline(always)]
fn tail_into_compact(edge: TailEdge) -> CompactEdge {
    let reader_and_bit = (edge.1 & !1) | (edge.2 & 1);
    (u64::from(edge.0) << 32) | u64::from(reader_and_bit)
}

const _: () = assert!(size_of::<CompactEdge>() == 8);
const _: () = assert!(size_of::<TailEdge>() == 12);

/// What a reader index holds and has cost: the engine's [`crate::Report::index`], printed in
/// the profile (read edges held, bytes an edge, allocations a phase).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct IndexCost {
    /// Membership writes issued, including entries later merged or cancelled.
    pub writes: u64,
    /// Read edges held: `(cell, reader)` writes kept (a pair written again after its run was
    /// sealed is held twice until a merge meets the two).
    pub edges: u64,
    /// Bytes held: [`Paired`]'s columns' capacity, exactly; [`Mapped`]'s entries' bytes, a lower
    /// bound (a B-tree node holds more than its entries).
    pub bytes: u64,
    /// Allocations made: [`Paired`]'s, exactly, over the request; [`Mapped`]'s B-tree nodes held
    /// now, a lower bound (a map of `n` entries holds at least `n / 15` of them, and one at least).
    pub allocations: u64,
    /// The most allocations one phase's merge made: filled by the engine.
    pub phase_allocations_max: u64,
    /// [`Paired`]'s runs held, and its seals (its sorts).
    pub runs: u32,
    pub seals: u32,
    /// Whether `bytes` and `allocations` are exact ([`Paired`]) or lower bounds ([`Mapped`]).
    pub exact: bool,
}

impl IndexCost {
    /// Bytes held an edge (0 for none).
    pub fn bytes_per_edge(&self) -> u64 {
        self.bytes.checked_div(self.edges).unwrap_or(0)
    }
}

enum EditsRepr<'a> {
    /// Interned 8-byte-per-edge representation produced by [`Paired::finish`].
    ///
    /// Invariants:
    /// - `names` is sorted strictly ascending by `Name`.
    /// - `cells` is sorted strictly ascending by `(names[cc.of], cc.cell)` (i.e. canonical `CellId`
    ///   order), and every `cc.of` is a valid index into `names`.
    /// - `edges` is sorted strictly ascending by `(edge.cell, edge.reader())`, each pair at most
    ///   once, with every `edge.cell` valid in `cells` and every `edge.reader()` valid in `names`.
    Compact {
        edges: SVec<'a, CompactEdge>,
        cells: SVec<'a, CompactCell>,
        names: SVec<'a, Name>,
    },
    /// Flat representation used by [`Mapped::finish`] (the test oracle) and tiny hand-built deltas.
    ///
    /// Invariant: sorted strictly ascending by `(CellId, Name)`, each pair at most once.
    Flat(SVec<'a, ((CellId, Name), bool)>),
}

/// The request's reader writes at its end, each `(cell, reader)` once with its newest write
/// (`true`: reads it from now on; `false`: no longer), sorted by cell then reader: what a form's
/// fold reads (overlay.rs `Work::readers`). Stored compactly at 8 bytes per edge for [`Paired`].
pub struct ReaderEdits<'a> {
    repr: EditsRepr<'a>,
}

impl<'a> ReaderEdits<'a> {
    pub fn new_in(alloc: SharedAlloc<'a>) -> ReaderEdits<'a> {
        ReaderEdits { repr: EditsRepr::Flat(Vec::new_in(alloc)) }
    }

    /// A single `(cell, reader) -> reads` membership edit.
    pub fn from_single(id: CellId, reader: Name, reads: bool, alloc: SharedAlloc<'a>) -> ReaderEdits<'a> {
        let mut edits = Vec::with_capacity_in(1, alloc);
        edits.push(((id, reader), reads));
        ReaderEdits { repr: EditsRepr::Flat(edits) }
    }

    /// Wraps a flat column already sorted strictly ascending by `(CellId, Name)`.
    pub fn from_sorted_flat(edits: SVec<'a, ((CellId, Name), bool)>) -> ReaderEdits<'a> {
        ReaderEdits { repr: EditsRepr::Flat(edits) }
    }

    /// Each cell written, ascending, with its writes (ascending by reader).
    pub fn iter(&self) -> ReaderEditsIter<'_> {
        let inner = match &self.repr {
            EditsRepr::Compact { edges, cells, names } => {
                ReaderEditsIterInner::Compact { edges: edges.as_slice(), cells: cells.as_slice(), names: names.as_slice() }
            }
            EditsRepr::Flat(edits) => ReaderEditsIterInner::Flat(edits.as_slice()),
        };
        ReaderEditsIter { inner }
    }

    /// Every `((CellId, Name), bool)` write, strictly ascending by `(CellId, Name)`.
    pub fn pairs(&self) -> impl Iterator<Item = ((CellId, Name), bool)> + '_ {
        self.iter().flat_map(|(id, edits)| edits.iter().map(move |(reader, reads)| ((id, reader), reads)))
    }

    /// The `index`-th `((CellId, Name), bool)` write in ascending order, decoded in `O(1)`.
    pub fn get(&self, index: usize) -> Option<((CellId, Name), bool)> {
        match &self.repr {
            EditsRepr::Compact { edges, cells, names } => {
                let edge = *edges.get(index)?;
                let cc = *cells.get(usize::try_from(edge_cell(edge)).unwrap_or(usize::MAX))?;
                let definer = *names.get(usize::try_from(cc.of).unwrap_or(usize::MAX))?;
                let reader = *names.get(usize::try_from(edge_reader(edge)).unwrap_or(usize::MAX))?;
                Some(((CellId { of: definer, cell: cc.cell }, reader), edge_reads(edge)))
            }
            EditsRepr::Flat(edits) => edits.get(index).copied(),
        }
    }

    /// The writes for `cell` alone, ascending by reader, in `O(log n)` with zero allocation.
    pub fn edits_of(&self, cell: CellId) -> Option<Edits<'_>> {
        match &self.repr {
            EditsRepr::Compact { edges, cells, names } => {
                let of_idx = u32::try_from(names.binary_search(&cell.of).ok()?).ok()?;
                let cell_idx = u32::try_from(
                    cells.binary_search_by(|cc| cc.of.cmp(&of_idx).then_with(|| cc.cell.cmp(&cell.cell))).ok()?,
                )
                .ok()?;
                let from = edges.partition_point(|&edge| edge_cell(edge) < cell_idx);
                let rest = edges.get(from..)?;
                let len = rest.partition_point(|&edge| edge_cell(edge) == cell_idx);
                let slice = rest.get(..len)?;
                (!slice.is_empty()).then_some(Edits { slice: EditsSlice::Compact { edges: slice, names: names.as_slice() } })
            }
            EditsRepr::Flat(edits) => {
                let from = edits.partition_point(|((id, _), _)| *id < cell);
                let rest = edits.get(from..)?;
                let len = rest.partition_point(|((id, _), _)| *id == cell);
                let slice = rest.get(..len)?;
                (!slice.is_empty()).then_some(Edits { slice: EditsSlice::Flat(slice) })
            }
        }
    }

    /// Whether any write removes a reader (`reads == false`) from a cell owned by `kind`.
    pub fn any_removed_of(&self, kind: Kind) -> bool {
        match &self.repr {
            EditsRepr::Compact { edges, cells, names } => {
                for &edge in edges.iter() {
                    if !edge_reads(edge)
                        && let Some(cc) = cells.get(usize::try_from(edge_cell(edge)).unwrap_or(usize::MAX))
                        && let Some(definer) = names.get(usize::try_from(cc.of).unwrap_or(usize::MAX))
                        && definer.kind == kind
                    {
                        return true;
                    }
                }
                false
            }
            EditsRepr::Flat(edits) => edits.iter().any(|((id, _), added)| !*added && id.of.kind == kind),
        }
    }

    /// The writes held: one a `(cell, reader)`.
    pub fn len(&self) -> usize {
        match &self.repr {
            EditsRepr::Compact { edges, .. } => edges.len(),
            EditsRepr::Flat(edits) => edits.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Exact heap capacity in bytes held by this delta.
    pub fn byte_size(&self) -> usize {
        match &self.repr {
            EditsRepr::Compact { edges, cells, names } => edges
                .capacity()
                .saturating_mul(size_of::<CompactEdge>())
                .saturating_add(cells.capacity().saturating_mul(size_of::<CompactCell>()))
                .saturating_add(names.capacity().saturating_mul(size_of::<Name>())),
            EditsRepr::Flat(edits) => edits.capacity().saturating_mul(size_of::<((CellId, Name), bool)>()),
        }
    }

    /// Keeps only the writes for which `keep(cell, reader, reads)` returns `Ok(true)`, in place.
    pub fn try_retain<E>(&mut self, mut keep: impl FnMut(CellId, Name, bool) -> Result<bool, E>) -> Result<(), E> {
        match &mut self.repr {
            EditsRepr::Compact { edges, cells, names } => {
                let mut kept = 0usize;
                for at in 0..edges.len() {
                    let Some(&edge) = edges.get(at) else { break };
                    let Some(&cc) = cells.get(usize::try_from(edge_cell(edge)).unwrap_or(usize::MAX)) else { continue };
                    let Some(&definer) = names.get(usize::try_from(cc.of).unwrap_or(usize::MAX)) else { continue };
                    let Some(&reader) = names.get(usize::try_from(edge_reader(edge)).unwrap_or(usize::MAX)) else { continue };
                    if keep(CellId { of: definer, cell: cc.cell }, reader, edge_reads(edge))? {
                        if let Some(dst) = edges.get_mut(kept) {
                            *dst = edge;
                        }
                        kept += 1;
                    }
                }
                edges.truncate(kept);
            }
            EditsRepr::Flat(edits) => {
                let mut kept = 0usize;
                for at in 0..edits.len() {
                    let Some(&entry) = edits.get(at) else { break };
                    let ((id, reader), added) = entry;
                    if keep(id, reader, added)? {
                        if let Some(dst) = edits.get_mut(kept) {
                            *dst = entry;
                        }
                        kept += 1;
                    }
                }
                edits.truncate(kept);
            }
        }
        Ok(())
    }

    /// Drops every removal tombstone (`reads == false`), in place (for `Plant::LostReaderTombstone`).
    pub fn retain_added(&mut self) {
        match &mut self.repr {
            EditsRepr::Compact { edges, .. } => edges.retain(|&edge| edge_reads(edge)),
            EditsRepr::Flat(edits) => edits.retain(|(_, added)| *added),
        }
    }

    /// Merges two sorted deltas keeping the newest write (`newer`) on equal `(cell, reader)` pairs.
    /// Preserves compact 8-byte-per-edge storage whenever either side is compact.
    pub fn merge_newer(older: ReaderEdits<'a>, newer: ReaderEdits<'a>, alloc: SharedAlloc<'a>) -> ReaderEdits<'a> {
        ReaderEdits::merge_newer_in(older, newer, alloc, Alloc::from(alloc))
    }

    /// [`ReaderEdits::merge_newer`] using `scratch` for transient remap tables (`n1_map`, `n2_map`,
    /// `c1_map`, `c2_map`) so they do not inflate the long-lived output allocator `alloc`.
    pub fn merge_newer_in(older: ReaderEdits<'a>, newer: ReaderEdits<'a>, alloc: SharedAlloc<'a>, scratch: Alloc<'_>) -> ReaderEdits<'a> {
        if older.is_empty() {
            return newer;
        }
        if newer.is_empty() {
            return older;
        }
        match (older.repr, newer.repr) {
            (EditsRepr::Flat(left), EditsRepr::Flat(right)) => {
                let mut out: SVec<'a, ((CellId, Name), bool)> = Vec::with_capacity_in(left.len().saturating_add(right.len()), alloc);
                let (mut i, mut j) = (0usize, 0usize);
                while let (Some(&a), Some(&b)) = (left.get(i), right.get(j)) {
                    match a.0.cmp(&b.0) {
                        Ordering::Less => {
                            out.push(a);
                            i += 1;
                        }
                        Ordering::Greater => {
                            out.push(b);
                            j += 1;
                        }
                        Ordering::Equal => {
                            out.push(b);
                            i += 1;
                            j += 1;
                        }
                    }
                }
                if let Some(rest) = left.get(i..) {
                    out.extend_from_slice(rest);
                }
                if let Some(rest) = right.get(j..) {
                    out.extend_from_slice(rest);
                }
                ReaderEdits { repr: EditsRepr::Flat(out) }
            }
            (left_repr, right_repr) => {
                let (e1, c1, n1) = into_compact_parts(left_repr, alloc);
                let (e2, c2, n2) = into_compact_parts(right_repr, alloc);
                merge_compact_edits(e1, c1, n1, e2, c2, n2, alloc, scratch)
            }
        }
    }
}

fn into_compact_parts<'a>(repr: EditsRepr<'a>, alloc: SharedAlloc<'a>) -> (SVec<'a, CompactEdge>, SVec<'a, CompactCell>, SVec<'a, Name>) {
    match repr {
        EditsRepr::Compact { edges, cells, names } => (edges, cells, names),
        EditsRepr::Flat(flat) => {
            let mut paired = Paired::new_in(alloc, Plant::None);
            paired.reserve(flat.len());
            for ((id, reader), reads) in flat {
                paired.write(id, reader, reads);
            }
            match paired.finish(alloc).repr {
                EditsRepr::Compact { edges, cells, names } => (edges, cells, names),
                EditsRepr::Flat(_) => (Vec::new_in(alloc), Vec::new_in(alloc), Vec::new_in(alloc)),
            }
        }
    }
}

fn count_merged_names(n1: &[Name], n2: &[Name]) -> usize {
    let (mut i, mut j, mut count) = (0usize, 0usize, 0usize);
    while let (Some(&a), Some(&b)) = (n1.get(i), n2.get(j)) {
        match a.cmp(&b) {
            Ordering::Less => i += 1,
            Ordering::Greater => j += 1,
            Ordering::Equal => {
                i += 1;
                j += 1;
            }
        }
        count += 1;
    }
    count.saturating_add(n1.len().saturating_sub(i)).saturating_add(n2.len().saturating_sub(j))
}

fn count_merged_cells(c1: &[CompactCell], c2: &[CompactCell], n1_map: &[u32], n2_map: &[u32]) -> usize {
    let (mut i, mut j, mut count) = (0usize, 0usize, 0usize);
    while let (Some(&ca), Some(&cb)) = (c1.get(i), c2.get(j)) {
        let oa = n1_map.get(usize::try_from(ca.of).unwrap_or(usize::MAX)).copied().unwrap_or(0);
        let ob = n2_map.get(usize::try_from(cb.of).unwrap_or(usize::MAX)).copied().unwrap_or(0);
        match oa.cmp(&ob).then_with(|| ca.cell.cmp(&cb.cell)) {
            Ordering::Less => i += 1,
            Ordering::Greater => j += 1,
            Ordering::Equal => {
                i += 1;
                j += 1;
            }
        }
        count += 1;
    }
    count.saturating_add(c1.len().saturating_sub(i)).saturating_add(c2.len().saturating_sub(j))
}

#[expect(clippy::too_many_arguments, reason = "compact delta parts plus output and scratch allocators")]
fn merge_compact_edits<'a>(
    e1: SVec<'a, CompactEdge>,
    c1: SVec<'a, CompactCell>,
    n1: SVec<'a, Name>,
    e2: SVec<'a, CompactEdge>,
    c2: SVec<'a, CompactCell>,
    n2: SVec<'a, Name>,
    alloc: SharedAlloc<'a>,
    scratch: Alloc<'_>,
) -> ReaderEdits<'a> {
    // Pre-count exact union length so `names` allocates once on `alloc` (never doubling or
    // stranding old buffers behind `n1_map`/`n2_map`).
    let names_len = count_merged_names(&n1, &n2);
    let mut names: SVec<'a, Name> = Vec::with_capacity_in(names_len, alloc);
    let mut n1_map: Vec<u32, Alloc<'_>> = Vec::from_elem_in(0u32, n1.len(), scratch);
    let mut n2_map: Vec<u32, Alloc<'_>> = Vec::from_elem_in(0u32, n2.len(), scratch);
    let (mut i, mut j) = (0usize, 0usize);
    while let (Some(&a), Some(&b)) = (n1.get(i), n2.get(j)) {
        let idx = u32::try_from(names.len()).unwrap_or(MAX_READER_ID);
        match a.cmp(&b) {
            Ordering::Less => {
                names.push(a);
                if let Some(slot) = n1_map.get_mut(i) {
                    *slot = idx;
                }
                i += 1;
            }
            Ordering::Greater => {
                names.push(b);
                if let Some(slot) = n2_map.get_mut(j) {
                    *slot = idx;
                }
                j += 1;
            }
            Ordering::Equal => {
                names.push(a);
                if let Some(slot) = n1_map.get_mut(i) {
                    *slot = idx;
                }
                if let Some(slot) = n2_map.get_mut(j) {
                    *slot = idx;
                }
                i += 1;
                j += 1;
            }
        }
    }
    while let Some(&a) = n1.get(i) {
        let idx = u32::try_from(names.len()).unwrap_or(MAX_READER_ID);
        names.push(a);
        if let Some(slot) = n1_map.get_mut(i) {
            *slot = idx;
        }
        i += 1;
    }
    while let Some(&b) = n2.get(j) {
        let idx = u32::try_from(names.len()).unwrap_or(MAX_READER_ID);
        names.push(b);
        if let Some(slot) = n2_map.get_mut(j) {
            *slot = idx;
        }
        j += 1;
    }
    drop(n1);
    drop(n2);

    let cells_len = count_merged_cells(&c1, &c2, &n1_map, &n2_map);
    let mut cells: SVec<'a, CompactCell> = Vec::with_capacity_in(cells_len, alloc);
    let mut c1_map: Vec<u32, Alloc<'_>> = Vec::from_elem_in(0u32, c1.len(), scratch);
    let mut c2_map: Vec<u32, Alloc<'_>> = Vec::from_elem_in(0u32, c2.len(), scratch);
    let (mut i, mut j) = (0usize, 0usize);
    while let (Some(&ca), Some(&cb)) = (c1.get(i), c2.get(j)) {
        let oa = n1_map.get(usize::try_from(ca.of).unwrap_or(usize::MAX)).copied().unwrap_or(0);
        let ob = n2_map.get(usize::try_from(cb.of).unwrap_or(usize::MAX)).copied().unwrap_or(0);
        let idx = u32::try_from(cells.len()).unwrap_or(u32::MAX);
        match oa.cmp(&ob).then_with(|| ca.cell.cmp(&cb.cell)) {
            Ordering::Less => {
                cells.push(CompactCell { of: oa, cell: ca.cell });
                if let Some(slot) = c1_map.get_mut(i) {
                    *slot = idx;
                }
                i += 1;
            }
            Ordering::Greater => {
                cells.push(CompactCell { of: ob, cell: cb.cell });
                if let Some(slot) = c2_map.get_mut(j) {
                    *slot = idx;
                }
                j += 1;
            }
            Ordering::Equal => {
                cells.push(CompactCell { of: oa, cell: ca.cell });
                if let Some(slot) = c1_map.get_mut(i) {
                    *slot = idx;
                }
                if let Some(slot) = c2_map.get_mut(j) {
                    *slot = idx;
                }
                i += 1;
                j += 1;
            }
        }
    }
    while let Some(&ca) = c1.get(i) {
        let oa = n1_map.get(usize::try_from(ca.of).unwrap_or(usize::MAX)).copied().unwrap_or(0);
        let idx = u32::try_from(cells.len()).unwrap_or(u32::MAX);
        cells.push(CompactCell { of: oa, cell: ca.cell });
        if let Some(slot) = c1_map.get_mut(i) {
            *slot = idx;
        }
        i += 1;
    }
    while let Some(&cb) = c2.get(j) {
        let ob = n2_map.get(usize::try_from(cb.of).unwrap_or(usize::MAX)).copied().unwrap_or(0);
        let idx = u32::try_from(cells.len()).unwrap_or(u32::MAX);
        cells.push(CompactCell { of: ob, cell: cb.cell });
        if let Some(slot) = c2_map.get_mut(j) {
            *slot = idx;
        }
        j += 1;
    }
    drop(c1);
    drop(c2);

    let remap = |edge: CompactEdge, cm: &[u32], nm: &[u32]| -> CompactEdge {
        let c = cm.get(usize::try_from(edge_cell(edge)).unwrap_or(usize::MAX)).copied().unwrap_or(0);
        let r = nm.get(usize::try_from(edge_reader(edge)).unwrap_or(usize::MAX)).copied().unwrap_or(0);
        edge_pack(c, r, edge_reads(edge))
    };
    let mut edges: SVec<'a, CompactEdge> = Vec::with_capacity_in(e1.len().saturating_add(e2.len()), alloc);
    let (mut i, mut j) = (0usize, 0usize);
    while let (Some(&raw_a), Some(&raw_b)) = (e1.get(i), e2.get(j)) {
        let a = remap(raw_a, &c1_map, &n1_map);
        let b = remap(raw_b, &c2_map, &n2_map);
        match edge_pair_key(a).cmp(&edge_pair_key(b)) {
            Ordering::Less => {
                edges.push(a);
                i += 1;
            }
            Ordering::Greater => {
                edges.push(b);
                j += 1;
            }
            Ordering::Equal => {
                edges.push(b);
                i += 1;
                j += 1;
            }
        }
    }
    while let Some(&raw_a) = e1.get(i) {
        edges.push(remap(raw_a, &c1_map, &n1_map));
        i += 1;
    }
    while let Some(&raw_b) = e2.get(j) {
        edges.push(remap(raw_b, &c2_map, &n2_map));
        j += 1;
    }
    drop(c2_map);
    drop(c1_map);
    drop(n2_map);
    drop(n1_map);
    ReaderEdits { repr: EditsRepr::Compact { edges, cells, names } }
}

enum ReaderEditsIterInner<'e> {
    Compact {
        edges: &'e [CompactEdge],
        cells: &'e [CompactCell],
        names: &'e [Name],
    },
    Flat(&'e [((CellId, Name), bool)]),
}

/// Iterator over cells in ascending [`CellId`] order, yielding each cell's [`Edits`].
pub struct ReaderEditsIter<'e> {
    inner: ReaderEditsIterInner<'e>,
}

impl<'e> Iterator for ReaderEditsIter<'e> {
    type Item = (CellId, Edits<'e>);

    fn next(&mut self) -> Option<Self::Item> {
        match &mut self.inner {
            ReaderEditsIterInner::Compact { edges, cells, names } => {
                let first = *edges.first()?;
                let cell_idx = edge_cell(first);
                let mut end = 1usize;
                while let Some(&next) = edges.get(end)
                    && edge_cell(next) == cell_idx
                {
                    end += 1;
                }
                let (group, rest) = edges.split_at_checked(end)?;
                *edges = rest;
                let cc = *cells.get(usize::try_from(cell_idx).unwrap_or(usize::MAX))?;
                let definer = *names.get(usize::try_from(cc.of).unwrap_or(usize::MAX))?;
                Some((
                    CellId { of: definer, cell: cc.cell },
                    Edits { slice: EditsSlice::Compact { edges: group, names } },
                ))
            }
            ReaderEditsIterInner::Flat(edits) => {
                let first = edits.first()?;
                let cell_id = first.0.0;
                let mut end = 1usize;
                while let Some(next) = edits.get(end)
                    && next.0.0 == cell_id
                {
                    end += 1;
                }
                let (group, rest) = edits.split_at_checked(end)?;
                *edits = rest;
                Some((cell_id, Edits { slice: EditsSlice::Flat(group) }))
            }
        }
    }
}

#[derive(Clone, Copy)]
enum EditsSlice<'e> {
    Compact {
        edges: &'e [CompactEdge],
        names: &'e [Name],
    },
    Flat(&'e [((CellId, Name), bool)]),
}

/// One cell's writes, ascending by reader.
#[derive(Clone, Copy)]
pub struct Edits<'e> {
    slice: EditsSlice<'e>,
}

impl<'e> Edits<'e> {
    /// Each reader written and whether it reads the cell from now on.
    pub fn iter(&self) -> EditsIter<'e> {
        EditsIter { slice: self.slice, at: 0 }
    }

    pub fn len(&self) -> usize {
        match self.slice {
            EditsSlice::Compact { edges, .. } => edges.len(),
            EditsSlice::Flat(edits) => edits.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Looks up `reader` in this cell's sorted writes in `O(log k)`.
    pub fn get(&self, reader: &Name) -> Option<bool> {
        match self.slice {
            EditsSlice::Compact { edges, names } => {
                let nr = u32::try_from(names.binary_search(reader).ok()?).ok()?;
                let at = edges.binary_search_by_key(&nr, |&edge| edge_reader(edge)).ok()?;
                edges.get(at).map(|&edge| edge_reads(edge))
            }
            EditsSlice::Flat(edits) => {
                let at = edits.binary_search_by_key(reader, |((_, r), _)| *r).ok()?;
                edits.get(at).map(|(_, reads)| *reads)
            }
        }
    }
}

/// Iterator over one cell's `(Name, bool)` writes, ascending by reader.
#[derive(Clone, Copy)]
pub struct EditsIter<'e> {
    slice: EditsSlice<'e>,
    at: usize,
}

impl Iterator for EditsIter<'_> {
    type Item = (Name, bool);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        let item = match self.slice {
            EditsSlice::Compact { edges, names } => {
                let edge = *edges.get(self.at)?;
                let reader = *names.get(usize::try_from(edge_reader(edge)).unwrap_or(usize::MAX))?;
                (reader, edge_reads(edge))
            }
            EditsSlice::Flat(edits) => {
                let ((_, reader), reads) = *edits.get(self.at)?;
                (reader, reads)
            }
        };
        self.at = self.at.saturating_add(1);
        Some(item)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining = match self.slice {
            EditsSlice::Compact { edges, .. } => edges.len().saturating_sub(self.at),
            EditsSlice::Flat(edits) => edits.len().saturating_sub(self.at),
        };
        (remaining, Some(remaining))
    }
}

impl ExactSizeIterator for EditsIter<'_> {}

/// The seam (rule 78): how a request keeps its writes to the reverse index. Each instantiation
/// gives the same answers to the same writes (readers_sim.rs).
pub trait ReaderIndex<'a> {
    /// An empty index over `alloc`. `plant` is the simulation's: [`Plant::LastReaderDropped`]
    /// is [`Paired`]'s planted bug, and nothing else here reads it.
    fn new_in(alloc: SharedAlloc<'a>, plant: Plant) -> Self
    where
        Self: Sized;

    /// Room for a batch of known membership changes. A replacement with an unknown
    /// difference grows the column only as it emits changes.
    fn reserve(&mut self, writes: usize);

    /// `reader`'s row reads `id` from now on (`true`) or no longer (`false`): the newest write of
    /// a pair wins.
    fn write(&mut self, id: CellId, reader: Name, reads: bool);

    /// Batch version of [`Self::write`] for one `reader` across `cells`, allowing implementations
    /// to intern `reader` once and reuse consecutive `id.of` lookups.
    fn write_reader_batch(&mut self, reader: Name, cells: &[CellId], reads: bool) {
        self.reserve(cells.len());
        for &id in cells {
            self.write(id, reader, reads);
        }
    }

    /// This request's writes of `id`'s readers into `out` (cleared first): each reader once,
    /// with its newest write, ascending by name. May sort what was written since the last
    /// question (`&mut`): the one sort a phase's writes get.
    fn edits_of(&mut self, id: CellId, out: &mut SVec<'a, (Name, bool)>);

    /// Every write of the request, newest per pair, sorted by cell then reader.
    fn finish(self, alloc: SharedAlloc<'a>) -> ReaderEdits<'a>
    where
        Self: Sized;

    /// What the index holds and has cost so far.
    fn cost(&self) -> IndexCost;
}

/// The engine's reader index: `Name` and `CellId` interned into dense tables, with membership
/// edges held as 8-byte sorted columns `(cell_u32, (reader_u31 << 1) | reads_bit)`.
pub struct Paired<'a> {
    alloc: SharedAlloc<'a>,
    /// Dense interned table of unique `Name`s (both readers and cell definers).
    names: SVec<'a, Name>,
    name_map: Map<NameKey, u32, DigestState, SharedAlloc<'a>>,
    /// Dense interned table of unique `CellId`s as `(definer_name_id, cell)` (20 bytes each).
    cells: SVec<'a, CompactCell>,
    cell_map: Map<CompactCell, u32, DigestState, SharedAlloc<'a>>,
    /// Sealed runs, oldest first: each sorted strictly by `(cell, reader)`.
    runs: SVec<'a, SVec<'a, CompactEdge>>,
    /// Unsealed writes since the last seal; released after big seals.
    tail: SVec<'a, TailEdge>,
    /// A question's scratch, kept across questions: `(reader_id, age, reads)`.
    scratch: SVec<'a, (u32, u64, bool)>,
    allocations: u64,
    seals: u32,
    writes: u64,
    plant: Plant,
}

impl<'a> Paired<'a> {
    fn intern_name(&mut self, name: Name) -> u32 {
        let key = NameKey(name);
        if let Some(&id) = self.name_map.get(&key) {
            return id;
        }
        let id = u32::try_from(self.names.len()).unwrap_or(MAX_READER_ID);
        let had_vec = self.names.capacity();
        self.names.push(name);
        self.allocations += u64::from(self.names.capacity() != had_vec);
        let had_map = self.name_map.capacity();
        self.name_map.insert(key, id);
        self.allocations += u64::from(self.name_map.capacity() != had_map);
        id
    }

    fn intern_cell(&mut self, id: CellId) -> u32 {
        let of = self.intern_name(id.of);
        let key = CompactCell { of, cell: id.cell };
        if let Some(&cid) = self.cell_map.get(&key) {
            return cid;
        }
        let cid = u32::try_from(self.cells.len()).unwrap_or(u32::MAX);
        let had_vec = self.cells.capacity();
        self.cells.push(key);
        self.allocations += u64::from(self.cells.capacity() != had_vec);
        let had_map = self.cell_map.capacity();
        self.cell_map.insert(key, cid);
        self.allocations += u64::from(self.cell_map.capacity() != had_map);
        cid
    }

    fn lookup_cell(&self, id: CellId) -> Option<u32> {
        let &of = self.name_map.get(&NameKey(id.of))?;
        self.cell_map.get(&CompactCell { of, cell: id.cell }).copied()
    }

    fn seal(&mut self) {
        if self.tail.is_empty() {
            return;
        }
        self.seals = self.seals.saturating_add(1);
        // Sort the 12-byte `(u32, u32, u32)` tail in place (`blaze_sort::sort`, zero allocation)
        // so sealing never commits transient radix-sort scratch into the long-lived `self.alloc`
        // (`RequestMem` / `Tag::Api`).
        blaze_sort::sort(&mut self.tail);
        let unique = 1 + self
            .tail
            .windows(2)
            .filter(|pair| pair.first().map(|&e| tail_pair_key(e)) != pair.get(1).map(|&e| tail_pair_key(e)))
            .count();
        let mut run: SVec<'a, CompactEdge> = Vec::with_capacity_in(unique, self.alloc);
        self.allocations += 1;
        for group in self.tail.chunk_by(|&a, &b| tail_pair_key(a) == tail_pair_key(b)) {
            if let Some(&newest) = group.last() {
                run.push(tail_into_compact(newest));
            }
        }
        self.tail.clear();
        if self.tail.capacity().saturating_mul(size_of::<TailEdge>()) > TAIL_RETAIN_BYTES {
            self.tail = Vec::new_in(self.alloc);
        }
        let had = self.runs.capacity();
        self.runs.push(run);
        self.allocations += u64::from(self.runs.capacity() != had);
        while self.runs.len() >= 2 {
            let n = self.runs.len();
            let older_len = self.runs.get(n - 2).map_or(0, Vec::len);
            let newer_len = self.runs.get(n - 1).map_or(0, Vec::len);
            if older_len > newer_len.saturating_mul(2) {
                break;
            }
            let (Some(newer), Some(older)) = (self.runs.pop(), self.runs.pop()) else {
                break;
            };
            let both = merge_compact_runs(&older, &newer, self.alloc);
            self.allocations += 1;
            self.runs.push(both);
        }
    }
    /// [`ReaderIndex::finish`] using a separate transient `scratch` allocator (such as a local
    /// `Frame`) for the temporary order/rank maps and LSD radix-sort buffers so none of them
    /// commit pages into the long-lived output allocator `alloc`.
    pub fn finish_in(self, alloc: SharedAlloc<'a>, scratch: Alloc<'_>) -> ReaderEdits<'a> {
        self.finish_with(alloc, Some(scratch))
    }

    fn finish_with(mut self, alloc: SharedAlloc<'a>, scratch: Option<Alloc<'_>>) -> ReaderEdits<'a> {
        self.seal();
        let Paired { names, name_map, mut cells, cell_map, mut runs, tail, scratch: query_scratch, .. } = self;
        drop(name_map);
        drop(cell_map);
        drop(tail);
        drop(query_scratch);
        while runs.len() >= 2 {
            let (Some(newer), Some(older)) = (runs.pop(), runs.pop()) else {
                break;
            };
            let both = merge_compact_runs(&older, &newer, alloc);
            runs.push(both);
        }
        let Some(mut merged) = runs.pop() else {
            return ReaderEdits::new_in(alloc);
        };
        drop(runs);
        if merged.is_empty() {
            return ReaderEdits::new_in(alloc);
        }

        let tmp: Alloc<'_> = match scratch {
            Some(s) => s,
            None => Alloc::from(alloc),
        };
        // Compute canonical ascending `Name` and `CellId` ranks so we remap and sort the 8-byte
        // `CompactEdge` column in place without materializing 83-byte tuples. Allocate exact-sized
        // outputs (`sorted_names`, `sorted_cells`) before transient rank/order tables so LIFO
        // uncarving reclaims transient buffers cleanly even when `tmp == alloc`.
        let mut sorted_names: SVec<'a, Name> = Vec::with_capacity_in(names.len(), alloc);
        let mut name_rank: Vec<u32, Alloc<'_>> = Vec::from_elem_in(0u32, names.len(), tmp);
        let mut name_order: Vec<u32, Alloc<'_>> = Vec::with_capacity_in(names.len(), tmp);
        for i in 0..names.len() {
            name_order.push(u32::try_from(i).unwrap_or(u32::MAX));
        }
        name_order.sort_unstable_by(|&a, &b| {
            let na = names.get(usize::try_from(a).unwrap_or(usize::MAX));
            let nb = names.get(usize::try_from(b).unwrap_or(usize::MAX));
            na.cmp(&nb)
        });
        for (rank, &id) in name_order.iter().enumerate() {
            let idx = usize::try_from(id).unwrap_or(usize::MAX);
            if let Some(&name) = names.get(idx) {
                sorted_names.push(name);
            }
            if let Some(slot) = name_rank.get_mut(idx) {
                *slot = u32::try_from(rank).unwrap_or(MAX_READER_ID);
            }
        }
        drop(name_order);
        drop(names);

        // Remap each cell's owner to its canonical `name_rank` once, then sort `cell_order` by
        // `(of, cell)` using LSD radix partitioning only when a separate `scratch` allocator is
        // supplied (otherwise in-place comparison sort avoids committing sort scratch in `alloc`).
        for cc in cells.iter_mut() {
            cc.of = name_rank.get(usize::try_from(cc.of).unwrap_or(usize::MAX)).copied().unwrap_or(0);
        }
        let mut sorted_cells: SVec<'a, CompactCell> = Vec::with_capacity_in(cells.len(), alloc);
        let mut cell_rank: Vec<u32, Alloc<'_>> = Vec::from_elem_in(0u32, cells.len(), tmp);
        let mut cell_order: Vec<u32, Alloc<'_>> = Vec::with_capacity_in(cells.len(), tmp);
        for i in 0..cells.len() {
            cell_order.push(u32::try_from(i).unwrap_or(u32::MAX));
        }
        if let Some(radix_scratch) = scratch {
            let sorted = blaze_sort::sort_by_key_in(radix_scratch, &mut cell_order, |&id| {
                cells.get(usize::try_from(id).unwrap_or(usize::MAX)).map_or(0, |cc| cc.of)
            });
            assert!(sorted.is_ok(), "blaze_engine::readers::Paired::finish (cell_order): {sorted:?}");
            let mut start = 0usize;
            while let Some(&first_id) = cell_order.get(start) {
                let group_of = cells.get(usize::try_from(first_id).unwrap_or(usize::MAX)).map_or(0, |cc| cc.of);
                let mut end = start + 1;
                while let Some(&next_id) = cell_order.get(end)
                    && cells.get(usize::try_from(next_id).unwrap_or(usize::MAX)).map_or(0, |cc| cc.of) == group_of
                {
                    end += 1;
                }
                if end - start > 1
                    && let Some(group) = cell_order.get_mut(start..end)
                {
                    group.sort_unstable_by_key(|&id| cells.get(usize::try_from(id).unwrap_or(usize::MAX)).map(|cc| cc.cell));
                }
                start = end;
            }
        } else {
            cell_order.sort_unstable_by(|&a, &b| {
                let ca = cells.get(usize::try_from(a).unwrap_or(usize::MAX)).map(|cc| (cc.of, cc.cell));
                let cb = cells.get(usize::try_from(b).unwrap_or(usize::MAX)).map(|cc| (cc.of, cc.cell));
                ca.cmp(&cb)
            });
        }
        for (rank, &id) in cell_order.iter().enumerate() {
            let idx = usize::try_from(id).unwrap_or(usize::MAX);
            if let Some(&cc) = cells.get(idx) {
                sorted_cells.push(cc);
            }
            if let Some(slot) = cell_rank.get_mut(idx) {
                *slot = u32::try_from(rank).unwrap_or(u32::MAX);
            }
        }
        drop(cell_order);
        drop(cells);

        for edge in merged.iter_mut() {
            let cr = cell_rank.get(usize::try_from(edge_cell(*edge)).unwrap_or(usize::MAX)).copied().unwrap_or(0);
            let nr = name_rank.get(usize::try_from(edge_reader(*edge)).unwrap_or(usize::MAX)).copied().unwrap_or(0);
            *edge = edge_pack(cr, nr, edge_reads(*edge));
        }
        drop(cell_rank);
        drop(name_rank);
        if let Some(radix_scratch) = scratch {
            // LSD radix sort on 8-byte `u64` keys in the transient `scratch` allocator.
            let sorted = blaze_sort::sort_in(radix_scratch, &mut merged);
            assert!(sorted.is_ok(), "blaze_engine::readers::Paired::finish (merged): {sorted:?}");
        } else {
            // In-place sort on 8-byte `u64` keys: zero transient allocation into `alloc` (`RequestMem`).
            blaze_sort::sort(&mut merged);
        }

        ReaderEdits {
            repr: EditsRepr::Compact {
                edges: merged,
                cells: sorted_cells,
                names: sorted_names,
            },
        }
    }
}

fn merge_compact_runs<'a>(older: &[CompactEdge], newer: &[CompactEdge], alloc: SharedAlloc<'a>) -> SVec<'a, CompactEdge> {
    let mut out: SVec<'a, CompactEdge> = Vec::with_capacity_in(older.len().saturating_add(newer.len()), alloc);
    let (mut i, mut j) = (0usize, 0usize);
    while let (Some(&a), Some(&b)) = (older.get(i), newer.get(j)) {
        match edge_pair_key(a).cmp(&edge_pair_key(b)) {
            Ordering::Less => {
                out.push(a);
                i += 1;
            }
            Ordering::Greater => {
                out.push(b);
                j += 1;
            }
            Ordering::Equal => {
                out.push(b);
                i += 1;
                j += 1;
            }
        }
    }
    if let Some(rest) = older.get(i..) {
        out.extend_from_slice(rest);
    }
    if let Some(rest) = newer.get(j..) {
        out.extend_from_slice(rest);
    }
    out
}

impl<'a> ReaderIndex<'a> for Paired<'a> {
    fn new_in(alloc: SharedAlloc<'a>, plant: Plant) -> Paired<'a> {
        Paired {
            alloc,
            names: Vec::new_in(alloc),
            name_map: Map::new(MapOpts { hasher: DigestState, alloc, capacity: None }),
            cells: Vec::new_in(alloc),
            cell_map: Map::new(MapOpts { hasher: DigestState, alloc, capacity: None }),
            runs: Vec::new_in(alloc),
            tail: Vec::new_in(alloc),
            scratch: Vec::new_in(alloc),
            allocations: 0,
            seals: 0,
            writes: 0,
            plant,
        }
    }

    fn reserve(&mut self, writes: usize) {
        let cap = usize::try_from(u32::MAX).unwrap_or(usize::MAX);
        let want = writes.min(cap.saturating_sub(self.tail.len()));
        let had = self.tail.capacity();
        self.tail.reserve(want);
        self.allocations += u64::from(self.tail.capacity() != had);
        // Pre-size dense interners once on large batches so phase 0 does not double repeatedly.
        if writes >= 512 && self.names.is_empty() && self.cells.is_empty() {
            let est_names = (writes / 64).clamp(64, 4_096);
            let est_cells = (writes / 4).clamp(256, 65_536);
            let h1 = self.names.capacity();
            self.names.reserve(est_names);
            self.allocations += u64::from(self.names.capacity() != h1);
            let h2 = self.name_map.capacity();
            self.name_map.reserve(est_names);
            self.allocations += u64::from(self.name_map.capacity() != h2);
            let h3 = self.cells.capacity();
            self.cells.reserve(est_cells);
            self.allocations += u64::from(self.cells.capacity() != h3);
            let h4 = self.cell_map.capacity();
            self.cell_map.reserve(est_cells);
            self.allocations += u64::from(self.cell_map.capacity() != h4);
        }
    }

    fn write(&mut self, id: CellId, reader: Name, reads: bool) {
        let cap = usize::try_from(u32::MAX).unwrap_or(usize::MAX);
        if self.tail.len() >= cap {
            self.seal();
        }
        let cell = self.intern_cell(id);
        let reader_id = self.intern_name(reader);
        let place = u32::try_from(self.tail.len()).unwrap_or(u32::MAX);
        let had = self.tail.capacity();
        self.tail.push(tail_pack(cell, reader_id, reads, place));
        self.allocations += u64::from(self.tail.capacity() != had);
        self.writes += 1;
    }

    fn write_reader_batch(&mut self, reader: Name, cells: &[CellId], reads: bool) {
        if cells.is_empty() {
            return;
        }
        self.reserve(cells.len());
        let cap = usize::try_from(u32::MAX).unwrap_or(usize::MAX);
        let reader_id = self.intern_name(reader);
        let mut last_of: Option<(Name, u32)> = None;
        for &id in cells {
            if self.tail.len() >= cap {
                self.seal();
            }
            let of = match last_of {
                Some((prev_name, prev_id)) if prev_name == id.of => prev_id,
                _ => {
                    let interned = self.intern_name(id.of);
                    last_of = Some((id.of, interned));
                    interned
                }
            };
            let key = CompactCell { of, cell: id.cell };
            let cell = if let Some(&cid) = self.cell_map.get(&key) {
                cid
            } else {
                let cid = u32::try_from(self.cells.len()).unwrap_or(u32::MAX);
                let had_vec = self.cells.capacity();
                self.cells.push(key);
                self.allocations += u64::from(self.cells.capacity() != had_vec);
                let had_map = self.cell_map.capacity();
                self.cell_map.insert(key, cid);
                self.allocations += u64::from(self.cell_map.capacity() != had_map);
                cid
            };
            let place = u32::try_from(self.tail.len()).unwrap_or(u32::MAX);
            let had = self.tail.capacity();
            self.tail.push(tail_pack(cell, reader_id, reads, place));
            self.allocations += u64::from(self.tail.capacity() != had);
            self.writes += 1;
        }
    }

    fn edits_of(&mut self, id: CellId, out: &mut SVec<'a, (Name, bool)>) {
        out.clear();
        let Some(cell_id) = self.lookup_cell(id) else {
            return;
        };
        self.seal();
        let Paired { names, runs, scratch, allocations, plant, .. } = self;
        scratch.clear();
        let had = scratch.capacity();
        for (age, run) in (0u64..).zip(runs.iter()) {
            let from = run.partition_point(|&edge| edge_cell(edge) < cell_id);
            for &edge in run.get(from..).unwrap_or(&[]) {
                if edge_cell(edge) != cell_id {
                    break;
                }
                scratch.push((edge_reader(edge), age, edge_reads(edge)));
            }
        }
        *allocations += u64::from(scratch.capacity() != had);
        // Within a reader id, the newest write last.
        scratch.sort_unstable_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)));
        for group in scratch.chunk_by(|a, b| a.0 == b.0) {
            if let Some(&(reader_id, _, reads)) = group.last()
                && let Some(&reader) = names.get(usize::try_from(reader_id).unwrap_or(usize::MAX))
            {
                out.push((reader, reads));
            }
        }
        // Preserve exact ascending `Name` order (Rule 25).
        out.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        if *plant == Plant::LastReaderDropped
            && let Some(at) = out.iter().rposition(|(_, reads)| *reads)
        {
            // The planted bug: the cell's last reader is lost.
            let _lost = out.remove_shift(at);
        }
    }

    fn finish(self, alloc: SharedAlloc<'a>) -> ReaderEdits<'a> {
        self.finish_with(alloc, None)
    }

    fn cost(&self) -> IndexCost {
        let edges: usize = self.runs.iter().map(Vec::len).sum::<usize>().saturating_add(self.tail.len());
        let runs_bytes: usize = self
            .runs
            .iter()
            .map(|run| run.capacity().saturating_mul(size_of::<CompactEdge>()))
            .sum::<usize>()
            .saturating_add(self.runs.capacity().saturating_mul(size_of::<SVec<'a, CompactEdge>>()))
            .saturating_add(self.tail.capacity().saturating_mul(size_of::<TailEdge>()));
        let intern_bytes: usize = self
            .names
            .capacity()
            .saturating_mul(size_of::<Name>())
            .saturating_add(self.cells.capacity().saturating_mul(size_of::<CompactCell>()))
            .saturating_add(self.name_map.capacity().saturating_mul(size_of::<(NameKey, u32)>() + 1))
            .saturating_add(self.cell_map.capacity().saturating_mul(size_of::<(CompactCell, u32)>() + 1));
        let scratch_bytes = self.scratch.capacity().saturating_mul(size_of::<(u32, u64, bool)>());
        let total_bytes = runs_bytes.saturating_add(intern_bytes).saturating_add(scratch_bytes);
        IndexCost {
            writes: self.writes,
            edges: u64::try_from(edges).unwrap_or(u64::MAX),
            bytes: u64::try_from(total_bytes).unwrap_or(u64::MAX),
            allocations: self.allocations,
            phase_allocations_max: 0,
            runs: u32::try_from(self.runs.len()).unwrap_or(u32::MAX),
            seals: self.seals,
            exact: true,
        }
    }
}

/// The index as it was before the columns (the module's doc): each cell's readers this request
/// added (`true`) or dropped (`false`), a map a cell.
pub struct Mapped<'a> {
    alloc: SharedAlloc<'a>,
    writes: u64,
    readers: SMap<'a, CellId, SMap<'a, Name, bool>>,
}

/// Entries a blaze-own B-tree node holds at most (btree.rs `CAPACITY`, `2 * B - 1` with `B = 8`):
/// a map of `n` entries holds at least `ceil(n / NODE)` nodes.
const NODE: u64 = 15;

impl<'a> ReaderIndex<'a> for Mapped<'a> {
    fn new_in(alloc: SharedAlloc<'a>, _plant: Plant) -> Mapped<'a> {
        Mapped { alloc, writes: 0, readers: BTreeMap::new_in(alloc) }
    }

    fn reserve(&mut self, _writes: usize) {}

    fn write(&mut self, id: CellId, reader: Name, reads: bool) {
        let alloc = self.alloc;
        self.readers.entry(id).or_insert_with(|| BTreeMap::new_in(alloc)).insert(reader, reads);
        self.writes += 1;
    }

    fn edits_of(&mut self, id: CellId, out: &mut SVec<'a, (Name, bool)>) {
        out.clear();
        if let Some(delta) = self.readers.get(&id) {
            for (reader, reads) in delta.iter() {
                out.push((*reader, *reads));
            }
        }
    }

    fn finish(self, alloc: SharedAlloc<'a>) -> ReaderEdits<'a> {
        let count: usize = self.readers.values().map(|delta| delta.len()).sum();
        let mut edits: SVec<'a, ((CellId, Name), bool)> = Vec::with_capacity_in(count, alloc);
        for (id, delta) in self.readers.iter() {
            for (reader, reads) in delta.iter() {
                edits.push(((*id, *reader), *reads));
            }
        }
        ReaderEdits::from_sorted_flat(edits)
    }

    fn cost(&self) -> IndexCost {
        let cells = self.readers.len() as u64;
        let mut edges = 0u64;
        let mut nodes = cells.div_ceil(NODE);
        for delta in self.readers.values() {
            let n = delta.len() as u64;
            edges += n;
            nodes += n.div_ceil(NODE).max(1);
        }
        let bytes = edges * size_of::<(Name, bool)>() as u64 + cells * size_of::<(CellId, SMap<'a, Name, bool>)>() as u64;
        IndexCost { writes: self.writes, edges, bytes, allocations: nodes, phase_allocations_max: 0, runs: 0, seals: 0, exact: false }
    }
}

#[cfg(test)]
mod compact_reader_edits_tests {
    use super::*;
    use blaze_id::ContentId;

    fn mk_name(kind: Kind, n: u32) -> Name {
        Name::new(kind, ContentId::of("compact reader edits name", &n.to_le_bytes()))
    }

    #[test]
    fn repeated_prefixes_and_late_subject_words_reach_the_name_hash() {
        let hash = |bytes| NameKey(Name::new(Kind::BodyCheck, ContentId(bytes))).digest_word();
        let zero = hash([0; 32]);
        assert_ne!(hash([1; 32]), zero);
        for index in [0, 8, 16, 24] {
            let mut bytes = [0; 32];
            bytes[index] = 1;
            assert_ne!(hash(bytes), zero);
        }
    }

    #[test]
    fn radix_reader_order_matches_derived_order_across_kinds() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut pairs = Vec::new_in(alloc);
        for kind in Kind::ALL.into_iter().rev() {
            for i in (0..64).rev() {
                let id = mk_cell(kind, i / 8, i / 2);
                pairs.push((id, mk_name(Kind::BodyCheck, i)));
            }
        }
        let mut expected = pairs.clone();
        expected.sort_unstable();
        canonicalize(&mut pairs, alloc, |&(id, reader)| (name_order(id.of), id.cell.0, name_order(reader)));
        assert_eq!(pairs.as_slice(), expected.as_slice());
    }

    #[test]
    fn merge_readers_matches_every_four_reader_membership_and_edit() {
        let alloc = blaze_own::testing::heap().shared();
        let mut names = [0, 1, 2, 3].map(|n| mk_name(Kind::BodyCheck, n));
        names.sort_unstable();
        let mut base = Vec::new_in(alloc);
        let mut edits = Vec::new_in(alloc);
        let mut expected = Vec::new_in(alloc);
        for bits in 0u32..16 {
            for mut writes in 0u32..81 {
                base.clear();
                edits.clear();
                expected.clear();
                for (i, &name) in names.iter().enumerate() {
                    let present = bits & (1 << i) != 0;
                    if present {
                        base.push(name);
                    }
                    let edit = writes % 3;
                    writes /= 3;
                    if edit != 0 {
                        edits.push((name, edit == 2));
                    }
                    if edit == 2 || (edit == 0 && present) {
                        expected.push(name);
                    }
                }
                merge_readers(&mut base, edits.iter().copied(), Vec::resize);
                assert_eq!(base.as_slice(), expected.as_slice());
            }
        }
    }

    fn mk_cell(kind: Kind, owner: u32, tag: u32) -> CellId {
        let mut bytes = [0u8; 16];
        bytes[..4].copy_from_slice(&tag.to_le_bytes());
        CellId { of: mk_name(kind, owner), cell: Cell(bytes) }
    }

    fn collect_via_iter<'a>(
        edits: &ReaderEdits<'_>,
        alloc: SharedAlloc<'a>,
    ) -> Vec<((CellId, Name), bool), SharedAlloc<'a>> {
        let mut out = Vec::new_in(alloc);
        for (id, delta) in edits.iter() {
            for (reader, reads) in delta.iter() {
                out.push(((id, reader), reads));
            }
        }
        out
    }

    #[test]
    fn compact_finish_memory_footprint_and_oracle_equivalence() {
        let alloc = blaze_own::testing::heap().shared();
        let mut paired = Paired::new_in(alloc, Plant::None);
        let mut mapped = Mapped::new_in(alloc, Plant::None);
        let mut oracle: SMap<'_, (CellId, Name), bool> = SMap::new_in(alloc);

        // 10,000 edges across 100 unique cells and 100 unique reader names, with overwrites
        // and deletions (`reads = false`).
        for c in 0..100u32 {
            let kind = if c % 3 == 0 { Kind::Signature } else { Kind::Given };
            let cid = mk_cell(kind, c % 25, c);
            for r in 0..100u32 {
                let reader = mk_name(Kind::BodyCheck, r);
                let reads = (c + r) % 5 != 0;
                paired.write(cid, reader, reads);
                mapped.write(cid, reader, reads);
                oracle.insert((cid, reader), reads);
            }
        }
        // Overwrite a subset to exercise newest-wins and seal transitions.
        let mut scratch = Vec::new_in(alloc);
        paired.edits_of(mk_cell(Kind::Signature, 0, 0), &mut scratch);
        for i in 0..50u32 {
            let cid = mk_cell(if i % 3 == 0 { Kind::Signature } else { Kind::Given }, i % 25, i);
            let reader = mk_name(Kind::BodyCheck, (i * 7) % 100);
            let reads = i % 2 == 0;
            paired.write(cid, reader, reads);
            mapped.write(cid, reader, reads);
            oracle.insert((cid, reader), reads);
        }

        let compact = paired.finish(alloc);
        let flat = mapped.finish(alloc);
        let mut expected = Vec::new_in(alloc);
        expected.extend(oracle.iter().map(|(&k, &v)| (k, v)));
        expected.sort_unstable_by_key(|&(k, _)| k);

        assert_eq!(compact.len(), 10_000);
        assert!(!compact.is_empty());
        assert_eq!(compact.len(), flat.len());
        assert_eq!(compact.len(), expected.len());

        // Strict memory bound: O(edges * 8 + cells * 20 + names * 33), far below 83 B/edge flat floor.
        let bytes_per_edge = compact.byte_size() / compact.len();
        assert!(
            bytes_per_edge <= 16,
            "compact ReaderEdits must stay <= 16 B/edge (got {bytes_per_edge} B/edge, {} bytes for {} edges; flat is {} B/edge)",
            compact.byte_size(),
            compact.len(),
            flat.byte_size() / flat.len(),
        );
        assert!(compact.byte_size() * 5 < flat.byte_size(), "compact ({}) must be >5x smaller than flat ({})", compact.byte_size(), flat.byte_size());

        // Exact ordering & element equivalence via iter(), pairs(), and get(i).
        assert_eq!(collect_via_iter(&compact, alloc).as_slice(), expected.as_slice());
        assert_eq!(collect_via_iter(&flat, alloc).as_slice(), expected.as_slice());
        assert!(compact.pairs().eq(expected.iter().copied()));
        for (i, &want) in expected.iter().enumerate() {
            assert_eq!(compact.get(i), Some(want));
            assert_eq!(flat.get(i), Some(want));
        }
        assert_eq!(compact.get(expected.len()), None);

        // Point lookups (`edits_of`, `Edits::get`, `any_removed_of`).
        assert!(compact.any_removed_of(Kind::Signature));
        assert!(compact.any_removed_of(Kind::Given));
        assert!(!compact.any_removed_of(Kind::Units));
        assert_eq!(compact.any_removed_of(Kind::Signature), flat.any_removed_of(Kind::Signature));
        assert_eq!(compact.any_removed_of(Kind::Units), flat.any_removed_of(Kind::Units));

        let present = mk_cell(Kind::Signature, 0, 0);
        let absent = mk_cell(Kind::Units, 999, 999);
        assert!(compact.edits_of(absent).is_none());
        assert!(flat.edits_of(absent).is_none());
        let dc = compact.edits_of(present).expect("present cell in compact");
        let df = flat.edits_of(present).expect("present cell in flat");
        assert_eq!(dc.len(), df.len());
        assert!(dc.iter().eq(df.iter()));
        for r in 0..100u32 {
            let reader = mk_name(Kind::BodyCheck, r);
            assert_eq!(dc.get(&reader), df.get(&reader));
            assert_eq!(dc.get(&reader), oracle.get(&(present, reader)).copied());
        }
        assert_eq!(dc.get(&mk_name(Kind::Units, 999)), None);
    }

    #[test]
    fn compact_empty_single_retain_and_merge_equivalence() {
        let alloc = blaze_own::testing::heap().shared();

        // Empty index.
        let empty_p = Paired::new_in(alloc, Plant::None).finish(alloc);
        let empty_m = Mapped::new_in(alloc, Plant::None).finish(alloc);
        assert!(empty_p.is_empty() && empty_m.is_empty());
        assert_eq!(empty_p.len(), 0);
        assert_eq!(empty_p.get(0), None);
        assert!(empty_p.iter().next().is_none());
        assert!(!empty_p.any_removed_of(Kind::Given));

        // Single-edge index (both `true` and `false`).
        let c0 = mk_cell(Kind::Given, 1, 1);
        let r0 = mk_name(Kind::BodyCheck, 1);
        let mut p1 = Paired::new_in(alloc, Plant::None);
        p1.write(c0, r0, true);
        p1.write(c0, r0, false);
        let mut single = p1.finish(alloc);
        assert_eq!(single.len(), 1);
        assert_eq!(single.get(0), Some(((c0, r0), false)));
        assert!(single.any_removed_of(Kind::Given));
        single.retain_added();
        assert!(single.is_empty());
        assert!(!single.any_removed_of(Kind::Given));
        assert!(single.edits_of(c0).is_none());

        // `try_retain` and `merge_newer` across Compact + Compact and Compact + Flat.
        let c1 = mk_cell(Kind::Signature, 2, 2);
        let c2 = mk_cell(Kind::Given, 3, 3);
        let r1 = mk_name(Kind::BodyCheck, 10);
        let r2 = mk_name(Kind::BodyCheck, 20);

        let mut p_old = Paired::new_in(alloc, Plant::None);
        p_old.write(c0, r0, true);
        p_old.write(c1, r1, true);
        p_old.write(c1, r2, false);
        let mut old_c = p_old.finish(alloc);

        let mut m_old = Mapped::new_in(alloc, Plant::None);
        m_old.write(c0, r0, true);
        m_old.write(c1, r1, true);
        m_old.write(c1, r2, false);
        let mut old_f = m_old.finish(alloc);

        let filter = |id: CellId, reader: Name, _added: bool| -> Result<bool, ()> { Ok(!(id == c1 && reader == r1)) };
        old_c.try_retain(filter).expect("retain compact");
        old_f.try_retain(filter).expect("retain flat");
        assert!(old_c.pairs().eq(old_f.pairs()));

        let mut p_new = Paired::new_in(alloc, Plant::None);
        p_new.write(c0, r0, false);
        p_new.write(c2, r2, true);
        let new_c = p_new.finish(alloc);

        let mut m_new = Mapped::new_in(alloc, Plant::None);
        m_new.write(c0, r0, false);
        m_new.write(c2, r2, true);
        let new_f = m_new.finish(alloc);

        let merged_cc = ReaderEdits::merge_newer(old_c, new_c, alloc);
        let merged_ff = ReaderEdits::merge_newer(old_f, new_f, alloc);
        assert!(merged_cc.pairs().eq(merged_ff.pairs()));
        assert_eq!(merged_cc.len(), 3);
        assert_eq!(merged_cc.edits_of(c0).and_then(|d| d.get(&r0)), Some(false));
        assert_eq!(merged_cc.edits_of(c1).and_then(|d| d.get(&r2)), Some(false));
        assert_eq!(merged_cc.edits_of(c2).and_then(|d| d.get(&r2)), Some(true));

        // Compact + Flat merge keeps compact representation.
        let single_flat = ReaderEdits::from_single(c2, r0, true, alloc);
        let merged_cf = ReaderEdits::merge_newer(merged_cc, single_flat, alloc);
        assert_eq!(merged_cf.len(), 4);
        assert_eq!(merged_cf.edits_of(c2).and_then(|d| d.get(&r0)), Some(true));
        assert_eq!(merged_cf.edits_of(c2).and_then(|d| d.get(&r2)), Some(true));
    }

    fn tail_unpack(edge: TailEdge) -> (u32, u32, u32, bool) {
        let cell = edge.0;
        let reader = edge.1 >> 1;
        let place = ((edge.1 & 1) << 31) | (edge.2 >> 1);
        let reads = (edge.2 & 1) != 0;
        (cell, reader, place, reads)
    }

    #[test]
    fn radix_sort_tail_and_compact_edge_boundary_and_equivalence() {
        let alloc = blaze_own::testing::heap().shared();
        let cells = [0u32, 1, 255, 256, 65_535, 65_536, u32::MAX - 1, u32::MAX];
        let readers = [0u32, 1, 127, 128, 0x3FFF_FFFF, MAX_READER_ID - 1, MAX_READER_ID];
        let places = [0u32, 1, 0x7FFF_FFFE, 0x7FFF_FFFF, 0x8000_0000, u32::MAX - 1, u32::MAX];

        // 1. Exact round-trip and boundary ordering for `TailEdge` and `CompactEdge`.
        let mut raw_tail: SVec<'_, (u32, u32, u32, bool)> = Vec::new_in(alloc);
        let mut packed_tail: SVec<'_, TailEdge> = Vec::new_in(alloc);
        let mut raw_compact: SVec<'_, (u32, u32, bool)> = Vec::new_in(alloc);
        let mut packed_compact: SVec<'_, CompactEdge> = Vec::new_in(alloc);

        // Push in scrambled order plus >= 8,192 synthetic records to force the LSD radix kernel.
        for &c in cells.iter().rev() {
            for &r in readers.iter().rev() {
                for &p in places.iter().rev() {
                    for reads in [true, false] {
                        let t = tail_pack(c, r, reads, p);
                        assert_eq!(tail_unpack(t), (c, r, p, reads));
                        let ce = tail_into_compact(t);
                        assert_eq!((edge_cell(ce), edge_reader(ce), edge_reads(ce)), (c, r, reads));
                        assert_eq!(tail_pair_key(t), edge_pair_key(ce));
                        raw_tail.push((c, r, p, reads));
                        packed_tail.push(t);
                    }
                }
                for reads in [true, false] {
                    raw_compact.push((c, r, reads));
                    packed_compact.push(edge_pack(c, r, reads));
                }
            }
        }
        for i in 0..8_192u32 {
            let c = i.wrapping_mul(2_654_435_761);
            let r = i.wrapping_mul(1_597_334_677) & MAX_READER_ID;
            let p = i.wrapping_mul(2_246_822_519);
            let reads = (i & 1) != 0;
            raw_tail.push((c, r, p, reads));
            packed_tail.push(tail_pack(c, r, reads, p));
            raw_compact.push((c, r, reads));
            packed_compact.push(edge_pack(c, r, reads));
        }

        raw_tail.sort_unstable();
        blaze_sort::sort_in(Alloc::from(alloc), &mut packed_tail).expect("tail radix sort");
        assert_eq!(packed_tail.len(), raw_tail.len());
        for (&got, &want) in packed_tail.iter().zip(raw_tail.iter()) {
            assert_eq!(tail_unpack(got), want);
        }

        raw_compact.sort_unstable();
        blaze_sort::sort_in(Alloc::from(alloc), &mut packed_compact).expect("compact radix sort");
        assert_eq!(packed_compact.len(), raw_compact.len());
        for (&got, &want) in packed_compact.iter().zip(raw_compact.iter()) {
            assert_eq!((edge_cell(got), edge_reader(got), edge_reads(got)), want);
        }
    }

    #[test]
    fn paired_seal_and_finish_radix_matches_reference_csr() {
        let alloc = blaze_own::testing::heap().shared();
        let mut paired = Paired::new_in(alloc, Plant::None);
        let mut mapped = Mapped::new_in(alloc, Plant::None);
        let mut scratch = Vec::new_in(alloc);

        // 12,000 writes (> LSD_FROM * d^2) with multi-cell definers, single-cell definers,
        // duplicate pairs in the same tail with alternating add/remove bits, and multiple seals.
        paired.reserve(12_000);
        for i in 0..12_000u32 {
            let owner = if i % 5 == 0 { 10_000 + i } else { i % 97 };
            let tag = i % 131;
            let kind = match i % 4 {
                0 => Kind::Signature,
                1 => Kind::Given,
                2 => Kind::Code,
                _ => Kind::BodyCheck,
            };
            let cell = mk_cell(kind, owner, tag);
            let reader = mk_name(Kind::BodyCheck, (i.wrapping_mul(37)) % 251);
            let reads = (i % 3) != 0;
            paired.write(cell, reader, reads);
            mapped.write(cell, reader, reads);
            // Duplicate write of the same pair in the same tail with opposite bit (newest must win).
            if i % 11 == 0 {
                paired.write(cell, reader, !reads);
                mapped.write(cell, reader, !reads);
            }
            if i == 5_999 {
                paired.edits_of(cell, &mut scratch);
            }
        }

        let compact = paired.finish(alloc);
        let flat = mapped.finish(alloc);
        assert!(compact.pairs().eq(flat.pairs()), "radix-sorted Paired::finish must match Mapped::finish");

        // Feed both into `Readers` CSR and verify byte-for-byte identical CSR structure.
        let mut csr_compact = crate::engine::Readers::new_in(alloc);
        let mut csr_flat = crate::engine::Readers::new_in(alloc);
        csr_compact.apply_edits(&compact);
        csr_flat.apply_edits(&flat);
        assert_eq!(csr_compact, csr_flat, "CSR built from radix-sorted Paired::finish must match reference");
    }

    #[test]
    fn control_tail_radix_pack_bug_is_caught() {
        use blaze_sim::{Broke, Config as SimConfig, Tape, control};
        use crate::sim::broke_oracle;

        let alloc = blaze_own::testing::heap().shared();
        const MISMATCH: &str = "tail radix order differs from reference";
        control(SimConfig::cases(32), false, true, MISMATCH, |tape: &Tape, drop_place_msb: bool| -> Result<(), Broke> {
            let mut raw: SVec<'_, (u32, u32, u32, bool)> = Vec::new_in(alloc);
            let mut packed: SVec<'_, TailEdge> = Vec::new_in(alloc);
            let n = 16 + tape.below(64, "entries");
            for i in 0..n {
                let c = u32::try_from(tape.below(4, "cell")).unwrap_or(0);
                let r = u32::try_from(tape.below(4, "reader")).unwrap_or(0);
                let p = if tape.coin("high place bit") {
                    0x8000_0000u32 | u32::try_from(i).unwrap_or(0)
                } else {
                    u32::try_from(i).unwrap_or(0)
                };
                let reads = tape.coin("reads");
                raw.push((c, r, p, reads));
                let mut edge = tail_pack(c, r, reads, p);
                if drop_place_msb {
                    // Planted bug: drop bit 31 of `place` from `w1`, breaking ordering across 2^31.
                    edge.1 &= !1;
                }
                packed.push(edge);
            }
            raw.sort_unstable();
            blaze_sort::sort_in(Alloc::from(alloc), &mut packed).expect("radix sort");
            for (&got, &want) in packed.iter().zip(raw.iter()) {
                let got_pair_reads = (got.0, got.1 >> 1, (got.2 & 1) != 0);
                let want_pair_reads = (want.0, want.1, want.3);
                if !(got_pair_reads == want_pair_reads && tail_unpack(got) == want) {
                    return Err(broke_oracle(format_args!("{MISMATCH}: got {:?}, want {:?}", tail_unpack(got), want)));
                }
            }
            Ok(())
        });
    }
}
