//! The reverse index as one request changes it: which rows read a cell (engine.rs invariant 4;
//! overlay.rs shadowing rule 3: the last answer's readers, less those this request dropped, plus
//! those it added). One seam, [`ReaderIndex`], a type parameter of the engine (rule 78), with two
//! strategies held equal decision for decision by readers_sim.rs:
//!
//! - [`Paired`], the engine's: sort bounded batches of writes into paged runs. A question
//!   seals the remaining tail, then finds a cell's readers in `O(log n)` per run.
//! - [`Mapped`], the index as it was: a map of cells, each to its own map of readers. Every cell
//!   read is a map of its own, and every map a node at least: the live-heap log of a 700-crate
//!   workspace 303 s into its Heads stage held 465 MB in 414,531 blocks under `Engine::merge`, the
//!   writes of this map among them, growing with every task merged. Kept as the reference the
//!   differential test drives beside the new one, and as the measure it is held to.
//!
//! # The floor (rule 67)
//!
//! An edge is two ids, the cell and the reader: [`FLOOR_BYTES_PER_EDGE`]. [`Paired`] holds one
//! entry an edge plus its newest-write flag and, in the tail, its place (the sort's scratch); large
//! runs allocate one page at a time.
//! [`IndexCost`] says both, and readers_sim.rs prints the ratios.

use core::cmp::Ordering;
use core::mem::size_of;

use blaze_drive::cells::Cell;
use blaze_drive::key::{Kind, Name};
use blaze_hash::{DigestKey, DigestState, Map, MapOpts, fold_part};
use blaze_own::brand::replace_linear;
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, BTreeMap, DropWith, LinearGuard, SharedAlloc};

use crate::engine::{CellId, Plant, SMap};
use crate::last::{guard_column, try_guarded_column};
use crate::pages::bep7::{opt_u32, sat_usize};
use crate::runs::newest_by;

/// The bytes an edge needs at the least: a cell and a reader, as the engine names them.
pub const FLOOR_BYTES_PER_EDGE: usize = size_of::<(CellId, Name)>();

/// The bytes one interned edge occupies in a sealed run: `cell: u32` plus `(reader << 1) | bit`.
pub const COMPACT_EDGE_BYTES: usize = size_of::<CompactEdge>();

/// Maximum unique interned reader index that fits in 31 bits alongside the `reads` flag bit.
const MAX_READER_ID: u32 = u32::MAX >> 1;

/// A compact index cannot represent a write, its canonical rank, or the scratch needed to sort it.
/// Definers may use the full name space. Only readers share a bit with membership.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReaderIndexOverflow {
    ReaderIdOverflow(u32),
    NameIndexOverflow(usize),
    CellIndexOverflow(usize),
    TailIndexOverflow(usize),
    MissingRank(u32),
    InvalidEdge(usize),
    MissingRun,
    Allocation(blaze_own::AllocFailure),
    SortScratch(blaze_own::AllocFailure),
}

impl core::fmt::Display for ReaderIndexOverflow {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::ReaderIdOverflow(id) => write!(f, "reader id {id} exceeds 31 bits"),
            Self::NameIndexOverflow(i) => write!(f, "reader name index {i} exceeds u32"),
            Self::CellIndexOverflow(i) => write!(f, "reader cell index {i} exceeds u32"),
            Self::TailIndexOverflow(i) => write!(f, "reader tail index {i} exceeds u32"),
            Self::MissingRank(id) => write!(f, "missing reader index remap for {id}"),
            Self::InvalidEdge(at) => write!(f, "invalid compact reader edge at index {at}"),
            Self::MissingRun => f.write_str("nonempty reader index yielded no merged run"),
            Self::Allocation(error) => write!(f, "allocating reader index: {error}"),
            Self::SortScratch(error) => write!(f, "sorting the reader index: {error}"),
        }
    }
}

impl core::error::Error for ReaderIndexOverflow {}

impl From<blaze_own::AllocFailure> for ReaderIndexOverflow {
    fn from(error: blaze_own::AllocFailure) -> Self {
        Self::Allocation(error)
    }
}

fn name_index(i: usize) -> Result<u32, ReaderIndexOverflow> {
    opt_u32(i).ok_or(ReaderIndexOverflow::NameIndexOverflow(i))
}

fn cell_index(i: usize) -> Result<u32, ReaderIndexOverflow> {
    opt_u32(i).ok_or(ReaderIndexOverflow::CellIndexOverflow(i))
}

fn rank_of(map: &[u32], id: u32) -> Result<u32, ReaderIndexOverflow> {
    map.get(sat_usize(id)).copied().ok_or(ReaderIndexOverflow::MissingRank(id))
}

/// Tail buffer capacity retained after a seal (bytes): larger tails are released back to the
/// allocator so a heavy phase does not pin idle scratch for the rest of the request.
const TAIL_RETAIN_BYTES: usize = 64 * 1024;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct NameKey(pub(crate) Name);

impl DigestKey for NameKey {
    #[inline(always)]
    fn digest_word(&self) -> u64 {
        // A crate prefix can be shared. Mix each word before the next XOR
        // so even identical adjacent words cannot cancel each other.
        crate::cell_table::fold_words(u64::from(self.0.kind.wire_byte()), &self.0.subject.0)
    }
}

/// The derived Ord of Name and CellId compares these fixed-width fields in order.
pub(crate) fn name_order(name: Name) -> (u8, [u8; 32]) {
    (name.kind.wire_byte(), name.subject.0)
}

/// Infallible constructors order their columns without requesting radix scratch.
pub(crate) fn canonicalize_in_place<T: Ord>(values: &mut [T]) {
    if values.iter().zip(values.iter().skip(1)).any(|(a, b)| a > b) {
        values.sort_unstable();
    }
}

/// Skip canonical columns and use fixed-width radix passes for large lists.
pub(crate) fn canonicalize<T: Ord, K: blaze_sort::RadixKey>(
    values: &mut [T],
    alloc: Alloc<'_>,
    key: impl Fn(&T) -> K,
) -> Result<(), ReaderIndexOverflow> {
    if values.len() < 1024 {
        canonicalize_in_place(values);
    } else if values.iter().zip(values.iter().skip(1)).any(|(a, b)| a > b) {
        blaze_sort::sort_by_key_in(alloc, values, key).map_err(ReaderIndexOverflow::SortScratch)?;
    }
    Ok(())
}

/// Apply sorted, unique writes to sorted, unique readers. Make room at the
/// front only for additions. The write cursor can never pass unread input.
pub(crate) fn merge_readers(
    base: &mut CapVec<Name>,
    edits: impl Iterator<Item = (Name, bool)> + Clone,
) -> Result<(), blaze_own::AllocFailure> using alloc: Alloc<'_> {
    let mut edits = edits.peekable();
    let Some(&(first, _)) = edits.peek() else { return Ok(()) };
    let extra = edits.clone().filter(|&(_, add)| add).count();
    let len = base.len();
    if extra != 0 {
        // Both counts come from live, non-zero-sized columns. Resize fills
        // the suffix with placeholders, which rotate to the front.
        base.try_resize(len.saturating_add(extra), first)?;
        let shift = extra.min(base.len());
        base.rotate_right(shift);
    }
    let mut read = extra;
    let mut write = 0;
    for (reader, add) in edits {
        while let Some(&old) = base.get(read).filter(|&&name| name < reader) {
            if let Some(slot) = base.get_mut(write) {
                *slot = old;
            }
            write += 1;
            read += 1;
        }
        if base.get(read) == Some(&reader) {
            read += 1;
        }
        if add {
            if let Some(slot) = base.get_mut(write) {
                *slot = reader;
            }
            write += 1;
        }
    }
    if let Some(rest) = base.get_mut(write..) {
        let gap = read.saturating_sub(write).min(rest.len());
        rest.rotate_left(gap);
        let final_len = base.len().saturating_sub(gap);
        base.truncate(final_len);
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct CompactCell {
    of: u32,
    cell: Cell,
}

impl DigestKey for CompactCell {
    #[inline(always)]
    fn digest_word(&self) -> u64 {
        let owner = fold_part(0, u64::from(self.of));
        crate::cell_table::fold_words(owner, &self.cell.0)
    }
}

/// One sealed compact edge: 8 bytes packed as `u64` = `(cell_u32 << 32) | (reader_u31 << 1) | reads_bit`.
///
/// The packed key orders by cell, then reader, then membership.
type CompactEdge = u64;

/// At most 48 MiB of unsealed writes, 32 MiB per compact page. Exercise page
/// crossings with small fixtures in the differential and retirement tests.
pub(crate) const EDGE_PAGE: usize = if cfg!(test) { 1 << 14 } else { 1 << 22 };

fn edge_pages(len: usize) -> usize {
    len / EDGE_PAGE + usize::from(len % EDGE_PAGE != 0)
}

/// Sorted by pair, with a possibly short last page. Neither merging two
/// runs nor publishing the final delta needs a graph-sized contiguous block.
struct EdgeRun<'a> {
    alloc: SharedAlloc<'a>,
    pages: CapVec<CapVec<CompactEdge>>,
    len: usize,
    limit: usize,
}

impl Drop for EdgeRun<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.pages, CapVec::new()).drop_with_alloc_elems(self.alloc.local());
    }
}

impl<'a> EdgeRun<'a> {
    fn new(limit: usize, alloc: SharedAlloc<'a>) -> Result<Self, ReaderIndexOverflow> {
        let pages = with alloc = alloc.local() { CapVec::try_with_capacity(edge_pages(limit)) }?;
        Ok(Self { alloc, pages, len: 0, limit })
    }

    fn push(&mut self, edge: CompactEdge) -> Result<(), ReaderIndexOverflow> {
        let cap = self.alloc.local();
        if let Some(page) = self.pages.get_mut_at(self.len / EDGE_PAGE) {
            with alloc = cap { page.try_push(edge) }.map_err(|r| r.why)?;
        } else {
            let capacity = self.limit.saturating_sub(self.len).min(EDGE_PAGE);
            let mut page = try_guarded_column(capacity, cap)?;
            with alloc = cap {
                page.try_push(edge).map_err(|r| r.why)?;
                self.pages.try_reserve(1)?;
                self.pages.push(LinearGuard::dismiss(page));
            }
        }
        self.len += 1;
        Ok(())
    }

    // A merge consumes the run once. Release each exhausted page immediately,
    // leaving any unvisited pages owned by the run if remapping fails.
    fn drain_edges(&mut self) -> impl Iterator<Item = CompactEdge> + '_ {
        let cap = self.alloc.local();
        self.pages.iter_mut().flat_map(move |page| {
            let mut index = 0;
            core::iter::from_fn(move || {
                if let Some(&edge) = page.get(index) {
                    index += 1;
                    Some(edge)
                } else {
                    with alloc = cap { page.clear_and_free() };
                    None
                }
            })
        })
    }

    fn len(&self) -> usize {
        self.len
    }

    fn bytes(&self) -> usize {
        self.pages.capacity().saturating_mul(size_of::<CapVec<CompactEdge>>()).saturating_add(
            self.pages
                .iter()
                .map(CapVec::capacity)
                .fold(0usize, usize::saturating_add)
                .saturating_mul(COMPACT_EDGE_BYTES),
        )
    }

    fn get(&self, at: usize) -> Option<&CompactEdge> {
        self.pages.get(at / EDGE_PAGE)?.get(at % EDGE_PAGE)
    }

    /// Establish that every offset in 0..len can be copied, even during unwind.
    fn validate_pages(&self) -> Result<(), ReaderIndexOverflow> {
        let mut start = 0;
        for page in self.pages.iter() {
            let expected = (self.len - start).min(EDGE_PAGE);
            if expected == 0 || page.len() != expected {
                return Err(ReaderIndexOverflow::InvalidEdge(start + page.len().min(expected)));
            }
            start += expected;
        }
        if start != self.len {
            return Err(ReaderIndexOverflow::InvalidEdge(start));
        }
        Ok(())
    }

    fn truncate(&mut self, len: usize) {
        let keep = edge_pages(len);
        while self.pages.len() > keep {
            let Some(page) = self.pages.pop() else { break };
            page.drop_with(self.alloc.local());
        }
        if let Some(end) = len.checked_sub(1) {
            if let Some(last) = self.pages.get_mut_at(end / EDGE_PAGE) {
                last.truncate(end % EDGE_PAGE + 1);
            }
        }
        self.len = len;
    }

    fn span(&self) -> EdgeSpan<'_> {
        EdgeSpan { run: self, start: 0, len: self.len }
    }

    fn cell(&self, id: u32) -> Option<EdgeSpan<'_>> {
        let all = self.span();
        let start = all.partition_point(|edge| edge_cell(edge) < id)?;
        let end = all.partition_point(|edge| edge_cell(edge) <= id)?;
        Some(EdgeSpan { run: self, start, len: end.checked_sub(start)? })
    }
}

/// A cell can straddle page boundaries. Keep its view borrowed and random-access.
#[derive(Clone, Copy)]
struct EdgeSpan<'e> {
    run: &'e EdgeRun<'e>,
    start: usize,
    len: usize,
}

impl EdgeSpan<'_> {
    fn get(&self, at: usize) -> Option<&CompactEdge> {
        if at >= self.len {
            return None;
        }
        self.run.get(self.start.checked_add(at)?)
    }

    fn partition_point(&self, before: impl Fn(CompactEdge) -> bool) -> Option<usize> {
        let (mut lo, mut hi) = (0, self.len);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if before(*self.get(mid)?) {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        Some(lo)
    }
}

#[inline(always)]
fn try_edge_pack(cell: u32, reader: u32, reads: bool) -> Result<CompactEdge, ReaderIndexOverflow> {
    if reader > MAX_READER_ID {
        return Err(ReaderIndexOverflow::ReaderIdOverflow(reader));
    }
    Ok((u64::from(cell) << 32) | (u64::from(reader) << 1) | if reads { 1 } else { 0 })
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
/// `Paired::seal` can take the last write of each group even with an unstable sort.
type TailEdge = (u32, u32, u32);

#[inline(always)]
const fn try_tail_pack(cell: u32, reader: u32, reads: bool, place: u32) -> Result<TailEdge, ReaderIndexOverflow> {
    if reader > MAX_READER_ID {
        return Err(ReaderIndexOverflow::ReaderIdOverflow(reader));
    }
    let w0 = cell;
    let w1 = (reader << 1) | (place >> 31);
    let w2 = (place << 1) | if reads { 1 } else { 0 };
    Ok((w0, w1, w2))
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

const _: [(); 8] = [(); size_of::<CompactEdge>()];
const _: [(); 12] = [(); size_of::<TailEdge>()];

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
    /// Column allocations (excluding transient sort scratch) for [`Paired`]; [`Mapped`]'s B-tree nodes held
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

struct FlatEdits<'a> {
    alloc: SharedAlloc<'a>,
    values: CapVec<((CellId, Name), bool)>,
}

impl Drop for FlatEdits<'_> {
    fn drop(&mut self) {
        with alloc = self.alloc.local() { self.values.clear_and_free() };
    }
}

enum EditsRepr<'a> {
    /// Interned 8-byte-per-edge representation produced by [`Paired::try_finish`].
    ///
    /// Invariants:
    /// - `names` is sorted strictly ascending by `Name`.
    /// - `cells` is sorted strictly ascending by `(names[cc.of], cc.cell)` (i.e. canonical `CellId`
    ///   order), and every `cc.of` is a valid index into `names`.
    /// - `edges` is sorted strictly ascending by `(edge.cell, edge.reader())`, each pair at most
    ///   once, with every `edge.cell` valid in `cells` and every `edge.reader()` valid in `names`.
    Compact(CompactParts<'a>),
    /// Flat representation used by [`Mapped::try_finish`] (the test oracle) and tiny hand-built deltas.
    ///
    /// Keep the public `from_sorted_flat` input intact so wrapping it requires no second allocation.
    /// Invariant: sorted strictly ascending by `(CellId, Name)`, each pair at most once.
    Flat(FlatEdits<'a>),
}

/// The request's reader writes at its end, each `(cell, reader)` once with its newest write
/// (`true`: reads it from now on; `false`: no longer), sorted by cell then reader: what a form's
/// fold reads (overlay.rs `Work::readers`). Stored compactly at 8 bytes per edge for [`Paired`].
pub struct ReaderEdits<'a> {
    repr: EditsRepr<'a>,
}

impl<'a> ReaderEdits<'a> {
    pub fn new_in(alloc: SharedAlloc<'a>) -> ReaderEdits<'a> {
        Self::from_sorted_flat(CapVec::new(), alloc)
    }

    /// A single `(cell, reader) -> reads` membership edit.
    pub fn from_single(id: CellId, reader: Name, reads: bool, alloc: SharedAlloc<'a>) -> ReaderEdits<'a> {
        let edits = with alloc = alloc.local() { CapVec::from_slice(&[((id, reader), reads)]) };
        Self::from_sorted_flat(edits, alloc)
    }

    /// Wraps a flat column already sorted strictly ascending by `(CellId, Name)`.
    /// `alloc` must be the grant used to grow `values`.
    pub fn from_sorted_flat(
        #[blaze::consumes] values: CapVec<((CellId, Name), bool)>,
        alloc: SharedAlloc<'a>,
    ) -> ReaderEdits<'a> {
        ReaderEdits { repr: EditsRepr::Flat(FlatEdits { alloc, values }) }
    }

    /// Each cell written, ascending, with its writes (ascending by reader).
    pub fn iter(&self) -> ReaderEditsIter<'_> {
        let inner = match &self.repr {
            EditsRepr::Compact(CompactParts { edges, cells, names, .. }) => {
                ReaderEditsIterInner::Compact { edges: edges.span(), cells: cells.as_slice(), names: names.as_slice() }
            }
            EditsRepr::Flat(FlatEdits { values: edits, .. }) => ReaderEditsIterInner::Flat(edits.as_slice()),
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
            EditsRepr::Compact(CompactParts { edges, cells, names, .. }) => {
                let edge = *edges.get(index)?;
                let cc = *cells.get(usize::try_from(edge_cell(edge)).unwrap_or(usize::MAX))?;
                let definer = *names.get(usize::try_from(cc.of).unwrap_or(usize::MAX))?;
                let reader = *names.get(usize::try_from(edge_reader(edge)).unwrap_or(usize::MAX))?;
                Some(((CellId { of: definer, cell: cc.cell }, reader), edge_reads(edge)))
            }
            EditsRepr::Flat(FlatEdits { values: edits, .. }) => edits.get(index).copied(),
        }
    }

    /// The writes for `cell` alone, ascending by reader, in `O(log n)` with zero allocation.
    pub fn edits_of(&self, cell: CellId) -> Option<Edits<'_>> {
        match &self.repr {
            EditsRepr::Compact(CompactParts { edges, cells, names, .. }) => {
                let of_idx = opt_u32(names.binary_search(&cell.of).ok()?)?;
                let cell_idx = opt_u32(
                    cells.binary_search_by(|cc| cc.of.cmp(&of_idx).then_with(|| cc.cell.cmp(&cell.cell))).ok()?,
                )?;
                let slice = edges.cell(cell_idx)?;
                (slice.len != 0).then_some(Edits { slice: EditsSlice::Compact { edges: slice, names: names.as_slice() } })
            }
            EditsRepr::Flat(FlatEdits { values: edits, .. }) => {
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
            EditsRepr::Compact(CompactParts { edges, cells, names, .. }) => {
                for &edge in edges.pages.iter().flat_map(|page| page.iter()) {
                    if !edge_reads(edge)
                        && cells.get(usize::try_from(edge_cell(edge)).unwrap_or(usize::MAX))
                            .and_then(|cc| names.get(usize::try_from(cc.of).unwrap_or(usize::MAX)))
                            .is_some_and(|definer| definer.kind == kind)
                    {
                        return true;
                    }
                }
                false
            }
            EditsRepr::Flat(FlatEdits { values: edits, .. }) => edits.iter().any(|((id, _), added)| !*added && id.of.kind == kind),
        }
    }

    /// The writes held: one a `(cell, reader)`.
    pub fn len(&self) -> usize {
        match &self.repr {
            EditsRepr::Compact(CompactParts { edges, .. }) => edges.len(),
            EditsRepr::Flat(FlatEdits { values: edits, .. }) => edits.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Exact heap capacity in bytes held by this delta.
    pub fn byte_size(&self) -> usize {
        match &self.repr {
            EditsRepr::Compact(CompactParts { edges, cells, names, .. }) => edges
                .bytes()
                .saturating_add(cells.capacity().saturating_mul(size_of::<CompactCell>()))
                .saturating_add(names.capacity().saturating_mul(size_of::<Name>())),
            EditsRepr::Flat(FlatEdits { values: edits, .. }) => edits.capacity().saturating_mul(size_of::<((CellId, Name), bool)>()),
        }
    }

    /// Keeps only the writes for which `keep(cell, reader, reads)` returns `Ok(true)`, in place.
    /// On error or unwind, preserve the current write and the unvisited suffix.
    pub fn try_retain<E: From<ReaderIndexOverflow>>(
        &mut self,
        mut keep: impl FnMut(CellId, Name, bool) -> Result<bool, E>,
    ) -> Result<(), E> {
        struct Retain<'r, 'a> {
            edits: &'r mut ReaderEdits<'a>,
            read: usize,
            kept: usize,
        }

        impl Retain<'_, '_> {
            fn keep_current(&mut self) {
                if self.kept < self.read {
                    // Both offsets are below the original length. The guard never
                    // changes the validated page layout until the final truncate.
                    match &mut self.edits.repr {
                        EditsRepr::Compact(CompactParts { edges, .. }) => {
                            let edge = edges.get(self.read).copied();
                            let slot = edges.pages.get_mut_at(self.kept / EDGE_PAGE)
                                .and_then(|page| page.get_mut(self.kept % EDGE_PAGE));
                            if let (Some(edge), Some(slot)) = (edge, slot) {
                                *slot = edge;
                            }
                        }
                        EditsRepr::Flat(FlatEdits { values: edits, .. }) => {
                            if let Some(edit) = edits.get(self.read).copied() {
                                if let Some(slot) = edits.get_mut(self.kept) {
                                    *slot = edit;
                                }
                            }
                        }
                    }
                }
                self.kept += 1;
                self.read += 1;
            }
        }

        impl Drop for Retain<'_, '_> {
            fn drop(&mut self) {
                // Close the gap without invoking the predicate again. Copies move
                // only left, so the suffix stays sorted and each pair occurs once.
                if self.kept == self.read {
                    return;
                }
                while self.read < self.edits.len() {
                    self.keep_current();
                }
                // A fully cancelled delta can outlive the request in a folded
                // answer. Drop its dictionaries and page directory as well.
                if self.kept == 0 {
                    let alloc = match &self.edits.repr {
                        EditsRepr::Compact(parts) => parts.alloc,
                        EditsRepr::Flat(flat) => flat.alloc,
                    };
                    *self.edits = ReaderEdits::new_in(alloc);
                    return;
                }
                match &mut self.edits.repr {
                    EditsRepr::Compact(CompactParts { edges, .. }) => edges.truncate(self.kept),
                    EditsRepr::Flat(FlatEdits { values: edits, .. }) => edits.truncate(self.kept),
                }
            }
        }

        if let EditsRepr::Compact(CompactParts { edges, .. }) = &self.repr {
            edges.validate_pages()?;
        }
        let len = self.len();
        let mut retain = Retain { edits: self, read: 0, kept: 0 };
        for at in 0..len {
            let ((id, reader), added) = retain.edits.get(at).ok_or(ReaderIndexOverflow::InvalidEdge(at))?;
            if keep(id, reader, added)? {
                retain.keep_current();
            } else {
                retain.read += 1;
            }
        }
        Ok(())
    }

    /// Drops every removal tombstone (`reads == false`), in place (for `Plant::LostReaderTombstone`).
    pub fn retain_added(&mut self) -> Result<(), ReaderIndexOverflow> {
        self.try_retain(|_, _, added| Ok(added))
    }

    /// Merges two sorted deltas keeping the newest write (`newer`) on equal `(cell, reader)` pairs.
    /// Preserves compact 8-byte-per-edge storage whenever either side is compact.
    pub fn try_merge_newer(older: Self, newer: Self, alloc: SharedAlloc<'a>) -> Result<Self, ReaderIndexOverflow> {
        Self::try_merge_newer_in(older, newer, alloc, Alloc::from(alloc))
    }

    /// [`ReaderEdits::try_merge_newer`] using `scratch` for transient remap tables (`n1_map`, `n2_map`,
    /// `c1_map`, `c2_map`) so they do not inflate the long-lived output allocator `alloc`.
    pub fn try_merge_newer_in(
        older: Self,
        newer: Self,
        alloc: SharedAlloc<'a>,
        scratch: Alloc<'_>,
    ) -> Result<Self, ReaderIndexOverflow> {
        if older.is_empty() {
            return Ok(newer);
        }
        if newer.is_empty() {
            return Ok(older);
        }
        match (older.repr, newer.repr) {
            (EditsRepr::Flat(left), EditsRepr::Flat(right)) => {
                let values = crate::runs::merged(&left.values, &right.values, alloc.local())?;
                Ok(ReaderEdits::from_sorted_flat(values, alloc))
            }
            (left_repr @ EditsRepr::Compact(_), right_repr @ EditsRepr::Compact(_))
            | (left_repr @ EditsRepr::Compact(_), right_repr @ EditsRepr::Flat(_))
            | (left_repr @ EditsRepr::Flat(_), right_repr @ EditsRepr::Compact(_)) => {
                let left = into_compact_parts(left_repr, alloc)?;
                let right = into_compact_parts(right_repr, alloc)?;
                merge_compact_edits(left, right, alloc, scratch)
            }
        }
    }
}

struct CompactParts<'a> {
    alloc: SharedAlloc<'a>,
    edges: EdgeRun<'a>,
    cells: CapVec<CompactCell>,
    names: CapVec<Name>,
}

impl Drop for CompactParts<'_> {
    fn drop(&mut self) {
        with alloc = self.alloc.local() {
            self.cells.clear_and_free();
            self.names.clear_and_free();
        }
    }
}

fn into_compact_parts<'a>(repr: EditsRepr<'a>, alloc: SharedAlloc<'a>) -> Result<CompactParts<'a>, ReaderIndexOverflow> {
    match repr {
        EditsRepr::Compact(parts) => Ok(parts),
        EditsRepr::Flat(flat) => {
            let mut paired = Paired::new_in(alloc, Plant::None);
            paired.reserve(flat.values.len())?;
            for &((id, reader), reads) in flat.values.iter() {
                paired.try_write(id, reader, reads)?;
            }
            paired.finish_parts(alloc, None)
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

fn count_merged_cells(c1: &[CompactCell], c2: &[CompactCell], n1_map: &[u32], n2_map: &[u32]) -> Result<usize, ReaderIndexOverflow> {
    let (mut i, mut j, mut count) = (0usize, 0usize, 0usize);
    while let (Some(&ca), Some(&cb)) = (c1.get(i), c2.get(j)) {
        let oa = rank_of(n1_map, ca.of)?;
        let ob = rank_of(n2_map, cb.of)?;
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
    Ok(count.saturating_add(c1.len().saturating_sub(i)).saturating_add(c2.len().saturating_sub(j)))
}

fn merge_compact_edits<'a>(
    mut left: CompactParts<'a>,
    mut right: CompactParts<'a>,
    alloc: SharedAlloc<'a>,
    scratch: Alloc<'_>,
) -> Result<ReaderEdits<'a>, ReaderIndexOverflow> {
    let (n1, n2) = (&left.names, &right.names);
    let (c1, c2) = (&left.cells, &right.cells);
    let cap = alloc.local();
    // Pre-count exact union length so `names` allocates once on `alloc` (never doubling or
    // stranding old buffers behind `n1_map`/`n2_map`).
    let names_len = count_merged_names(n1, n2);
    name_index(names_len.saturating_sub(1))?;
    let mut names = try_guarded_column(names_len, alloc.local())?;
    let mut n1_map = guard_column(with alloc = scratch { CapVec::try_from_elem(0u32, n1.len()) }?, scratch);
    let mut n2_map = guard_column(with alloc = scratch { CapVec::try_from_elem(0u32, n2.len()) }?, scratch);
    let (mut i, mut j) = (0usize, 0usize);
    while let (Some(&a), Some(&b)) = (n1.get(i), n2.get(j)) {
        let idx = name_index(names.len())?;
        match a.cmp(&b) {
            Ordering::Less => {
                with alloc = cap { names.push(a) };
                if let Some(slot) = n1_map.get_mut(i) {
                    *slot = idx;
                }
                i += 1;
            }
            Ordering::Greater => {
                with alloc = cap { names.push(b) };
                if let Some(slot) = n2_map.get_mut(j) {
                    *slot = idx;
                }
                j += 1;
            }
            Ordering::Equal => {
                with alloc = cap { names.push(a) };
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
        let idx = name_index(names.len())?;
        with alloc = cap { names.push(a) };
        if let Some(slot) = n1_map.get_mut(i) {
            *slot = idx;
        }
        i += 1;
    }
    while let Some(&b) = n2.get(j) {
        let idx = name_index(names.len())?;
        with alloc = cap { names.push(b) };
        if let Some(slot) = n2_map.get_mut(j) {
            *slot = idx;
        }
        j += 1;
    }
    with alloc = left.alloc.local() { left.names.clear_and_free() };
    with alloc = right.alloc.local() { right.names.clear_and_free() };

    let cells_len = count_merged_cells(c1, c2, &n1_map, &n2_map)?;
    cell_index(cells_len.saturating_sub(1))?;
    let mut cells = try_guarded_column(cells_len, alloc.local())?;
    let mut c1_map = guard_column(with alloc = scratch { CapVec::try_from_elem(0u32, c1.len()) }?, scratch);
    let mut c2_map = guard_column(with alloc = scratch { CapVec::try_from_elem(0u32, c2.len()) }?, scratch);
    let (mut i, mut j) = (0usize, 0usize);
    while let (Some(&ca), Some(&cb)) = (c1.get(i), c2.get(j)) {
        let oa = rank_of(&n1_map, ca.of)?;
        let ob = rank_of(&n2_map, cb.of)?;
        let idx = cell_index(cells.len())?;
        match oa.cmp(&ob).then_with(|| ca.cell.cmp(&cb.cell)) {
            Ordering::Less => {
                with alloc = cap { cells.push(CompactCell { of: oa, cell: ca.cell }) };
                if let Some(slot) = c1_map.get_mut(i) {
                    *slot = idx;
                }
                i += 1;
            }
            Ordering::Greater => {
                with alloc = cap { cells.push(CompactCell { of: ob, cell: cb.cell }) };
                if let Some(slot) = c2_map.get_mut(j) {
                    *slot = idx;
                }
                j += 1;
            }
            Ordering::Equal => {
                with alloc = cap { cells.push(CompactCell { of: oa, cell: ca.cell }) };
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
        let oa = rank_of(&n1_map, ca.of)?;
        let idx = cell_index(cells.len())?;
        with alloc = cap { cells.push(CompactCell { of: oa, cell: ca.cell }) };
        if let Some(slot) = c1_map.get_mut(i) {
            *slot = idx;
        }
        i += 1;
    }
    while let Some(&cb) = c2.get(j) {
        let ob = rank_of(&n2_map, cb.of)?;
        let idx = cell_index(cells.len())?;
        with alloc = cap { cells.push(CompactCell { of: ob, cell: cb.cell }) };
        if let Some(slot) = c2_map.get_mut(j) {
            *slot = idx;
        }
        j += 1;
    }
    with alloc = left.alloc.local() { left.cells.clear_and_free() };
    with alloc = right.alloc.local() { right.cells.clear_and_free() };

    let remap = |edge: CompactEdge, cm: &[u32], nm: &[u32]| -> Result<CompactEdge, ReaderIndexOverflow> {
        let c = rank_of(cm, edge_cell(edge))?;
        let r = rank_of(nm, edge_reader(edge))?;
        try_edge_pack(c, r, edge_reads(edge))
    };
    let edges = merge_compact_runs(&mut left.edges, &mut right.edges, alloc, |edge| remap(edge, &c1_map, &n1_map), |edge| remap(edge, &c2_map, &n2_map))?;
    drop(c2_map);
    drop(c1_map);
    drop(n2_map);
    drop(n1_map);
    let parts = CompactParts {
        alloc,
        edges,
        cells: LinearGuard::dismiss(cells),
        names: LinearGuard::dismiss(names),
    };
    Ok(ReaderEdits { repr: EditsRepr::Compact(parts) })
}

enum ReaderEditsIterInner<'e> {
    Compact {
        edges: EdgeSpan<'e>,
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
                let first = *edges.get(0)?;
                let cell_idx = edge_cell(first);
                let mut end = 1usize;
                while edges.get(end).is_some_and(|&next| edge_cell(next) == cell_idx) {
                    end += 1;
                }
                let group = EdgeSpan { len: end, ..*edges };
                edges.start = edges.start.checked_add(end)?;
                edges.len = edges.len.checked_sub(end)?;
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
                while edits.get(end).is_some_and(|next| next.0.0 == cell_id) {
                    end += 1;
                }
                // The first element exists and each increment passed get(end).
                let group = (*edits).get(..end)?;
                *edits = (*edits).get(end..)?;
                Some((cell_id, Edits { slice: EditsSlice::Flat(group) }))
            }
        }
    }
}

#[derive(Clone, Copy)]
enum EditsSlice<'e> {
    Compact {
        edges: EdgeSpan<'e>,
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
            EditsSlice::Compact { edges, .. } => edges.len,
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
                let nr = opt_u32(names.binary_search(reader).ok()?)?;
                let at = edges.partition_point(|edge| edge_reader(edge) < nr)?;
                let edge = *edges.get(at)?;
                (edge_reader(edge) == nr).then_some(edge_reads(edge))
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
            EditsSlice::Compact { edges, .. } => edges.len.saturating_sub(self.at),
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
    fn reserve(&mut self, writes: usize) -> Result<(), ReaderIndexOverflow>;

    /// `reader`'s row reads `id` from now on (`true`) or no longer (`false`): the newest write of
    /// a pair wins.
    fn try_write(&mut self, id: CellId, reader: Name, reads: bool) -> Result<(), ReaderIndexOverflow>;

    /// Batch version of [`Self::try_write`] for one `reader` across `cells`, allowing implementations
    /// to intern `reader` once and reuse consecutive `id.of` lookups.
    /// A failed batch may have applied a prefix. Discard the index on error.
    fn try_write_reader_batch(&mut self, reader: Name, cells: &[CellId], reads: bool) -> Result<(), ReaderIndexOverflow> {
        self.reserve(cells.len())?;
        for &id in cells {
            self.try_write(id, reader, reads)?;
        }
        Ok(())
    }

    /// This request's writes of `id`'s readers into `out` (cleared first): each reader once,
    /// with its newest write, ascending by name. May sort what was written since the last
    /// question (`&mut`): the one sort a phase's writes get.
    fn edits_of(&mut self, id: CellId, out: &mut CapVec<(Name, bool)>) -> Result<(), ReaderIndexOverflow> using alloc: Alloc<'_>;

    /// Every write of the request, newest per pair, sorted by cell then reader.
    /// A reader's rank can grow when names are sorted, even if every write fit.
    fn try_finish(self, alloc: SharedAlloc<'a>) -> Result<ReaderEdits<'a>, ReaderIndexOverflow>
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
    names: CapVec<Name>,
    name_map: Map<NameKey, u32, DigestState, SharedAlloc<'a>>,
    /// Dense interned table of unique `CellId`s as `(definer_name_id, cell)` (20 bytes each).
    cells: CapVec<CompactCell>,
    cell_map: Map<CompactCell, u32, DigestState, SharedAlloc<'a>>,
    /// Sealed runs, oldest first: each sorted strictly by `(cell, reader)`.
    runs: CapVec<EdgeRun<'a>>,
    /// Reuse full pages while appending, release large tails at query boundaries.
    tail: CapVec<TailEdge>,
    /// A question's scratch, kept across questions: `(reader_id, age, reads)`.
    scratch: CapVec<(u32, u64, bool)>,
    allocations: u64,
    seals: u32,
    writes: u64,
    plant: Plant,
}

impl Drop for Paired<'_> {
    fn drop(&mut self) {
        with alloc = self.alloc.local() {
            self.scratch.clear_and_free();
            self.tail.clear_and_free();
            self.runs.clear_and_free();
            self.cells.clear_and_free();
            self.names.clear_and_free();
        }
    }
}

impl<'a> Paired<'a> {
    fn intern_name(&mut self, name: Name) -> Result<u32, ReaderIndexOverflow> {
        let key = NameKey(name);
        if let Some(&id) = self.name_map.get(&key) {
            return Ok(id);
        }
        let id = name_index(self.names.len())?;
        // Reserve the dense slot before publishing its ID. The push cannot grow.
        let had_map = self.name_map.capacity();
        let had_vec = self.names.capacity();
        with alloc = self.alloc.local() { self.names.try_reserve(1) }?;
        self.name_map.try_get_or_insert_with(&key, |&key| (key, id))?;
        with alloc = self.alloc.local() { self.names.push(name) };
        self.allocations = self.allocations.saturating_add(u64::from(self.names.capacity() != had_vec))
            .saturating_add(u64::from(self.name_map.capacity() != had_map));
        Ok(id)
    }

    fn intern_cell(&mut self, key: CompactCell) -> Result<u32, ReaderIndexOverflow> {
        if let Some(&cid) = self.cell_map.get(&key) {
            return Ok(cid);
        }
        let cid = cell_index(self.cells.len())?;
        let had_map = self.cell_map.capacity();
        let had_vec = self.cells.capacity();
        with alloc = self.alloc.local() { self.cells.try_reserve(1) }?;
        self.cell_map.try_get_or_insert_with(&key, |&key| (key, cid))?;
        with alloc = self.alloc.local() { self.cells.push(key) };
        self.allocations = self.allocations.saturating_add(u64::from(self.cells.capacity() != had_vec))
            .saturating_add(u64::from(self.cell_map.capacity() != had_map));
        Ok(cid)
    }

    fn lookup_cell(&self, id: CellId) -> Option<u32> {
        let &of = self.name_map.get(&NameKey(id.of))?;
        self.cell_map.get(&CompactCell { of, cell: id.cell }).copied()
    }

    fn reserve_tail(&mut self, additional: usize) -> Result<(), ReaderIndexOverflow> {
        let had = self.tail.capacity();
        let wanted = self.tail.len().saturating_add(additional).min(EDGE_PAGE);
        if wanted > had {
            let capacity = wanted.max(had.saturating_mul(2)).clamp(4, EDGE_PAGE);
            with alloc = self.alloc.local() { self.tail.try_reserve_exact(capacity - self.tail.len()) }?;
            self.allocations = self.allocations.saturating_add(1);
        }
        Ok(())
    }

    fn append(&mut self, cell: u32, reader: u32, reads: bool) -> Result<(), ReaderIndexOverflow> {
        if self.tail.len() == EDGE_PAGE {
            self.seal()?;
        }
        if self.tail.len() == self.tail.capacity() {
            self.reserve_tail(1)?;
        }
        let place = opt_u32(self.tail.len()).ok_or(ReaderIndexOverflow::TailIndexOverflow(self.tail.len()))?;
        with alloc = self.alloc.local() { self.tail.push(try_tail_pack(cell, reader, reads, place)?) };
        self.writes = self.writes.saturating_add(1);
        Ok(())
    }

    fn seal(&mut self) -> Result<(), ReaderIndexOverflow> {
        if self.tail.is_empty() {
            return Ok(());
        }
        // Full pages amortize radix scratch. Drop it before allocating the run.
        if self.tail.len() == EDGE_PAGE {
            blaze_sort::sort_in(Alloc::from(self.alloc), &mut self.tail).map_err(ReaderIndexOverflow::SortScratch)?;
        } else {
            blaze_sort::sort(&mut self.tail);
        }
        let unique = newest_by(&self.tail, |&edge| tail_pair_key(edge)).count();
        let mut run = EdgeRun::new(unique, self.alloc)?;
        self.allocations = self.allocations.saturating_add(2);
        for &newest in newest_by(&self.tail, |&edge| tail_pair_key(edge)) {
            run.push(tail_into_compact(newest))?;
        }
        // A lookup can seal a live index. Keep every installed run until the
        // entire merge cascade succeeds. Only the temporary right side can
        // drain its pages early. The tail retains the original write ranks.
        let mut keep = self.runs.len();
        for (at, older) in self.runs.iter().enumerate().rev() {
            if older.len() > run.len().saturating_mul(2) {
                break;
            }
            let out = EdgeRun::new(older.len().saturating_add(run.len()), self.alloc)?;
            let left = older.pages.iter().flat_map(|page| page.iter().copied());
            let merged = merge_edges(out, left.map(Ok), run.drain_edges().map(Ok))?;
            self.allocations = self.allocations.saturating_add(1)
                .saturating_add(u64::try_from(merged.pages.len()).unwrap_or(u64::MAX));
            run = merged;
            keep = at;
        }
        let had = self.runs.capacity();
        with alloc = self.alloc.local() {
            if keep == self.runs.len() {
                self.runs.try_reserve(1)?;
            }
            self.runs.truncate(keep);
            self.runs.push(run);
        }
        self.tail.clear();
        self.allocations = self.allocations.saturating_add(u64::from(self.runs.capacity() != had));
        self.seals = self.seals.saturating_add(1);
        Ok(())
    }

    /// [`ReaderIndex::try_finish`] using a separate transient `scratch` allocator (such as a local
    /// `Frame`) for the temporary order/rank maps and LSD radix-sort buffers so none of them
    /// commit pages into the long-lived output allocator `alloc`.
    pub fn try_finish_in(self, alloc: SharedAlloc<'a>, scratch: Alloc<'_>) -> Result<ReaderEdits<'a>, ReaderIndexOverflow> {
        self.finish_with(alloc, Some(scratch))
    }

    fn finish_with(self, alloc: SharedAlloc<'a>, scratch: Option<Alloc<'_>>) -> Result<ReaderEdits<'a>, ReaderIndexOverflow> {
        let parts = self.finish_parts(alloc, scratch)?;
        if parts.edges.len() == 0 {
            return Ok(ReaderEdits::new_in(alloc));
        }
        Ok(ReaderEdits { repr: EditsRepr::Compact(parts) })
    }

    fn finish_parts(mut self, alloc: SharedAlloc<'a>, scratch: Option<Alloc<'_>>) -> Result<CompactParts<'a>, ReaderIndexOverflow> {
        self.seal()?;
        if self.runs.is_empty() {
            return Ok(CompactParts {
                alloc,
                edges: EdgeRun::new(0, alloc)?,
                cells: CapVec::new(),
                names: CapVec::new(),
            });
        }
        // The input and output allocators may differ. Keep each moved column
        // paired with its original handle and release the hash tables now.
        let input = self.alloc.local();
        let names = guard_column(replace_linear(&mut self.names, CapVec::new()), input);
        let mut cells = guard_column(replace_linear(&mut self.cells, CapVec::new()), input);
        let mut runs = LinearGuard::new(
            replace_linear(&mut self.runs, CapVec::new()),
            |v: CapVec<EdgeRun<'a>>| v.drop_with(input),
        );
        drop(self);
        let cap = alloc.local();
        let tmp: Alloc<'_> = match scratch {
            Some(s) => s,
            None => Alloc::from(alloc),
        };
        // Compute canonical ascending `Name` and `CellId` ranks so we remap and sort
        // compact pages in place without materializing 83-byte tuples. Allocate exact-sized
        // outputs (`sorted_names`, `sorted_cells`) before transient rank/order tables so LIFO
        // uncarving reclaims transient buffers cleanly even when `tmp == alloc`.
        let mut sorted_names = try_guarded_column(names.len(), alloc.local())?;
        let mut name_rank = guard_column(with alloc = tmp { CapVec::try_from_elem(0u32, names.len()) }?, tmp);
        let mut name_order = try_guarded_column::<u32>(names.len(), tmp)?;
        for i in 0..names.len() {
            with alloc = tmp { name_order.push(name_index(i)?) };
        }
        name_order.sort_unstable_by(|&a, &b| {
            let na = names.get(usize::try_from(a).unwrap_or(usize::MAX));
            let nb = names.get(usize::try_from(b).unwrap_or(usize::MAX));
            na.cmp(&nb)
        });
        for (rank, &id) in name_order.iter().enumerate() {
            let missing = ReaderIndexOverflow::MissingRank(id);
            let idx = sat_usize(id);
            with alloc = cap { sorted_names.push(*names.get(idx).ok_or(missing)?) };
            *name_rank.get_mut(idx).ok_or(missing)? = name_index(rank)?;
        }
        drop(name_order);
        drop(names);

        // Remap each cell's owner to its canonical `name_rank` once, then sort `cell_order` by
        // `(of, cell)` using LSD radix partitioning only when a separate `scratch` allocator is
        // supplied (otherwise in-place comparison sort avoids committing sort scratch in `alloc`).
        for cc in cells.iter_mut() {
            cc.of = rank_of(&name_rank, cc.of)?;
        }
        let mut sorted_cells = try_guarded_column(cells.len(), alloc.local())?;
        let mut cell_rank = guard_column(with alloc = tmp { CapVec::try_from_elem(0u32, cells.len()) }?, tmp);
        let mut cell_order = try_guarded_column::<u32>(cells.len(), tmp)?;
        for i in 0..cells.len() {
            with alloc = tmp { cell_order.push(cell_index(i)?) };
        }
        if let Some(radix_scratch) = scratch {
            blaze_sort::sort_by_key_in(radix_scratch, &mut cell_order, |&id| {
                cells.get(usize::try_from(id).unwrap_or(usize::MAX)).map_or(0, |cc| cc.of)
            })
            .map_err(ReaderIndexOverflow::SortScratch)?;
            let mut start = 0usize;
            while let Some(&first_id) = cell_order.get(start) {
                let group_of = cells.get(usize::try_from(first_id).unwrap_or(usize::MAX)).map_or(0, |cc| cc.of);
                let mut end = start + 1;
                while cell_order.get(end).is_some_and(|&next_id| {
                    cells.get(usize::try_from(next_id).unwrap_or(usize::MAX)).map_or(0, |cc| cc.of) == group_of
                }) {
                    end += 1;
                }
                if let Some(group) = cell_order.get_mut(start..end).filter(|g| g.len() > 1) {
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
            let missing = ReaderIndexOverflow::MissingRank(id);
            let idx = sat_usize(id);
            with alloc = cap { sorted_cells.push(*cells.get(idx).ok_or(missing)?) };
            *cell_rank.get_mut(idx).ok_or(missing)? = cell_index(rank)?;
        }
        drop(cell_order);
        drop(cells);

        // A rank permutation preserves pair equality. Sort each page separately,
        // then merge in original age order so the newest membership still wins.
        let mut ordered = LinearGuard::new(CapVec::new(), |v: CapVec<EdgeRun<'a>>| v.drop_with(cap));
        for run in runs.iter_mut() {
            if run.len() == 0 {
                return Err(ReaderIndexOverflow::MissingRun);
            }
            run.validate_pages()?;
            for start in (0..run.len()).step_by(EDGE_PAGE) {
                let page = run.pages.get_mut_at(start / EDGE_PAGE)
                    .ok_or(ReaderIndexOverflow::InvalidEdge(start))?;
                for edge in page.iter_mut() {
                    let cr = rank_of(&cell_rank, edge_cell(*edge))?;
                    let nr = rank_of(&name_rank, edge_reader(*edge))?;
                    *edge = try_edge_pack(cr, nr, edge_reads(*edge))?;
                }
                if scratch.is_some() || page.len() == EDGE_PAGE {
                    blaze_sort::sort_in(tmp, page.as_mut_slice()).map_err(ReaderIndexOverflow::SortScratch)?;
                } else {
                    blaze_sort::sort(page.as_mut_slice());
                }
                // The page moves without copying, so its run keeps the original allocator.
                let mut sorted = EdgeRun::new(page.len(), run.alloc)?;
                sorted.len = page.len();
                with alloc = run.alloc.local() {
                    sorted.pages.push(replace_linear(page, CapVec::new()));
                }
                push_run(&mut ordered, sorted, alloc)?;
            }
        }
        drop(runs);
        drop(cell_rank);
        drop(name_rank);
        let mut merged = ordered.pop().ok_or(ReaderIndexOverflow::MissingRun)?;
        while let Some(older) = ordered.pop() {
            merged = merge_ranked_runs(older, merged, alloc)?;
        }

        Ok(CompactParts {
            alloc,
            edges: merged,
            cells: LinearGuard::dismiss(sorted_cells),
            names: LinearGuard::dismiss(sorted_names),
        })
    }
}

/// Keep runs decreasing geometrically. A small retirement wave cannot
/// repeatedly copy the large base. Only finalization can consume both sides.
fn push_run<'a>(runs: &mut CapVec<EdgeRun<'a>>, mut run: EdgeRun<'a>, alloc: SharedAlloc<'a>) -> Result<(), ReaderIndexOverflow> {
    while let Some(older) = runs.pop() {
        if older.len() > run.len().saturating_mul(2) {
            with alloc = alloc.local() { runs.push(older) };
            break;
        }
        run = merge_ranked_runs(older, run, alloc)?;
    }
    with alloc = alloc.local() { runs.try_push(run) }.map_err(|r| r.why)?;
    Ok(())
}

/// Already ranked pages need no fallible remapping.
fn merge_ranked_runs<'a>(mut older: EdgeRun<'a>, mut newer: EdgeRun<'a>, alloc: SharedAlloc<'a>) -> Result<EdgeRun<'a>, ReaderIndexOverflow> {
    merge_compact_runs(&mut older, &mut newer, alloc, Ok, Ok)
}

/// Consume both inputs page by page. Exhausting a page frees its block for
/// the output, so the merge needs at most two partially read input pages
/// and one partially filled output page beyond the live edge payload.
fn merge_compact_runs<'a>(
    older: &mut EdgeRun<'a>,
    newer: &mut EdgeRun<'a>,
    alloc: SharedAlloc<'a>,
    old_key: impl Fn(CompactEdge) -> Result<CompactEdge, ReaderIndexOverflow>,
    new_key: impl Fn(CompactEdge) -> Result<CompactEdge, ReaderIndexOverflow>,
) -> Result<EdgeRun<'a>, ReaderIndexOverflow> {
    let out = EdgeRun::new(older.len().saturating_add(newer.len()), alloc)?;
    merge_edges(out, older.drain_edges().map(old_key), newer.drain_edges().map(new_key))
}

fn merge_edges<'a>(
    mut out: EdgeRun<'a>,
    mut left: impl Iterator<Item = Result<CompactEdge, ReaderIndexOverflow>>,
    mut right: impl Iterator<Item = Result<CompactEdge, ReaderIndexOverflow>>,
) -> Result<EdgeRun<'a>, ReaderIndexOverflow> {
    let mut a = left.next().transpose()?;
    let mut b = right.next().transpose()?;
    while let (Some(old), Some(new)) = (a, b) {
        match edge_pair_key(old).cmp(&edge_pair_key(new)) {
            Ordering::Less => {
                out.push(old)?;
                a = left.next().transpose()?;
            }
            Ordering::Greater => {
                out.push(new)?;
                b = right.next().transpose()?;
            }
            Ordering::Equal => {
                out.push(new)?;
                a = left.next().transpose()?;
                b = right.next().transpose()?;
            }
        }
    }
    if let Some(last) = a.or(b) {
        out.push(last)?;
    }
    for edge in left.chain(right) {
        out.push(edge?)?;
    }
    Ok(out)
}

impl<'a> ReaderIndex<'a> for Paired<'a> {
    fn new_in(alloc: SharedAlloc<'a>, plant: Plant) -> Paired<'a> {
        Paired {
            alloc,
            names: CapVec::new(),
            name_map: Map::new(MapOpts { hasher: DigestState, alloc, capacity: None }),
            cells: CapVec::new(),
            cell_map: Map::new(MapOpts { hasher: DigestState, alloc, capacity: None }),
            runs: CapVec::new(),
            tail: CapVec::new(),
            scratch: CapVec::new(),
            allocations: 0,
            seals: 0,
            writes: 0,
            plant,
        }
    }

    fn reserve(&mut self, writes: usize) -> Result<(), ReaderIndexOverflow> {
        self.reserve_tail(writes)?;
        // Pre-size dense interners once on large batches so phase 0 does not double repeatedly.
        if writes >= 512 && self.names.is_empty() && self.cells.is_empty() {
            let est_names = (writes / 64).clamp(64, 4_096);
            let est_cells = (writes / 4).clamp(256, 65_536);
            let h1 = self.names.capacity();
            with alloc = self.alloc.local() { self.names.try_reserve(est_names) }?;
            self.allocations = self.allocations.saturating_add(u64::from(self.names.capacity() != h1));
            let h2 = self.name_map.capacity();
            self.name_map.try_reserve(est_names)?;
            self.allocations = self.allocations.saturating_add(u64::from(self.name_map.capacity() != h2));
            let h3 = self.cells.capacity();
            with alloc = self.alloc.local() { self.cells.try_reserve(est_cells) }?;
            self.allocations = self.allocations.saturating_add(u64::from(self.cells.capacity() != h3));
            let h4 = self.cell_map.capacity();
            self.cell_map.try_reserve(est_cells)?;
            self.allocations = self.allocations.saturating_add(u64::from(self.cell_map.capacity() != h4));
        }
        Ok(())
    }

    fn try_write(&mut self, id: CellId, reader: Name, reads: bool) -> Result<(), ReaderIndexOverflow> {
        let of = self.intern_name(id.of)?;
        let cell = self.intern_cell(CompactCell { of, cell: id.cell })?;
        let reader_id = self.intern_name(reader)?;
        self.append(cell, reader_id, reads)
    }

    fn try_write_reader_batch(&mut self, reader: Name, cells: &[CellId], reads: bool) -> Result<(), ReaderIndexOverflow> {
        if cells.is_empty() {
            return Ok(());
        }
        self.reserve(cells.len())?;
        let reader_id = self.intern_name(reader)?;
        let mut last_of: Option<(Name, u32)> = None;
        for &id in cells {
            let of = match last_of {
                Some((prev_name, prev_id)) if prev_name == id.of => prev_id,
                Some(_) | None => {
                    let interned = self.intern_name(id.of)?;
                    last_of = Some((id.of, interned));
                    interned
                }
            };
            let key = CompactCell { of, cell: id.cell };
            let cell = self.intern_cell(key)?;
            self.append(cell, reader_id, reads)?;
        }
        Ok(())
    }

    fn edits_of(&mut self, id: CellId, out: &mut CapVec<(Name, bool)>) -> Result<(), ReaderIndexOverflow> using alloc: Alloc<'_> {
        out.clear();
        let Some(cell_id) = self.lookup_cell(id) else {
            return Ok(());
        };
        self.seal()?;
        if self.tail.capacity().saturating_mul(size_of::<TailEdge>()) > TAIL_RETAIN_BYTES {
            with alloc = self.alloc.local() { self.tail.clear_and_free() };
        }
        let cap = self.alloc.local();
        let Paired { names, runs, scratch, allocations, plant, .. } = self;
        scratch.clear();
        let had = scratch.capacity();
        for (age, run) in (0u64..).zip(runs.iter()) {
            let from = run.span().partition_point(|edge| edge_cell(edge) < cell_id)
                .ok_or(ReaderIndexOverflow::InvalidEdge(run.len()))?;
            let mut at = from;
            while let Some(&edge) = run.get(at).filter(|&&edge| edge_cell(edge) == cell_id) {
                at += 1;
                with alloc = cap { scratch.try_push((edge_reader(edge), age, edge_reads(edge))) }.map_err(|r| r.why)?;
            }
        }
        *allocations = allocations.saturating_add(u64::from(scratch.capacity() != had));
        // Within a reader id, the newest write last.
        scratch.sort_unstable_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)));
        for &(reader_id, _, reads) in newest_by(scratch, |write| write.0) {
            let missing = ReaderIndexOverflow::MissingRank(reader_id);
            let id = sat_usize(reader_id);
            out.try_push((*names.get(id).ok_or(missing)?, reads)).map_err(|r| r.why)?;
        }
        // Preserve exact ascending `Name` order (Rule 25).
        out.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        if *plant == Plant::LastReaderDropped {
            if let Some(at) = out.iter().rposition(|(_, reads)| *reads) {
                // The planted bug: the cell's last reader is lost.
                let _lost = out.remove_shift(at);
            }
        }
        Ok(())
    }

    fn try_finish(self, alloc: SharedAlloc<'a>) -> Result<ReaderEdits<'a>, ReaderIndexOverflow> {
        self.finish_with(alloc, None)
    }

    fn cost(&self) -> IndexCost {
        let edges = self.runs.iter().map(EdgeRun::len).fold(self.tail.len(), usize::saturating_add);
        let runs_bytes: usize = self
            .runs
            .iter()
            .map(EdgeRun::bytes)
            .fold(0usize, usize::saturating_add)
            .saturating_add(self.runs.capacity().saturating_mul(size_of::<EdgeRun<'a>>()))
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

    fn reserve(&mut self, _writes: usize) -> Result<(), ReaderIndexOverflow> { Ok(()) }

    fn try_write(&mut self, id: CellId, reader: Name, reads: bool) -> Result<(), ReaderIndexOverflow> {
        use blaze_own::btree::Entry;

        match self.readers.entry(id) {
            Entry::Occupied(mut entry) => {
                let _ = entry.get_mut().try_insert(reader, reads).map_err(|r| r.why)?;
            }
            Entry::Vacant(entry) => {
                // Publish a new cell only once its first reader is present.
                let mut delta = BTreeMap::new_in(self.alloc);
                let _ = delta.try_insert(reader, reads).map_err(|r| r.why)?;
                let _ = entry.try_insert(delta).map_err(|r| r.why)?;
            }
        }
        self.writes = self.writes.saturating_add(1);
        Ok(())
    }

    fn edits_of(&mut self, id: CellId, out: &mut CapVec<(Name, bool)>) -> Result<(), ReaderIndexOverflow> using alloc: Alloc<'_> {
        out.clear();
        if let Some(delta) = self.readers.get(&id) {
            for (reader, reads) in delta.iter() {
                out.try_push((*reader, *reads)).map_err(|r| r.why)?;
            }
        }
        Ok(())
    }

    fn try_finish(self, alloc: SharedAlloc<'a>) -> Result<ReaderEdits<'a>, ReaderIndexOverflow> {
        let count = self.readers.values().map(|delta| delta.len()).fold(0usize, usize::saturating_add);
        let mut edits = try_guarded_column(count, alloc.local())?;
        for (id, delta) in self.readers.iter() {
            for (reader, reads) in delta.iter() {
                with alloc = alloc.local() { edits.push(((*id, *reader), *reads)) };
            }
        }
        Ok(ReaderEdits::from_sorted_flat(LinearGuard::dismiss(edits), alloc))
    }

    fn cost(&self) -> IndexCost {
        let cells = u64::try_from(self.readers.len()).unwrap_or(u64::MAX);
        let mut edges = 0u64;
        let nodes_for = |n: u64| n / NODE + u64::from(n % NODE != 0);
        let mut nodes = nodes_for(cells);
        for delta in self.readers.values() {
            let n = u64::try_from(delta.len()).unwrap_or(u64::MAX);
            edges = edges.saturating_add(n);
            nodes = nodes.saturating_add(nodes_for(n).max(1));
        }
        let edge_bytes = u64::try_from(size_of::<(Name, bool)>()).unwrap_or(u64::MAX);
        let cell_bytes = u64::try_from(size_of::<(CellId, SMap<'a, Name, bool>)>()).unwrap_or(u64::MAX);
        let bytes = edges.saturating_mul(edge_bytes).saturating_add(cells.saturating_mul(cell_bytes));
        IndexCost { writes: self.writes, edges, bytes, allocations: nodes, phase_allocations_max: 0, runs: 0, seals: 0, exact: false }
    }
}

#[cfg(test)]
mod compact_reader_edits_tests {
    use super::{
        Alloc, CapVec, Cell, CellId, CompactEdge, CompactParts, DigestKey, EDGE_PAGE, EdgeRun, EditsRepr,
        Kind, MAX_READER_ID, Mapped, Name, NameKey, Paired, Plant, ReaderEdits, ReaderIndex,
        ReaderIndexOverflow, SMap, TailEdge, canonicalize, cell_index, edge_cell, edge_pages,
        edge_pair_key, edge_reader, edge_reads, guard_column, merge_compact_runs, merge_readers,
        name_index, name_order, rank_of, tail_into_compact, tail_pair_key, try_edge_pack,
        try_guarded_column, try_tail_pack,
    };
    use crate::test_support::Require;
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
    fn refused_radix_scratch_stops_canonicalization() {
        let fail = blaze_own::testing::FailAt::at(blaze_own::testing::heap().alloc(), 0);
        let erased = blaze_own::Erased::new(&fail);
        let mut values = [0u32; 1024];
        values[0] = 1;
        let result = canonicalize(&mut values, erased.handle(), |&v| v);
        assert!(matches!(result, Err(ReaderIndexOverflow::SortScratch(_))));
        assert_eq!(values[0], 1);
    }

    #[test]
    fn radix_reader_order_matches_derived_order_across_kinds() -> Result<(), ReaderIndexOverflow> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut pairs = guard_column(CapVec::new(), alloc);
        for kind in Kind::ALL.into_iter().rev() {
            for i in (0..64).rev() {
                let id = mk_cell(kind, i / 8, i / 2);
                with alloc = alloc { pairs.try_push((id, mk_name(Kind::BodyCheck, i))) }.map_err(|r| r.why)?;
            }
        }
        let mut expected = guard_column(with alloc = alloc { pairs.try_clone_in() }?, alloc);
        expected.sort_unstable();
        canonicalize(&mut pairs, alloc, |&(id, reader)| (name_order(id.of), id.cell.0, name_order(reader)))?;
        assert_eq!(pairs.as_slice(), expected.as_slice());
        Ok(())
    }

    #[test]
    fn merge_readers_matches_every_four_reader_membership_and_edit() -> Result<(), blaze_own::AllocFailure> {
        let alloc = blaze_own::testing::heap().shared();
        let mut names = [0, 1, 2, 3].map(|n| mk_name(Kind::BodyCheck, n));
        names.sort_unstable();
        let mut base = guard_column(CapVec::new(), alloc.local());
        let mut edits = try_guarded_column(4, alloc.local())?;
        let mut expected = try_guarded_column(4, alloc.local())?;
        for bits in 0u32..16 {
            for mut writes in 0u32..81 {
                base.clear();
                edits.clear();
                expected.clear();
                for (i, &name) in names.iter().enumerate() {
                    let present = bits & (1 << i) != 0;
                    if present {
                        with alloc = alloc.local() { base.push(name) };
                    }
                    let edit = writes % 3;
                    writes /= 3;
                    if edit != 0 {
                        with alloc = alloc.local() { edits.push((name, edit == 2)) };
                    }
                    if edit == 2 || (edit == 0 && present) {
                        with alloc = alloc.local() { expected.push(name) };
                    }
                }
                with alloc = alloc.local() { merge_readers(&mut base, edits.iter().copied()) }?;
                assert_eq!(base.as_slice(), expected.as_slice());
            }
        }
        Ok(())
    }

    fn mk_cell(kind: Kind, owner: u32, tag: u32) -> CellId {
        let mut bytes = [0u8; 16];
        bytes[..4].copy_from_slice(&tag.to_le_bytes());
        CellId { of: mk_name(kind, owner), cell: Cell(bytes) }
    }

    #[test]
    fn compact_limits_reject_overflow_without_large_tables() {
        let too_large = MAX_READER_ID + 1;
        let error = ReaderIndexOverflow::ReaderIdOverflow(too_large);
        assert_eq!(try_edge_pack(0, too_large, true), Err(error));
        assert_eq!(try_tail_pack(0, too_large, false, 0), Err(error));
        let tail = try_tail_pack(u32::MAX, MAX_READER_ID, true, u32::MAX).require("largest tail");
        assert_eq!(tail_unpack(tail), (u32::MAX, MAX_READER_ID, u32::MAX, true));
        assert_eq!(try_edge_pack(u32::MAX, MAX_READER_ID, true), Ok(tail_into_compact(tail)));
        if let Ok(max) = usize::try_from(u32::MAX) {
            assert_eq!(name_index(max), Ok(u32::MAX));
            assert_eq!(cell_index(max), Ok(u32::MAX));
            if let Some(next) = max.checked_add(1) {
                assert_eq!(name_index(next), Err(ReaderIndexOverflow::NameIndexOverflow(next)));
                assert_eq!(cell_index(next), Err(ReaderIndexOverflow::CellIndexOverflow(next)));
            }
        }
    }

    #[test]
    fn retain_rejects_missing_edges_and_bad_ranks() -> Result<(), ReaderIndexOverflow> {
        let alloc = blaze_own::testing::heap().shared();
        let cell = mk_cell(Kind::Signature, 1, 1);
        let mut index = Paired::new_in(alloc, Plant::None);
        for i in 0..3 {
            index.try_write(cell, mk_name(Kind::BodyCheck, i), false)?;
        }
        let mut edits = index.try_finish(alloc)?;
        let last = edits.get(2).require("third write");
        let EditsRepr::Compact(CompactParts { edges, .. }) = &mut edits.repr else { panic!("expected compact edits") };
        edges.pages[0][1] = try_edge_pack(u32::MAX, 0, false)?;
        assert_eq!(edits.retain_added(), Err(ReaderIndexOverflow::InvalidEdge(1)));
        // The first write was removed. The guard preserved the bad edge and the suffix.
        assert_eq!(edits.len(), 2);
        assert_eq!(edits.get(1), Some(last));
        let EditsRepr::Compact(CompactParts { edges, .. }) = &mut edits.repr else { panic!("expected compact edits") };
        let original_len = edges.len();
        edges.truncate(0);
        edges.len = original_len; // Plant a missing directory without leaking its pages.
        assert_eq!(edits.retain_added(), Err(ReaderIndexOverflow::InvalidEdge(0)));
        Ok(())
    }

    #[test]
    fn refused_live_merge_preserves_every_run_and_retries() -> Result<(), ReaderIndexOverflow> {
        let cell = mk_cell(Kind::Signature, 1, 1);
        let [a, b, c, d] = [0, 1, 2, 3].map(|n| mk_name(Kind::BodyCheck, n));
        // Each of the three outputs allocates a directory and a page.
        for offset in 0..6 {
            let fail = blaze_own::testing::FailAt::never(blaze_own::testing::heap().shared());
            let erased = blaze_own::Erased::new(&fail);
            let alloc = erased.shared();
            let mut index = Paired::new_in(alloc, Plant::None);
            for reader in [a, b, c] {
                index.try_write(cell, reader, true)?;
            }
            index.seal()?;
            index.try_write(cell, d, true)?;
            index.seal()?;
            index.try_write(cell, a, false)?;
            let before = index.cost();
            assert_eq!(before.runs, 2);
            fail.fail_at(fail.seen() + offset);
            assert!(matches!(index.seal(), Err(ReaderIndexOverflow::Allocation(_))));
            let after = index.cost();
            assert_eq!((after.runs, after.seals, after.edges, after.writes),
                (before.runs, before.seals, before.edges, before.writes));
            let edits = index.try_finish(alloc)?;
            let group = edits.edits_of(cell).ok_or(ReaderIndexOverflow::MissingRun)?;
            assert_eq!(group.len(), 4);
            for reader in [a, b, c, d] {
                assert_eq!(group.get(&reader), Some(reader != a));
            }
        }
        Ok(())
    }

    #[test]
    fn finish_refuses_an_empty_run_in_a_nonempty_index() -> Result<(), ReaderIndexOverflow> {
        let alloc = blaze_own::testing::heap().shared();
        let mut index = Paired::new_in(alloc, Plant::None);
        let empty = EdgeRun::new(0, alloc)?;
        with alloc = alloc.local() { index.runs.push(empty) };
        assert!(matches!(index.try_finish(alloc), Err(ReaderIndexOverflow::MissingRun)));
        Ok(())
    }

    #[test]
    fn merge_reports_overflow_in_the_remaining_run() -> Result<(), ReaderIndexOverflow> {
        let alloc = blaze_own::testing::heap().shared();
        let mut old = EdgeRun::new(1, alloc)?;
        old.push(try_edge_pack(0, 0, true).require("valid reader"))?;
        let mut new = EdgeRun::new(3, alloc)?;
        new.push(try_edge_pack(0, 0, false).require("valid reader"))?;
        new.push(try_edge_pack(0, 1, true).require("valid reader"))?;
        new.push(try_edge_pack(0, 2, true).require("valid reader"))?;
        let result = merge_compact_runs(&mut old, &mut new, alloc, Ok, |edge| {
            let rank = rank_of(&[0, 1, MAX_READER_ID + 1], edge_reader(edge))?;
            try_edge_pack(edge_cell(edge), rank, edge_reads(edge))
        });
        assert!(matches!(result, Err(ReaderIndexOverflow::ReaderIdOverflow(id)) if id == MAX_READER_ID + 1));
        Ok(())
    }

    #[test]
    fn fallible_mixed_merge_keeps_the_newest_write() -> Result<(), ReaderIndexOverflow> {
        let alloc = blaze_own::testing::heap().shared();
        let reader = mk_name(Kind::BodyCheck, 3);
        let cell = mk_cell(Kind::Signature, 2, 1);
        let mut paired = Paired::new_in(alloc, Plant::None);
        paired.try_write_reader_batch(reader, &[cell], true)?;
        let older = paired.try_finish_in(alloc, Alloc::from(alloc))?;
        assert_eq!(older.get(0), Some(((cell, reader), true)));
        let mut mapped = Mapped::new_in(alloc, Plant::None);
        mapped.try_write(cell, reader, false)?;
        let newer = mapped.try_finish(alloc)?;
        let merged = ReaderEdits::try_merge_newer(older, newer, alloc)?;
        assert_eq!(merged.len(), 1);
        assert_eq!(merged.get(0), Some(((cell, reader), false)));
        Ok(())
    }

    #[test]
    fn bounded_pages_preserve_newest_membership_through_retirement_and_finish() -> Result<(), ReaderIndexOverflow> {
        let alloc = blaze_own::testing::heap().shared();
        let mut index = Paired::new_in(alloc, Plant::None);
        let mut out = guard_column(CapVec::new(), alloc.local());
        // Neither a reader batch nor a cell's finished group divides a page.
        let mut cells = try_guarded_column(257, alloc.local())?;
        with alloc = alloc.local() { cells.try_extend_from_iter((0..257).map(|tag| mk_cell(Kind::Signature, 1, tag))) }?;
        let mut readers = try_guarded_column(257, alloc.local())?;
        with alloc = alloc.local() { readers.try_extend_from_iter((0..257).map(|i| mk_name(Kind::BodyCheck, i))) }?;
        let count = readers.len() * cells.len();
        // A phase reservation and the two write paths must share the same cap.
        index.reserve(count)?;
        assert!(index.tail.capacity() <= EDGE_PAGE);
        for &reader in readers.iter() {
            index.try_write_reader_batch(reader, &cells, true)?;
        }
        assert_eq!(crate::pages::bep7::sat_usize(index.seals), (count - 1) / EDGE_PAGE);
        assert!(index.tail.capacity() <= EDGE_PAGE);
        with alloc = alloc.local() { index.edits_of(cells[0], &mut out) }?;
        assert_eq!(out.len(), readers.len());
        for &reader in readers.iter() {
            index.try_write(cells[0], reader, false)?;
        }
        for &cell in cells.iter() {
            with alloc = alloc.local() { index.edits_of(cell, &mut out) }?;
            assert_eq!(out.len(), readers.len());
            assert!(out.iter().all(|&(_, reads)| reads == (cell != cells[0])));
        }
        assert_eq!(crate::pages::bep7::sat_usize(index.seals), edge_pages(count) + 1);
        assert!(index.cost().bytes < 2 * 1024 * 1024);
        let mut finished = index.try_finish(alloc)?;
        let EditsRepr::Compact(CompactParts { edges, .. }) = &finished.repr else { panic!("expected compact edits") };
        assert!(edges.pages.len() > 1);
        assert!(edges.pages.iter().all(|page| page.capacity() <= EDGE_PAGE));
        assert_eq!(finished.len(), count);
        for &cell in cells.iter() {
            let group = finished.edits_of(cell).require("cell in finished delta");
            assert_eq!(group.len(), readers.len());
            for reader in readers.iter() {
                assert_eq!(group.get(reader), Some(cell != cells[0]));
            }
        }
        finished.retain_added()?;
        assert_eq!(finished.len(), count - readers.len());
        assert!(finished.edits_of(cells[0]).is_none());
        assert_eq!(finished.pairs().count(), finished.len());
        Ok(())
    }

    #[test]
    fn compact_finish_memory_footprint_and_oracle_equivalence() -> Result<(), ReaderIndexOverflow> {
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
                paired.try_write(cid, reader, reads)?;
                mapped.try_write(cid, reader, reads)?;
                oracle.insert((cid, reader), reads);
            }
        }
        // Overwrite a subset to exercise newest-wins and seal transitions.
        let mut scratch = guard_column(CapVec::new(), alloc.local());
        with alloc = alloc.local() { paired.edits_of(mk_cell(Kind::Signature, 0, 0), &mut scratch) }?;
        for i in 0..50u32 {
            let cid = mk_cell(if i % 3 == 0 { Kind::Signature } else { Kind::Given }, i % 25, i);
            let reader = mk_name(Kind::BodyCheck, (i * 7) % 100);
            let reads = i % 2 == 0;
            paired.try_write(cid, reader, reads)?;
            mapped.try_write(cid, reader, reads)?;
            oracle.insert((cid, reader), reads);
        }

        let compact = paired.try_finish(alloc)?;
        let flat = mapped.try_finish(alloc)?;
        let mut expected = try_guarded_column(oracle.len(), alloc.local())?;
        with alloc = alloc.local() { expected.try_extend_from_iter(oracle.iter().map(|(&k, &v)| (k, v))) }?;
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
        for column in [&compact, &flat] {
            let entries = column.iter().flat_map(|(id, delta)| delta.iter().map(move |pair| (id, pair)));
            assert!(entries.eq(expected.iter().map(|&((id, reader), added)| (id, (reader, added)))));
            assert!(column.pairs().eq(expected.iter().copied()));
        }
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
        let dc = compact.edits_of(present).require("present cell in compact");
        let df = flat.edits_of(present).require("present cell in flat");
        assert_eq!(dc.len(), df.len());
        assert!(dc.iter().eq(df.iter()));
        for r in 0..100u32 {
            let reader = mk_name(Kind::BodyCheck, r);
            assert_eq!(dc.get(&reader), df.get(&reader));
            assert_eq!(dc.get(&reader), oracle.get(&(present, reader)).copied());
        }
        assert_eq!(dc.get(&mk_name(Kind::Units, 999)), None);
        Ok(())
    }

    #[test]
    fn compact_empty_single_retain_and_merge_equivalence() -> Result<(), ReaderIndexOverflow> {
        let alloc = blaze_own::testing::heap().shared();

        // Empty index.
        let empty_p = Paired::new_in(alloc, Plant::None).try_finish(alloc)?;
        let empty_m = Mapped::new_in(alloc, Plant::None).try_finish(alloc)?;
        assert!(empty_p.is_empty() && empty_m.is_empty());
        assert_eq!(empty_p.len(), 0);
        assert_eq!(empty_p.get(0), None);
        assert!(empty_p.iter().next().is_none());
        assert!(!empty_p.any_removed_of(Kind::Given));

        // Single-edge index (both `true` and `false`).
        let c0 = mk_cell(Kind::Given, 1, 1);
        let r0 = mk_name(Kind::BodyCheck, 1);
        let mut p1 = Paired::new_in(alloc, Plant::None);
        p1.try_write(c0, r0, true)?;
        p1.try_write(c0, r0, false)?;
        let mut single = p1.try_finish(alloc)?;
        assert_eq!(single.len(), 1);
        assert_eq!(single.get(0), Some(((c0, r0), false)));
        assert!(single.any_removed_of(Kind::Given));
        single.retain_added()?;
        assert!(single.is_empty());
        assert_eq!(single.byte_size(), 0);
        assert!(!single.any_removed_of(Kind::Given));
        assert!(single.edits_of(c0).is_none());

        // `try_retain` and `try_merge_newer` across Compact + Compact and Compact + Flat.
        let c1 = mk_cell(Kind::Signature, 2, 2);
        let c2 = mk_cell(Kind::Given, 3, 3);
        let r1 = mk_name(Kind::BodyCheck, 10);
        let r2 = mk_name(Kind::BodyCheck, 20);

        let mut p_old = Paired::new_in(alloc, Plant::None);
        p_old.try_write(c0, r0, true)?;
        p_old.try_write(c1, r1, true)?;
        p_old.try_write(c1, r2, false)?;
        let mut old_c = p_old.try_finish(alloc)?;

        let mut m_old = Mapped::new_in(alloc, Plant::None);
        m_old.try_write(c0, r0, true)?;
        m_old.try_write(c1, r1, true)?;
        m_old.try_write(c1, r2, false)?;
        let mut old_f = m_old.try_finish(alloc)?;

        let filter = |id: CellId, reader: Name, _added: bool| -> Result<bool, ReaderIndexOverflow> { Ok(!(id == c1 && reader == r1)) };
        old_c.try_retain(filter)?;
        old_f.try_retain(filter)?;
        assert!(old_c.pairs().eq(old_f.pairs()));

        let mut p_new = Paired::new_in(alloc, Plant::None);
        p_new.try_write(c0, r0, false)?;
        p_new.try_write(c2, r2, true)?;
        let new_c = p_new.try_finish(alloc)?;

        let mut m_new = Mapped::new_in(alloc, Plant::None);
        m_new.try_write(c0, r0, false)?;
        m_new.try_write(c2, r2, true)?;
        let new_f = m_new.try_finish(alloc)?;

        let merged_cc = ReaderEdits::try_merge_newer(old_c, new_c, alloc)?;
        let merged_ff = ReaderEdits::try_merge_newer(old_f, new_f, alloc)?;
        assert!(merged_cc.pairs().eq(merged_ff.pairs()));
        assert_eq!(merged_cc.len(), 3);
        assert_eq!(merged_cc.edits_of(c0).and_then(|d| d.get(&r0)), Some(false));
        assert_eq!(merged_cc.edits_of(c1).and_then(|d| d.get(&r2)), Some(false));
        assert_eq!(merged_cc.edits_of(c2).and_then(|d| d.get(&r2)), Some(true));

        // Compact + Flat merge keeps compact representation.
        let single_flat = ReaderEdits::from_single(c2, r0, true, alloc);
        let merged_cf = ReaderEdits::try_merge_newer(merged_cc, single_flat, alloc)?;
        assert_eq!(merged_cf.len(), 4);
        assert_eq!(merged_cf.edits_of(c2).and_then(|d| d.get(&r0)), Some(true));
        assert_eq!(merged_cf.edits_of(c2).and_then(|d| d.get(&r2)), Some(true));
        Ok(())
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
        let mut raw_tail = guard_column(CapVec::<(u32, u32, u32, bool)>::new(), alloc.local());
        let mut packed_tail = guard_column(CapVec::<TailEdge>::new(), alloc.local());
        let mut raw_compact = guard_column(CapVec::<(u32, u32, bool)>::new(), alloc.local());
        let mut packed_compact = guard_column(CapVec::<CompactEdge>::new(), alloc.local());

        // Push in scrambled order plus >= 8,192 synthetic records to force the LSD radix kernel.
        for &c in cells.iter().rev() {
            for &r in readers.iter().rev() {
                for &p in places.iter().rev() {
                    for reads in [true, false] {
                        let t = try_tail_pack(c, r, reads, p).require("31-bit reader");
                        assert_eq!(tail_unpack(t), (c, r, p, reads));
                        let ce = tail_into_compact(t);
                        assert_eq!((edge_cell(ce), edge_reader(ce), edge_reads(ce)), (c, r, reads));
                        assert_eq!(tail_pair_key(t), edge_pair_key(ce));
                        with alloc = alloc.local() { raw_tail.push((c, r, p, reads)) };
                        with alloc = alloc.local() { packed_tail.push(t) };
                    }
                }
                for reads in [true, false] {
                    with alloc = alloc.local() { raw_compact.push((c, r, reads)) };
                    with alloc = alloc.local() { packed_compact.push(try_edge_pack(c, r, reads).require("31-bit reader")) };
                }
            }
        }
        for i in 0..8_192u32 {
            let c = i.wrapping_mul(2_654_435_761);
            let r = i.wrapping_mul(1_597_334_677) & MAX_READER_ID;
            let p = i.wrapping_mul(2_246_822_519);
            let reads = (i & 1) != 0;
            with alloc = alloc.local() { raw_tail.push((c, r, p, reads)) };
            with alloc = alloc.local() { packed_tail.push(try_tail_pack(c, r, reads, p).require("31-bit reader")) };
            with alloc = alloc.local() { raw_compact.push((c, r, reads)) };
            with alloc = alloc.local() { packed_compact.push(try_edge_pack(c, r, reads).require("31-bit reader")) };
        }

        raw_tail.sort_unstable();
        blaze_sort::sort_in(Alloc::from(alloc), &mut packed_tail).require("tail radix sort");
        assert_eq!(packed_tail.len(), raw_tail.len());
        for (&got, &want) in packed_tail.iter().zip(raw_tail.iter()) {
            assert_eq!(tail_unpack(got), want);
        }

        raw_compact.sort_unstable();
        blaze_sort::sort_in(Alloc::from(alloc), &mut packed_compact).require("compact radix sort");
        assert_eq!(packed_compact.len(), raw_compact.len());
        for (&got, &want) in packed_compact.iter().zip(raw_compact.iter()) {
            assert_eq!((edge_cell(got), edge_reader(got), edge_reads(got)), want);
        }
    }

    #[test]
    fn paired_seal_and_finish_radix_matches_reference_csr() -> Result<(), ReaderIndexOverflow> {
        let alloc = blaze_own::testing::heap().shared();
        let mut paired = Paired::new_in(alloc, Plant::None);
        let mut mapped = Mapped::new_in(alloc, Plant::None);
        let mut scratch = guard_column(CapVec::new(), alloc.local());

        // 12,000 writes (> LSD_FROM * d^2) with multi-cell definers, single-cell definers,
        // duplicate pairs in the same tail with alternating add/remove bits, and multiple seals.
        paired.reserve(12_000)?;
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
            paired.try_write(cell, reader, reads)?;
            mapped.try_write(cell, reader, reads)?;
            // Duplicate write of the same pair in the same tail with opposite bit (newest must win).
            if i % 11 == 0 {
                paired.try_write(cell, reader, !reads)?;
                mapped.try_write(cell, reader, !reads)?;
            }
            if i == 5_999 {
                with alloc = alloc.local() { paired.edits_of(cell, &mut scratch) }?;
            }
        }

        let compact = paired.try_finish(alloc)?;
        let flat = mapped.try_finish(alloc)?;
        assert!(compact.pairs().eq(flat.pairs()), "radix-sorted Paired::try_finish must match Mapped::try_finish");

        // Feed both into `Readers` CSR and verify byte-for-byte identical CSR structure.
        let mut csr_compact = crate::engine::Readers::new_in(alloc);
        let mut csr_flat = crate::engine::Readers::new_in(alloc);
        csr_compact.apply_edits(&compact);
        csr_flat.apply_edits(&flat);
        assert_eq!(csr_compact, csr_flat, "CSR built from radix-sorted Paired::try_finish must match reference");
        Ok(())
    }

    #[test]
    fn control_tail_radix_pack_bug_is_caught() {
        use blaze_sim::{Broke, Config as SimConfig, Tape, control};
        use crate::sim::broke_oracle;

        let alloc = blaze_own::testing::heap().shared();
        const MISMATCH: &str = "tail radix order differs from reference";
        control(SimConfig::cases(32), false, true, MISMATCH, |tape: &Tape, drop_place_msb: bool| -> Result<(), Broke> {
            let mut raw = guard_column(CapVec::<(u32, u32, u32, bool)>::new(), alloc.local());
            let mut packed = guard_column(CapVec::<TailEdge>::new(), alloc.local());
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
                with alloc = alloc.local() { raw.push((c, r, p, reads)) };
                let mut edge = try_tail_pack(c, r, reads, p).require("31-bit reader");
                if drop_place_msb {
                    // Planted bug: drop bit 31 of `place` from `w1`, breaking ordering across 2^31.
                    edge.1 &= !1;
                }
                with alloc = alloc.local() { packed.push(edge) };
            }
            raw.sort_unstable();
            blaze_sort::sort_in(Alloc::from(alloc), &mut packed).require("radix sort");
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
