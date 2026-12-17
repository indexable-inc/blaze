//! The per-task recorder of every read (end-state.md D157): ONE list a task fills while it runs,
//! of the names cells its walks and rows consulted (lane CELL's [`NameCell`], put through
//! [`CellSink`]; a crate's lang rows are one, [`NameCell::Lang`]), the heads it read and the impl buckets it read. The
//! list is sorted and deduplicated ONCE, when the task ends ([`Recorder::finish`], rule 25):
//! what a task read is then a function of its questions, never of the order it asked them.
//!
//! A recorder is the task's own (made in its frame, dropped with it); the tables it records
//! reads of hold no per-task cache, so a read is listed for EVERY task that asks it, not only
//! for the first (front2 reads.rs, "What is not listed": the old world's cause).
//!
//! A read is not given its digest here: the merge decides each cell's digest from the same
//! tables a later run checks it against (names_cells.rs `seen_in`), so the two cannot disagree.

use core::cell::{Cell, OnceCell, RefCell};

pub use super::dense_reads::BodyReadScratch;

use blaze_id::ItemKey;
use blaze_own::{Alloc, cap::{Box, Vec}};
use blaze_hash::cap::{Map, Set};
use crate::guarded::{Covariant, ExtendScratch, dedup_sorted};
use blaze_scope::cell_key::{BindingKeys, CellKey};
use blaze_scope::names_cells::{CellSink, NameCell, Section, name_bloom_bits};
use blaze_surface::Namespace;

/// The most reads one task keeps before it is refused (rule 18): a body that reads more is
/// [`ReadsFull`], never a list cut short.
pub const MOST_READS: usize = 1 << 20;
const MEMO_LIMIT: usize = 1 << 16;

/// One read of a task. Ordered (and so sorted) by its derived `Ord`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum TableRead {
    /// A cell of a crate's names, as lane CELL defines it (its `CrateScope` record's cell table).
    Names(NameCell),
    /// Tokens consumed while reading the declaration. The CLI places this on the
    /// signature part of the physical file, or the expansion that supplied it.
    Signature { key: ItemKey },
    /// Tokens consumed while lowering or evaluating the definition, including its body.
    Text { key: ItemKey },
    /// Raw bytes of a source file (e.g. to compute `line!()` / `column!()` coordinates in a head
    /// or body): placed on the file's `FileItems` `WHOLE` cell so shifting a line invalidates any
    /// cached head or body that observed line/column positions, even when the file's surface
    /// digest (`Section::Items`) did not change.
    File { krate: [u8; 8], file: u32 },
    /// A head read whole: the item by its checker key's 16 bytes (front2 reads.rs `Fact::key`,
    /// big-endian) and which part (the `FactKind` byte: signature, predicates, ADT, ..).
    Head { item: [u8; 16], part: u8 },
    /// One crate's impl bucket (crate: its key's first 16 bytes, all zero for a fact of the
    /// whole graph; bucket: [`bucket_cell`], or [`UNFILED`], or [`INCOHERENT`]).
    Impls { krate: [u8; 16], bucket: [u8; 16] },
}

/// The bucket cell of a crate's list of impls filed under no bucket.
pub const UNFILED: [u8; 16] = [0xff; 16];
/// The bucket cell of the one fact "which crates may write incoherent impls".
pub const INCOHERENT: [u8; 16] = [0xfe; 16];

const BUCKET_DOMAIN: &str = "blaze-ladder front2 tables bucket cell 1";

/// The cell of an impl bucket by its key's bytes (blaze-scope items_record `BucketKey::bytes`).
pub fn bucket_cell(key: &[u8]) -> [u8; 16] {
    let id = blaze_id::ContentId::of(BUCKET_DOMAIN, key);
    let mut cell = [0u8; 16];
    for (byte, source) in cell.iter_mut().zip(id.0) {
        *byte = source;
    }
    cell
}

/// Which record a read is of: what the engine names the read by (its `CellId`'s `Name`), with
/// [`TableRead::cell`] as the cell.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ReadOf {
    /// The `CrateScope` record of the crate whose keys begin with these 8 bytes.
    Names { krate: [u8; 8] },
    /// The input text of an item. Its physical source is placed by the plan.
    Source { key: ItemKey },
    /// The whole raw text of a crate's source file (`Kind::FileItems`, `WHOLE`).
    File { krate: [u8; 8], file: u32 },
    /// The head record of the item (its checker key's 16 bytes).
    Head { item: [u8; 16] },
    /// The impl table of the crate (its key's first 16 bytes; zero: the whole graph's fact).
    Impls { krate: [u8; 16] },
}

/// A canonical identity used while recording.  A caller that already knows the engine cell
/// can provide it so aliases that answer the same cell do not occupy separate recorder slots.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct PlacedCell {
    pub kind: u8,
    pub subject: [u8; 32],
    pub cell: [u8; 16],
}

/// A stretch-certified target. For the life of a recorder each slot must always
/// denote the same complete placed identity, including its record kind.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CoarseRead {
    pub slot: u32,
    pub placed: PlacedCell,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum ReadKey {
    Raw(TableRead),
    Placed(PlacedCell),
}

impl TableRead {
    /// The record the read is of.
    pub fn of(self) -> ReadOf {
        match self {
            TableRead::Names(cell) => ReadOf::Names { krate: cell.crate_prefix() },
            TableRead::Signature { key } | TableRead::Text { key } => ReadOf::Source { key },
            TableRead::File { krate, file } => ReadOf::File { krate, file },
            TableRead::Head { item, .. } => ReadOf::Head { item },
            TableRead::Impls { krate, .. } => ReadOf::Impls { krate },
        }
    }

    /// The read's cell in its record ([`TableRead::of`]): a names cell's key, a head's part, an
    /// impl table's bucket.
    pub fn cell(self) -> [u8; 16] {
        match self {
            TableRead::Names(cell) => cell.key(),
            TableRead::Signature { .. } => *b"signature tokens",
            TableRead::Text { .. } => *b"definition text\0",
            TableRead::File { file, .. } => {
                let mut cell = *b"file bytes\0\0\0\0\0\0";
                for (byte, source) in cell.iter_mut().skip(12).zip(file.to_le_bytes()) {
                    *byte = source;
                }
                cell
            }
            TableRead::Head { part, .. } => {
                let mut cell = [0u8; 16];
                let [first, ..] = &mut cell;
                *first = part;
                cell
            }
            TableRead::Impls { bucket, .. } => bucket,
        }
    }

    /// A workspace places this question on its physical outline or expansion producer.
    /// A standalone check asks its `Make` for the item input directly.
    pub fn is_source(self) -> bool {
        matches!(self, Self::Signature { .. } | Self::Text { .. } | Self::File { .. })
    }

    /// Returns the 8-byte crate prefix (`CrateItemKey::prefix`) of the crate semantically
    /// referenced by this read, or `None` for speculative impl-bucket probes and crate-level
    /// metadata scans (`TableRead::Impls`, `TableRead::File`, `NameCell::Root`, `Lang`,
    /// `Incoherent`, `InternalSymbols`, `Links`, `Exports`, `ImplRows`, `Files`, `Extensions`,
    /// `CfgAtoms`, `Whole`).
    #[inline]
    pub fn semantic_dep_prefix(self) -> Option<[u8; 8]> {
        match self {
            TableRead::Names(
                NameCell::Binding { module, .. }
                | NameCell::Module { module }
                | NameCell::Textual { module },
            ) => Some(module.crate_prefix()),
            TableRead::Names(NameCell::Item { key } | NameCell::Expansion { call: key }) => {
                Some(key.crate_prefix())
            }
            TableRead::Names(NameCell::Members { owner } | NameCell::Variants { owner }) => {
                Some(owner.crate_prefix())
            }
            TableRead::Names(NameCell::MemberOf { member }) => Some(member.crate_prefix()),
            TableRead::Names(NameCell::VariantOf { variant }) => Some(variant.crate_prefix()),
            TableRead::Names(NameCell::Beginning { first }) | TableRead::Head { item: first, .. } => {
                let [a, b, c, d, e, f, g, h, ..] = first;
                Some([a, b, c, d, e, f, g, h])
            }
            TableRead::Signature { key } | TableRead::Text { key } => Some(key.crate_prefix()),
            TableRead::Impls { .. }
            | TableRead::File { .. }
            | TableRead::Names(
                NameCell::Root { .. }
                | NameCell::Lang { .. }
                | NameCell::Incoherent { .. }
                | NameCell::InternalSymbols { .. }
                | NameCell::Links { .. }
                | NameCell::Exports { .. }
                | NameCell::ImplRows { .. }
                | NameCell::Files { .. }
                | NameCell::Extensions { .. }
                | NameCell::CfgAtoms { .. }
                | NameCell::Whole { .. },
            ) => None,
        }
    }
}

/// Where the view puts each read: the recorder, or a test's sink.
pub trait ReadSink {
    fn read(&self, read: TableRead);

    /// Which checker question the reads that follow answer (`Some`), or that its answer is in
    /// (`None`): blaze-typeck `World::asking`, handed down by the body's world (front2
    /// world_items.rs). A recorder counts each offer under the question's kind and, for a
    /// [`Asking::repeat`](blaze_typeck::Asking::repeat) under [`Repeats::Quiet`], offers
    /// nothing until the answer is in. A sink that lists every read keeps this default.
    fn asking(&self, ask: Option<blaze_typeck::Asking>) {
        let _ = ask;
    }

    /// The read of `module`'s own binding of `(ns, name)` (blaze-scope names_cells.rs
    /// `CellSink::put_binding`): the cell `NameCell::Binding { module, name: cell_key(ns, name) }`.
    /// This default derives the key per read; a recorder derives it once per DISTINCT read
    /// (blaze-scope cell_key.rs `BindingKeys`), byte-equal (rule 21).
    fn binding(&self, module: ItemKey, ns: Namespace, name: &str) {
        self.read(TableRead::Names(NameCell::Binding { module, name: blaze_scope::cell_key::cell_key(ns, name) }));
    }

    /// A read emitted from a high-frequency query path (`BodyHeadFacts`, `Tables::impls_read`,
    /// `collect_body_reads`) where the caller's sink may skip re-offering an already-recorded
    /// head, impl-bucket, or item key within the same body without changing the kept read list.
    fn read_once_hint(&self, read: TableRead) {
        self.read(read);
    }

    /// The read of a crate's `NameCell::Root { krate }`: a sink may deduplicate repeated root
    /// offers within one body without changing the kept read list.
    fn root(&self, krate: [u8; 8]) {
        self.read(TableRead::Names(NameCell::Root { krate }));
    }

    /// Whether offers are currently muted (a repeated question under [`Repeats::Quiet`]).
    fn is_muted(&self) -> bool {
        false
    }

    /// Whether the stretch's [`StretchFront`](super::task::StretchFront) reads have been seeded
    /// via [`Recorder::seed_preplaced`], so `body_world` does not need to replay them per body.
    fn front_seeded(&self) -> bool {
        false
    }
}

/// A [`ReadSink`] as the names walk's [`CellSink`]: each cell a [`TableRead::Names`], each
/// binding read handed on as the read itself, so the sink keys it ([`ReadSink::binding`]).
pub struct NamesInto<'s>(pub &'s dyn ReadSink);

impl CellSink for NamesInto<'_> {
    fn put(&self, cell: NameCell) {
        self.0.read(TableRead::Names(cell));
    }

    fn put_binding(&self, module: ItemKey, ns: Namespace, name: &str) {
        self.0.binding(module, ns, name);
    }
}

/// A task's reads were more than [`MOST_READS`] (rule 18).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ReadsFull {
    pub most: usize,
}

impl core::fmt::Display for ReadsFull {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "the task read more than {} cells (front2 tables/recorder.rs `MOST_READS`)", self.most)
    }
}

/// What a recorder is made from.
pub struct RecorderOpts<'a> {
    /// The task's frame: the list lives there and leaves with the task's result.
    pub alloc: Alloc<'a>,
}

/// What a recorder was offered and what it kept (the Bodies stage's reads line, blaze-cli
/// engine_bodies.rs): `offered` every read put, repeats too; `kept` the distinct ones, the
/// list [`Recorder::finish`] sorts; `sort_compares` the compares that sort made. A body that
/// resolves hundreds of paths in a handful of scopes offers thousands and keeps tens.
///
/// THE FLOOR (rule 67): `offered == kept`, 1.0 offers per kept read, when every question a
/// body asks is distinct and each answer offers each of its cells once. `memo` are the offers
/// a repeated question did not make ([`Repeats::Quiet`]); `filtered` the repeats the
/// membership filters answered; `covered` the kept fine cells of a
/// crate's names whose whole section the body had already read (counted, still kept: a coarse
/// read covering fine ones changes the list, so it is the list's own change, not this one).
/// `by_kind` splits `offered` by the checker question being answered (blaze-typeck
/// `QUESTION_KINDS`, then [`OUTSIDE_ASKS`]: setup, lowering and the verdict's own fact reads).
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct ReadTally {
    pub offered: u64,
    pub kept: u64,
    pub sort_compares: u64,
    pub memo: u64,
    pub filtered: u64,
    pub covered: u64,
    pub by_kind: [u64; ASK_SLOTS],
}

/// The [`ReadTally::by_kind`] slot of reads made outside any checker question.
pub const OUTSIDE_ASKS: usize = blaze_typeck::QUESTION_KINDS.len();
/// The slots of [`ReadTally::by_kind`]: each question kind, then [`OUTSIDE_ASKS`].
pub const ASK_SLOTS: usize = OUTSIDE_ASKS + 1;

impl ReadTally {
    /// Both summed, saturating (the stage sums its bodies').
    pub fn add(&mut self, other: ReadTally) {
        self.offered = self.offered.saturating_add(other.offered);
        self.kept = self.kept.saturating_add(other.kept);
        self.sort_compares = self.sort_compares.saturating_add(other.sort_compares);
        self.memo = self.memo.saturating_add(other.memo);
        self.filtered = self.filtered.saturating_add(other.filtered);
        self.covered = self.covered.saturating_add(other.covered);
        for (a, b) in self.by_kind.iter_mut().zip(other.by_kind.iter()) {
            *a = a.saturating_add(*b);
        }
    }

    /// The slot's name: a question kind's, or `outside` ([`OUTSIDE_ASKS`]).
    pub fn kind_name(slot: usize) -> &'static str {
        blaze_typeck::QUESTION_KINDS.get(slot).copied().unwrap_or("outside")
    }

    /// The `most` slots that offered most, largest first, ties by slot (deterministic, rule
    /// 25); empty slots left out.
    pub fn most_offering(&self, most: usize) -> ([(usize, u64); ASK_SLOTS], usize) {
        let mut slots = [(0usize, 0u64); ASK_SLOTS];
        for (s, pair) in slots.iter_mut().zip(self.by_kind.iter().copied().enumerate()) {
            *s = pair;
        }
        slots.sort_unstable_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
        let shown = slots.iter().take(most).take_while(|s| s.1 > 0).count();
        (slots, shown)
    }
}

/// How a recorder meets a repeated question (blaze-typeck `Asking::repeat`): the seam its
/// oracle runs both sides of (rule 78; tables/task.rs `compare_repeats`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Repeats {
    /// Every read of every answer is offered, repeats too (the recorder before the memo).
    Offer,
    /// A repeated question's reads were recorded at its first answer: none is offered.
    Quiet,
}

/// Maximum distinct `(module, ns, name)` bindings tracked in [`BindingSeenFilter`] (rule 18).
const MOST_SEEN_BINDINGS: usize = 1 << 16;

/// L0 direct-mapped slots in [`BindingSeenFilter`] (a power of two).
const BINDING_FILTER_L0: usize = 64;

/// Compact deduplication filter with `N` inline slots (`N` a power of two):
/// - Small working sets (`inline_len <= N`): linear scan over `inline[..inline_len]`, 0 allocations.
/// - Larger working sets (`inline_len == u8::MAX`): spills lazily into a scratch `HashSet` in
///   `alloc` and repurposes `inline` as an `N`-slot direct-mapped L0 cache in front of the set
///   (every inline slot holds a genuinely seen key migrated before switching modes, so an all-zero
///   key can never false-hit).
pub(super) struct SeenFilter<'a, K: Copy + Eq + core::hash::Hash, const N: usize> {
    inline: [Cell<K>; N],
    inline_len: Cell<u8>,
    overflow: RefCell<Option<Covariant<'a, Set<K>>>>,
}

impl<'a, K: Copy + Eq + core::hash::Hash, const N: usize> SeenFilter<'a, K, N> {
    pub(super) fn new(zero: K) -> Self {
        const {
            assert!(N > 0 && N.is_power_of_two() && N < 255);
        }
        Self {
            inline: core::array::from_fn(|_| Cell::new(zero)),
            inline_len: Cell::new(0),
            overflow: RefCell::new(None),
        }
    }

    #[inline]
    pub(super) fn contains(&self, key: K, slot: usize) -> bool {
        let len = self.inline_len.get();
        if len == u8::MAX {
            let Some(cell) = self.inline.get(slot & (N - 1)) else { return false };
            if cell.get() == key {
                return true;
            }
            if self.overflow.borrow().as_ref().is_some_and(|set| set.contains(&key)) {
                cell.set(key);
                return true;
            }
            return false;
        }
        for cell in self.inline.iter().take(usize::from(len)) {
            if cell.get() == key {
                return true;
            }
        }
        false
    }

    #[inline]
    pub(super) fn insert(&self, key: K, slot: usize, alloc: Alloc<'a>) {
        let len = self.inline_len.get();
        if len == u8::MAX {
            let mut overflow = self.overflow.borrow_mut();
            let set = overflow.get_or_insert_with(|| Covariant::new(Set::new(), alloc));
            with alloc = set.get().1 { set.insert(key); }
            if let Some(cell) = self.inline.get(slot & (N - 1)) {
                cell.set(key);
            }
            return;
        }
        let idx = usize::from(len);
        if let Some(cell) = self.inline.get(idx) {
            cell.set(key);
            self.inline_len.set(len.saturating_add(1));
            return;
        }
        // Migrate all `N` already-seen inline keys into the overflow set before enabling
        // direct-mapped L0 lookups so every inline slot holds a member of `set`.
        let mut overflow = self.overflow.borrow_mut();
        // clear() retains the allocation. Rehydrate on every transition, including reuse.
        let set = overflow.get_or_insert_with(|| Covariant::new(Set::new(), alloc));
        with alloc = set.get().1 {
            for cell in self.inline.iter() {
                set.insert(cell.get());
            }
            set.insert(key);
        }
        if let Some(cell) = self.inline.get(slot & (N - 1)) {
            cell.set(key);
        }
        self.inline_len.set(u8::MAX);
    }

    fn bytes(&self) -> usize {
        self.overflow.borrow().as_ref().map_or(0, |set| filter_bytes::<K>(set.capacity()))
    }

    fn clear(&self) {
        self.inline_len.set(0);
        if let Some(set) = self.overflow.borrow_mut().as_mut() {
            set.clear();
        }
    }
}

#[derive(Clone, Copy)]
struct BindingSeenEntry {
    hash: u64,
    module: ItemKey,
    ns: Namespace,
    at: u32,
    len: u32,
    next: u32,
}

impl BindingSeenEntry {
    fn name<'a>(&self, names: &'a [u8]) -> Option<&'a [u8]> {
        let start = usize::try_from(self.at).ok()?;
        let end = usize::try_from(self.at.checked_add(self.len)?).ok()?;
        names.get(start..end)
    }
}

struct BindingSeenState<'a> {
    entries: Covariant<'a, Vec<BindingSeenEntry>>,
    names: Covariant<'a, Vec<u8>>,
    buckets: Covariant<'a, Map<u64, u32>>,
}

/// Exact, collision-free deduplication filter for `(module, ns, name: &str)` binding offers:
/// compares full `(module, ns, name.as_bytes())` so hash collisions or reused stack `&str`
/// buffers can never produce false hits (rule 21), with a 64-slot L0 direct-mapped fast path.
struct BindingSeenFilter<'a> {
    l0: [Cell<u32>; BINDING_FILTER_L0],
    state: RefCell<BindingSeenState<'a>>,
}

#[inline]
fn binding_seen_hash(module: ItemKey, ns: Namespace, name: &str) -> u64 {
    use core::hash::Hasher as _;
    let mut h = blaze_hash::FixedHasher::default();
    h.write(&module.0.0);
    h.write_u8(ns.byte());
    h.write(name.as_bytes());
    h.finish()
}

impl<'a> BindingSeenFilter<'a> {
    fn new(alloc: Alloc<'a>) -> Self {
        Self {
            l0: [const { Cell::new(0) }; BINDING_FILTER_L0],
            state: RefCell::new(BindingSeenState {
                entries: Covariant::new(Vec::new(), alloc),
                names: Covariant::new(Vec::new(), alloc),
                buckets: Covariant::new(Map::new(), alloc),
            }),
        }
    }

    #[inline]
    fn contains(&self, module: ItemKey, ns: Namespace, name: &str) -> bool {
        let hash = binding_seen_hash(module, ns, name);
        let [low, ..] = hash.to_le_bytes();
        let Some(l0) = self.l0.get(usize::from(low) & (BINDING_FILTER_L0 - 1)) else { return false };
        let state = self.state.borrow();
        if state.entries.is_empty() {
            return false;
        }
        let name_bytes = name.as_bytes();
        if let Some(idx) = l0.get().checked_sub(1) {
            if usize::try_from(idx).ok().and_then(|i| state.entries.as_slice().get(i)).is_some_and(|entry| {
                entry.hash == hash
                    && entry.module == module
                    && entry.ns == ns
                    && entry.name(&state.names) == Some(name_bytes)
            }) {
                return true;
            }
        }
        let Some(&head) = state.buckets.get().0.get(&hash) else {
            return false;
        };
        let mut cur = head;
        while cur != u32::MAX {
            let Some(entry) = usize::try_from(cur).ok().and_then(|i| state.entries.as_slice().get(i)) else {
                break;
            };
            if entry.module == module
                && entry.ns == ns
                && entry.name(&state.names) == Some(name_bytes)
            {
                l0.set(cur.saturating_add(1));
                return true;
            }
            cur = entry.next;
        }
        false
    }

    fn insert(&self, module: ItemKey, ns: Namespace, name: &str) {
        let mut state = self.state.borrow_mut();
        if state.entries.len() >= MOST_SEEN_BINDINGS {
            return;
        }
        let (Ok(idx), Ok(at), Ok(len)) = (
            u32::try_from(state.entries.len()),
            u32::try_from(state.names.len()),
            u32::try_from(name.len()),
        ) else {
            return;
        };
        if at.checked_add(len).is_none() || idx == u32::MAX {
            return;
        }
        let hash = binding_seen_hash(module, ns, name);
        let [low, ..] = hash.to_le_bytes();
        let Some(l0) = self.l0.get(usize::from(low) & (BINDING_FILTER_L0 - 1)) else { return };
        let name_bytes = name.as_bytes();
        if let Some(&head) = state.buckets.get().0.get(&hash) {
            let mut cur = head;
            while cur != u32::MAX {
                let Some(entry) = usize::try_from(cur).ok().and_then(|i| state.entries.as_slice().get(i)) else {
                    break;
                };
                if entry.module == module
                    && entry.ns == ns
                    && entry.name(&state.names) == Some(name_bytes)
                {
                    l0.set(cur.saturating_add(1));
                    return;
                }
                cur = entry.next;
            }
        }
        let prev_head = state.buckets.get().0.get(&hash).copied().unwrap_or(u32::MAX);
        with alloc = state.names.get().1 {
            state.names.extend_from_slice(name_bytes);
            state.entries.push(BindingSeenEntry {
                hash,
                module,
                ns,
                at,
                len,
                next: prev_head,
            });
            state.buckets.insert(hash, idx);
        }
        l0.set(idx.saturating_add(1));
    }

    fn clear(&self) {
        for cell in self.l0.iter() {
            cell.set(0);
        }
        let mut state = self.state.borrow_mut();
        state.entries.clear();
        state.names.clear();
        state.buckets.clear();
    }
}

/// Lazily allocated recorder-persistent fast-skip filters shared across every item checked on
/// one [`Recorder`] (allocated in the recorder's scratch allocator so `ObservedReads` keeps a
/// minimal stack frame and consecutive items in a multi-item entry reuse warm deduplication).
pub(super) struct RecorderFilters<'a> {
    pub(super) head: SeenFilter<'a, u128, 16>,
    pub(super) root: SeenFilter<'a, [u8; 8], 16>,
    pub(super) item: SeenFilter<'a, ItemKey, 16>,
    pub(super) impls: SeenFilter<'a, ([u8; 16], [u8; 16]), 16>,
    pub(super) module: SeenFilter<'a, ItemKey, 16>,
    pub(super) textual: SeenFilter<'a, ItemKey, 8>,
    pub(super) members: SeenFilter<'a, ItemKey, 8>,
    pub(super) member_of: SeenFilter<'a, ItemKey, 8>,
    pub(super) variants: SeenFilter<'a, ItemKey, 8>,
    binding: BindingSeenFilter<'a>,
}

// blaze_hash::cap packs seven live keys and one empty slot per eight
// control bytes. Filters only insert and clear, so capacity has no tombstones.
fn filter_bytes<T>(capacity: usize) -> usize {
    let slots = capacity / 7 * 8;
    // The live table's allocation already fits this layout (blaze_hash::raw::layout).
    blaze_mem::align::align_up(slots, core::mem::align_of::<T>()) + slots * core::mem::size_of::<T>()
}

impl<'a> RecorderFilters<'a> {
    fn bytes(&self) -> usize {
        let state = self.binding.state.borrow();
        core::mem::size_of::<Self>()
            + self.head.bytes() + self.root.bytes() + self.item.bytes() + self.impls.bytes()
            + self.module.bytes() + self.textual.bytes() + self.members.bytes()
            + self.member_of.bytes() + self.variants.bytes()
            + state.entries.capacity() * core::mem::size_of::<BindingSeenEntry>()
            + state.names.capacity() + filter_bytes::<(u64, u32)>(state.buckets.capacity())
    }

    fn new(alloc: Alloc<'a>) -> Self {
        let zero_key = ItemKey(blaze_id::ContentId([0; 32]));
        Self {
            head: SeenFilter::new(0),
            root: SeenFilter::new([0; 8]),
            item: SeenFilter::new(zero_key),
            impls: SeenFilter::new(([0; 16], [0; 16])),
            module: SeenFilter::new(zero_key),
            textual: SeenFilter::new(zero_key),
            members: SeenFilter::new(zero_key),
            member_of: SeenFilter::new(zero_key),
            variants: SeenFilter::new(zero_key),
            binding: BindingSeenFilter::new(alloc),
        }
    }

    #[inline]
    pub(super) fn binding_contains(&self, module: ItemKey, ns: Namespace, name: &str) -> bool {
        self.binding.contains(module, ns, name)
    }

    #[inline]
    pub(super) fn binding_insert(&self, module: ItemKey, ns: Namespace, name: &str) {
        self.binding.insert(module, ns, name);
    }

    fn clear_bloom_filters(&self) {
        self.binding.clear();
        self.module.clear();
        self.textual.clear();
    }

    fn clear_all(&self) {
        self.head.clear();
        self.root.clear();
        self.item.clear();
        self.impls.clear();
        self.module.clear();
        self.textual.clear();
        self.members.clear();
        self.member_of.clear();
        self.variants.clear();
        self.binding.clear();
    }
}

/// Stretch-scoped binding cell-key cache shared across consecutive bodies in one stretch
/// (single-threaded per worker, zero locks).
///
/// `blaze_scope::cell_key::cell_key(ns, name)` is a pure function of `(ns, name)` (independent of
/// `module`), so keying the inner [`BindingKeys`] with a fixed dummy module derives each distinct
/// `(ns, name)` BLAKE3 cell key once per stretch across all modules and bodies while each
/// [`Recorder`] still emits `NameCell::Binding { module, name: key }` with the real `module` and
/// deduplicates per-body via its own dense index.
pub struct SharedBindingKeys {
    inner: RefCell<BindingKeys<'static>>,
}

const SHARED_BINDING_MODULE: ItemKey = ItemKey(blaze_id::ContentId([0; 32]));

impl SharedBindingKeys {
    pub fn new(alloc: Alloc<'static>) -> SharedBindingKeys {
        SharedBindingKeys { inner: RefCell::new(BindingKeys::new_in(alloc)) }
    }

    /// How many distinct `(ns, name)` cell keys this stretch cache has derived via BLAKE3.
    pub fn derived(&self) -> u64 {
        self.inner.borrow().derived()
    }

    fn key(&self, ns: Namespace, name: &str) -> CellKey {
        self.inner.borrow_mut().key(SHARED_BINDING_MODULE, ns, name).key
    }
}

enum BindingCache<'a> {
    Owned(RefCell<BindingKeys<'a>>),
    Shared(&'a SharedBindingKeys),
}

/// Slice projection helper for `core::cell::Ref::map` with late-bound `'a` so bootstrap builds
/// with pre-fix `blaze` binaries discharge `'a: 'r` cleanly alongside the `blaze-borrow` fix.
#[inline]
fn reads_as_slice<'r, 'a, T>(v: &'r Covariant<'a, Vec<T>>) -> &'r [T] {
    v.as_slice()
}

/// A worker lends only heap-owned scratch. A standalone recorder uses its own
/// allocator. The closure cannot store a frame reference in the worker.
enum Scratch<'a> {
    Owned(Covariant<'a, Box<BodyReadScratch<'a>>>),
    Worker(&'a mut BodyReadScratch<'static>),
}

impl Scratch<'_> {
    #[inline]
    fn with_mut<T>(&mut self, f: impl FnOnce(&mut BodyReadScratch<'_>) -> T) -> T {
        match self {
            Self::Owned(s) => f(s),
            Self::Worker(s) => f(s),
        }
    }

    fn bytes(&self) -> u64 {
        match self {
            Self::Owned(s) => s.bytes() + u64::try_from(core::mem::size_of_val(&***s)).unwrap_or(u64::MAX),
            Self::Worker(s) => s.bytes(),
        }
    }
}

// As with reads_as_slice, keep the guard borrow independent of the allocator
// lifetime. The batch bounds belong to the recorder, outside Ref::map.
fn placements<'r, 'a>(scratch: &'r Scratch<'a>) -> &'r [ReadKey] {
    match scratch {
        Scratch::Owned(s) => s.seen.as_slice(),
        Scratch::Worker(s) => s.seen.as_slice(),
    }
}

/// Borrowed projection of canonical identities without a second full-width copy.
pub struct PlacedKeys<'r> {
    keys: core::cell::Ref<'r, [ReadKey]>,
    batch: core::ops::Range<usize>,
}

impl PlacedKeys<'_> {
    pub fn len(&self) -> usize {
        self.batch.len()
    }

    pub fn is_empty(&self) -> bool {
        self.batch.is_empty()
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = Option<PlacedCell>> + '_ {
        // A broken batch boundary must never silently shorten a caller's zip with raw reads.
        self.batch.clone().map(move |index| match self.keys.get(index) {
            Some(ReadKey::Raw(_)) | None => None,
            Some(ReadKey::Placed(cell)) => Some(*cell),
        })
    }
}

/// One task's reads. Only the pending raw representatives leave the recorder.
/// The dense canonical index lives through all of an entry's item transfers.
pub struct Recorder<'a> {
    alloc: Alloc<'a>,
    reads: RefCell<Covariant<'a, Vec<TableRead>>>,
    scratch: RefCell<Scratch<'a>>,
    /// Offsets into the dense canonical key array.
    transferred_start: usize,
    pending_start: usize,
    /// Set while a recorder allocation is in progress, so an unwind identifies its list.
    allocating: Cell<Option<&'static str>>,
    checking: Cell<Option<&'static str>>,
    /// Lazily allocated recorder-persistent [`SeenFilter`] + [`BindingSeenFilter`] table used by
    /// `ObservedReads` (0 bytes allocated for standalone recorders outside `ObservedReads`).
    filters: OnceCell<Covariant<'a, blaze_own::cap::Box<RecorderFilters<'a>>>>,
    /// Reads offered since the last item transferred its new cells, including repeats; a
    /// repeated question's muted offers are not ([`Recorder::memo`]).
    offered: Cell<u64>,
    /// How a repeated question is met ([`Repeats`]).
    repeats: Cell<Repeats>,
    /// The question being answered, as the checker said it ([`ReadSink::asking`]).
    asking: Cell<Option<blaze_typeck::Asking>>,
    /// Offers a repeated question did not make ([`ReadTally::memo`]).
    memo: Cell<u64>,
    /// Repeats the filter answered ([`ReadTally::filtered`]).
    filtered: Cell<u64>,
    /// Kept names cells a kept whole section covers ([`ReadTally::covered`]).
    covered: Cell<u64>,
    /// Offers by question kind ([`ReadTally::by_kind`]).
    by_kind: [Cell<u64>; ASK_SLOTS],
    /// Crates whose entire names section was kept.
    wholes: RefCell<Covariant<'a, Set<[u8; 8]>>>,
    full: Cell<bool>,
    /// A test's planted bug: reads of this cell are dropped ([`Recorder::plant_drop`]).
    dropped: Cell<Option<NameCell>>,
    /// Whether this recorder has already been bulk-seeded with its stretch's pre-placed
    /// `StretchFront` reads ([`Recorder::mark_front_seeded`]).
    front_seeded: Cell<bool>,
    /// The binding reads' cell keys, each derived once ([`ReadSink::binding`]): a names lookup
    /// hashes nothing here on a repeat (per-recorder or stretch-shared via [`SharedBindingKeys`]).
    binding_keys: BindingCache<'a>,
    /// Accumulate by module without shifting an ordered array on every new key.
    bloom_masks: RefCell<Covariant<'a, Map<ItemKey, u128>>>,
    blooms_dirty: Cell<bool>,
    /// Sorted emission buffer, retained across [`Recorder::clear_mod_blooms`] resets.
    mod_blooms: RefCell<Covariant<'a, Vec<(ItemKey, u128)>>>,
    /// Distinct crate prefixes (`[u8; 8]`) observed from semantic (non-speculative) `TableRead`s
    /// before any `FrozenCrate` widening, used for exact semantic unused-dependency detection.
    semantic_deps: RefCell<Covariant<'a, Set<[u8; 8]>>>,
    /// Single-slot fast cache of the last recorded semantic crate prefix (avoids `RefCell` borrow
    /// on consecutive lookups into the same crate).
    last_semantic_dep: Cell<[u8; 8]>,
}

impl<'a> Recorder<'a> {
    pub fn new(opts: RecorderOpts<'a>) -> Recorder<'a> {
        let alloc = opts.alloc;
        Self::new_with_cache(opts, BindingCache::Owned(RefCell::new(BindingKeys::new_in(alloc))))
    }

    /// Creates a recorder sharing `shared`'s stretch-scoped `(ns, name) -> CellKey` BLAKE3 memo
    /// while keeping all read deduplication strictly per-recorder (rule 21).
    pub fn with_shared_bindings(opts: RecorderOpts<'a>, shared: &'a SharedBindingKeys) -> Recorder<'a> {
        Self::new_with_cache(opts, BindingCache::Shared(shared))
    }

    /// Start a new entry with empty membership while retaining worker allocations.
    pub fn with_scratch(
        opts: RecorderOpts<'a>,
        shared: &'a SharedBindingKeys,
        scratch: &'a mut BodyReadScratch<'static>,
    ) -> Recorder<'a> {
        scratch.reset();
        Self::from_scratch(opts, BindingCache::Shared(shared), Scratch::Worker(scratch))
    }

    fn new_with_cache(opts: RecorderOpts<'a>, binding_keys: BindingCache<'a>) -> Recorder<'a> {
        let scratch = with alloc = opts.alloc {
            Covariant::new(Box::new(BodyReadScratch::new(alloc)), alloc)
        };
        Self::from_scratch(opts, binding_keys, Scratch::Owned(scratch))
    }

    fn from_scratch(opts: RecorderOpts<'a>, binding_keys: BindingCache<'a>, scratch: Scratch<'a>) -> Recorder<'a> {
        Recorder {
            alloc: opts.alloc,
            reads: RefCell::new(Covariant::new(Vec::new(), opts.alloc)),
            scratch: RefCell::new(scratch),
            transferred_start: 0,
            pending_start: 0,
            allocating: Cell::new(None),
            checking: Cell::new(None),
            filters: OnceCell::new(),
            offered: Cell::new(0),
            repeats: Cell::new(Repeats::Quiet),
            asking: Cell::new(None),
            memo: Cell::new(0),
            filtered: Cell::new(0),
            covered: Cell::new(0),
            by_kind: [const { Cell::new(0) }; ASK_SLOTS],
            wholes: RefCell::new(Covariant::new(Set::new(), opts.alloc)),
            full: Cell::new(false),
            dropped: Cell::new(None),
            front_seeded: Cell::new(false),
            binding_keys,
            bloom_masks: RefCell::new(Covariant::new(Map::new(), opts.alloc)),
            blooms_dirty: Cell::new(false),
            mod_blooms: RefCell::new(Covariant::new(Vec::new(), opts.alloc)),
            semantic_deps: RefCell::new(Covariant::new(Set::new(), opts.alloc)),
            last_semantic_dep: Cell::new([0u8; 8]),
        }
    }

    /// Records a semantically referenced crate prefix (`[u8; 8]`) observed during head/body
    /// resolution, ignoring builtins and zero sentinels.
    #[inline]
    pub fn note_semantic_dep(&self, prefix: [u8; 8]) {
        if prefix == [0u8; 8] || prefix == blaze_scope::BUILTIN_PREFIX || self.last_semantic_dep.get() == prefix {
            return;
        }
        self.last_semantic_dep.set(prefix);
        with alloc = self.alloc { self.semantic_deps.borrow_mut().insert(prefix); }
    }

    /// Append this recorder's distinct foreign prefixes in unspecified order.
    /// When combining many items, sort and deduplicate once after the final append.
    pub fn append_semantic_deps(&self, own: [u8; 8], out: &mut impl Extend<[u8; 8]>) {
        let deps = self.semantic_deps.borrow();
        out.extend(deps.iter().copied().filter(|&prefix| prefix != own));
    }

    /// Append this recorder's foreign semantic dependencies and canonicalize the union.
    pub fn collect_semantic_deps(&self, own: [u8; 8], out: &mut Covariant<'_, Vec<[u8; 8]>>) {
        let alloc = out.get().1;
        self.append_semantic_deps(own, &mut ExtendScratch(out, alloc));
        out.sort_unstable();
        dedup_sorted(out);
    }

    /// Lazily initializes and returns this recorder's persistent fast-skip filter table
    /// (`ObservedReads`).
    #[inline]
    pub(super) fn filters(&self) -> &RecorderFilters<'a> {
        self.filters
            .get_or_init(|| with alloc = self.alloc {
                Covariant::new(blaze_own::cap::Box::new(RecorderFilters::new(alloc)), alloc)
            })
    }

    fn refresh_mod_blooms(&self) {
        if !self.blooms_dirty.get() {
            return;
        }
        let masks = self.bloom_masks.borrow();
        let mut rows = self.mod_blooms.borrow_mut();
        rows.clear();
        self.allocating.set(Some("the sorted module bloom list"));
        with alloc = self.alloc {
            rows.extend_from_iter(masks.iter().map(|(&module, &mask)| (module, mask)));
        }
        self.allocating.set(None);
        rows.as_mut_slice().sort_unstable_by_key(|row| row.0);
        self.blooms_dirty.set(false);
    }

    /// Per-module 128-bit masks. Module and Textual contribute zero, exact
    /// bindings their name bits and opaque key replays all bits. Entries are
    /// sorted strictly ascending by module [`ItemKey`] (Rule 25). Drop the view
    /// before asking for an updated projection after further reads.
    pub fn mod_blooms(&self) -> core::cell::Ref<'_, [(ItemKey, u128)]> {
        fn slice<'r>(blooms: &'r Covariant<'_, Vec<(ItemKey, u128)>>) -> &'r [(ItemKey, u128)] {
            blooms.as_slice()
        }
        self.refresh_mod_blooms();
        core::cell::Ref::map(self.mod_blooms.borrow(), slice)
    }

    /// Direct slice view of [`Recorder::mod_blooms`] when `&mut self` is held.
    pub fn mod_blooms_slice(&mut self) -> &[(ItemKey, u128)] {
        self.refresh_mod_blooms();
        self.mod_blooms.get_mut().as_slice()
    }

    /// Resets accumulated per-module Bloom masks in place while retaining the backing allocation
    /// (zero heap churn between items on a shared stretch recorder).
    pub fn clear_mod_blooms(&self) {
        self.bloom_masks.borrow_mut().clear();
        self.blooms_dirty.set(true);
        if let Some(filters) = self.filters.get() {
            filters.clear_bloom_filters();
        }
    }

    /// How many binding cell keys this recorder (or its shared stretch cache) derived: one per
    /// distinct binding read, whatever the number of lookups (the floor's counter).
    pub fn binding_keys_derived(&self) -> u64 {
        match &self.binding_keys {
            BindingCache::Owned(keys) => keys.borrow().derived(),
            BindingCache::Shared(shared) => shared.derived(),
        }
    }

    /// Offers and newly kept cells since the last transfer (all of them for a single task).
    pub fn tally(&self) -> ReadTally {
        ReadTally {
            offered: self.offered.get(),
            kept: u64::try_from(self.reads.borrow().len()).unwrap_or(u64::MAX),
            sort_compares: 0,
            memo: self.memo.get(),
            filtered: self.filtered.get(),
            covered: self.covered.get(),
            by_kind: core::array::from_fn(|i| self.by_kind.get(i).map_or(0, Cell::get)),
        }
    }

    /// How this recorder meets a repeated question from now on (the oracle's two sides,
    /// tables/task.rs `compare_repeats`); a new recorder is [`Repeats::Quiet`].
    pub fn set_repeats(&self, repeats: Repeats) {
        self.repeats.set(repeats);
    }

    /// Retained heap and arena capacity, including owned inline scratch,
    /// worker buffers, optional task filters and metadata. Excludes stack
    /// storage and BindingKeys, which exposes no capacity and may be shared.
    pub fn table_bytes(&self) -> u64 {
        let list = self.reads.borrow().capacity() * core::mem::size_of::<TableRead>();
        let blooms = self.mod_blooms.borrow().capacity() * core::mem::size_of::<(ItemKey, u128)>()
            + filter_bytes::<(ItemKey, u128)>(self.bloom_masks.borrow().capacity());
        let prefixes = filter_bytes::<[u8; 8]>(self.wholes.borrow().capacity())
            + filter_bytes::<[u8; 8]>(self.semantic_deps.borrow().capacity());
        let filters = self.filters.get().map_or(0, |filters| filters.bytes());
        self.scratch.borrow().bytes() + u64::try_from(list + blooms + prefixes + filters).unwrap_or(u64::MAX)
    }

    pub fn allocating(&self) -> Option<&'static str> {
        self.allocating.get().or(self.checking.get())
    }

    pub(super) fn checking(&self, what: Option<&'static str>) {
        self.checking.set(what);
    }

    /// Transfer just this item's first reads. The entry's uniqueness index and binding
    /// memo live through its last item. A failed item leaves its entire pending prefix here.
    pub(super) fn take_item(&mut self) -> Result<(Covariant<'a, Vec<TableRead>>, ReadTally), ReadsFull> {
        self.check_bound()?;
        let tally = self.tally();
        self.transferred_start = self.pending_start;
        self.pending_start = placements(self.scratch.get_mut()).len();
        let pending = self.reads.get_mut();
        let empty = Covariant::new(Vec::new(), self.alloc);
        self.offered.set(0);
        self.memo.set(0);
        self.filtered.set(0);
        self.covered.set(0);
        self.by_kind.iter().for_each(|c| c.set(0));
        Ok((core::mem::replace(pending, empty), tally))
    }

    /// Return a transferred item's list after placement, reusing its slots for the next
    /// item's new cells. Dropping a non-top buffer would leave it in the entry's bump frame.
    pub fn reuse_item_buffer(&mut self, mut batch: Covariant<'a, Vec<TableRead>>) {
        let pending = self.reads.get_mut();
        if pending.is_empty() && pending.capacity() < batch.capacity() {
            batch.clear();
            *pending = batch;
        }
    }

    /// PLANTED BUG, for tests only: every read of `cell` is dropped from now on, as a view
    /// that forgot to record one question would leave it out.
    #[doc(hidden)]
    pub fn plant_drop(&self, cell: NameCell) {
        self.dropped.set(Some(cell));
        if let Some(filters) = self.filters.get() {
            filters.clear_all();
        }
    }

    /// A head read whole ([`TableRead::Head`]).
    pub fn head(&self, item: [u8; 16], part: u8) {
        self.read(TableRead::Head { item, part });
    }

    /// An impl bucket read ([`TableRead::Impls`]).
    pub fn impls(&self, krate: [u8; 16], bucket: [u8; 16]) {
        self.read(TableRead::Impls { krate, bucket });
    }

    /// A crate's lang rows ([`NameCell::Lang`]: a names cell, absent where it declares none).
    pub fn lang(&self, krate: [u8; 8]) {
        self.read(TableRead::Names(NameCell::Lang { krate }));
    }

    /// A section of a crate's names read whole (a question no cell answers).
    pub fn whole(&self, krate: [u8; 8], section: Section) {
        self.read(TableRead::Names(NameCell::Whole { krate, section }));
    }

    /// An items row's cell.
    pub fn item(&self, key: ItemKey) {
        self.read(TableRead::Names(NameCell::Item { key }));
    }

    /// The task's reads, sorted and each once: the one sort of the task (rule 25).
    pub fn finish(self) -> Result<Covariant<'a, Vec<TableRead>>, ReadsFull> {
        self.finish_tallied().map(|(reads, _)| reads)
    }

    /// [`Recorder::finish`] with what was offered, kept and compared ([`ReadTally`]). The list
    /// holds each read once already (`seen`), so the sort is of the distinct reads alone.
    pub fn finish_tallied(self) -> Result<(Covariant<'a, Vec<TableRead>>, ReadTally), ReadsFull> {
        let (mut reads, mut tally) = self.distinct()?;
        let compares = Cell::new(0u64);
        reads.sort_unstable_by(|a, b| {
            compares.set(compares.get() + 1);
            a.cmp(b)
        });
        tally.sort_compares = compares.get();
        Ok((reads, tally))
    }

    /// For consumers that canonicalize the placed IDs. Insertion order, each key once.
    pub fn distinct(self) -> Result<(Covariant<'a, Vec<TableRead>>, ReadTally), ReadsFull> {
        let tally = self.tally();
        self.check_bound()?;
        Ok((self.reads.into_inner(), tally))
    }

    /// The distinct keys retained before the recorder is finished, including a prefix that ended
    /// at [`ReadsFull`]. Drop this guard before offering further reads to this recorder.
    pub fn recorded_prefix(&self) -> core::cell::Ref<'_, [TableRead]> {
        core::cell::Ref::map(self.reads.borrow(), reads_as_slice)
    }

    /// Canonical identities in [`Recorder::recorded_prefix`] order. None requires raw placement.
    /// This guard borrows scratch until dropped. Release it before offering further reads.
    pub fn placed_keys(&self) -> PlacedKeys<'_> {
        let keys = core::cell::Ref::map(self.scratch.borrow(), placements);
        PlacedKeys { batch: self.pending_start..keys.len(), keys }
    }

    /// Canonical identities aligned with the last unsorted take_item transfer.
    /// Release this scratch guard before offering the next item's reads.
    pub fn transferred_placements(&self) -> PlacedKeys<'_> {
        let keys = core::cell::Ref::map(self.scratch.borrow(), placements);
        PlacedKeys { batch: self.transferred_start..self.pending_start, keys }
    }

    /// A growing evaluator's distinct keys. A cursor into this slice remains valid until the
    /// recorder is dropped, since reads only append. Retain the cursor, releasing the slice
    /// guard before offering further reads. An overflow invalidates the entire proof.
    pub fn keys(&self) -> Result<core::cell::Ref<'_, [TableRead]>, ReadsFull> {
        self.check_bound()?;
        Ok(self.recorded_prefix())
    }

    /// Replay a cached value's inputs. An incomplete list makes the receiving
    /// task's own proof incomplete as well.
    pub(crate) fn replay(&self, rows: Result<&[TableRead], ReadsFull>) {
        match rows {
            Ok(rows) => rows.iter().for_each(|&row| self.read(row)),
            Err(_) => self.full.set(true),
        }
    }

    /// Whether offers are currently muted (a repeated question under [`Repeats::Quiet`]).
    #[inline]
    pub fn is_muted(&self) -> bool {
        self.repeats.get() == Repeats::Quiet && self.asking.get().is_some_and(|a| a.repeat)
    }

    #[inline]
    pub(super) fn in_repeat_ask(&self) -> bool {
        self.asking.get().is_some_and(|a| a.repeat)
    }

    #[inline]
    pub(super) fn has_plant_drop(&self) -> bool {
        self.dropped.get().is_some()
    }

    /// Marks that this recorder has been seeded with its stretch's pre-placed `StretchFront` reads.
    #[inline]
    pub fn mark_front_seeded(&self) {
        self.front_seeded.set(true);
    }

    /// Seed by content. A caller may reuse storage between offers, and a new
    /// alias of an already placed cell can carry new semantic or Bloom evidence.
    pub fn seed_preplaced(&self, items: &[(TableRead, Option<PlacedCell>)]) {
        if items.is_empty() {
            return;
        }
        if self.is_muted() {
            self.memo.set(self.memo.get().saturating_add(u64::try_from(items.len()).unwrap_or(u64::MAX)));
            return;
        }
        let mut reads = self.reads.borrow_mut();
        let start = reads.len();
        self.scratch.borrow_mut().with_mut(|scratch| {
            for &(read, cell) in items {
                if self.drops(read) {
                    continue;
                }
                self.account(read);
                let fresh = self.insert(scratch, &mut reads, read, cell);
                // At the cap a duplicate is harmless. Only an unseen key
                // invalidates the proof and allows the batch scan to stop.
                if self.full.get() {
                    break;
                }
                // Warm at most one representative per target. Aliases must
                // never fill a raw memo behind a single preplaced cell.
                if fresh && cell.is_some() && !matches!(read, TableRead::Impls { .. }) {
                    self.memoize(scratch, read);
                }
            }
        });
        let added = u64::try_from(reads.len() - start).unwrap_or(u64::MAX);
        self.offered.set(self.offered.get().saturating_add(added));
        let slot = self.asking.get().map_or(OUTSIDE_ASKS, |a| a.kind.min(OUTSIDE_ASKS));
        if let Some(count) = self.by_kind.get(slot) {
            count.set(count.get().saturating_add(added));
        }
    }

    pub fn seed_preplaced_one(&self, read: TableRead, cell: Option<PlacedCell>) {
        self.seed_preplaced(&[(read, cell)]);
    }

    fn check_bound(&self) -> Result<(), ReadsFull> {
        if self.full.get() { Err(ReadsFull { most: MOST_READS }) } else { Ok(()) }
    }
}

impl ReadSink for Recorder<'_> {
    fn read(&self, read: TableRead) {
        if self.offer() && !self.drops(read) {
            self.account(read);
            self.keep(read, None);
        }
    }

    fn binding(&self, module: ItemKey, ns: Namespace, name: &str) {
        if let Some(read) = self.offer_binding(module, ns, name) {
            self.keep(read, None);
        }
    }

    fn asking(&self, ask: Option<blaze_typeck::Asking>) {
        self.asking.set(ask);
    }

    fn is_muted(&self) -> bool {
        Recorder::is_muted(self)
    }

    fn front_seeded(&self) -> bool {
        self.front_seeded.get()
    }
}

impl Recorder<'_> {
    /// One offer: `false` when a repeated question is being answered under [`Repeats::Quiet`]
    /// (its reads were recorded at its first answer: the run's memo, blaze-typeck
    /// `Reads::heard`), counted as `memo` and nothing else done; else counted under the
    /// question's kind, and the caller goes on to keep it.
    fn offer(&self) -> bool {
        if self.is_muted() {
            self.memo.set(self.memo.get().saturating_add(1));
            return false;
        }
        self.offered.set(self.offered.get().saturating_add(1));
        let slot = self.asking.get().map_or(OUTSIDE_ASKS, |a| a.kind.min(OUTSIDE_ASKS));
        if let Some(c) = self.by_kind.get(slot) {
            c.set(c.get().saturating_add(1));
        }
        true
    }

    fn or_mod_bloom(&self, module: ItemKey, bits: u128) {
        self.allocating.set(Some("the per-module binding bloom table"));
        with alloc = self.alloc {
            *self.bloom_masks.borrow_mut().entry(module).or_insert(0) |= bits;
        }
        self.allocating.set(None);
        self.blooms_dirty.set(true);
    }

    #[inline]
    fn drops(&self, read: TableRead) -> bool {
        matches!(read, TableRead::Names(cell) if self.dropped.get() == Some(cell))
    }

    /// Account before any memo or canonical-key hit. A structural read contributes
    /// zero, an exact binding contributes its bits and an opaque replay all bits.
    #[inline]
    fn account(&self, read: TableRead) {
        if let Some(prefix) = read.semantic_dep_prefix() {
            self.note_semantic_dep(prefix);
        }
        match read {
            TableRead::Names(NameCell::Binding { module, .. }) => self.or_mod_bloom(module, u128::MAX),
            TableRead::Names(NameCell::Module { module } | NameCell::Textual { module }) => self.or_mod_bloom(module, 0),
            TableRead::Signature { .. }
            | TableRead::Text { .. }
            | TableRead::File { .. }
            | TableRead::Head { .. }
            | TableRead::Impls { .. }
            | TableRead::Names(
                NameCell::Item { .. }
                | NameCell::Expansion { .. }
                | NameCell::Members { .. }
                | NameCell::Variants { .. }
                | NameCell::MemberOf { .. }
                | NameCell::VariantOf { .. }
                | NameCell::Beginning { .. }
                | NameCell::Root { .. }
                | NameCell::Lang { .. }
                | NameCell::Incoherent { .. }
                | NameCell::InternalSymbols { .. }
                | NameCell::Links { .. }
                | NameCell::Exports { .. }
                | NameCell::ImplRows { .. }
                | NameCell::Files { .. }
                | NameCell::Extensions { .. }
                | NameCell::CfgAtoms { .. }
                | NameCell::Whole { .. },
            ) => {}
        }
    }

    fn offer_binding(&self, module: ItemKey, ns: Namespace, name: &str) -> Option<TableRead> {
        if !self.offer() {
            return None;
        }
        self.allocating.set(Some("the binding-name key table"));
        let key = match &self.binding_keys {
            BindingCache::Owned(keys) => keys.borrow_mut().key(module, ns, name).key,
            BindingCache::Shared(shared) => shared.key(ns, name),
        };
        self.allocating.set(None);
        let read = TableRead::Names(NameCell::Binding { module, name: key });
        if self.drops(read) {
            return None;
        }
        self.note_semantic_dep(module.crate_prefix());
        self.or_mod_bloom(module, name_bloom_bits(ns, name));
        Some(read)
    }

    /// ObservedReads owns an exact per-kind filter for this callback. There
    /// is no need for a second copy of the raw key in the placement memo.
    pub(super) fn binding_filtered<E>(
        &self,
        module: ItemKey,
        ns: Namespace,
        name: &str,
        place: impl FnOnce(TableRead) -> Result<Option<PlacedCell>, E>,
    ) -> Result<(), E> {
        let Some(read) = self.offer_binding(module, ns, name) else { return Ok(()) };
        self.place_offered(read, || place(read), false)
    }

    /// A derived name may outlive a failed placement. Only a successful
    /// placement can enter the raw-question memo, even for owned binding keys.
    pub(super) fn binding_mapped<E>(
        &self,
        module: ItemKey,
        ns: Namespace,
        name: &str,
        place: impl FnOnce(TableRead) -> Result<Option<PlacedCell>, E>,
    ) -> Result<(), E> {
        let Some(read) = self.offer_binding(module, ns, name) else { return Ok(()) };
        self.place_offered(read, || place(read), true)
    }

    pub(super) fn read_filtered<E>(&self, read: TableRead, place: impl FnOnce() -> Result<Option<PlacedCell>, E>) -> Result<(), E> {
        if !self.offer() || self.drops(read) {
            return Ok(());
        }
        self.account(read);
        self.place_offered(read, place, false)
    }

    pub(super) fn read_mapped<E>(&self, read: TableRead, place: impl FnOnce() -> Result<Option<PlacedCell>, E>) -> Result<(), E> {
        if !self.offer() || self.drops(read) {
            return Ok(());
        }
        self.account(read);
        // Impl probes are already deduplicated in the bucket union.
        self.place_offered(read, place, !matches!(read, TableRead::Impls { .. }))
    }

    fn memoize(&self, scratch: &mut BodyReadScratch<'_>, read: TableRead) {
        self.allocating.set(Some("the raw read placement memo"));
        if scratch.mapped.len() >= MEMO_LIMIT {
            scratch.mapped.clear();
        }
        scratch.mapped.insert(read);
        self.allocating.set(None);
    }

    #[inline]
    fn filtered(&self) {
        self.filtered.set(self.filtered.get().saturating_add(1));
    }

    fn place_offered<E>(
        &self,
        read: TableRead,
        place: impl FnOnce() -> Result<Option<PlacedCell>, E>,
        memo: bool,
    ) -> Result<(), E> {
        if memo && self.scratch.borrow_mut().with_mut(|scratch| scratch.mapped.contains(&read)) {
            self.filtered();
            return Ok(());
        }
        let cell = match place() {
            Ok(cell) => cell,
            Err(error) => {
                // Preserve the failed prefix without hiding a subsequent retry.
                self.keep(read, None);
                return Err(error);
            }
        };
        self.scratch.borrow_mut().with_mut(|scratch| {
            if memo {
                self.memoize(scratch, read);
            }
            if !self.insert(scratch, &mut self.reads.borrow_mut(), read, cell) {
                self.filtered();
            }
        });
        Ok(())
    }

    /// Record an already placed engine cell.
    pub fn read_cell(&self, read: TableRead, cell: PlacedCell) {
        if self.offer() && !self.drops(read) {
            self.account(read);
            self.keep(read, Some(cell));
        }
    }

    /// Record a certified target without entering any raw placement memo.
    #[inline]
    pub fn read_coarse(&self, read: TableRead, coarse: CoarseRead) {
        if self.offer() && !self.drops(read) {
            self.account(read);
            self.keep_coarse(coarse, || read);
        }
    }

    /// Derive a representative binding key only for the first hit. Later
    /// aliases still contribute their own exact masks and semantic dependencies.
    pub fn binding_coarse(&self, module: ItemKey, ns: Namespace, name: &str, coarse: CoarseRead) {
        if self.has_plant_drop() {
            if let Some(read) = self.offer_binding(module, ns, name) {
                self.keep_coarse(coarse, || read);
            }
            return;
        }
        if !self.offer() {
            return;
        }
        self.note_semantic_dep(module.crate_prefix());
        self.or_mod_bloom(module, name_bloom_bits(ns, name));
        self.keep_coarse(coarse, || TableRead::Names(NameCell::Binding {
            module,
            name: blaze_scope::cell_key::cell_key(ns, name),
        }));
    }

    #[inline]
    fn keep_coarse(&self, coarse: CoarseRead, representative: impl FnOnce() -> TableRead) {
        self.scratch.borrow_mut().with_mut(|scratch| {
            if scratch.coarse.test_and_set(coarse.slot)
                || !self.insert(scratch, &mut self.reads.borrow_mut(), representative(), Some(coarse.placed))
            {
                self.filtered();
            }
        });
    }

    fn keep(&self, read: TableRead, cell: Option<PlacedCell>) {
        self.scratch.borrow_mut().with_mut(|scratch| {
            if !self.insert(scratch, &mut self.reads.borrow_mut(), read, cell) {
                self.filtered();
            }
        });
    }

    /// The single append point keeps canonical and representative order aligned,
    /// including mixtures of preplaced, coarse and ordinary observations.
    fn insert(
        &self,
        scratch: &mut BodyReadScratch<'_>,
        reads: &mut Covariant<'_, Vec<TableRead>>,
        read: TableRead,
        cell: Option<PlacedCell>,
    ) -> bool {
        let key = match cell {
            Some(cell) => ReadKey::Placed(cell),
            None => ReadKey::Raw(read),
        };
        if scratch.seen.len() >= MOST_READS {
            if !scratch.seen.contains(&key) {
                self.full.set(true);
            }
            return false;
        }
        self.allocating.set(Some("the distinct read key table"));
        let fresh = scratch.seen.insert(key);
        if fresh {
            self.allocating.set(Some("the distinct read list"));
            with alloc = reads.get().1 { reads.push(read); }
            self.note_coverage(read);
        }
        self.allocating.set(None);
        fresh
    }

    /// On a cell's first keep: a whole names section is noted; a fine cell of a crate's names
    /// section already read whole is counted `covered` (kept all the same: [`ReadTally`]).
    /// Only the cells whose digest is a function of the names record's bytes alone (blaze-cli
    /// names.rs hands `Section::Names` the names record): a binding, a module's scope, its
    /// textual sequence.
    fn note_coverage(&self, read: TableRead) {
        let TableRead::Names(cell) = read else { return };
        match cell {
            NameCell::Whole { krate, section: Section::Names } => {
                self.allocating.set(Some("the whole sections read"));
                with alloc = self.alloc { self.wholes.borrow_mut().insert(krate); }
            }
            NameCell::Binding { .. } | NameCell::Module { .. } | NameCell::Textual { .. } => {
                let wholes = self.wholes.borrow();
                if !wholes.is_empty() && wholes.contains(&cell.crate_prefix()) {
                    self.covered.set(self.covered.get().saturating_add(1));
                }
            }
            NameCell::Whole { section: Section::Items | Section::Expansions, .. }
            | NameCell::Item { .. }
            | NameCell::Expansion { .. }
            | NameCell::Members { .. }
            | NameCell::Variants { .. }
            | NameCell::MemberOf { .. }
            | NameCell::VariantOf { .. }
            | NameCell::Beginning { .. }
            | NameCell::Root { .. }
            | NameCell::Lang { .. }
            | NameCell::Incoherent { .. }
            | NameCell::InternalSymbols { .. }
            | NameCell::Links { .. }
            | NameCell::Exports { .. }
            | NameCell::ImplRows { .. }
            | NameCell::Files { .. }
            | NameCell::Extensions { .. }
            | NameCell::CfgAtoms { .. } => {}
        }
    }
}

impl CellSink for Recorder<'_> {
    fn put(&self, cell: NameCell) {
        self.read(TableRead::Names(cell));
    }

    fn put_binding(&self, module: ItemKey, ns: Namespace, name: &str) {
        ReadSink::binding(self, module, ns, name);
    }
}

#[cfg(test)]
mod tests {
    use blaze_id::{ContentId, ItemKey};
    use blaze_scope::names_cells::NameCell;

    use super::{ReadOf, ReadSink, Recorder, RecorderOpts, Repeats, TableRead};

    fn key(n: u8) -> ItemKey {
        ItemKey(ContentId([n; 32]))
    }

    /// The same reads put in two orders, with repeats, finish as one list: sorted, each once.
    #[test]
    fn reads_finish_sorted_and_once_whatever_the_order() {
        let alloc = blaze_own::testing::heap().alloc();
        let reads = [
            TableRead::Names(NameCell::Item { key: key(3) }),
            TableRead::Head { item: [1; 16], part: 3 },
            TableRead::Names(NameCell::Module { module: key(1) }),
            TableRead::Impls { krate: [2; 16], bucket: [9; 16] },
            TableRead::Names(NameCell::Lang { krate: [4; 8] }),
            TableRead::Signature { key: key(3) },
            TableRead::Text { key: key(3) },
        ];
        let forward = Recorder::new(RecorderOpts { alloc });
        for r in reads.iter().chain(reads.iter()) {
            forward.read(*r);
        }
        let backward = Recorder::new(RecorderOpts { alloc });
        for r in reads.iter().rev() {
            backward.read(*r);
        }
        let (forward, backward) = (crate::must_ok(forward.finish(), "within the cap"), crate::must_ok(backward.finish(), "within the cap"));
        assert_eq!(&forward[..], &backward[..]);
        assert_eq!(forward.len(), reads.len(), "each read once");
        assert!(forward.windows(2).all(|w| w[0] < w[1]), "sorted: {:?}", &forward[..]);
    }

    #[test]
    fn a_body_read_and_a_signature_read_name_distinct_inputs_of_one_item() {
        let key = key(3);
        let signature = TableRead::Signature { key };
        let body = TableRead::Text { key };
        assert_eq!(signature.of(), ReadOf::Source { key });
        assert_eq!(body.of(), signature.of());
        assert_ne!(body.cell(), signature.cell());
        assert_ne!(TableRead::Names(NameCell::Item { key }).of(), body.of());
    }

    #[test]
    fn repeated_items_do_not_allocate_or_place_the_same_questions_again() {
        let frame = crate::must_ok(blaze_mem::Frame::with_reserve(1 << 20, blaze_mem::tag::Tag::Infer), "recorder frame");
        let erased = blaze_own::Erased::new(&frame);
        let mut recorder = Recorder::new(RecorderOpts { alloc: erased.handle() });
        let mut placements = 0;
        let mut offers = 0;
        let mut kept = 0;
        let mut first_peak = 0;
        for item in 0..100 {
            for n in 0..100u8 {
                let read = TableRead::Names(NameCell::Item { key: key(n % 10) });
                crate::must_ok(recorder.read_mapped(read, || {
                    placements += 1;
                    Ok::<_, core::convert::Infallible>(Some(super::PlacedCell { kind: 1, subject: [1; 32], cell: [n % 2; 16] }))
                }), "record mapped read");
            }
            let (batch, tally) = crate::must_ok(recorder.take_item(), "within the entry bound");
            assert_eq!(batch.len(), if item == 0 { 2 } else { 0 });
            offers += tally.offered;
            kept += tally.kept;
            recorder.reuse_item_buffer(batch);
            if item == 0 {
                first_peak = frame.peak();
            } else {
                assert_eq!(frame.peak(), first_peak);
            }
        }
        assert_eq!((offers, kept, placements), (10_000, 2, 10));
        std::println!("100 items: 10000 offers, 2 kept, 10 placements, no scratch growth after item one");
    }

    #[test]
    fn transferred_and_pending_placements_stay_disjoint_across_batches() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut recorder = Recorder::new(RecorderOpts { alloc });
        let cell = super::PlacedCell { kind: 1, subject: [2; 32], cell: [3; 16] };
        recorder.item(key(1));
        let (first, _) = crate::must_ok(recorder.take_item(), "first batch");
        recorder.reuse_item_buffer(first);
        recorder.read_cell(TableRead::Text { key: key(2) }, cell);
        assert!(recorder.transferred_placements().iter().eq([None]));
        assert!(recorder.placed_keys().iter().eq([Some(cell)]));
        let (second, _) = crate::must_ok(recorder.take_item(), "second batch");
        recorder.reuse_item_buffer(second);
        recorder.item(key(3));
        assert!(recorder.transferred_placements().iter().eq([Some(cell)]));
        assert!(recorder.placed_keys().iter().eq([None]));
        let (third, _) = crate::must_ok(recorder.take_item(), "third batch");
        recorder.reuse_item_buffer(third);
        recorder.item(key(3));
        let (empty, _) = crate::must_ok(recorder.take_item(), "duplicate-only batch");
        assert!(empty.is_empty());
        recorder.item(key(4));
        assert!(recorder.transferred_placements().is_empty());
        assert_eq!(recorder.transferred_placements().iter().len(), 0);
        assert!(recorder.placed_keys().iter().eq([None]));
    }

    /// The run memo at the recorder (`Repeats`): one tape of asks, a question asked again
    /// re-reading what it read the first time, gives one list under `Offer` and `Quiet`; `Quiet`
    /// offers the repeat's reads to nobody (`memo`) and counts the rest under the question's
    /// kind. CONTROL: a repeat that reads a cell its first answer did not (an answer that is no
    /// function of its question) makes the lists differ: the body oracle (tables/task.rs
    /// `compare_repeats`) would see it.
    #[test]
    fn a_repeated_question_offers_nothing_and_keeps_one_list() {
        use blaze_typeck::Asking;
        let alloc = blaze_own::testing::heap().alloc();
        let (a, b, c) = (TableRead::Names(NameCell::Module { module: key(1) }), TableRead::Names(NameCell::Item { key: key(2) }), TableRead::Names(NameCell::Item { key: key(5) }));
        let tape = |r: &Recorder<'_>, second: &[TableRead]| {
            r.asking(Some(Asking { kind: 8, repeat: false }));
            [a, b, a].iter().for_each(|x| r.read(*x));
            r.asking(None);
            r.read(c);
            r.asking(Some(Asking { kind: 8, repeat: true }));
            second.iter().for_each(|x| r.read(*x));
            r.asking(None);
        };
        let run = |repeats: Repeats, second: &[TableRead]| {
            let r = Recorder::new(RecorderOpts { alloc });
            r.set_repeats(repeats);
            tape(&r, second);
            crate::must_ok(r.finish_tallied(), "within the cap")
        };
        let (offer, offer_tally) = run(Repeats::Offer, &[a, b, a]);
        let (quiet, quiet_tally) = run(Repeats::Quiet, &[a, b, a]);
        assert_eq!(&offer[..], &quiet[..], "one list either way");
        assert_eq!((offer_tally.offered, offer_tally.memo), (7, 0));
        assert_eq!((quiet_tally.offered, quiet_tally.memo), (4, 3));
        assert_eq!((quiet_tally.by_kind[8], quiet_tally.by_kind[super::OUTSIDE_ASKS]), (3, 1), "offers by question kind");
        // The control: the repeat reads `c2`, which no first answer read.
        let c2 = TableRead::Names(NameCell::Item { key: key(6) });
        let (offer, _) = run(Repeats::Offer, &[a, c2]);
        let (quiet, _) = run(Repeats::Quiet, &[a, c2]);
        assert_ne!(&offer[..], &quiet[..], "an answer that reads more the second time must show");
        std::println!("repeats: 7 offers -> 4 with the memo (3 muted), one list; a repeat that reads more is seen");
    }

    /// Inline membership answers repeats without changing the list.
    #[test]
    fn the_filter_answers_recent_repeats_and_keeps_the_list() {
        let alloc = blaze_own::testing::heap().alloc();
        let r = Recorder::new(RecorderOpts { alloc });
        let (m, p) = (TableRead::Names(NameCell::Module { module: key(1) }), TableRead::Names(NameCell::Module { module: key(9) }));
        for _ in 0..10 {
            r.read(m);
            r.read(p);
        }
        let (list, tally) = crate::must_ok(r.finish_tallied(), "within the cap");
        assert_eq!(list.len(), 2);
        assert_eq!((tally.offered, tally.filtered), (20, 18), "two modules, every repeat met by the filter");
    }

    /// `read_mapped` hits the raw memo on repeats without hiding placement errors.
    #[test]
    fn read_mapped_filters_raw_repeats_and_keeps_errors_visible() {
        let alloc = blaze_own::testing::heap().alloc();
        let r = Recorder::new(RecorderOpts { alloc });
        let ok_read = TableRead::Names(NameCell::Root { krate: [1; 8] });
        let err_read = TableRead::Names(NameCell::Root { krate: [2; 8] });
        let mut placements = 0u32;
        for _ in 0..8 {
            crate::must_ok(r.read_mapped(ok_read, || {
                placements += 1;
                Ok::<_, ()>(Some(super::PlacedCell { kind: 1, subject: [1; 32], cell: [1; 16] }))
            }), "ok placement");
        }
        assert_eq!(placements, 1);
        assert_eq!(r.read_mapped(err_read, || Err(())), Err(()));
        assert_eq!(r.read_mapped(err_read, || Err(())), Err(()), "placement error must not be cached in placement memo");
        let (list, tally) = crate::must_ok(r.finish_tallied(), "within the cap");
        assert_eq!(list.len(), 2);
        assert_eq!(tally.filtered, 8, "7 repeats of ok_read in placement memo + 1 repeat of err_read in keep");
    }

    /// Control: the planted drop removes exactly that cell.
    #[test]
    fn a_planted_drop_removes_its_cell() {
        let alloc = blaze_own::testing::heap().alloc();
        let r = Recorder::new(RecorderOpts { alloc });
        r.plant_drop(NameCell::Item { key: key(3) });
        r.item(key(3));
        r.item(key(4));
        let list = crate::must_ok(r.finish(), "within the cap");
        assert_eq!(&list[..], &[TableRead::Names(NameCell::Item { key: key(4) })]);
    }

    /// Impl-table reads bypass the secondary `mapped` hash set while still deduplicating
    /// in the canonical index and surfacing placement errors.
    #[test]
    fn read_mapped_skips_mapped_set_for_impls_and_deduplicates() {
        let alloc = blaze_own::testing::heap().alloc();
        let r = Recorder::new(RecorderOpts { alloc });
        let r1 = TableRead::Impls { krate: [1; 16], bucket: [0xaa; 16] };
        let r2 = TableRead::Impls { krate: [2; 16], bucket: [0xaa; 16] };
        let place = |k: u8| super::PlacedCell { kind: 7, subject: [k; 32], cell: [0xaa; 16] };
        assert!(r.read_mapped(r1, || Ok::<_, ()>(Some(place(1)))).is_ok());
        assert!(r.read_mapped(r2, || Ok::<_, ()>(Some(place(2)))).is_ok());
        // Repeat of r1 and r2: `seen` keeps each once and `mapped` stayed empty.
        assert!(r.read_mapped(r1, || Ok::<_, ()>(Some(place(1)))).is_ok());
        assert!(r.read_mapped(r2, || Ok::<_, ()>(Some(place(2)))).is_ok());
        assert_eq!(r.scratch.borrow_mut().with_mut(|scratch| scratch.mapped.len()), 0);
        let list = match r.finish() {
            Ok(list) => list,
            Err(_) => {
                assert!(false, "within the cap");
                return;
            }
        };
        assert_eq!(list.len(), 2);
    }

    /// Stretch-shared binding keys derive each `(ns, name)` once across multiple modules and
    /// recorders while producing byte-identical read lists and placement counts per recorder.
    #[test]
    fn shared_binding_keys_hash_once_and_keep_per_recorder_reads_equal() {
        let alloc = blaze_own::testing::heap().alloc();
        let shared = super::SharedBindingKeys::new(alloc);
        let mods = [key(1), key(2), key(3)];
        let names = ["Vec", "Option", "Result", "Copy"];
        let mut placements = 0u32;
        for &m in &mods {
            let owned = Recorder::new(RecorderOpts { alloc });
            let pooled = Recorder::with_shared_bindings(RecorderOpts { alloc }, &shared);
            for _ in 0..3 {
                for &n in &names {
                    owned.binding(m, blaze_surface::Namespace::Types, n);
                    crate::must_ok(pooled
                        .binding_mapped(m, blaze_surface::Namespace::Types, n, |read| {
                            placements += 1;
                            let cell = if let TableRead::Names(NameCell::Binding { name, .. }) = read {
                                name.0
                            } else {
                                [0; 16]
                            };
                            Ok::<_, ()>(Some(super::PlacedCell { kind: 1, subject: m.0.0, cell }))
                        }), "placement ok");
                }
            }
            let owned_reads = crate::must_ok(owned.finish(), "within cap");
            let pooled_reads = crate::must_ok(pooled.finish(), "within cap");
            assert_eq!(&owned_reads[..], &pooled_reads[..], "identical read list for module {m:?}");
            assert_eq!(pooled_reads.len(), names.len());
        }
        assert_eq!(shared.derived(), blaze_own::Int::widen_to::<u64>(names.len()), "each (ns, name) hashed once across all 3 modules");
        assert_eq!(placements, crate::must_ok(u32::try_from(mods.len() * names.len()), "placement count"), "each distinct (module, ns, name) placed once per recorder");
    }

    /// `seed_preplaced` inserts pre-placed cells directly without duplicate offers and warms
    /// `placement memo` so subsequent `read_mapped` calls for the same raw read skip placement.
    #[test]
    fn seed_preplaced_deduplicates_and_warms_placement_memo() {
        let alloc = blaze_own::testing::heap().alloc();
        let r = Recorder::new(RecorderOpts { alloc });
        let r1 = TableRead::Names(NameCell::Lang { krate: [1; 8] });
        let r2 = TableRead::Names(NameCell::Root { krate: [1; 8] });
        let c1 = super::PlacedCell { kind: 1, subject: [1; 32], cell: [0x11; 16] };
        let c2 = super::PlacedCell { kind: 1, subject: [1; 32], cell: [0x22; 16] };
        r.seed_preplaced(&[(r1, Some(c1)), (r2, Some(c2)), (r1, Some(c1))]);
        r.mark_front_seeded();
        assert!(r.front_seeded());
        let mut placements = 0u32;
        crate::must_ok(r.read_mapped(r1, || {
            placements += 1;
            Ok::<_, ()>(Some(c1))
        }), "ok");
        assert_eq!(placements, 0, "seeded raw read hits placement memo without calling place");
        let (list, tally) = crate::must_ok(r.finish_tallied(), "within cap");
        assert_eq!(list.len(), 2);
        assert_eq!(tally.kept, 2);
        assert_eq!(tally.offered, 3, "2 seeded distinct cells + 1 read_mapped offer");
        assert_eq!(tally.filtered, 1, "read_mapped repeat filtered by placement memo");
    }

    /// Pillar #4 `ModBloom`: `Recorder` accumulates per-module 128-bit Bloom masks on `Binding`
    /// lookups in strictly ascending `ItemKey` order (deterministic regardless of lookup order),
    /// retains capacity across `clear_mod_blooms` (zero heap churn), re-accumulates even repeated
    /// lookups after reset, and conservatively widens non-string `NameCell::Binding` reads to
    /// `u128::MAX` so zero false negatives can occur.
    #[test]
    fn mod_blooms_accumulate_sorted_zero_churn_and_no_false_negatives() {
        use blaze_scope::names_cells::{bloom_may_contain, name_bloom_bits};
        use blaze_surface::Namespace;

        let alloc = blaze_own::testing::heap().alloc();
        let m1 = key(1);
        let m2 = key(2);
        let m3 = key(3);

        // Order independence + bitwise OR accumulation on owned cache.
        let mut r_fwd = Recorder::new(RecorderOpts { alloc });
        let r_rev = Recorder::new(RecorderOpts { alloc });
        r_fwd.binding(m1, Namespace::Types, "Vec");
        r_fwd.binding(m2, Namespace::Values, "sort");
        r_fwd.binding(m1, Namespace::Macros, "vec");
        r_rev.binding(m1, Namespace::Macros, "vec");
        r_rev.binding(m2, Namespace::Values, "sort");
        r_rev.binding(m1, Namespace::Types, "Vec");

        let want_m1 = name_bloom_bits(Namespace::Types, "Vec") | name_bloom_bits(Namespace::Macros, "vec");
        let want_m2 = name_bloom_bits(Namespace::Values, "sort");
        {
            let sorted = r_fwd.mod_blooms();
            assert_eq!(&*sorted, &[(m1, want_m1), (m2, want_m2)]);
            assert_eq!(sorted.as_ptr(), r_fwd.mod_blooms().as_ptr());
        }
        assert_eq!(r_fwd.mod_blooms_slice(), &[(m1, want_m1), (m2, want_m2)]);
        assert_eq!(&*r_rev.mod_blooms(), &[(m1, want_m1), (m2, want_m2)]);
        assert!(bloom_may_contain(want_m1, Namespace::Types, "Vec"));
        assert!(bloom_may_contain(want_m1, Namespace::Macros, "vec"));
        assert!(bloom_may_contain(want_m2, Namespace::Values, "sort"));

        // `clear_mod_blooms` retains capacity (zero heap churn) and re-populates repeated lookups.
        let cap_before = r_fwd.mod_blooms.borrow().capacity();
        let ptr_before = r_fwd.mod_blooms.borrow().as_ptr();
        r_fwd.clear_mod_blooms();
        assert!(r_fwd.mod_blooms().is_empty());
        assert_eq!(r_fwd.mod_blooms.borrow().capacity(), cap_before);
        r_fwd.binding(m1, Namespace::Types, "Vec");
        assert_eq!(r_fwd.mod_blooms.borrow().as_ptr(), ptr_before, "reusing cleared buffer must not reallocate");
        assert_eq!(&*r_fwd.mod_blooms(), &[(m1, name_bloom_bits(Namespace::Types, "Vec"))]);

        // Shared binding cache + `binding_mapped` accumulates exact Bloom bits and survives clear.
        let shared = super::SharedBindingKeys::new(alloc);
        let pooled = Recorder::with_shared_bindings(RecorderOpts { alloc }, &shared);
        crate::must_ok(pooled
            .binding_mapped(m2, Namespace::Types, "Option", |_| Ok::<_, ()>(None)), "ok");
        crate::must_ok(pooled
            .binding_mapped(m1, Namespace::Values, "ok_or", |_| Ok::<_, ()>(None)), "ok");
        assert_eq!(
            &*pooled.mod_blooms(),
            &[(m1, name_bloom_bits(Namespace::Values, "ok_or")), (m2, name_bloom_bits(Namespace::Types, "Option"))]
        );
        pooled.clear_mod_blooms();
        crate::must_ok(pooled
            .binding_mapped(m2, Namespace::Types, "Option", |_| Ok::<_, ()>(None)), "ok");
        assert_eq!(&*pooled.mod_blooms(), &[(m2, name_bloom_bits(Namespace::Types, "Option"))]);

        // Direct/replayed `NameCell::Binding` without `&str` conservatively widens to `u128::MAX`.
        pooled.read(TableRead::Names(NameCell::Binding {
            module: m3,
            name: blaze_scope::cell_key::cell_key(Namespace::Types, "Direct"),
        }));
        assert_eq!(
            &*pooled.mod_blooms(),
            &[(m2, name_bloom_bits(Namespace::Types, "Option")), (m3, u128::MAX)]
        );
    }

    /// Repeated batches are idempotent and re-apply binding masks after a Bloom reset.
    #[test]
    fn seed_preplaced_preserves_blooms_and_single_items() {
        use blaze_surface::Namespace;
        let alloc = blaze_own::testing::heap().alloc();
        let r = Recorder::new(RecorderOpts { alloc });
        let r1 = TableRead::Names(NameCell::Root { krate: [1; 8] });
        let r2 = TableRead::Impls { krate: [2; 16], bucket: [0xaa; 16] };
        let c1 = super::PlacedCell { kind: 1, subject: [1; 32], cell: [0x11; 16] };
        let c2 = super::PlacedCell { kind: 2, subject: [2; 32], cell: [0x22; 16] };
        let batch = [(r1, Some(c1)), (r2, Some(c2))];
        r.seed_preplaced(&batch);
        // Repeat calls leave kept and offered counts unchanged.
        r.seed_preplaced(&batch);
        assert_eq!(r.tally().kept, 2);
        assert_eq!(r.tally().offered, 2);

        // `seed_preplaced_one` in a loop at the same stack slot records every distinct read.
        for k in 3..8u8 {
            let rd = TableRead::Impls { krate: [k; 16], bucket: [0xbb; 16] };
            let pc = super::PlacedCell { kind: 2, subject: [k; 32], cell: [0xbb; 16] };
            r.seed_preplaced_one(rd, Some(pc));
        }
        assert_eq!(r.tally().kept, 7);

        // Batch containing `NameCell::Binding` still re-populates `ModBloom` after `clear_mod_blooms`.
        let m = key(9);
        let b_read = TableRead::Names(NameCell::Binding {
            module: m,
            name: blaze_scope::cell_key::cell_key(Namespace::Types, "Item"),
        });
        let b_batch = [(b_read, None)];
        r.seed_preplaced(&b_batch);
        assert_eq!(&*r.mod_blooms(), &[(m, u128::MAX)]);
        r.clear_mod_blooms();
        assert!(r.mod_blooms().is_empty());
        r.seed_preplaced(&b_batch);
        assert_eq!(&*r.mod_blooms(), &[(m, u128::MAX)]);

        r.seed_preplaced(&batch);
        let list = crate::must_ok(r.finish(), "within cap");
        assert_eq!(list.len(), 8);
    }

    /// Spilled membership answers every repeat and agrees with a sorted oracle.
    #[test]
    fn wide_filter_keeps_exact_set_and_high_hit_rate() {
        let alloc = blaze_own::testing::heap().alloc();
        let r = Recorder::new(RecorderOpts { alloc });
        let mut oracle = super::Covariant::new(super::Vec::new(), alloc);
        let mut pool = super::Covariant::new(super::Vec::new(), alloc);
        for i in 0..160u16 {
            let mut bytes = [0u8; 32];
            bytes[30..32].copy_from_slice(&i.to_be_bytes());
            bytes[3] = i.wrapping_mul(37).to_le_bytes()[0];
            let read = TableRead::Names(NameCell::Module { module: ItemKey(ContentId(bytes)) });
            with alloc = alloc {
                pool.push(read);
                oracle.push(read);
            }
        }
        for _ in 0..4 {
            for &rd in pool.iter() {
                r.read(rd);
            }
        }
        oracle.sort_unstable();
        crate::guarded::dedup_sorted(&mut oracle);
        let (got, tally) = crate::must_ok(r.finish_tallied(), "within cap");
        assert_eq!(&got[..], &oracle[..]);
        assert_eq!(tally.offered, 640);
        assert_eq!(tally.filtered, 480, "all repeats answered by dense membership");
    }

    /// Semantic dependency-prefix tracking records real semantic lookups (`Binding`, `Item`,
    /// `Head`, `Signature`, `Text`, `Members`) while excluding speculative probes (`Impls`, `Lang`,
    /// `Root`, `Links`, `Incoherent`, `Whole`) and the crate's own prefix.
    #[test]
    fn semantic_dep_prefixes_filter_speculative_probes_and_own_crate() {
        let alloc = blaze_own::testing::heap().alloc();
        let r = Recorder::new(RecorderOpts { alloc });
        let mk_key = |tag: u8, id: u8| {
            let mut b = [0u8; 32];
            b[0] = tag;
            b[16] = id;
            ItemKey(ContentId(b))
        };
        let own = mk_key(1, 1).crate_prefix();
        let dep_head = mk_key(2, 1);
        let dep_item = mk_key(3, 1);
        let dep_bind = mk_key(4, 1);
        let ghost_probe = mk_key(5, 1);

        // Speculative probes on `ghost_probe` MUST NOT count as semantic usage.
        r.read(TableRead::Impls { krate: [5u8; 16], bucket: [0xaa; 16] });
        r.read(TableRead::Names(NameCell::Root { krate: ghost_probe.crate_prefix() }));
        r.read(TableRead::Names(NameCell::Lang { krate: ghost_probe.crate_prefix() }));
        r.read(TableRead::Names(NameCell::Links { krate: ghost_probe.crate_prefix() }));
        r.read(TableRead::Names(NameCell::Incoherent { krate: ghost_probe.crate_prefix() }));
        let mk_head = |key: ItemKey| -> [u8; 16] {
            let mut out = [0u8; 16];
            out.copy_from_slice(&key.0.0[..16]);
            out
        };
        r.read(TableRead::Names(NameCell::Whole {
            krate: ghost_probe.crate_prefix(),
            section: blaze_scope::names_cells::Section::Names,
        }));
        r.read(TableRead::Names(NameCell::ImplRows { krate: ghost_probe.crate_prefix() }));

        // Neither compiler builtins nor a zero sentinel name a dependency.
        for prefix in [blaze_scope::BUILTIN_PREFIX, [0; 8]] {
            let mut item = [1; 16];
            item[..8].copy_from_slice(&prefix);
            r.read(TableRead::Head { item, part: 0 });
        }
        // Own-crate reads MUST be excluded when collecting with `own`.
        r.read(TableRead::Head { item: mk_head(mk_key(1, 2)), part: 0 });
        r.read(TableRead::Signature { key: mk_key(1, 3) });

        // Real semantic lookups on foreign deps MUST be recorded (deduplicated & sorted).
        r.read(TableRead::Head { item: mk_head(dep_head), part: 0 });
        r.read(TableRead::Head { item: mk_head(dep_head), part: 0 });
        r.read(TableRead::Names(NameCell::Item { key: dep_item }));
        r.binding(dep_bind, blaze_surface::Namespace::Types, "Thing");

        let mut got = super::Covariant::new(super::Vec::new(), alloc);
        r.collect_semantic_deps(own, &mut got);
        // A repeated collection must deduplicate across batches too.
        r.collect_semantic_deps(own, &mut got);
        assert_eq!(
            got.as_slice(),
            &[dep_head.crate_prefix(), dep_item.crate_prefix(), dep_bind.crate_prefix()],
            "expected exact sorted semantic dep prefixes excluding own crate and speculative probes"
        );
    }
}
