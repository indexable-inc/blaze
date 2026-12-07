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

use blaze_id::ItemKey;
use blaze_own::{AVec, Alloc, cap::Vec};
use blaze_hash::cap::{Map, Set};
use crate::guarded::Covariant;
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
    cell.copy_from_slice(&id.0[..16]);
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

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum ReadKey {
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
                cell[12..16].copy_from_slice(&file.to_le_bytes());
                cell
            }
            TableRead::Head { part, .. } => {
                let mut cell = [0u8; 16];
                cell[0] = part;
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
            TableRead::Names(NameCell::Beginning { first }) => Some([
                first[0], first[1], first[2], first[3], first[4], first[5], first[6], first[7],
            ]),
            TableRead::Signature { key } | TableRead::Text { key } => Some(key.crate_prefix()),
            TableRead::Head { item, .. } => Some([
                item[0], item[1], item[2], item[3], item[4], item[5], item[6], item[7],
            ]),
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

    /// Whether the stretch's [`StretchFront`] reads have already been bulk-seeded into this sink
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
/// direct-mapped filter answered with one compare (no hash); `covered` the kept fine cells of a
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
        for (i, s) in slots.iter_mut().enumerate() {
            *s = (i, self.by_kind[i]);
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

/// The direct-mapped filter's slots ([`Recorder::keep`]): a power of two (9 index bits).
const FILTER_SLOTS: usize = 512;

/// Maximum distinct preplaced slice batches tracked per recorder in `seeded_batches` (rule 18).
const MOST_SEEDED_BATCHES: usize = 256;

/// Maximum distinct `(module, ns, name)` bindings tracked in [`BindingSeenFilter`] (rule 18).
const MOST_SEEN_BINDINGS: usize = 1 << 16;

/// L0 direct-mapped slots in [`BindingSeenFilter`] (a power of two).
const BINDING_FILTER_L0: usize = 64;

fn alloc_filter_slots<'a, T>(alloc: Alloc<'a>) -> Covariant<'a, Vec<Cell<Option<T>>>> {
    with alloc = alloc {
        let mut slots = Covariant::new(Vec::with_capacity(FILTER_SLOTS), alloc);
        slots.extend_from_iter((0..FILTER_SLOTS).map(|_| Cell::new(None)));
        slots
    }
}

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
            assert!(N > 0 && N.is_power_of_two() && N < u8::MAX as usize);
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
            let cell = &self.inline[slot & (N - 1)];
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
            self.inline[slot & (N - 1)].set(key);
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
        let set = overflow.get_or_insert_with(|| {
            let mut set = Covariant::new(Set::new(), alloc);
            for cell in self.inline.iter() {
                with alloc = alloc { set.insert(cell.get()); }
            }
            set
        });
        with alloc = set.get().1 { set.insert(key); }
        self.inline[slot & (N - 1)].set(key);
        self.inline_len.set(u8::MAX);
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
    h.write_u8(ns as u8);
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
        let l0_slot = (hash as usize) & (BINDING_FILTER_L0 - 1);
        let state = self.state.borrow();
        if state.entries.is_empty() {
            return false;
        }
        let name_bytes = name.as_bytes();
        let idx1 = self.l0[l0_slot].get();
        if idx1 != 0
            && let Some(entry) = state.entries.as_slice().get((idx1 - 1) as usize)
            && entry.hash == hash
            && entry.module == module
            && entry.ns == ns
            && state
                .names
                .as_slice()
                        .get(entry.at as usize..entry.at as usize + entry.len as usize)
                == Some(name_bytes)
        {
            return true;
        }
        let Some(&head) = state.buckets.get().0.get(&hash) else {
            return false;
        };
        let mut cur = head;
        while cur != u32::MAX {
            let Some(entry) = state.entries.as_slice().get(cur as usize) else {
                break;
            };
            if entry.module == module
                && entry.ns == ns
                && state
                    .names
                    .as_slice()
                        .get(entry.at as usize..entry.at as usize + entry.len as usize)
                    == Some(name_bytes)
            {
                self.l0[l0_slot].set(cur.saturating_add(1));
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
        let l0_slot = (hash as usize) & (BINDING_FILTER_L0 - 1);
        let name_bytes = name.as_bytes();
        if let Some(&head) = state.buckets.get().0.get(&hash) {
            let mut cur = head;
            while cur != u32::MAX {
                let Some(entry) = state.entries.as_slice().get(cur as usize) else {
                    break;
                };
                if entry.module == module
                    && entry.ns == ns
                    && state
                        .names
                        .as_slice()
                        .get(entry.at as usize..entry.at as usize + entry.len as usize)
                        == Some(name_bytes)
                {
                    self.l0[l0_slot].set(cur.saturating_add(1));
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
        self.l0[l0_slot].set(idx.saturating_add(1));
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

impl<'a> RecorderFilters<'a> {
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

    fn clear_bindings(&self) {
        self.binding.clear();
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
/// deduplicates per-body via its own `recent_raw`/`mapped`/`recent`/`seen` tables.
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
fn avec_as_slice<'r, 'a, T>(v: &'r AVec<'a, T>) -> &'r [T] {
    v.as_slice()
}

/// One task's reads (module docs).
///
/// A read is kept once, when first offered: the common case is the SAME cell read again and
/// again (every path of a body resolved through a handful of scopes, each lookup logging the
/// cell it read: blaze-scope names_cells.rs `Logged`), so a repeat costs one compare against
/// its slot of the direct-mapped filter, or one probe of `seen`, and is never pushed; a
/// repeated QUESTION offers nothing at all ([`Repeats::Quiet`]). Before (tempo, 2026-11-17, a
/// stack sample of `engine-check`): every offer was pushed and the whole tape, repeats and all,
/// sorted at the end: 538 samples in `read`, 265 in the sort's compares.
pub struct Recorder<'a> {
    /// The recorder's scratch allocator (for lazy [`RecorderFilters`] allocation).
    alloc: Alloc<'a>,
    /// First observations still to be handed to the caller, in insertion order.
    reads: RefCell<AVec<'a, TableRead>>,
    /// Every cell seen by this entry, including earlier items' transferred observations.
    seen: RefCell<Covariant<'a, Set<ReadKey>>>,
    /// Raw questions whose placement succeeded in this entry. Bounded independently of
    /// the proof: evicting this memo can only cause another placement of the same question.
    mapped: RefCell<Covariant<'a, Set<TableRead>>>,
    /// Set while a recorder allocation is in progress, so an unwind identifies its list.
    allocating: Cell<Option<&'static str>>,
    checking: Cell<Option<&'static str>>,
    /// THE DIRECT-MAPPED FILTER in front of `seen`: the key last kept or met at each slot
    /// ([`slot_of`], 9 bits of the key, no hash). Kept in the recorder's scratch allocator (not on
    /// the stack) so widening to 512 slots adds 0 stack bytes.
    recent: Covariant<'a, Vec<Cell<Option<ReadKey>>>>,
    /// Direct-mapped filter in front of `mapped` for raw questions placed via [`Recorder::read_mapped`]:
    /// kept in the recorder's scratch allocator (not on the stack) and only populated after
    /// placement succeeds (or on a `mapped` hit), so a placement error is never hidden.
    recent_raw: Covariant<'a, Vec<Cell<Option<TableRead>>>>,
    /// Preplaced slices (`(ptr, len, has_binding)`) already seeded into this recorder via
    /// [`Recorder::seed_preplaced`], so stretch-lived `StretchFront` and `BucketIndex` slices are
    /// seeded once per recorder instead of re-scanned on every item.
    seeded_batches: RefCell<Covariant<'a, Vec<(usize, usize, bool)>>>,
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
    /// The crates whose names section this recorder kept whole (`NameCell::Whole { section:
    /// Names }`): few, scanned only when a cell is kept for the first time.
    wholes: RefCell<Covariant<'a, Vec<[u8; 8]>>>,
    full: Cell<bool>,
    /// A test's planted bug: reads of this cell are dropped ([`Recorder::plant_drop`]).
    dropped: Cell<Option<NameCell>>,
    /// Whether this recorder has already been bulk-seeded with its stretch's pre-placed
    /// `StretchFront` reads ([`Recorder::mark_front_seeded`]).
    front_seeded: Cell<bool>,
    /// The binding reads' cell keys, each derived once ([`ReadSink::binding`]): a names lookup
    /// hashes nothing here on a repeat (per-recorder or stretch-shared via [`SharedBindingKeys`]).
    binding_keys: BindingCache<'a>,
    /// Per-module 128-bit Bloom masks accumulated on `Binding` lookups (Pillar #4 `ModBloom`),
    /// maintained in strictly ascending `ItemKey` order for deterministic emission and zero heap
    /// churn across [`Recorder::clear_mod_blooms`] resets.
    mod_blooms: RefCell<Covariant<'a, Vec<(ItemKey, u128)>>>,
    /// Set by [`Recorder::clear_mod_blooms`] so repeat binding lookups on a long-lived recorder
    /// still re-populate the current item's per-module Bloom masks.
    blooms_reset: Cell<bool>,
    /// Distinct crate prefixes (`[u8; 8]`) observed from semantic (non-speculative) `TableRead`s
    /// before any `FrozenCrate` widening, used for exact semantic unused-dependency detection.
    semantic_deps: RefCell<Covariant<'a, Vec<[u8; 8]>>>,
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

    fn new_with_cache(opts: RecorderOpts<'a>, binding_keys: BindingCache<'a>) -> Recorder<'a> {
        Recorder {
            alloc: opts.alloc,
            reads: RefCell::new(AVec::new_in(opts.alloc)),
            seen: RefCell::new(Covariant::new(Set::new(), opts.alloc)),
            mapped: RefCell::new(Covariant::new(Set::new(), opts.alloc)),
            allocating: Cell::new(None),
            checking: Cell::new(None),
            recent: alloc_filter_slots(opts.alloc),
            recent_raw: alloc_filter_slots(opts.alloc),
            seeded_batches: RefCell::new(Covariant::new(Vec::new(), opts.alloc)),
            filters: OnceCell::new(),
            offered: Cell::new(0),
            repeats: Cell::new(Repeats::Quiet),
            asking: Cell::new(None),
            memo: Cell::new(0),
            filtered: Cell::new(0),
            covered: Cell::new(0),
            by_kind: [const { Cell::new(0) }; ASK_SLOTS],
            wholes: RefCell::new(Covariant::new(Vec::new(), opts.alloc)),
            full: Cell::new(false),
            dropped: Cell::new(None),
            front_seeded: Cell::new(false),
            binding_keys,
            mod_blooms: RefCell::new(Covariant::new(Vec::new(), opts.alloc)),
            blooms_reset: Cell::new(false),
            semantic_deps: RefCell::new(Covariant::new(Vec::new(), opts.alloc)),
            last_semantic_dep: Cell::new([0u8; 8]),
        }
    }

    /// Records a semantically referenced crate prefix (`[u8; 8]`) observed during head/body
    /// resolution, ignoring zero sentinels and deduplicating in O(1) for consecutive hits.
    #[inline]
    pub fn note_semantic_dep(&self, prefix: [u8; 8]) {
        if prefix == [0u8; 8] || self.last_semantic_dep.get() == prefix {
            return;
        }
        self.last_semantic_dep.set(prefix);
        let mut deps = self.semantic_deps.borrow_mut();
        if !deps.contains(&prefix) {
            with alloc = self.alloc { deps.push(prefix); }
        }
    }

    /// Appends all distinct foreign crate prefixes (`prefix != own`) semantically referenced
    /// through this recorder into `out`, sorted and deduplicated.
    pub fn collect_semantic_deps<A: core::alloc::Allocator>(&self, own: [u8; 8], out: &mut blaze_own::Vec<[u8; 8], A>) {
        let deps = self.semantic_deps.borrow();
        for &p in deps.iter() {
            if p != own && p != [0u8; 8] {
                out.push(p);
            }
        }
        out.sort_unstable();
        out.dedup();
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

    /// Clears the memo of preplaced slice pointers seeded via [`Recorder::seed_preplaced`].
    /// Called after a `StretchStore` rollover so reset frame addresses cannot alias new slices.
    pub fn clear_seeded_batches(&self) {
        self.seeded_batches.borrow_mut().clear();
    }

    /// Per-module 128-bit binding Bloom masks accumulated during this task's `Binding` lookups,
    /// sorted strictly ascending by module [`ItemKey`] (Rule 25). Derefs directly to
    /// `&[(ItemKey, u128)]` so `Bodies`/`Heads` can feed masks into `Overlay::set_reader_bloom`
    /// with zero allocation.
    pub fn mod_blooms(&self) -> core::cell::Ref<'_, [(ItemKey, u128)]> {
        fn slice<'r>(blooms: &'r Covariant<'_, Vec<(ItemKey, u128)>>) -> &'r [(ItemKey, u128)] {
            blooms.as_slice()
        }
        core::cell::Ref::map(self.mod_blooms.borrow(), slice)
    }

    /// Direct slice view of [`Recorder::mod_blooms`] when `&mut self` is held (zero `RefCell`
    /// borrow overhead, matching [`Recorder::take_item`]).
    pub fn mod_blooms_slice(&mut self) -> &[(ItemKey, u128)] {
        self.mod_blooms.get_mut().as_slice()
    }

    /// Resets accumulated per-module Bloom masks in place while retaining the backing allocation
    /// (zero heap churn between items on a shared stretch recorder).
    pub fn clear_mod_blooms(&self) {
        self.mod_blooms.borrow_mut().clear();
        self.blooms_reset.set(true);
        if let Some(filters) = self.filters.get() {
            filters.clear_bindings();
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
            kept: self.reads.borrow().len() as u64,
            sort_compares: 0,
            memo: self.memo.get(),
            filtered: self.filtered.get(),
            covered: self.covered.get(),
            by_kind: core::array::from_fn(|i| self.by_kind[i].get()),
        }
    }

    /// How this recorder meets a repeated question from now on (the oracle's two sides,
    /// tables/task.rs `compare_repeats`); a new recorder is [`Repeats::Quiet`].
    pub fn set_repeats(&self, repeats: Repeats) {
        self.repeats.set(repeats);
    }

    /// Capacity bytes of the pending list, the canonical set, the direct-mapped filter (its
    /// fixed slots) and the placement memo (adds only). The floor is one list of distinct cells. The binding-key memo is
    /// not counted (blaze-scope cell_key.rs `BindingKeys` says no size; its rows are a names
    /// lookup's, one per distinct binding read: [`Recorder::binding_keys_derived`]).
    pub fn table_bytes(&self) -> u64 {
        let slot = core::mem::size_of::<ReadKey>() as u64;
        let raw = core::mem::size_of::<TableRead>() as u64;
        let list = self.reads.borrow().capacity() as u64 * raw;
        let seen = self.seen.borrow().capacity() as u64 * (slot + 1);
        let filter = (core::mem::size_of_val(self.recent.as_slice()) + core::mem::size_of_val(self.recent_raw.as_slice())) as u64;
        let blooms = u64::try_from(
            self.mod_blooms
                .borrow()
                .capacity()
                .saturating_mul(core::mem::size_of::<(ItemKey, u128)>()),
        )
        .unwrap_or(u64::MAX);
        list + seen + filter + self.mapped.borrow().capacity() as u64 * (raw + 1) + blooms
    }

    pub fn allocating(&self) -> Option<&'static str> {
        self.allocating.get().or(self.checking.get())
    }

    pub(super) fn checking(&self, what: Option<&'static str>) {
        self.checking.set(what);
    }

    /// Transfer just this item's first reads. The entry's uniqueness index and binding
    /// memo live through its last item. A failed item leaves its entire pending prefix here.
    pub(super) fn take_item(&mut self) -> Result<(AVec<'a, TableRead>, ReadTally), ReadsFull> {
        self.check_bound()?;
        let tally = self.tally();
        let pending = self.reads.get_mut();
        let empty = AVec::new_in(*pending.allocator());
        self.offered.set(0);
        self.memo.set(0);
        self.filtered.set(0);
        self.covered.set(0);
        self.by_kind.iter().for_each(|c| c.set(0));
        Ok((core::mem::replace(pending, empty), tally))
    }

    /// Return a transferred item's list after placement, reusing its slots for the next
    /// item's new cells. Dropping a non-top buffer would leave it in the entry's bump frame.
    pub fn reuse_item_buffer(&mut self, mut batch: AVec<'a, TableRead>) {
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
        self.seeded_batches.borrow_mut().clear();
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
    pub fn finish(self) -> Result<AVec<'a, TableRead>, ReadsFull> {
        self.finish_tallied().map(|(reads, _)| reads)
    }

    /// [`Recorder::finish`] with what was offered, kept and compared ([`ReadTally`]). The list
    /// holds each read once already (`seen`), so the sort is of the distinct reads alone.
    pub fn finish_tallied(self) -> Result<(AVec<'a, TableRead>, ReadTally), ReadsFull> {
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
    pub fn distinct(self) -> Result<(AVec<'a, TableRead>, ReadTally), ReadsFull> {
        let tally = self.tally();
        self.check_bound()?;
        Ok((self.reads.into_inner(), tally))
    }

    /// The distinct keys retained before the recorder is finished, including a prefix that ended
    /// at [`ReadsFull`].
    pub fn recorded_prefix(&self) -> core::cell::Ref<'_, [TableRead]> {
        core::cell::Ref::map(self.reads.borrow(), avec_as_slice)
    }

    /// A growing evaluator's distinct keys. A cursor into this slice remains valid until the
    /// recorder is dropped, since reads only append. An overflow invalidates the entire proof.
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

    /// Bulk-seeds pre-placed `(TableRead, Option<PlacedCell>)` entries (for example a stretch's
    /// deduplicated `StretchFront` or `BucketIndex` reads) directly into `seen`, `reads`, `recent`,
    /// and `recent_raw`, acquiring `seen` and `reads` once per batch and tracking stable slice
    /// batches in `seeded_batches` so stretch-lived slices are scanned once per recorder rather
    /// than on every item (rule 21: preserves the exact set of kept reads, `MOST_READS` cap,
    /// `ModBloom` widening, and `dropped` hook).
    pub fn seed_preplaced(&self, items: &[(TableRead, Option<PlacedCell>)]) {
        if items.is_empty() {
            return;
        }
        if self.is_muted() {
            let count = u64::try_from(items.len()).unwrap_or(u64::MAX);
            self.memo.set(self.memo.get().saturating_add(count));
            return;
        }
        let dropped = self.dropped.get();
        let ptr = items.as_ptr().addr();
        let len = items.len();
        let blooms_reset = self.blooms_reset.get();
        if dropped.is_none()
            && self
                .seeded_batches
                .borrow()
                .iter()
                .any(|&(p, l, has_binding)| p == ptr && l == len && (!has_binding || !blooms_reset))
        {
            return;
        }
        let has_binding = self.seed_preplaced_slice(items, dropped, blooms_reset);
        if dropped.is_none() && !self.full.get() {
            let mut batches = self.seeded_batches.borrow_mut();
            if let Some(existing) = batches.iter_mut().find(|(p, l, _)| *p == ptr && *l == len) {
                existing.2 = has_binding;
            } else if batches.len() < MOST_SEEDED_BATCHES {
                with alloc = self.alloc { batches.push((ptr, len, has_binding)); }
            }
        }
    }

    /// Seeds a single pre-placed `(TableRead, Option<PlacedCell>)` entry without memoizing its
    /// slice address in `seeded_batches` (safe for temporary stack slices reused across loop
    /// iterations, such as per-trait own-crate `ImplBucket` probes).
    pub fn seed_preplaced_one(&self, read: TableRead, cell: Option<PlacedCell>) {
        if self.is_muted() {
            self.memo.set(self.memo.get().saturating_add(1));
            return;
        }
        let dropped = self.dropped.get();
        let blooms_reset = self.blooms_reset.get();
        let _ = self.seed_preplaced_slice(&[(read, cell)], dropped, blooms_reset);
    }

    fn seed_preplaced_slice(
        &self,
        items: &[(TableRead, Option<PlacedCell>)],
        dropped: Option<NameCell>,
        blooms_reset: bool,
    ) -> bool {
        let slot_idx = self.asking.get().map_or(OUTSIDE_ASKS, |a| a.kind.min(OUTSIDE_ASKS));
        let mut added = 0u64;
        let mut has_binding = false;
        let mut seen = self.seen.borrow_mut();
        let mut reads = self.reads.borrow_mut();
        for &(read, cell) in items {
            if let (TableRead::Names(name), Some(drop_cell)) = (read, dropped)
                && name == drop_cell
            {
                continue;
            }
            if matches!(read, TableRead::Names(NameCell::Binding { .. })) {
                has_binding = true;
            }
            let key = match cell {
                Some(placed) => ReadKey::Placed(placed),
                None => ReadKey::Raw(read),
            };
            let recent = self.recent.as_slice().get(slot_of(key));
            if recent.is_some_and(|slot| slot.get() == Some(key)) {
                if blooms_reset
                    && let TableRead::Names(NameCell::Binding { module, .. }) = read
                {
                    self.or_mod_bloom(module, u128::MAX);
                }
                continue;
            }
            if seen.len() == MOST_READS {
                if !seen.contains(&key) {
                    self.full.set(true);
                }
                drop(reads);
                drop(seen);
                if added > 0 {
                    self.offered.set(self.offered.get().saturating_add(added));
                    if let Some(c) = self.by_kind.get(slot_idx) {
                        c.set(c.get().saturating_add(added));
                    }
                }
                return has_binding;
            }
            if seen.len() == seen.capacity() {
                self.allocating.set(Some("the distinct read key table"));
            }
            let fresh = with alloc = self.alloc { seen.insert(key) };
            if let Some(slot) = recent {
                slot.set(Some(key));
            }
            if fresh {
                added = added.saturating_add(1);
                self.allocating.set(Some("the distinct read list"));
                reads.push(read);
                self.note_coverage(read);
            }
            if (fresh || blooms_reset)
                && let TableRead::Names(NameCell::Binding { module, .. }) = read
            {
                // Pre-placed `NameCell::Binding` carries only the hashed `CellKey`, not `&str`:
                // conservatively OR all 128 bits (`u128::MAX`) so Bloom filtering has zero false
                // negatives.
                self.or_mod_bloom(module, u128::MAX);
            }
            self.allocating.set(None);
            if let Some(raw_slot) = self.recent_raw.as_slice().get(slot_of(ReadKey::Raw(read))) {
                raw_slot.set(Some(read));
            }
        }
        drop(reads);
        drop(seen);
        if added > 0 {
            self.offered.set(self.offered.get().saturating_add(added));
            if let Some(c) = self.by_kind.get(slot_idx) {
                c.set(c.get().saturating_add(added));
            }
        }
        has_binding
    }

    fn check_bound(&self) -> Result<(), ReadsFull> {
        if self.full.get() { Err(ReadsFull { most: MOST_READS }) } else { Ok(()) }
    }
}

impl ReadSink for Recorder<'_> {
    fn read(&self, read: TableRead) {
        if let Some(prefix) = read.semantic_dep_prefix() {
            self.note_semantic_dep(prefix);
        }
        if self.offer() {
            self.keep(read, None);
        }
    }

    fn binding(&self, module: ItemKey, ns: Namespace, name: &str) {
        self.note_semantic_dep(module.crate_prefix());
        if let Some(read) = self.first_binding(module, ns, name) {
            self.keep_inner(read, None, true);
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
        let ask = self.asking.get();
        if let Some(a) = ask
            && a.repeat
            && self.repeats.get() == Repeats::Quiet
        {
            self.memo.set(self.memo.get().saturating_add(1));
            return false;
        }
        self.offered.set(self.offered.get().saturating_add(1));
        let slot = ask.map_or(OUTSIDE_ASKS, |a| a.kind.min(OUTSIDE_ASKS));
        let c = &self.by_kind[slot];
        c.set(c.get().saturating_add(1));
        true
    }

    fn or_mod_bloom(&self, module: ItemKey, bits: u128) {
        let mut blooms = self.mod_blooms.borrow_mut();
        match blooms.binary_search_by_key(&module, |&(k, _)| k) {
            Ok(at) => {
                if let Some(entry) = blooms.as_mut_slice().get_mut(at) {
                    entry.1 |= bits;
                }
            }
            Err(at) => {
                if blooms.len() == blooms.capacity() {
                    self.allocating.set(Some("the per-module binding bloom table"));
                }
                with alloc = self.alloc { blooms.insert_shift(at, (module, bits)); }
                self.allocating.set(None);
            }
        }
    }

    fn record_mod_bloom(&self, module: ItemKey, ns: Namespace, name: &str) {
        self.or_mod_bloom(module, name_bloom_bits(ns, name));
    }

    pub(super) fn first_binding(&self, module: ItemKey, ns: Namespace, name: &str) -> Option<TableRead> {
        if !self.offer() {
            return None;
        }
        self.allocating.set(Some("the binding-name key table"));
        let dropped = self.dropped.get();
        let out = match &self.binding_keys {
            BindingCache::Owned(keys) => {
                let binding = keys.borrow_mut().key(module, ns, name);
                let emit = binding.fresh || dropped.is_some();
                let cell = NameCell::Binding { module, name: binding.key };
                if (emit || self.blooms_reset.get()) && dropped != Some(cell) {
                    self.allocating.set(None);
                    self.record_mod_bloom(module, ns, name);
                }
                emit.then_some(TableRead::Names(cell))
            }
            BindingCache::Shared(shared) => {
                // Shared cache covers the whole stretch: every body must still deduplicate via its
                // own recorder (`keep` / `read_mapped_offered`) so no read is ever dropped.
                let key = shared.key(ns, name);
                let cell = NameCell::Binding { module, name: key };
                if dropped != Some(cell) {
                    self.allocating.set(None);
                    self.record_mod_bloom(module, ns, name);
                }
                Some(TableRead::Names(cell))
            }
        };
        self.allocating.set(None);
        out
    }

    /// Records a binding read with placement (`ObservedReads::binding`): hashes `(ns, name)` once
    /// per stretch when backed by [`SharedBindingKeys`], and deduplicates per-recorder before
    /// invoking `place`.
    pub(super) fn binding_mapped<E>(
        &self,
        module: ItemKey,
        ns: Namespace,
        name: &str,
        place: impl FnOnce(TableRead) -> Result<Option<PlacedCell>, E>,
    ) -> Result<(), E> {
        self.note_semantic_dep(module.crate_prefix());
        if !self.offer() {
            return Ok(());
        }
        let dropped = self.dropped.get();
        match &self.binding_keys {
            BindingCache::Owned(keys) => {
                self.allocating.set(Some("the binding-name key table"));
                let binding = keys.borrow_mut().key(module, ns, name);
                self.allocating.set(None);
                let cell = NameCell::Binding { module, name: binding.key };
                let emit = binding.fresh || dropped.is_some();
                if (emit || self.blooms_reset.get()) && dropped != Some(cell) {
                    self.record_mod_bloom(module, ns, name);
                }
                if emit {
                    let read = TableRead::Names(cell);
                    match place(read) {
                        Ok(placed) => self.keep_inner(read, placed, true),
                        Err(error) => {
                            self.keep_inner(read, None, true);
                            return Err(error);
                        }
                    }
                }
                Ok(())
            }
            BindingCache::Shared(shared) => {
                self.allocating.set(Some("the binding-name key table"));
                let key = shared.key(ns, name);
                self.allocating.set(None);
                let cell = NameCell::Binding { module, name: key };
                let read = TableRead::Names(cell);
                let recent_hit = !self.blooms_reset.get()
                    && self
                        .recent_raw
                        .as_slice()
                        .get(slot_of(ReadKey::Raw(read)))
                        .is_some_and(|slot| slot.get() == Some(read));
                if !recent_hit && dropped != Some(cell) {
                    self.record_mod_bloom(module, ns, name);
                }
                self.read_mapped_offered_inner(read, || place(read), true)
            }
        }
    }

    /// Place each raw question on its first offer. A hit skips deriving the cell digest,
    /// searching the crate list and probing the canonical set. A placement error ends the
    /// check; keep its key out of the memo so a later check cannot hide the error.
    pub(super) fn read_mapped<E>(&self, read: TableRead, place: impl FnOnce() -> Result<Option<PlacedCell>, E>) -> Result<(), E> {
        if let Some(prefix) = read.semantic_dep_prefix() {
            self.note_semantic_dep(prefix);
        }
        if !self.offer() {
            return Ok(());
        }
        self.read_mapped_offered_inner(read, place, false)
    }

    fn read_mapped_offered_inner<E>(
        &self,
        read: TableRead,
        place: impl FnOnce() -> Result<Option<PlacedCell>, E>,
        exact_bloom_recorded: bool,
    ) -> Result<(), E> {
        let recent = self.recent_raw.as_slice().get(slot_of(ReadKey::Raw(read)));
        if recent.is_some_and(|slot| slot.get() == Some(read)) {
            if !exact_bloom_recorded
                && self.blooms_reset.get()
                && let TableRead::Names(NameCell::Binding { module, .. }) = read
            {
                self.or_mod_bloom(module, u128::MAX);
            }
            self.filtered.set(self.filtered.get().saturating_add(1));
            return Ok(());
        }
        // Impl table reads are already deduplicated per body by `BucketReadUnion` and placed in
        // O(1) via `ReadIds::impl_names`; skip `self.mapped` (which would otherwise hold tens of
        // thousands of one-shot impl keys alongside `self.seen`).
        if matches!(read, TableRead::Impls { .. }) {
            return match place() {
                Ok(cell) => {
                    if let Some(slot) = recent {
                        slot.set(Some(read));
                    }
                    self.keep_inner(read, cell, exact_bloom_recorded);
                    Ok(())
                }
                Err(error) => {
                    self.keep_inner(read, None, exact_bloom_recorded);
                    Err(error)
                }
            };
        }
        let mut mapped = self.mapped.borrow_mut();
        if mapped.len() == MEMO_LIMIT {
            if mapped.contains(&read) {
                if let Some(slot) = recent {
                    slot.set(Some(read));
                }
                if !exact_bloom_recorded
                    && self.blooms_reset.get()
                    && let TableRead::Names(NameCell::Binding { module, .. }) = read
                {
                    self.or_mod_bloom(module, u128::MAX);
                }
                return Ok(());
            }
            mapped.clear();
            for cell in self.recent_raw.iter() {
                cell.set(None);
            }
        }
        let may_grow = mapped.len() == mapped.capacity();
        if may_grow {
            self.allocating.set(Some("the raw read placement memo"));
        }
        let first = with alloc = self.alloc { mapped.insert(read) };
        if may_grow {
            self.allocating.set(None);
        }
        if !first {
            if let Some(slot) = recent {
                slot.set(Some(read));
            }
            if !exact_bloom_recorded
                && self.blooms_reset.get()
                && let TableRead::Names(NameCell::Binding { module, .. }) = read
            {
                self.or_mod_bloom(module, u128::MAX);
            }
            return Ok(());
        }
        match place() {
            Ok(cell) => {
                if let Some(slot) = recent {
                    slot.set(Some(read));
                }
                self.keep_inner(read, cell, exact_bloom_recorded);
            }
            Err(error) => {
                mapped.remove(&read);
                // Early setup or seed refusal can stop the check before its stored
                // placement error is returned. The prefix must still name this question.
                self.keep_inner(read, None, exact_bloom_recorded);
                return Err(error);
            }
        }
        Ok(())
    }

    /// Record `read` under an already placed engine cell.  This is used by the body checker,
    /// whose scope grain can make many raw questions answer the same cell.
    pub fn read_cell(&self, read: TableRead, cell: PlacedCell) {
        if self.offer() {
            self.keep_inner(read, Some(cell), false);
        }
    }

    pub(super) fn keep(&self, read: TableRead, cell: Option<PlacedCell>) {
        self.keep_inner(read, cell, false);
    }

    fn keep_inner(&self, read: TableRead, cell: Option<PlacedCell>, exact_bloom_recorded: bool) {
        if let (TableRead::Names(name), Some(dropped)) = (read, self.dropped.get())
            && name == dropped
        {
            return;
        }
        let key = match cell {
            Some(cell) => ReadKey::Placed(cell),
            None => ReadKey::Raw(read),
        };
        // The filter first: a recent repeat is one load and one compare, no hash.
        let recent = &self.recent[slot_of(key)];
        if recent.get() == Some(key) {
            if !exact_bloom_recorded
                && self.blooms_reset.get()
                && let TableRead::Names(NameCell::Binding { module, .. }) = read
            {
                self.or_mod_bloom(module, u128::MAX);
            }
            self.filtered.set(self.filtered.get().saturating_add(1));
            return;
        }
        recent.set(Some(key));
        let mut seen = self.seen.borrow_mut();
        if seen.len() == MOST_READS {
            if !seen.contains(&key) {
                self.full.set(true);
            }
            return;
        }
        if seen.len() == seen.capacity() {
            self.allocating.set(Some("the distinct read key table"));
        }
        let fresh = with alloc = self.alloc { seen.insert(key) };
        drop(seen);
        if fresh {
            self.allocating.set(Some("the distinct read list"));
            self.reads.borrow_mut().push(read);
            self.note_coverage(read);
        }
        if !exact_bloom_recorded
            && (fresh || self.blooms_reset.get())
            && let TableRead::Names(NameCell::Binding { module, .. }) = read
        {
            // Non-string `NameCell::Binding` (e.g. replayed or direct `read`) lacks `&str`:
            // conservatively OR `u128::MAX` so Bloom filtering never drops a true dependency.
            self.or_mod_bloom(module, u128::MAX);
        }
        self.allocating.set(None);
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
                with alloc = self.alloc { self.wholes.borrow_mut().push(krate); }
            }
            NameCell::Binding { .. } | NameCell::Module { .. } | NameCell::Textual { .. } => {
                let wholes = self.wholes.borrow();
                if !wholes.is_empty() && wholes.contains(&cell.crate_prefix()) {
                    self.covered.set(self.covered.get().saturating_add(1));
                }
            }
            _ => {}
        }
    }
}

/// The filter slot of `key`: 9+ mixed bits of what tells two cells of a body apart (an item key's
/// tail bytes, a cell key's head bytes, a head's part), folded with the variant's tag, so the
/// cells a path walk offers again and again (its module's scope, the prelude's, the crate root)
/// spread across all 512 slots with minimal collision. No hash: it is the filter's whole cost.
fn slot_of(key: ReadKey) -> usize {
    let item = |k: ItemKey| {
        ((usize::from(k.0.0[30]) << 8) | usize::from(k.0.0[31])) ^ (usize::from(k.0.0[3]) << 1)
    };
    let krate8 = |k: [u8; 8]| (usize::from(k[6]) << 8) | usize::from(k[7]);
    let h: usize = match key {
        ReadKey::Placed(p) => {
            let c = (usize::from(p.cell[1]) << 8) | usize::from(p.cell[0]);
            let s = (usize::from(p.subject[30]) << 8) | usize::from(p.subject[31]);
            c ^ s ^ (usize::from(p.kind) << 2)
        }
        ReadKey::Raw(TableRead::Names(cell)) => match cell {
            NameCell::Binding { module, name } => {
                let n = (usize::from(name.0[1]) << 8) | usize::from(name.0[0]);
                item(module) ^ n
            }
            NameCell::Module { module } => item(module) ^ 0x011,
            NameCell::Textual { module } => item(module) ^ 0x022,
            NameCell::Root { krate } => krate8(krate) ^ 0x033,
            NameCell::Lang { krate } => krate8(krate) ^ 0x044,
            NameCell::Incoherent { krate } => krate8(krate) ^ 0x055,
            NameCell::InternalSymbols { krate } => krate8(krate) ^ 0x045,
            NameCell::Links { krate } => krate8(krate) ^ 0x046,
            NameCell::ImplRows { krate } => krate8(krate) ^ 0x047,
            NameCell::Files { krate } => krate8(krate) ^ 0x048,
            NameCell::Extensions { krate } => krate8(krate) ^ 0x049,
            NameCell::CfgAtoms { krate } => krate8(krate) ^ 0x04a,
            NameCell::Exports { krate } => krate8(krate) ^ 0x04b,
            NameCell::Whole { krate, section } => krate8(krate) ^ usize::from(section as u8) ^ 0x066,
            NameCell::Variants { owner } => item(owner) ^ 0x077,
            NameCell::Members { owner } => item(owner) ^ 0x088,
            NameCell::Item { key } => item(key) ^ 0x099,
            NameCell::Expansion { call } => item(call) ^ 0x0aa,
            NameCell::MemberOf { member } => item(member) ^ 0x0bb,
            NameCell::VariantOf { variant } => item(variant) ^ 0x0cc,
            NameCell::Beginning { first } => {
                ((usize::from(first[14]) << 8) | usize::from(first[15])) ^ 0x0dd
            }
        },
        ReadKey::Raw(TableRead::Signature { key }) => item(key) ^ 0x10e,
        ReadKey::Raw(TableRead::Text { key }) => item(key) ^ 0x11e,
        ReadKey::Raw(TableRead::File { krate, file }) => krate8(krate) ^ (file as usize) ^ 0x13e,
        ReadKey::Raw(TableRead::Head { item: k, part }) => {
            ((usize::from(k[14]) << 8) | usize::from(k[15])) ^ (usize::from(part.rotate_left(4)) << 1)
        }
        ReadKey::Raw(TableRead::Impls { krate, bucket }) => {
            let k = (usize::from(krate[14]) << 8) | usize::from(krate[15]);
            let b = (usize::from(bucket[1]) << 8) | usize::from(bucket[0]);
            k ^ b ^ 0x12e
        }
    };
    (h ^ (h >> 7)) & (FILTER_SLOTS - 1)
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
        let (forward, backward) = (forward.finish().expect("within the cap"), backward.finish().expect("within the cap"));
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
        let frame = blaze_mem::Frame::with_reserve(1 << 20, blaze_mem::tag::Tag::Infer).expect("recorder frame");
        let erased = blaze_own::Erased::new(&frame);
        let mut recorder = Recorder::new(RecorderOpts { alloc: erased.handle() });
        let mut placements = 0;
        let mut offers = 0;
        let mut kept = 0;
        let mut first_peak = 0;
        for item in 0..100 {
            for n in 0..100u8 {
                let read = TableRead::Names(NameCell::Item { key: key(n % 10) });
                recorder.read_mapped(read, || {
                    placements += 1;
                    Ok::<_, core::convert::Infallible>(Some(super::PlacedCell { kind: 1, subject: [1; 32], cell: [n % 2; 16] }))
                }).unwrap();
            }
            let (batch, tally) = recorder.take_item().expect("within the entry bound");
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
            r.finish_tallied().expect("within the cap")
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

    /// The direct-mapped filter answers a recent repeat with no probe and changes no list.
    #[test]
    fn the_filter_answers_recent_repeats_and_keeps_the_list() {
        let alloc = blaze_own::testing::heap().alloc();
        let r = Recorder::new(RecorderOpts { alloc });
        let (m, p) = (TableRead::Names(NameCell::Module { module: key(1) }), TableRead::Names(NameCell::Module { module: key(9) }));
        for _ in 0..10 {
            r.read(m);
            r.read(p);
        }
        let (list, tally) = r.finish_tallied().expect("within the cap");
        assert_eq!(list.len(), 2);
        assert_eq!((tally.offered, tally.filtered), (20, 18), "two modules in two slots: every repeat met by the filter");
    }

    /// `read_mapped` hits the direct-mapped raw filter on repeats without hiding placement errors.
    #[test]
    fn read_mapped_filters_recent_raw_repeats_and_keeps_errors_visible() {
        let alloc = blaze_own::testing::heap().alloc();
        let r = Recorder::new(RecorderOpts { alloc });
        let ok_read = TableRead::Names(NameCell::Root { krate: [1; 8] });
        let err_read = TableRead::Names(NameCell::Root { krate: [2; 8] });
        let mut placements = 0u32;
        for _ in 0..8 {
            r.read_mapped(ok_read, || {
                placements += 1;
                Ok::<_, ()>(Some(super::PlacedCell { kind: 1, subject: [1; 32], cell: [1; 16] }))
            }).expect("ok placement");
        }
        assert_eq!(placements, 1);
        assert_eq!(r.read_mapped(err_read, || Err(())), Err(()));
        assert_eq!(r.read_mapped(err_read, || Err(())), Err(()), "placement error must not be cached in recent_raw");
        let (list, tally) = r.finish_tallied().expect("within the cap");
        assert_eq!(list.len(), 2);
        assert_eq!(tally.filtered, 8, "7 repeats of ok_read in recent_raw + 1 repeat of err_read in keep");
    }

    /// Control: the planted drop removes exactly that cell.
    #[test]
    fn a_planted_drop_removes_its_cell() {
        let alloc = blaze_own::testing::heap().alloc();
        let r = Recorder::new(RecorderOpts { alloc });
        r.plant_drop(NameCell::Item { key: key(3) });
        r.item(key(3));
        r.item(key(4));
        let list = r.finish().expect("within the cap");
        assert_eq!(&list[..], &[TableRead::Names(NameCell::Item { key: key(4) })]);
    }

    /// Impl-table reads bypass the secondary `mapped` hash set while still deduplicating
    /// cleanly in `recent_raw` + `seen` and surfacing placement errors.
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
        assert_eq!(r.mapped.borrow().len(), 0);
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
                    pooled
                        .binding_mapped(m, blaze_surface::Namespace::Types, n, |read| {
                            placements += 1;
                            let cell = match read {
                                TableRead::Names(NameCell::Binding { name, .. }) => name.0,
                                _ => [0; 16],
                            };
                            Ok::<_, ()>(Some(super::PlacedCell { kind: 1, subject: m.0.0, cell }))
                        })
                        .expect("placement ok");
                }
            }
            let owned_reads = owned.finish().expect("within cap");
            let pooled_reads = pooled.finish().expect("within cap");
            assert_eq!(&owned_reads[..], &pooled_reads[..], "identical read list for module {m:?}");
            assert_eq!(pooled_reads.len(), names.len());
        }
        assert_eq!(shared.derived(), names.len() as u64, "each (ns, name) hashed once across all 3 modules");
        assert_eq!(placements, (mods.len() * names.len()) as u32, "each distinct (module, ns, name) placed once per recorder");
    }

    /// `seed_preplaced` inserts pre-placed cells directly without duplicate offers and warms
    /// `recent_raw` so subsequent `read_mapped` calls for the same raw read skip placement.
    #[test]
    fn seed_preplaced_deduplicates_and_warms_recent_raw() {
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
        r.read_mapped(r1, || {
            placements += 1;
            Ok::<_, ()>(Some(c1))
        })
        .expect("ok");
        assert_eq!(placements, 0, "seeded raw read hits recent_raw without calling place");
        let (list, tally) = r.finish_tallied().expect("within cap");
        assert_eq!(list.len(), 2);
        assert_eq!(tally.kept, 2);
        assert_eq!(tally.offered, 3, "2 seeded distinct cells + 1 read_mapped offer");
        assert_eq!(tally.filtered, 1, "read_mapped repeat filtered by recent_raw");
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
        assert_eq!(&*r_fwd.mod_blooms(), &[(m1, want_m1), (m2, want_m2)]);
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
        pooled
            .binding_mapped(m2, Namespace::Types, "Option", |_| Ok::<_, ()>(None))
            .expect("ok");
        pooled
            .binding_mapped(m1, Namespace::Values, "ok_or", |_| Ok::<_, ()>(None))
            .expect("ok");
        assert_eq!(
            &*pooled.mod_blooms(),
            &[(m1, name_bloom_bits(Namespace::Values, "ok_or")), (m2, name_bloom_bits(Namespace::Types, "Option"))]
        );
        pooled.clear_mod_blooms();
        pooled
            .binding_mapped(m2, Namespace::Types, "Option", |_| Ok::<_, ()>(None))
            .expect("ok");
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

    /// `seed_preplaced` caches stable slice batches per recorder (skipping repeat scans), resets
    /// cleanly on `clear_seeded_batches`, re-applies `ModBloom` for batches containing `Binding`
    /// after `clear_mod_blooms`, and `seed_preplaced_one` never aliases stack-reused addresses.
    #[test]
    fn seed_preplaced_caches_batches_and_preserves_blooms_and_single_items() {
        use blaze_surface::Namespace;
        let alloc = blaze_own::testing::heap().alloc();
        let r = Recorder::new(RecorderOpts { alloc });
        let r1 = TableRead::Names(NameCell::Root { krate: [1; 8] });
        let r2 = TableRead::Impls { krate: [2; 16], bucket: [0xaa; 16] };
        let c1 = super::PlacedCell { kind: 1, subject: [1; 32], cell: [0x11; 16] };
        let c2 = super::PlacedCell { kind: 2, subject: [2; 32], cell: [0x22; 16] };
        let batch = [(r1, Some(c1)), (r2, Some(c2))];
        r.seed_preplaced(&batch);
        assert_eq!(r.seeded_batches.borrow().len(), 1);
        // Repeat call on the exact same slice skips without changing kept/offered.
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

        // `clear_seeded_batches` clears the batch memo without losing seen reads.
        r.clear_seeded_batches();
        assert!(r.seeded_batches.borrow().is_empty());
        r.seed_preplaced(&batch);
        assert_eq!(r.seeded_batches.borrow().len(), 1);
        let list = r.finish().expect("within cap");
        assert_eq!(list.len(), 8);
    }

    /// 512-slot `recent` filter handles > 128 distinct reads without thrashing and keeps exact
    /// bit-identical read sets against an unfiltered oracle.
    #[test]
    fn wide_filter_keeps_exact_set_and_high_hit_rate() {
        let alloc = blaze_own::testing::heap().alloc();
        let r = Recorder::new(RecorderOpts { alloc });
        let mut oracle = blaze_own::AVec::new_in(alloc);
        let mut pool = blaze_own::AVec::new_in(alloc);
        for i in 0..160u16 {
            let mut bytes = [0u8; 32];
            bytes[30] = (i >> 8) as u8;
            bytes[31] = (i & 0xff) as u8;
            bytes[3] = (i.wrapping_mul(37) & 0xff) as u8;
            let read = TableRead::Names(NameCell::Module { module: ItemKey(ContentId(bytes)) });
            pool.push(read);
            oracle.push(read);
        }
        for _ in 0..4 {
            for &rd in pool.iter() {
                r.read(rd);
            }
        }
        oracle.sort_unstable();
        oracle.dedup();
        let (got, tally) = r.finish_tallied().expect("within cap");
        assert_eq!(&got[..], &oracle[..]);
        assert_eq!(tally.offered, 640);
        // With 512 slots and 160 distinct keys, most repeats hit `recent` directly (at 64 slots
        // all 160 would thrash with 0 hits).
        assert!(tally.filtered >= 300, "expected wide 512-slot filter to catch repeats, got {}", tally.filtered);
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

        // Own-crate reads MUST be excluded when collecting with `own`.
        r.read(TableRead::Head { item: mk_head(mk_key(1, 2)), part: 0 });
        r.read(TableRead::Signature { key: mk_key(1, 3) });

        // Real semantic lookups on foreign deps MUST be recorded (deduplicated & sorted).
        r.read(TableRead::Head { item: mk_head(dep_head), part: 0 });
        r.read(TableRead::Head { item: mk_head(dep_head), part: 0 });
        r.read(TableRead::Names(NameCell::Item { key: dep_item }));
        r.binding(dep_bind, blaze_surface::Namespace::Types, "Thing");

        let mut got: blaze_own::Vec<[u8; 8], _> = blaze_own::Vec::new_in(alloc);
        r.collect_semantic_deps(own, &mut got);
        assert_eq!(
            got.as_slice(),
            &[dep_head.crate_prefix(), dep_item.crate_prefix(), dep_bind.crate_prefix()],
            "expected exact sorted semantic dep prefixes excluding own crate and speculative probes"
        );
    }
}
