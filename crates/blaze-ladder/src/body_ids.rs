//! `blaze run` on records (decision D106): a code record is FOUND by a key made from text and
//! today's facts BEFORE any check, and a found record is followed to the instances it declares
//! with nothing checked, lowered or named.
//!
//! THE SEAM ([`BodyIds`], agreed with the command's lane, PIPELINE runner 4): the command hands
//! over, per fn, its BodyCheck identity (the drive's task key for that body, made from the
//! item's text and the text around the bodies of its file) and the read list its BodyCheck
//! record holds, and answers what a fact is today. The ladder holds no drive type: a fact is 32
//! opaque bytes ([`Read`], the row a code record's read section holds).
//!
//! THE KEY ([`record_key`]) of one instance, from exactly:
//!
//! 1. the instance's SYMBOL (the hash of its instance name: its item's key and its ground
//!    arguments, symbols.rs);
//! 2. its fn's BODYCHECK KEY (text);
//! 3. that record's READ LIST, each fact with the digest it has today: what the check read
//!    (crate grain today: each crate scope it asked, with that scope's exports);
//! 4. the INSTANCE'S FACTS: for every item its name holds (an ADT, a fn item, a `dyn`'s traits,
//!    a closure's or a coroutine's owner), the crate fact of that item's crate
//!    ([`BodyIds::crate_fact`]): the layouts and the impls picked at the instance, which no
//!    body's check read;
//! 5. the target, the tier, the settings, the toolchain and the forms, as code_records.rs
//!    `code_key` writes them.
//!
//! This is the drive's value key (blaze-drive key.rs `value_key`: a task key and the digest each
//! read saw) for a code record: "valid by its key, or else by its read list checked against
//! today's facts" in one lookup. It replaces `code_records::body_digest(text, checker reads)`,
//! whose reads exist only AFTER the check, and the ground part of `KeyParts`, which needed the
//! checked body's types.
//!
//! WHEN A BODY HAS NO KEY (never a guess, never a silent whole rebuild: rule 3): the command
//! holds no BodyCheck record for it ([`Unkeyed::NoRecord`]), or the record it holds read a fact
//! that has moved ([`Unkeyed::Stale`]: the check would read other things today, so its list is
//! not today's). That ONE instance is made and NOT put, and the walk says so in its row
//! ([`Stepped::Unkeyed`]) and its counts; the driver opens a span for each. Every other instance is
//! still found.
//!
//! THE WALK ([`Walk`]) is sans-IO: it asks the seam, the store ([`CodeStore`]), the maker
//! ([`Make`]: checks, lowers, builds, emits and seals ONE instance) and the entry's form
//! ([`Form`]) and holds only its table. Its one step is [`Walk::one`]: ONE row keyed, found or
//! made, and what its entry declares reached as rows with nothing done for them (D124: the
//! `blaze run` parent answers one `Need` at a time with it and never walks ahead of what is
//! asked). [`Walk::run`], the walk to a fixpoint, is [`Walk::root`] then `one` over the rows in
//! order.
//!
//! THE TABLE stores one row per instance in the caller's allocator. Names and declared rows
//! live in flat arenas. Each row also retains its first declarer, its recursion depth and the
//! root of a shared item index for that path. A found instance retains no body or checked tables.
//!
//! THE READ LIST (F20): what the build of an instance reads beyond its key (a dependency's
//! layouts, constants, statics, callee ABIs, vtable shapes, projections, drop impls, resolved
//! calls, C symbols: code_reads.rs) is not in the key. The make records it at the one world the
//! builders take (run/make_one.rs `Asking`), the entry carries it, and an entry found under its
//! key is taken only after the maker asks every row again today ([`Make::verify`]). Code
//! records are no engine rows with cells (they live in the [`CodeStore`]), so nothing dirties
//! them forward: the check is here, at lookup. A row answered otherwise makes the instance
//! again; the new entry goes under its CONTENT key and the instance's key points to it
//! (`CodeStore::point`), so a key never holds two values (rule 21) and a found entry is read
//! through the pointer.
//!
//! OPEN, said rather than guessed: a static's entry (its initializer's reads) carries no read
//! list yet; closure facts read from an owner other than the instance's fn are in neither
//! (code_reads.rs "FORWARDED, NOT RECORDED"). A coroutine state an entry read is laid again
//! by the verifier and its rows asked of that lay (code_reads.rs `ReadKind::Laid`,
//! `CoroutineState`).

use core::fmt;

use blaze_code::datum::DatumView;
use blaze_code::record::Symbol;
use blaze_tier::record::FormError;
use blaze_hash::cap::Map;
use blaze_ids::producer::{CodeBuilder, ProducerId};
use blaze_ids::{ContentId, Hasher};
use blaze_own::Alloc;
use blaze_own::cap::Vec as CapVec;
pub use blaze_code::Read;
use blaze_typeck::ItemKey;
pub use blaze_build::synthetic_item::{FIXED_KEYS as SYNTHETIC_FIXED_KEYS, is_synthetic_item_key, witness_byval_foreign_key};

use crate::code_records::reads::{ReadList, Verdict};
use crate::code_records::statics::{STATIC_ENTRY_MAGIC, StaticEntryView};
pub use crate::code_records::PolyCanonicalArtifact;
use crate::code_records::{Builder, CodeClass, CodeKey, CodeRecordError, CodeStore, Declared, ENTRY_FORM, EntryError, EntryView, KeyPlant, ReadRows, StoreError, VtableDatum, hash_builder_with_producer};
use crate::guarded::{Covariant, dedup_sorted, unique_prefix_by};
use crate::symbols::{fn_symbol_of_name, static_symbol, tls_symbol};

/// Magic + format version for lightweight LIR-only walk entries (`BLZLRS01`): carries all
/// walk-facing declarations, direct call-graph edges, vtable datums, and canonical read-list rows
/// without emitting throwaway `TierName::Reference` machine code on cold `--release` AOT walks.
///
/// Store isolation invariant (Rule 21 & Rule 51): a `BLZLRS01` stub has no machine code and must
/// never be stored into `HomeCodeStore` under a `TierName::Reference` key.
pub const LIR_STUB_MAGIC: &[u8; 8] = b"BLZLRS01";

/// Encodes a canonical `BLZLRS01` LIR-only walk entry carrying `declared`, `statics`, `tls`,
/// sorted/deduped `direct_calls`, `vtables`, and canonical `reads` (no machine code).
///
/// Layout (little-endian):
/// - `LIR_STUB_MAGIC` (8B)
/// - `ENTRY_FORM` (4B)
/// - `declared`: count (u32), then each `(tabled: 16B, name_len: u32, name: [u8])`, sorted & deduped
/// - `statics`: count (u32), then each `ItemKey` (16B), ascending & unique
/// - `tls`: count (u32), then each `ItemKey` (16B), ascending & unique
/// - `direct_calls`: count (u32), then each `[u8; 32]` (32B), ascending & unique
/// - `vtables`: count (u32), then each `(symbol: 32B, datum_len: u32, datum: [u8])`, ascending & unique
/// - `reads`: count (u32), then each `(question_len: u32, question: [u8], answer: 32B)`, ascending & unique
#[expect(clippy::too_many_arguments, reason = "encodes every canonical section of a BLZLRS01 LIR-only walk stub")]
pub fn make_lir_stub_entry<'a, 'd>(
    declared: &mut [Declared<'d>],
    statics: &[ItemKey],
    tls: &[ItemKey],
    direct_calls: &mut [[u8; 32]],
    vtables: &mut [VtableDatum<'_>],
    reads: &ReadList<'_>,
    alloc: Alloc<'a>,
) -> Result<EntryBuffer<'a>, CodeRecordError> {
    declared.sort_unstable_by(|a, b| (a.tabled, a.name).cmp(&(b.tabled, b.name)));
    let declarations = unique_prefix_by(declared, |a, b| a == b);
    direct_calls.sort_unstable();
    let calls = unique_prefix_by(direct_calls, |a, b| a == b);
    let vtables = crate::code_records::canonical_vtables(vtables);

    let len32 = |n: usize, what: &'static str| {
        u32::try_from(n).map_err(|_| CodeRecordError::Seal(FormError::TooLarge { what }))
    };

    with alloc = alloc {
        let mut out = EntryBuffer::new(CapVec::new(), alloc);
        out.extend_from_slice(LIR_STUB_MAGIC);
        out.extend_from_slice(&ENTRY_FORM.to_le_bytes());

        out.extend_from_slice(&len32(declarations.len(), "LIR stub's declared instances")?.to_le_bytes());
        for d in declarations {
            out.extend_from_slice(&d.tabled.0.to_le_bytes());
            out.extend_from_slice(&len32(d.name.len(), "LIR stub's declared instance name")?.to_le_bytes());
            out.extend_from_slice(d.name);
        }

        crate::code_records::put_statics(statics, |bytes| out.extend_from_slice(bytes), alloc)
            .map_err(|what| CodeRecordError::Seal(FormError::TooLarge { what }))?;
        crate::code_records::put_statics(tls, |bytes| out.extend_from_slice(bytes), alloc)
            .map_err(|what| CodeRecordError::Seal(FormError::TooLarge { what }))?;

        out.extend_from_slice(&len32(calls.len(), "LIR stub's direct calls")?.to_le_bytes());
        for call in calls {
            out.extend_from_slice(call);
        }

        out.extend_from_slice(&len32(vtables.len(), "LIR stub's vtables")?.to_le_bytes());
        for v in vtables.iter() {
            out.extend_from_slice(&v.symbol.0);
            out.extend_from_slice(&len32(v.datum.len(), "LIR stub's vtable datum")?.to_le_bytes());
            out.extend_from_slice(v.datum);
        }

        out.extend_from_slice(&len32(reads.len(), "LIR stub's read list")?.to_le_bytes());
        for (question, answer) in reads.rows() {
            out.extend_from_slice(&len32(question.len(), "LIR stub's read-list question")?.to_le_bytes());
            out.extend_from_slice(question);
            out.extend_from_slice(&answer.0);
        }
        Ok(out)
    }
}

/// Zero-copy validated view over a `BLZLRS01` LIR-only walk stub.
#[derive(Clone, Copy)]
pub struct LirStubView<'b> {
    declared: &'b [u8],
    declared_count: u32,
    statics: &'b [u8],
    thread_locals: &'b [u8],
    direct_calls: &'b [u8],
    direct_calls_count: u32,
    vtables: &'b [u8],
    vtables_count: u32,
    reads: &'b [u8],
    reads_count: u32,
}

struct StubCursor<'b> {
    bytes: &'b [u8],
    at: usize,
}

impl<'b> StubCursor<'b> {
    fn take(&mut self, n: usize, what: &'static str) -> Result<&'b [u8], EntryError> {
        let end = self.at.checked_add(n).ok_or(EntryError::Truncated { what })?;
        let out = self.bytes.get(self.at..end).ok_or(EntryError::Truncated { what })?;
        self.at = end;
        Ok(out)
    }

    fn take_array<const N: usize>(&mut self, what: &'static str) -> Result<[u8; N], EntryError> {
        let slice = self.take(N, what)?;
        let mut out = [0u8; N];
        out.copy_from_slice(slice);
        Ok(out)
    }

    fn u32(&mut self, what: &'static str) -> Result<u32, EntryError> {
        Ok(u32::from_le_bytes(self.take_array::<4>(what)?))
    }

    fn len(&mut self, what: &'static str) -> Result<usize, EntryError> {
        usize::try_from(self.u32(what)?).map_err(|_| EntryError::Truncated { what })
    }

    fn declared(&mut self) -> Result<Declared<'b>, EntryError> {
        let key = u128::from_le_bytes(self.take_array::<16>("LIR stub declared instance's fn")?);
        let len = self.len("LIR stub declared instance's name length")?;
        let name = self.take(len, "LIR stub declared instance's name")?;
        Ok(Declared { tabled: ItemKey(key), name })
    }

    fn statics_block(&mut self, what: &'static str) -> Result<&'b [u8], EntryError> {
        let count = self.len(what)?;
        let byte_len = count.checked_mul(16).ok_or(EntryError::Truncated { what })?;
        let keys = self.take(byte_len, what)?;
        let mut last: Option<u128> = None;
        for chunk in keys.chunks_exact(16) {
            let mut arr = [0u8; 16];
            arr.copy_from_slice(chunk);
            let key = u128::from_le_bytes(arr);
            if last.is_some_and(|before| before >= key) {
                return Err(EntryError::StaticsOrder);
            }
            last = Some(key);
        }
        Ok(keys)
    }

    fn vtable_raw(&mut self) -> Result<(Symbol, &'b [u8]), EntryError> {
        let sym = self.take_array::<32>("LIR stub vtable symbol")?;
        let len = self.len("LIR stub vtable datum length")?;
        let bytes = self.take(len, "LIR stub vtable datum")?;
        Ok((Symbol(sym), bytes))
    }

    fn read_row(&mut self) -> Result<(&'b [u8], ContentId), EntryError> {
        let len = self.len("LIR stub read-list question length")?;
        let question = self.take(len, "LIR stub read-list question")?;
        let answer = self.take_array::<32>("LIR stub read-list answer")?;
        Ok((question, ContentId(answer)))
    }
}

impl<'b> LirStubView<'b> {
    /// Validates and decodes `bytes` as a `BLZLRS01` LIR-only walk stub in place.
    pub fn read(bytes: &'b [u8]) -> Result<LirStubView<'b>, EntryError> {
        let mut c = StubCursor { bytes, at: 0 };
        if c.take(8, "LIR stub magic")? != LIR_STUB_MAGIC {
            return Err(EntryError::Magic);
        }
        let form = c.u32("LIR stub form")?;
        if form != ENTRY_FORM {
            return Err(EntryError::Form { found: form });
        }

        let declared_count = c.u32("LIR stub declared count")?;
        let declared_start = c.at;
        for _ in 0..declared_count {
            let _ = c.declared()?;
        }
        let declared = bytes
            .get(declared_start..c.at)
            .ok_or(EntryError::Truncated { what: "LIR stub declared instances" })?;

        let statics = c.statics_block("LIR stub declared statics")?;
        let thread_locals = c.statics_block("LIR stub declared thread-locals")?;

        let direct_calls_count = c.u32("LIR stub direct calls count")?;
        let dc_usize = usize::try_from(direct_calls_count).map_err(|_| EntryError::Truncated { what: "LIR stub direct calls" })?;
        let dc_bytes = dc_usize.checked_mul(32).ok_or(EntryError::Truncated { what: "LIR stub direct calls" })?;
        let direct_calls = c.take(dc_bytes, "LIR stub direct calls")?;
        let mut last_call: Option<[u8; 32]> = None;
        for chunk in direct_calls.chunks_exact(32) {
            let mut sym = [0u8; 32];
            sym.copy_from_slice(chunk);
            if last_call.is_some_and(|before| before >= sym) {
                return Err(EntryError::VtablesOrder);
            }
            last_call = Some(sym);
        }

        let vtables_count = c.u32("LIR stub vtables count")?;
        let vtables_start = c.at;
        let mut last_vtable: Option<[u8; 32]> = None;
        for _ in 0..vtables_count {
            let (symbol, datum_bytes) = c.vtable_raw()?;
            let _ = DatumView::read(datum_bytes).map_err(EntryError::VtableDatum)?;
            if last_vtable.is_some_and(|before| before >= symbol.0) {
                return Err(EntryError::VtablesOrder);
            }
            last_vtable = Some(symbol.0);
        }
        let vtables = bytes
            .get(vtables_start..c.at)
            .ok_or(EntryError::Truncated { what: "LIR stub vtables" })?;

        let reads_count = c.u32("LIR stub read-list count")?;
        let reads_start = c.at;
        let mut last_q: Option<&[u8]> = None;
        for _ in 0..reads_count {
            let (question, _) = c.read_row()?;
            if last_q.is_some_and(|before| before >= question) {
                return Err(EntryError::ReadsOrder);
            }
            last_q = Some(question);
        }
        if c.at != bytes.len() {
            return Err(EntryError::Trailing);
        }
        let reads = bytes
            .get(reads_start..)
            .ok_or(EntryError::Truncated { what: "LIR stub read list" })?;
        Ok(LirStubView {
            declared,
            declared_count,
            statics,
            thread_locals,
            direct_calls,
            direct_calls_count,
            vtables,
            vtables_count,
            reads,
            reads_count,
        })
    }

    pub fn declared_count(&self) -> u32 {
        self.declared_count
    }

    pub fn each_declared<E>(
        &self,
        mut each: impl FnMut(Declared<'b>) -> Result<(), E>,
        malformed: impl Fn(EntryError) -> E,
    ) -> Result<(), E> {
        let mut c = StubCursor { bytes: self.declared, at: 0 };
        for _ in 0..self.declared_count {
            each(c.declared().map_err(&malformed)?)?;
        }
        Ok(())
    }

    pub fn each_static(&self, mut each: impl FnMut(ItemKey)) {
        for chunk in self.statics.chunks_exact(16) {
            let mut arr = [0u8; 16];
            arr.copy_from_slice(chunk);
            each(ItemKey(u128::from_le_bytes(arr)));
        }
    }

    pub fn each_thread_local(&self, mut each: impl FnMut(ItemKey)) {
        for chunk in self.thread_locals.chunks_exact(16) {
            let mut arr = [0u8; 16];
            arr.copy_from_slice(chunk);
            each(ItemKey(u128::from_le_bytes(arr)));
        }
    }

    pub fn direct_calls_count(&self) -> u32 {
        self.direct_calls_count
    }

    /// Raw packed `[u8; 32]` bytes of sorted, deduplicated direct `Space::Func` callee symbols.
    pub fn direct_calls_bytes(&self) -> &'b [u8] {
        self.direct_calls
    }

    pub fn each_direct_call(&self, mut each: impl FnMut([u8; 32])) {
        for chunk in self.direct_calls.chunks_exact(32) {
            let mut sym = [0u8; 32];
            sym.copy_from_slice(chunk);
            each(sym);
        }
    }

    pub fn vtables_count(&self) -> u32 {
        self.vtables_count
    }

    pub fn each_vtable<E>(
        &self,
        mut each: impl FnMut(Symbol, DatumView<'b>) -> Result<(), E>,
        malformed: impl Fn(EntryError) -> E,
    ) -> Result<(), E> {
        let mut c = StubCursor { bytes: self.vtables, at: 0 };
        for _ in 0..self.vtables_count {
            let (symbol, datum_bytes) = c.vtable_raw().map_err(&malformed)?;
            let datum = DatumView::read(datum_bytes).map_err(EntryError::VtableDatum).map_err(&malformed)?;
            each(symbol, datum)?;
        }
        Ok(())
    }

    /// Iterates every carried `(vtable_symbol, raw_datum_bytes)` slice without re-parsing datums.
    pub fn each_vtable_bytes<E>(
        &self,
        mut each: impl FnMut(Symbol, &'b [u8]) -> Result<(), E>,
        malformed: impl Fn(EntryError) -> E,
    ) -> Result<(), E> {
        let mut c = StubCursor { bytes: self.vtables, at: 0 };
        for _ in 0..self.vtables_count {
            let (symbol, datum_bytes) = c.vtable_raw().map_err(&malformed)?;
            each(symbol, datum_bytes)?;
        }
        Ok(())
    }

    pub fn reads_count(&self) -> u32 {
        self.reads_count
    }

    /// Canonical read-list payload bytes (the `reads_count` rows, in `EntryView`'s exact wire form).
    pub fn reads_raw_bytes(&self) -> &'b [u8] {
        self.reads
    }

    pub fn reads(&self) -> ReadRows<'b> {
        ReadRows::new(self.reads, self.reads_count)
    }
}

/// Magic + format version for canonical incremental call-graph edge caches (`BLZCEG01`):
/// maps each visited row's `(Symbol, content_digest)` to its sorted, deduplicated outgoing
/// edges (callees, statics, vtables, thread-locals) so unchanged functions expand their
/// reachability frontier in `O(deg)` without decoding stored entries or re-running
/// [`Make::verify_keyed`].
pub const CALL_EDGES_MAGIC: &[u8; 8] = b"BLZCEG01";

/// Zero-copy borrowed view over one visited row's canonical sorted outgoing edge list inside a
/// [`WalkEdgeCache`].
#[derive(Clone, Copy)]
pub struct CallEdges<'b> {
    callees: &'b [(ItemKey, u32, u32)],
    names: &'b [u8],
    statics: &'b [ItemKey],
    vtables: &'b [Symbol],
    thread_locals: &'b [ItemKey],
}

impl<'b> CallEdges<'b> {
    /// Count of declared `RowKind::Instance` callee edges.
    pub fn callees_len(&self) -> usize {
        self.callees.len()
    }

    /// The `idx`-th canonical callee `(tabled_fn, instance_name_bytes)`, in ascending
    /// `(tabled_fn, instance_name_bytes)` order.
    pub fn callee(&self, idx: usize) -> Option<(ItemKey, &'b [u8])> {
        let &(tabled, at, len) = self.callees.get(idx)?;
        let start = usize::try_from(at).ok()?;
        let n = usize::try_from(len).ok()?;
        let end = start.checked_add(n)?;
        let name = self.names.get(start..end)?;
        Some((tabled, name))
    }

    /// Canonical sorted, deduplicated declared `RowKind::Static` items.
    pub fn statics(&self) -> &'b [ItemKey] {
        self.statics
    }

    /// Canonical sorted, deduplicated referenced vtable symbols.
    pub fn vtables(&self) -> &'b [Symbol] {
        self.vtables
    }

    /// Canonical sorted, deduplicated declared `RowKind::ThreadLocal` items.
    pub fn thread_locals(&self) -> &'b [ItemKey] {
        self.thread_locals
    }

    /// Total outgoing edge degree across callees, statics, vtables, and thread-locals.
    pub fn degree(&self) -> usize {
        self.callees
            .len()
            .saturating_add(self.statics.len())
            .saturating_add(self.vtables.len())
            .saturating_add(self.thread_locals.len())
    }

    /// `true` iff this row has zero outgoing edges.
    pub fn is_empty(&self) -> bool {
        self.degree() == 0
    }
}

#[derive(Clone, Copy)]
struct EdgeEntry {
    symbol: Symbol,
    content_digest: [u8; 32],
    callees: (u32, u32),
    statics: (u32, u32),
    vtables: (u32, u32),
    thread_locals: (u32, u32),
}

/// Compact, deterministic, zero-copy incremental call-graph edge index keyed by
/// `(Symbol, content_digest)`.
///
/// Stores every visited row's canonical sorted outgoing edge list in flat caller-allocated
/// arenas so [`Walk::begin_from_cached_edges`] expands unchanged rows in `O(deg)` without
/// decoding bodies or invoking [`Make::verify_keyed`].
pub struct WalkEdgeCache<'a> {
    entries: Covariant<'a, CapVec<EdgeEntry>>,
    callee_rows: Covariant<'a, CapVec<(ItemKey, u32, u32)>>,
    name_arena: Covariant<'a, CapVec<u8>>,
    statics: Covariant<'a, CapVec<ItemKey>>,
    vtables: Covariant<'a, CapVec<Symbol>>,
    thread_locals: Covariant<'a, CapVec<ItemKey>>,
    index: Covariant<'a, Map<([u8; 32], [u8; 32]), u32>>,
}

pub(super) fn slice_range<T>(buf: &[T], range: (u32, u32)) -> Option<&[T]> {
    let start = usize::try_from(range.0).ok()?;
    let len = usize::try_from(range.1).ok()?;
    let end = start.checked_add(len)?;
    buf.get(start..end)
}

impl<'a> WalkEdgeCache<'a> {
    /// Creates an empty edge cache backed by `alloc`.
    pub fn new_in(alloc: Alloc<'a>) -> WalkEdgeCache<'a> {
        WalkEdgeCache {
            entries: Covariant::new(CapVec::new(), alloc),
            callee_rows: Covariant::new(CapVec::new(), alloc),
            name_arena: Covariant::new(CapVec::new(), alloc),
            statics: Covariant::new(CapVec::new(), alloc),
            vtables: Covariant::new(CapVec::new(), alloc),
            thread_locals: Covariant::new(CapVec::new(), alloc),
            index: Covariant::new(Map::new(), alloc),
        }
    }

    /// Number of cached `(Symbol, content_digest)` rows.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// `true` iff no rows are cached.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Looks up the canonical outgoing [`CallEdges`] for `(symbol, content_digest)` in `O(1)`
    /// with zero allocation and zero decoding.
    pub fn get(&self, symbol: Symbol, content_digest: [u8; 32]) -> Option<CallEdges<'_>> {
        let &entry_idx_u32 = self.index.get().0.get(&(symbol.0, content_digest))?;
        let entry_idx = usize::try_from(entry_idx_u32).ok()?;
        let entry = self.entries.as_slice().get(entry_idx)?;
        let callees = slice_range(self.callee_rows.as_slice(), entry.callees)?;
        let statics = slice_range(self.statics.as_slice(), entry.statics)?;
        let vtables = slice_range(self.vtables.as_slice(), entry.vtables)?;
        let thread_locals = slice_range(self.thread_locals.as_slice(), entry.thread_locals)?;
        Some(CallEdges {
            callees,
            names: self.name_arena.as_slice(),
            statics,
            vtables,
            thread_locals,
        })
    }

    /// Records the canonical sorted, deduplicated outgoing edge list for `(symbol, content_digest)`.
    /// Returns `Ok(false)` if `(symbol, content_digest)` is already indexed (content-addressed
    /// immutability, Rule 21), or `Ok(true)` when newly inserted.
    #[expect(clippy::too_many_arguments, reason = "inserts one canonical (symbol, content_digest) edge row across all four edge categories")]
    pub fn insert(
        &mut self,
        symbol: Symbol,
        content_digest: [u8; 32],
        callees: &[(ItemKey, &[u8])],
        statics: &[ItemKey],
        vtables: &[Symbol],
        thread_locals: &[ItemKey],
        scratch: Alloc<'_>,
    ) -> Result<bool, EntryError> {
        let key = (symbol.0, content_digest);
        if self.index.contains_key(&key) {
            return Ok(false);
        }

        let (mut sorted_callees, mut sorted_statics, mut sorted_vtables, mut sorted_tls) = with alloc = scratch {
            (
                Covariant::new(CapVec::from_slice(callees), scratch),
                Covariant::new(CapVec::from_slice(statics), scratch),
                Covariant::new(CapVec::from_slice(vtables), scratch),
                Covariant::new(CapVec::from_slice(thread_locals), scratch),
            )
        };
        sorted_callees.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(b.1)));
        dedup_sorted(&mut sorted_callees);

        sorted_statics.sort_unstable();
        dedup_sorted(&mut sorted_statics);

        sorted_vtables.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        dedup_sorted(&mut sorted_vtables);

        sorted_tls.sort_unstable();
        dedup_sorted(&mut sorted_tls);

        let callee_start = u32::try_from(self.callee_rows.len())
            .map_err(|_| EntryError::Truncated { what: "WalkEdgeCache callee rows" })?;
        let callee_len = u32::try_from(sorted_callees.len())
            .map_err(|_| EntryError::Truncated { what: "WalkEdgeCache callee count" })?;
        let static_start = u32::try_from(self.statics.len())
            .map_err(|_| EntryError::Truncated { what: "WalkEdgeCache statics" })?;
        let static_len = u32::try_from(sorted_statics.len())
            .map_err(|_| EntryError::Truncated { what: "WalkEdgeCache statics count" })?;
        let vtable_start = u32::try_from(self.vtables.len())
            .map_err(|_| EntryError::Truncated { what: "WalkEdgeCache vtables" })?;
        let vtable_len = u32::try_from(sorted_vtables.len())
            .map_err(|_| EntryError::Truncated { what: "WalkEdgeCache vtables count" })?;
        let tls_start = u32::try_from(self.thread_locals.len())
            .map_err(|_| EntryError::Truncated { what: "WalkEdgeCache thread-locals" })?;
        let tls_len = u32::try_from(sorted_tls.len())
            .map_err(|_| EntryError::Truncated { what: "WalkEdgeCache thread-locals count" })?;
        let entry_idx = u32::try_from(self.entries.len())
            .map_err(|_| EntryError::Truncated { what: "WalkEdgeCache entry count" })?;

        let mut total_name_bytes = self.name_arena.len();
        for &(_, name) in sorted_callees.iter() {
            let Some(next) = total_name_bytes.checked_add(name.len()) else {
                return Err(EntryError::Truncated { what: "WalkEdgeCache name arena" });
            };
            if u32::try_from(next).is_err() || u32::try_from(name.len()).is_err() {
                return Err(EntryError::Truncated { what: "WalkEdgeCache name arena" });
            }
            total_name_bytes = next;
        }

        let alloc = self.entries.get().1;
        for &(tabled, name) in sorted_callees.iter() {
            let at = u32::try_from(self.name_arena.len())
                .map_err(|_| EntryError::Truncated { what: "WalkEdgeCache name offset" })?;
            let len = u32::try_from(name.len())
                .map_err(|_| EntryError::Truncated { what: "WalkEdgeCache name length" })?;
            with alloc = alloc {
                self.name_arena.extend_from_slice(name);
                self.callee_rows.push((tabled, at, len));
            }
        }
        with alloc = alloc {
            self.statics.extend_from_slice(sorted_statics.as_slice());
            self.vtables.extend_from_slice(sorted_vtables.as_slice());
            self.thread_locals.extend_from_slice(sorted_tls.as_slice());
            self.entries.push(EdgeEntry {
                symbol,
                content_digest,
                callees: (callee_start, callee_len),
                statics: (static_start, static_len),
                vtables: (vtable_start, vtable_len),
                thread_locals: (tls_start, tls_len),
            });
            self.index.insert(key, entry_idx);
        }
        Ok(true)
    }

    /// Encodes the entire edge cache into a deterministic `BLZCEG01` byte image (entries sorted
    /// ascending by `(symbol, content_digest)`, Rule 25).
    pub fn encode<'b>(&self, alloc: Alloc<'b>) -> Result<Covariant<'b, CapVec<u8>>, EntryError> {
        let mut order = with alloc = alloc {
            let mut order = Covariant::new(CapVec::with_capacity(self.entries.len()), alloc);
            order.extend_from_iter(0..self.entries.len());
            order
        };
        order.sort_unstable_by(|&a, &b| {
            let ea = self.entries.as_slice().get(a);
            let eb = self.entries.as_slice().get(b);
            match (ea, eb) {
                (Some(la), Some(lb)) => la
                    .symbol
                    .0
                    .cmp(&lb.symbol.0)
                    .then_with(|| la.content_digest.cmp(&lb.content_digest)),
                (None, _) | (Some(_), None) => a.cmp(&b),
            }
        });

        with alloc = alloc {
            let mut out = Covariant::new(CapVec::new(), alloc);
            out.extend_from_slice(CALL_EDGES_MAGIC);
            out.extend_from_slice(&ENTRY_FORM.to_le_bytes());
            let entry_count = u32::try_from(order.len())
                .map_err(|_| EntryError::Truncated { what: "BLZCEG01 entry count" })?;
            out.extend_from_slice(&entry_count.to_le_bytes());

            for &idx in order.iter() {
                let Some(entry) = self.entries.as_slice().get(idx) else {
                    continue;
                };
                out.extend_from_slice(&entry.symbol.0);
                out.extend_from_slice(&entry.content_digest);

                let callees = slice_range(self.callee_rows.as_slice(), entry.callees)
                    .ok_or(EntryError::Truncated { what: "BLZCEG01 callees" })?;
                let callee_count = u32::try_from(callees.len())
                    .map_err(|_| EntryError::Truncated { what: "BLZCEG01 callee count" })?;
                out.extend_from_slice(&callee_count.to_le_bytes());
                for &(tabled, at, len) in callees {
                    let start = usize::try_from(at)
                        .map_err(|_| EntryError::Truncated { what: "BLZCEG01 callee name offset" })?;
                    let n = usize::try_from(len)
                        .map_err(|_| EntryError::Truncated { what: "BLZCEG01 callee name length" })?;
                    let end = start
                        .checked_add(n)
                        .ok_or(EntryError::Truncated { what: "BLZCEG01 callee name end" })?;
                    let name = self
                        .name_arena
                        .as_slice().get(start..end)
                        .ok_or(EntryError::Truncated { what: "BLZCEG01 callee name" })?;
                    out.extend_from_slice(&tabled.0.to_le_bytes());
                    out.extend_from_slice(&len.to_le_bytes());
                    out.extend_from_slice(name);
                }

                let statics = slice_range(self.statics.as_slice(), entry.statics)
                    .ok_or(EntryError::Truncated { what: "BLZCEG01 statics" })?;
                let statics_count = u32::try_from(statics.len())
                    .map_err(|_| EntryError::Truncated { what: "BLZCEG01 statics count" })?;
                out.extend_from_slice(&statics_count.to_le_bytes());
                for &item in statics {
                    out.extend_from_slice(&item.0.to_le_bytes());
                }

                let vtables = slice_range(self.vtables.as_slice(), entry.vtables)
                    .ok_or(EntryError::Truncated { what: "BLZCEG01 vtables" })?;
                let vtables_count = u32::try_from(vtables.len())
                    .map_err(|_| EntryError::Truncated { what: "BLZCEG01 vtables count" })?;
                out.extend_from_slice(&vtables_count.to_le_bytes());
                for &vsym in vtables {
                    out.extend_from_slice(&vsym.0);
                }

                let tls = slice_range(self.thread_locals.as_slice(), entry.thread_locals)
                    .ok_or(EntryError::Truncated { what: "BLZCEG01 thread-locals" })?;
                let tls_count = u32::try_from(tls.len())
                    .map_err(|_| EntryError::Truncated { what: "BLZCEG01 thread-locals count" })?;
                out.extend_from_slice(&tls_count.to_le_bytes());
                for &item in tls {
                    out.extend_from_slice(&item.0.to_le_bytes());
                }
            }
            Ok(out)
        }
    }

    /// Validates and decodes a canonical `BLZCEG01` byte image into a [`WalkEdgeCache`],
    /// rejecting any magic/form mismatch, truncation, out-of-order entries, or trailing bytes
    /// (Rule 3).
    pub fn decode(bytes: &[u8], alloc: Alloc<'a>) -> Result<WalkEdgeCache<'a>, EntryError> {
        let mut c = StubCursor { bytes, at: 0 };
        if c.take(8, "BLZCEG01 magic")? != CALL_EDGES_MAGIC {
            return Err(EntryError::Magic);
        }
        let form = c.u32("BLZCEG01 form")?;
        if form != ENTRY_FORM {
            return Err(EntryError::Form { found: form });
        }
        let entry_count = c.len("BLZCEG01 entry count")?;
        let mut cache = WalkEdgeCache::new_in(alloc);
        let mut last_key: Option<([u8; 32], [u8; 32])> = None;

        for _ in 0..entry_count {
            let sym = Symbol(c.take_array::<32>("BLZCEG01 symbol")?);
            let digest = c.take_array::<32>("BLZCEG01 content digest")?;
            let key = (sym.0, digest);
            if last_key.is_some_and(|before| before >= key) {
                return Err(EntryError::VtablesOrder);
            }
            last_key = Some(key);

            let callee_count = c.len("BLZCEG01 callee count")?;
            let callee_start = u32::try_from(cache.callee_rows.len())
                .map_err(|_| EntryError::Truncated { what: "BLZCEG01 callee start" })?;
            let callee_len = u32::try_from(callee_count)
                .map_err(|_| EntryError::Truncated { what: "BLZCEG01 callee count" })?;
            let mut last_callee: Option<(ItemKey, &[u8])> = None;
            for _ in 0..callee_count {
                let d = c.declared()?;
                if last_callee.is_some_and(|before| before >= (d.tabled, d.name)) {
                    return Err(EntryError::VtablesOrder);
                }
                last_callee = Some((d.tabled, d.name));
                let at = u32::try_from(cache.name_arena.len())
                    .map_err(|_| EntryError::Truncated { what: "BLZCEG01 callee name offset" })?;
                let len = u32::try_from(d.name.len())
                    .map_err(|_| EntryError::Truncated { what: "BLZCEG01 callee name length" })?;
                with alloc = alloc {
                    cache.name_arena.extend_from_slice(d.name);
                    cache.callee_rows.push((d.tabled, at, len));
                }
            }

            let statics_raw = c.statics_block("BLZCEG01 statics")?;
            let static_start = u32::try_from(cache.statics.len())
                .map_err(|_| EntryError::Truncated { what: "BLZCEG01 statics start" })?;
            let static_count = statics_raw.len() / 16;
            let static_len = u32::try_from(static_count)
                .map_err(|_| EntryError::Truncated { what: "BLZCEG01 statics count" })?;
            for chunk in statics_raw.chunks_exact(16) {
                let mut arr = [0u8; 16];
                arr.copy_from_slice(chunk);
                with alloc = alloc {
                    cache.statics.push(ItemKey(u128::from_le_bytes(arr)));
                }
            }

            let vtable_count = c.len("BLZCEG01 vtables count")?;
            let vtable_bytes = vtable_count
                .checked_mul(32)
                .ok_or(EntryError::Truncated { what: "BLZCEG01 vtables" })?;
            let vtables_raw = c.take(vtable_bytes, "BLZCEG01 vtables")?;
            let vtable_start = u32::try_from(cache.vtables.len())
                .map_err(|_| EntryError::Truncated { what: "BLZCEG01 vtables start" })?;
            let vtable_len = u32::try_from(vtable_count)
                .map_err(|_| EntryError::Truncated { what: "BLZCEG01 vtables count" })?;
            let mut last_vt: Option<[u8; 32]> = None;
            for chunk in vtables_raw.chunks_exact(32) {
                let mut arr = [0u8; 32];
                arr.copy_from_slice(chunk);
                if last_vt.is_some_and(|before| before >= arr) {
                    return Err(EntryError::VtablesOrder);
                }
                last_vt = Some(arr);
                with alloc = alloc {
                    cache.vtables.push(Symbol(arr));
                }
            }

            let tls_raw = c.statics_block("BLZCEG01 thread-locals")?;
            let tls_start = u32::try_from(cache.thread_locals.len())
                .map_err(|_| EntryError::Truncated { what: "BLZCEG01 thread-locals start" })?;
            let tls_count = tls_raw.len() / 16;
            let tls_len = u32::try_from(tls_count)
                .map_err(|_| EntryError::Truncated { what: "BLZCEG01 thread-locals count" })?;
            for chunk in tls_raw.chunks_exact(16) {
                let mut arr = [0u8; 16];
                arr.copy_from_slice(chunk);
                with alloc = alloc {
                    cache.thread_locals.push(ItemKey(u128::from_le_bytes(arr)));
                }
            }

            let entry_idx = u32::try_from(cache.entries.len())
                .map_err(|_| EntryError::Truncated { what: "BLZCEG01 entry index" })?;
            with alloc = alloc {
                cache.entries.push(EdgeEntry {
                    symbol: sym,
                    content_digest: digest,
                    callees: (callee_start, callee_len),
                    statics: (static_start, static_len),
                    vtables: (vtable_start, vtable_len),
                    thread_locals: (tls_start, tls_len),
                });
                cache.index.insert(key, entry_idx);
            }
        }

        if c.at != bytes.len() {
            return Err(EntryError::Trailing);
        }
        Ok(cache)
    }
}

/// Version 4: delegates builder hashing to `code_records::hash_builder_with_producer` so
/// `builder.edition` and `blaze_lir::legalize::hash_version` are hashed identically to
/// `code_records::code_key` (previously version 3 omitted both).
const KEY_DOMAIN: &str = "blaze-ladder code record key 4";

/// One fn's BodyCheck identity, as the command read it.
#[derive(Clone, Copy, Debug)]
pub struct BodyId<'r> {
    /// The drive's BodyCheck task key for the body: from text, no check run.
    pub key: ContentId,
    /// The read list the BodyCheck record holds, sorted by `fact`, unique; EMPTY when the
    /// command holds no record for this body.
    pub reads: &'r [Read],
}

/// What the command hands the run path (the module doc, "The seam").
pub trait BodyIds {
    /// The fn whose checker key is `item`; `None`: the command has no such fn.
    fn body_check(&self, item: ItemKey) -> Option<BodyId<'_>>;
    /// The digest `fact` has today; `None`: absent today.
    fn today(&self, fact: &[u8; 32]) -> Option<[u8; 32]>;
    /// The crate-grain fact of the crate that defines `item`, with today's digest.
    fn crate_fact(&self, item: ItemKey) -> Option<Read>;
    /// The class of the crate that defines `item` (code_records.rs [`CodeClass`]): an
    /// instance is the toolchain's when every item of its name is. A seam that tells no
    /// toolchain crate from another answers `Program` for all: its code is then kept by the
    /// program's root alone, which only shortens its life (the command's seam, blaze-cli
    /// run_ids.rs, tells them).
    fn class(&self, item: ItemKey) -> CodeClass {
        let _ = item;
        CodeClass::Program
    }
}

/// The key of the code record of the instance `symbol` (the module doc, "The key"). `body.reads`
/// are today's (the caller checked each against [`BodyIds::today`]); `facts` are sorted by fact
/// and unique.
/// `producer` is the code builder's identity (D105): code made by another builder is another
/// key, never read as current.
pub fn record_key(symbol: Symbol, body: &BodyId<'_>, facts: &[Read], builder: &Builder, producer: &ProducerId<CodeBuilder>) -> CodeKey {
    let mut h = Hasher::new(KEY_DOMAIN);
    h.part(&symbol.0);
    h.id(&body.key);
    for list in [body.reads, facts] {
        h.update(&blaze_own::Int::widen_to::<u64>(list.len()).to_le_bytes());
        for read in list {
            h.update(&read.fact);
            h.update(&read.digest);
        }
    }
    hash_builder_with_producer(&mut h, builder, producer, KeyPlant::None);
    CodeKey(h.finish())
}

/// Computes the content-addressed [`CodeKey`] of a previously walked instance `(symbol, tabled, name)`
/// against today's [`BodyIds`], [`Builder`], and [`ProducerId<CodeBuilder>`], without compiling it.
/// Returns `None` if `tabled` has no valid body record today, any read moved, or any item in `name`
/// lacks a crate fact. Uses the exact same inputs as `Walk::start` (rule 30).
pub fn instance_key(
    symbol: Symbol,
    tabled: ItemKey,
    name: &[u8],
    ids: &dyn BodyIds,
    builder: &Builder,
    producer: &ProducerId<CodeBuilder>,
    alloc: Alloc<'_>,
) -> Option<CodeKey> {
    let body = ids.body_check(tabled)?;
    if body.reads.is_empty() {
        return None;
    }
    for read in body.reads {
        if ids.today(&read.fact) != Some(read.digest) {
            return None;
        }
    }
    with alloc = alloc {
        let mut items = Covariant::new(CapVec::new(), alloc);
        each_item(name, |item| items.push(item)).ok()?;
        items.sort_unstable();
        dedup_sorted(&mut items);
        let mut facts = Covariant::new(CapVec::with_capacity(items.len()), alloc);
        for &item in items.iter() {
            facts.push(ids.crate_fact(item)?);
        }
        facts.sort_unstable();
        dedup_sorted(&mut facts);
        Some(record_key(symbol, &body, facts.as_slice(), builder, producer))
    }
}

/// Why an instance name's items cannot be listed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NameError {
    /// The name ends inside a part, at byte `at`.
    Truncated { at: usize },
    /// A tag symbols.rs never writes, at byte `at`.
    Tag { tag: u8, at: usize },
    /// A reference, at byte `at`, to a node not written before it.
    Ref { at: usize },
    /// Bytes past the name's last part, from byte `at`.
    Trailing { at: usize },
}

impl fmt::Display for NameError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let rule = "an instance name is its item's key, a count, the distinct nodes of its arguments and a reference per argument (blaze-ladder symbols.rs `encode_instance_into`)";
        match *self {
            NameError::Truncated { at } => write!(f, "an instance name ends inside a part at byte {at}: {rule}"),
            NameError::Tag { tag, at } => write!(f, "an instance name holds the tag {tag} at byte {at}, which the form never writes: {rule}"),
            NameError::Ref { at } => write!(f, "an instance name refers, at byte {at}, to a node not written before it: {rule}"),
            NameError::Trailing { at } => write!(f, "an instance name has bytes past its end, from byte {at}: {rule}"),
        }
    }
}

impl std::error::Error for NameError {}

/// Each crate-backed item an instance name holds, in name order, without a ground table: the item
/// itself, then per DISTINCT node the key its tag carries (symbols.rs' table: 12 ADT, 13 fn
/// item, 17 a `dyn`'s principal, 18 a `dyn`'s projection's trait, 19 auto trait, 20 closure's
/// owner, 23 coroutine's owner). A node is written once however often the arguments reach it,
/// so the calls are linear in the name's bytes; one item may still come more than once (`Vec`
/// at two arguments is two nodes). The nodes are a flat stream, each a tag, its payload, a
/// child count and its children's references, so no tree is rebuilt; every reference is
/// checked to point before its node.
pub fn each_item(name: &[u8], mut each: impl FnMut(ItemKey)) -> Result<(), NameError> {
    let name = crate::symbols::instance_without_context(name);
    let mut crate_item = |item| {
        if !is_synthetic_item_key(item) {
            each(item);
        }
    };
    let key_at = |at: usize| -> Result<ItemKey, NameError> {
        let bytes = name.get(at..at + 16).ok_or(NameError::Truncated { at })?;
        let mut wide = [0u8; 16];
        wide.copy_from_slice(bytes);
        Ok(ItemKey(u128::from_le_bytes(wide)))
    };
    let size_at = |at: usize| -> Result<usize, NameError> {
        let bytes = name.get(at..at + 4).ok_or(NameError::Truncated { at })?;
        let size = u32::from_le_bytes(bytes.try_into().map_err(|_| NameError::Truncated { at })?);
        usize::try_from(size).map_err(|_| NameError::Truncated { at })
    };
    crate_item(key_at(0)?);
    // The item's key (16) and the count of arguments (4); at no argument, nothing more.
    let args = size_at(16)?;
    let mut at = 20;
    if args == 0 {
        return if name.len() == at { Ok(()) } else { Err(NameError::Trailing { at }) };
    }
    let nodes = size_at(at)?;
    at += 4;
    for index in 0..nodes {
        let tag = *name.get(at).ok_or(NameError::Truncated { at })?;
        // (the payload's bytes, whether it starts with an item's key)
        let (payload, keyed) = match tag {
            0 | 1 | 5 | 6 | 7 | 10 | 11 | 15 | 16 | 26 | 27 => (0, false),
            2 | 3 | 4 | 8 | 9 | 21 => (1, false),
            12 | 13 | 17 | 19 | 24 => (16, true),
            14 => (16, false),
            18 => (24, true),
            20 | 23 => (20, true),
            22 => (4, false),
            25 => (8, false),
            _ => return Err(NameError::Tag { tag, at }),
        };
        if keyed {
            crate_item(key_at(at + 1)?);
        }
        // The tag, the payload, the child count, then each child's reference.
        let kids = size_at(at + 1 + payload)?;
        at += 1 + payload + 4;
        if kids > (name.len() - at) / 4 {
            return Err(NameError::Truncated { at });
        }
        for _ in 0..kids {
            if size_at(at)? >= index {
                return Err(NameError::Ref { at });
            }
            at += 4;
        }
    }
    // A reference per argument.
    if args > name.len().saturating_sub(at) / 4 {
        return Err(NameError::Truncated { at });
    }
    for _ in 0..args {
        if size_at(at)? >= nodes {
            return Err(NameError::Ref { at });
        }
        at += 4;
    }
    if at != name.len() {
        return Err(NameError::Trailing { at });
    }
    Ok(())
}

/// The instances one entry declares, copied out of its bytes: (tabled fn, name) rows over one
/// text; and the statics and thread-locals it declares, by item key.
pub struct DeclaredList<'a> {
    rows: Covariant<'a, CapVec<(ItemKey, usize, usize)>>,
    text: Covariant<'a, CapVec<u8>>,
    statics: Covariant<'a, CapVec<ItemKey>>,
    thread_locals: Covariant<'a, CapVec<ItemKey>>,
}

impl<'a> DeclaredList<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> DeclaredList<'a> {
        DeclaredList {
            rows: Covariant::new(CapVec::new(), alloc),
            text: Covariant::new(CapVec::new(), alloc),
            statics: Covariant::new(CapVec::new(), alloc),
            thread_locals: Covariant::new(CapVec::new(), alloc),
        }
    }

    pub fn clear(&mut self) {
        self.rows.clear();
        self.text.clear();
        self.statics.clear();
        self.thread_locals.clear();
    }

    /// A thread-local the entry declares (its record names it): its template is a row.
    pub fn push_thread_local(&mut self, item: ItemKey) {
        with alloc = self.thread_locals.get().1 {
            self.thread_locals.push(item);
        }
    }

    /// The declared thread-locals, in the entry's order.
    pub fn thread_locals(&self) -> &[ItemKey] {
        &self.thread_locals
    }

    pub fn push(&mut self, tabled: ItemKey, name: &[u8]) {
        let at = self.text.len();
        with alloc = self.rows.get().1 {
            self.text.extend_from_slice(name);
            self.rows.push((tabled, at, self.text.len()));
        }
    }

    /// A static the entry declares (its record names it).
    pub fn push_static(&mut self, item: ItemKey) {
        with alloc = self.statics.get().1 {
            self.statics.push(item);
        }
    }

    /// The declared statics, in the entry's order.
    pub fn statics(&self) -> &[ItemKey] {
        &self.statics
    }

    /// The count of declared instances (the statics are [`DeclaredList::statics`]).
    pub fn len(&self) -> usize {
        self.rows.len()
    }

    /// Whether it declares no instance, no static and no thread-local.
    pub fn is_empty(&self) -> bool {
        self.rows.is_empty() && self.statics.is_empty() && self.thread_locals.is_empty()
    }

    /// Row `i`: its tabled fn and its instance name, or a zero key and empty name if absent.
    pub fn row(&self, i: usize) -> (ItemKey, &[u8]) {
        let Some(&(tabled, start, end)) = self.rows.as_slice().get(i) else {
            return (ItemKey(0), &[]);
        };
        (tabled, self.text.as_slice().get(start..end).unwrap_or(&[]))
    }
}

/// How an entry's bytes say what it declares: one path for a found entry and a made one.
pub trait Form {
    /// Only the canonical code form has a nested bzcode record. Custom forms
    /// keep their own declaration and read-list decoders.
    fn code_entry<'e>(
        &self, _store: &'e dyn CodeStore, _under: CodeKey, _entry: &'e [u8],
    ) -> Result<Option<EntryView<'e>>, EntryError> {
        Ok(None)
    }
    /// Appends each instance `entry` declares to `out`, in the entry's order.
    fn declared(&self, entry: &[u8], out: &mut DeclaredList<'_>) -> Result<(), EntryError>;
    /// The rows of `entry`'s read list (code_reads.rs): a found entry with any is taken only
    /// when [`Make::verify`] says it holds. A form whose entries hold no read list (the walk's
    /// model forms) has none to say: 0.
    fn reads(&self, entry: &[u8]) -> Result<u32, EntryError> {
        let _ = entry;
        Ok(0)
    }
}

/// The run path's entry form: a code record's (code_records.rs `make_entry`, read by
/// `EntryView`) or a static's (code_records.rs `statics::make_static_entry`, read by
/// `StaticEntryView`), told by the magic.
pub struct EntryForm;

impl Form for EntryForm {
    fn code_entry<'e>(
        &self, store: &'e dyn CodeStore, under: CodeKey, entry: &'e [u8],
    ) -> Result<Option<EntryView<'e>>, EntryError> {
        if entry.starts_with(&crate::code_records::ENTRY_MAGIC) {
            return store.read_entry(under, entry).map(Some);
        }
        Ok(None)
    }

    fn declared(&self, entry: &[u8], out: &mut DeclaredList<'_>) -> Result<(), EntryError> {
        if entry.starts_with(&STATIC_ENTRY_MAGIC) {
            let view = StaticEntryView::read(entry)?;
            view.each_declared(
                |d| {
                    out.push(d.tabled, d.name);
                    Ok(())
                },
                |e| e,
            )?;
            view.each_static(|item| out.push_static(item));
            return Ok(());
        }
        if entry.starts_with(LIR_STUB_MAGIC) {
            let view = LirStubView::read(entry)?;
            view.each_declared(
                |d| {
                    out.push(d.tabled, d.name);
                    Ok(())
                },
                |e| e,
            )?;
            view.each_static(|item| out.push_static(item));
            view.each_thread_local(|item| out.push_thread_local(item));
            return Ok(());
        }
        EntryView::read(entry)?.append_declared(out)
    }

    /// A code entry's (or `BLZLRS01` LIR-only stub's) read-list rows; a static's entry carries
    /// none (the module doc's OPEN).
    fn reads(&self, entry: &[u8]) -> Result<u32, EntryError> {
        if entry.starts_with(&STATIC_ENTRY_MAGIC) {
            return Ok(0);
        }
        if entry.starts_with(LIR_STUB_MAGIC) {
            return Ok(LirStubView::read(entry)?.reads_count());
        }
        Ok(EntryView::read(entry)?.reads_count())
    }
}

impl EntryView<'_> {
    pub fn append_declared(&self, out: &mut DeclaredList<'_>) -> Result<(), EntryError> {
        self.each_declared(
            |d| {
                out.push(d.tabled, d.name);
                Ok(())
            },
            |e| e,
        )?;
        self.each_static(|item| out.push_static(item));
        self.each_thread_local(|item| out.push_thread_local(item));
        Ok(())
    }
}

/// The on-demand side: the front end and the builder, made on first need. One call checks,
/// lowers, builds, emits and seals ONE instance, or makes ONE static's datum; nothing else of
/// the program is touched.
///
/// Every make takes the row's [`Make::Grant`] (D163, rules 74 and 76): the proof that the row's
/// body may run, made by the gate and handed down unread by anything between. The production
/// maker's grant is blaze-cli run_ids.rs `Runnable`, so nothing reaches the make path without the
/// gate having let it; a walk with no gate ([`Walk::run`], the fixtures) makes a [`Fixture`]
/// grant, and only a maker whose grant is [`Fixture`] takes one.
pub trait Make {
    type Error;
    /// What the make path accepts as leave to make a row (the trait doc).
    type Grant: Grant;

    /// Supplies the current checked-body identity when the walk could key the instance.
    fn set_checked_body_digest(&mut self, _digest: Option<ContentId>) {}
    /// Appends to `entry` the entry of the instance `name`, tabled as the fn `tabled`, under
    /// `grant`, its fn's proof.
    fn make(&mut self, grant: &Self::Grant, tabled: ItemKey, name: &[u8], entry: &mut EntryBuffer<'_>) -> Result<(), Self::Error>;
    /// Appends to `entry` the entry of static `item` (code_records.rs `statics`): its
    /// initializer evaluated, its value made a datum.
    fn make_static(&mut self, grant: &Self::Grant, item: ItemKey, entry: &mut EntryBuffer<'_>) -> Result<(), Self::Error>;
    /// Appends to `entry` the TEMPLATE entry of thread-local `item` (code_records.rs
    /// `statics::make_template_entry`): its initial value made a read-only datum.
    fn make_thread_local(&mut self, grant: &Self::Grant, item: ItemKey, entry: &mut EntryBuffer<'_>) -> Result<(), Self::Error>;
    /// Takes the canonical poly entry to publish or retain when the walk finishes the last make.
    fn take_poly_artifact(&mut self) -> Option<PolyCanonicalArtifact> {
        None
    }
    /// Whether `entry`, found under the key of the instance `name` tabled as `tabled`, still
    /// holds: every row of its read list asked again today (code_reads.rs `verify_today`).
    /// Asked only of an entry with rows ([`Form::reads`]), with no grant: nothing is made.
    /// `Ok(None)`: this maker asks no read list again, and the walk refuses the entry by name
    /// ([`WalkError::Unverified`]); it is never taken unasked (rule 3).
    fn verify(&mut self, tabled: ItemKey, name: &[u8], entry: &[u8]) -> Result<Option<Verdict>, Self::Error> {
        let _ = (tabled, name, entry);
        Ok(None)
    }
    /// Keyed verification hook receiving `(key, under)` (instance key and content key of the
    /// stored entry) so a suite-level or certificate-checked verifier can memoize `Verdict::Holds`
    /// within a single checked snapshot without re-evaluating read lists. Defaults to [`Make::verify`].
    fn verify_keyed(&mut self, _key: CodeKey, _under: CodeKey, tabled: ItemKey, name: &[u8], entry: &[u8]) -> Result<Option<Verdict>, Self::Error> {
        self.verify(tabled, name, entry)
    }
    /// A nested record proof can skip its digest, never the read-list check.
    fn verify_pinned(
        &mut self, key: CodeKey, under: CodeKey, tabled: ItemKey, name: &[u8], entry: &[u8],
        _proof: Option<blaze_tier::record::VerifiedRecordBytes<'_>>,
    ) -> Result<Option<Verdict>, Self::Error> {
        self.verify_keyed(key, under, tabled, name, entry)
    }
}

/// A proof a make takes ([`Make::Grant`]). It is held, not read: the make path's signature is
/// the check (rule 76), and which proof a maker takes is its type (`Maker<'_, G>`): blaze-cli
/// run_ids.rs `Runnable` for the run, [`Fixture`] for a walk with no gate. Implemented by those
/// two only.
pub trait Grant {}

/// The grant of a walk with no gate ([`Walk::run`], make_one.rs `walk_records`: the fixtures
/// and the examples). Made only in this module; a maker taking it is its own instantiation
/// (`Maker<'_, Fixture>`), never the production maker's.
///
/// Gated behind `#[cfg(any(test, feature = "testing"))]` so production code is structurally
/// forced to supply a real gate proof (`Grant`) via `Maker::of_start` / `Maker::of_roots`.
///
/// ```compile_fail
/// // Outside body_ids.rs no fixture grant is made by hand: its field is private.
/// let forged = blaze_ladder::body_ids::Fixture(());
/// ```
#[cfg(any(test, feature = "testing"))]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Fixture(());

#[cfg(any(test, feature = "testing"))]
impl Grant for Fixture {}

/// What a walk row is: a fn instance (its code record), a static (its datum) or a thread-local
/// (its template's datum, under symbols.rs `tls_symbol`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RowKind {
    Instance,
    Static,
    ThreadLocal,
}

/// A static's row name: its item's key and no arguments (an instance name's form, so
/// [`each_item`] lists the item and the key takes its crate's fact).
fn static_name(item: ItemKey) -> [u8; 20] {
    let mut name = [0u8; 20];
    for (dst, byte) in name.iter_mut().zip(item.0.to_le_bytes()) {
        *dst = byte;
    }
    name
}

/// Why an instance was made without a key (the module doc).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Unkeyed {
    /// The command holds no BodyCheck record for its fn.
    NoRecord,
    /// The BodyCheck record read `fact`, which is another digest (or absent) today.
    Stale { fact: [u8; 32] },
}

/// Where one instance's walk is: waiting, or done, with what was done.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum How {
    /// Not reached by the loop yet.
    Waiting,
    /// Begun ([`Walk::begin`]): keyed and not found, its entry being made by whoever holds its
    /// [`Pending`]; neither stepped again nor begun again until [`Walk::finish`] or
    /// [`Walk::abandon`] takes the pending.
    Making,
    /// Stepped ([`Walk::one`]): what was done for it, its key with it when it has one.
    Done(Stepped),
}

/// A row begun ([`Walk::begin`]) whose entry is to be made: what the make is ([`Pending::order`])
/// and what [`Walk::finish`] needs after it (the key, or why there is none; the class the put
/// files it under). Its fields are private and its only maker is `begin`, so a finish is
/// always of a row this walk keyed and did not find (rule 76); not `Copy` or `Clone`, so one
/// begun row is finished once (D194).
#[must_use = "a begun row is finished (`Walk::finish`) or abandoned (`Walk::abandon`)"]
#[derive(Debug, PartialEq, Eq)]
pub struct Pending {
    row: u32,
    order: Order,
    keyed: Result<CodeKey, Unkeyed>,
    class: CodeClass,
}

impl Pending {
    /// The row being made.
    pub fn row(&self) -> usize {
        blaze_own::blaze_int::idx(self.row)
    }

    /// The make, apart from the walk: what a worker runs ([`Order::make`]).
    pub fn order(&self) -> Order {
        self.order
    }

    /// The key the made entry will be put under; `None` for an unkeyed instance (made, never
    /// put: its make is its own task, D194).
    pub fn key(&self) -> Option<CodeKey> {
        self.keyed.ok()
    }
}

/// One make, apart from the walk ([`Pending::order`]): the row's tabled fn and kind. With the
/// row's name (its walk's [`Walk::name`], copied by the caller) it is all a worker needs to make
/// the entry, so the make runs off the walk's thread (D194) and the walk stays the relay's.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Order {
    pub tabled: ItemKey,
    pub kind: RowKind,
    pub checked_body_digest: Option<ContentId>,
}

impl Order {
    /// The entry of this order's row appended to `entry` by `make`, under `grant` (the row's
    /// proof, unread here). `name` is the row's instance name (ignored for a static or a
    /// thread-local, whose item is `tabled`).
    pub fn make<M: Make>(self, make: &mut M, grant: &M::Grant, name: &[u8], entry: &mut EntryBuffer<'_>) -> Result<(), WalkError<M::Error>> {
        match self.kind {
            RowKind::Instance => {
                make.set_checked_body_digest(self.checked_body_digest);
                make.make(grant, self.tabled, name, entry)
            }
            RowKind::Static => make.make_static(grant, self.tabled, entry),
            RowKind::ThreadLocal => make.make_thread_local(grant, self.tabled, entry),
        }
        .map_err(|why| WalkError::Make { tabled: self.tabled, why })
    }
}

/// What [`Walk::begin`] answered: the row stepped (found under its key, or done before), or
/// begun, its entry to be made ([`Pending`]).
#[derive(Debug)]
pub enum Begun<'w> {
    Stepped(One<'w>),
    Make(Pending),
}

/// What one step did with its instance, each answer carrying what it holds: a found or made
/// entry is under its key, so the key is in the variant, never an `Option` beside it (a keyed
/// answer with no key cannot be written).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stepped {
    /// Its entry was in the store under its key, its read list holding today: nothing checked,
    /// lowered or built. The key is the one the entry's bytes are under (`CodeStore::get`): its
    /// content key, which the instance's key points to.
    Found(CodeKey),
    /// Made and put under its content key, which the instance's key now points to; the content
    /// key is held.
    Made(CodeKey),
    /// Made and not put: why it has no key.
    Unkeyed(Unkeyed),
}

impl Stepped {
    /// The key the entry is under; `None` for one made without a key.
    pub fn key(self) -> Option<CodeKey> {
        match self {
            Stepped::Found(key) | Stepped::Made(key) => Some(key),
            Stepped::Unkeyed(_) => None,
        }
    }
}

/// Why the walk stopped.
#[derive(Debug)]
pub enum WalkError<E> {
    /// The command has no fn for `tabled`, which an entry (or the caller) names.
    NoBody { tabled: ItemKey },
    /// The row of an instance of `tabled` was stepped or begun while it was being made
    /// ([`How::Making`]): its [`Pending`] is held elsewhere, and only `finish` or `abandon` takes
    /// it (D194: one make per row).
    Making { tabled: ItemKey },
    /// A [`Pending`] of an instance of `tabled` handed to [`Walk::finish`] or [`Walk::abandon`]
    /// of a walk whose row it names is not being made for that fn: another walk's, or finished
    /// already (D194).
    NotBegun { tabled: ItemKey },
    /// The command has no crate fact for `item`, which the instance of `tabled` names.
    NoCrateFact { tabled: ItemKey, item: ItemKey },
    /// An instance's name does not list.
    Name { tabled: ItemKey, why: NameError },
    /// One symbol declared as tabled under two fns: an entry's declaration is wrong.
    TwoTabled { symbol: Symbol, first: ItemKey, second: ItemKey },
    /// The store refused a read or a write.
    Store(StoreError),
    /// An entry (found, or just made) does not read.
    Entry { tabled: ItemKey, found: bool, why: EntryError },
    /// The maker refused the instance of `tabled`.
    Make { tabled: ItemKey, why: E },
    /// The entry of an instance of `tabled` was found with `rows` read-list rows, and the
    /// walk's maker asks no read list again ([`Make::verify`]): refused, never taken unasked.
    Unverified { tabled: ItemKey, rows: u32 },
    /// The maker could not ask the found entry's read list of an instance of `tabled` again.
    Verify { tabled: ItemKey, why: E },
    /// More instances than `most` (rule 18).
    Cap { most: usize },
    /// An instance name of `bytes` bytes, past `most` ([`NAME_MOST_BYTES`] and the forest's
    /// header), declared by the instance of `declarer` (`None`: a root), whose name's first
    /// items are `heads` (rule 18). symbols.rs refuses a name past its cap while it is made, so
    /// this is a name from a stored entry.
    NameTooLarge { tabled: ItemKey, declarer: Option<ItemKey>, bytes: usize, most: usize, heads: [Option<ItemKey>; 3] },
    /// The walk's arena of names would pass `u32::MAX` bytes (its offsets are 4 bytes) at the
    /// instance of `tabled`: `bytes` held, `adding` more (rule 18).
    ArenaFull { tabled: ItemKey, bytes: usize, adding: usize },
    /// rustc's "reached the recursion limit while instantiating": the instance of `item`
    /// (tabled `tabled`) has `depth` instances of `item` above it on the chain of instances that
    /// first declared it, past `limit` (the crate's `#![recursion_limit]`, 128 when unset);
    /// `declarer` is the tabled fn of the instance that declared it.
    RecursionLimit { tabled: ItemKey, item: ItemKey, declarer: Option<ItemKey>, depth: u32, limit: u32 },
}

impl<E: fmt::Display> fmt::Display for WalkError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            WalkError::NoBody { tabled } => write!(f, "the record walk reached fn {:#x}, and the command's body ids hold no such fn (blaze-ladder body_ids.rs `BodyIds::body_check`)", tabled.0),
            WalkError::Making { tabled } => write!(
                f,
                "the record walk's row of an instance of fn {:#x} was stepped while its entry was being made (body_ids.rs `Walk::begin`: one make per row until `finish` or `abandon`, D194)",
                tabled.0
            ),
            WalkError::NotBegun { tabled } => write!(
                f,
                "a made entry of an instance of fn {:#x} was handed back to a record walk whose row is not being made for it: another walk's, or finished already (body_ids.rs `Walk::finish`, D194)",
                tabled.0
            ),
            WalkError::NoCrateFact { tabled, item } => write!(f, "an instance of fn {:#x} names item {:#x}, whose crate has no fact (body_ids.rs `BodyIds::crate_fact`): its record's key would miss that crate (rule 21)", tabled.0, item.0),
            WalkError::Name { tabled, why } => write!(f, "an instance of fn {:#x}: {why}", tabled.0),
            WalkError::TwoTabled { symbol, first, second } => {
                write!(f, "the instance of symbol {} is declared as tabled under fn {:#x} and under fn {:#x}: one instance is built from one fn (body_ids.rs `Walk`)", blaze_hex::Hex(symbol.0.get(..6).ok_or(fmt::Error)?), first.0, second.0)
            }
            WalkError::Store(why) => why.fmt(f),
            WalkError::Entry { tabled, found: true, why } => write!(f, "the stored entry of an instance of fn {:#x}: {why}", tabled.0),
            WalkError::Entry { tabled, found: false, why } => write!(f, "the entry just made for an instance of fn {:#x}: {why}", tabled.0),
            WalkError::Make { tabled, why } => write!(f, "the instance of fn {:#x} was not made: {why}", tabled.0),
            WalkError::Unverified { tabled, rows } => write!(
                f,
                "the stored entry of an instance of fn {:#x} has {rows} read-list rows, and this walk's maker asks none again (body_ids.rs `Make::verify`): it is not taken unasked (rule 3)",
                tabled.0
            ),
            WalkError::Verify { tabled, why } => write!(f, "the read list of the stored entry of an instance of fn {:#x} was not asked again: {why}", tabled.0),
            WalkError::Cap { most } => write!(f, "the record walk met more than {most} instances (its cap, rule 18)"),
            WalkError::NameTooLarge { tabled, declarer, bytes, most, heads } => {
                write!(f, "an instance of fn {:#x}", tabled.0)?;
                if let Some(d) = declarer {
                    write!(f, ", declared by an instance of fn {:#x},", d.0)?;
                }
                write!(f, " has a name of {bytes} bytes, past the walk's cap of {most} (body_ids.rs `Walk::reach`, rule 18); its name's first items:")?;
                heads.iter().flatten().try_for_each(|h| write!(f, " {:#x}", h.0))
            }
            WalkError::ArenaFull { tabled, bytes, adding } => write!(
                f,
                "the record walk's names hold {bytes} bytes, and the name of an instance of fn {:#x} adds {adding}: past 4 GiB, its offsets' width (body_ids.rs `Walk::reach`, rule 18)",
                tabled.0
            ),
            WalkError::RecursionLimit { tabled, item, declarer, depth, limit } => {
                write!(f, "reached the recursion limit while instantiating fn {:#x}", item.0)?;
                if *tabled != *item {
                    write!(f, " (tabled under fn {:#x})", tabled.0)?;
                }
                if let Some(d) = declarer {
                    write!(f, ", declared by an instance of fn {:#x}", d.0)?;
                }
                write!(
                    f,
                    ": {depth} instances of it above it on the chain that declared it, past the limit {limit} (`#![recursion_limit]`, 128 when unset; rustc's \"reached the recursion limit while instantiating\")"
                )
            }
        }
    }
}

impl<E: fmt::Debug + fmt::Display> std::error::Error for WalkError<E> {}

/// A walk's counts: the line a run prints (`summary`).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Counts {
    /// Instances reached.
    pub reached: usize,
    pub found: usize,
    /// Made and put.
    pub made: usize,
    /// Made and not put: no BodyCheck record.
    pub no_record: usize,
    /// Made and not put: a BodyCheck record whose read moved.
    pub stale: usize,
    /// The longest instance name reached, in bytes.
    pub longest_name: usize,
    /// The most distinct items one name stepped with a key holds.
    pub most_name_items: usize,
    /// The bytes of every name reached (the walk's arena).
    pub arena: usize,
    /// Found entries whose read list was asked again and held (counted in `found`).
    pub verified: usize,
    /// Found entries whose read list answered otherwise today: made again (counted in `made`).
    pub stale_reads: usize,
    /// The first found entry whose read list did not hold: its fn and the verdict (the row's
    /// kind and item). What a test prints when a walk it expects to find everything makes one.
    pub first_moved: Option<(ItemKey, Verdict)>,
}

impl Counts {
    /// Calls of the maker: one per instance not found.
    pub fn make_calls(&self) -> usize {
        self.made + self.no_record + self.stale
    }
}

impl fmt::Display for Counts {
    /// `code records: reached R, found F (read lists held V), made M (read lists moved L),
    /// unkeyed U (no record N, stale S); names: longest B bytes, most items I, arena A bytes`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "code records: reached {}, found {} (read lists held {}), made {} (read lists moved {}), unkeyed {} (no record {}, stale {}); names: longest {} bytes, most items {}, arena {} bytes",
            self.reached,
            self.found,
            self.verified,
            self.made,
            self.stale_reads,
            self.no_record + self.stale,
            self.no_record,
            self.stale,
            self.longest_name,
            self.most_name_items,
            self.arena
        )?;
        if let Some((tabled, verdict)) = self.first_moved {
            write!(f, "; first moved: {:#x} ({verdict:?})", tabled.0)?;
        }
        Ok(())
    }
}

/// A persistent Patricia trie for one declarer path. A leaf points to the last
/// instance of its item, so the name and depth stay in the row table. Branches
/// test strictly increasing bit positions, starting at the low end of the key.
#[derive(Clone, Copy)]
enum DepthNode {
    Leaf(usize),
    Branch { bit: u32, children: [usize; 2] },
}

blaze_own::soa! {
    /// One row of [`Walk`]'s per-instance table (9 columns packed into one allocation).
    #[derive(Clone, Copy)]
    struct WalkRow, WalkRows, WalkRowRef {
        symbol: Symbol => symbols / symbols_mut,
        /// A fn instance's tabled fn; a static's own item.
        tabled: ItemKey => tabled / tabled_mut,
        kind: RowKind => kinds / kinds_mut,
        /// Each name's (start, length) in `arena`.
        name: (u32, u32) => names / names_mut,
        /// Each row's state, its key in it once stepped with one ([`Stepped`]): the one home of a
        /// row's key.
        how: How => how / how_mut,
        /// Each row's (start, length) in `edges`: the rows its entry declares, set when the row
        /// stops being [`How::Waiting`] (empty until then).
        declares: (u32, u32) => declares / declares_mut,
        /// Each row's declarer: the row whose step first reached it ([`NO_ROW`] for a root). The
        /// rows by their declarers are a tree: the chain an error names, and the recursion depth.
        declarer: u32 => declarer / declarer_mut,
        /// Each fn instance row's recursion depth: 1 + the depth of the nearest row on its declarer
        /// chain that instantiates the same item (0 when none does); 0 for a static's row.
        depth: u32 => depth / depth_mut,
        /// Includes this row. Statics and thread locals inherit the declarer's root unchanged.
        depth_root: Option<usize> => depth_roots / depth_roots_mut,
    }
}

/// The record walk's table (the module doc, "The table"): columns, row `n` the `n`th instance
/// reached.
pub struct Walk<'a> {
    alloc: Alloc<'a>,
    rows: WalkRows<Alloc<'a>>,
    depth_nodes: Covariant<'a, CapVec<DepthNode>>,
    arena: Covariant<'a, CapVec<u8>>,
    /// The declared rows of every row done, in each entry's order.
    edges: Covariant<'a, CapVec<u32>>,
    /// Open addressing over `rows.symbols()` by a symbol's first eight bytes (a symbol is a content
    /// digest: its bytes are the hash, so the table has no seed); 0 is empty, else the row + 1.
    /// A power of two long, at most half full.
    slots: Covariant<'a, CapVec<u32>>,
    /// The deepest an item may instantiate itself down one declarer chain: rustc's
    /// `recursion_limit` ([`DEFAULT_RECURSION_LIMIT`] until [`Walk::set_recursion_limit`]).
    recursion_limit: u32,
    /// The most distinct items of one name stepped with a key ([`Counts::most_name_items`]).
    most_name_items: usize,
    /// [`Counts::verified`] and [`Counts::stale_reads`].
    verified: usize,
    stale_reads: usize,
    /// Rows expanded in `O(deg)` directly from [`WalkEdgeCache`] via
    /// [`Walk::begin_from_cached_edges`] without decoding stored entries or verifying read lists.
    edge_cache_hits: usize,
    /// Placed rows whose verified content key was absent from `store` during [`Walk::step_placed`]
    /// (e.g. evicted by disk-cap GC) and returned [`PlacedStep::Evicted`] for clean recomputation.
    placed_evictions: u64,
    /// [`Counts::first_moved`].
    first_moved: Option<(ItemKey, Verdict)>,
}

/// A row index that is no row: a root's declarer.
const NO_ROW: u32 = u32::MAX;

/// rustc's default `recursion_limit` (the Reference, "Limits"): 128.
pub const DEFAULT_RECURSION_LIMIT: u32 = 128;

/// The longest instance name the walk files (rule 18): a forest at its cap
/// ([`crate::symbols::NAME_MOST_BYTES`]) and its header (item key, argument count, node count)
/// and argument references, the arguments bounded by the cap's nodes.
pub const WALK_MOST_NAME: usize = crate::symbols::NAME_MOST_BYTES + 24 + 4 * blaze_own::blaze_int::idx(crate::symbols::NAME_MOST_NODES);

/// Reusable output for a make. Grow it with the allocator returned by `entry.get().1`.
pub type EntryBuffer<'a> = Covariant<'a, CapVec<u8>>;

/// The buffers one step of the walk ([`Walk::one`]) fills, made once by the caller and reused
/// by every step, so a step allocates nothing once they have grown.
pub struct Scratch<'a> {
    /// The instance name of the row being done (copied out of the walk's arena).
    name: Covariant<'a, CapVec<u8>>,
    /// The entry the maker made in the last step; empty when that step made nothing.
    made: EntryBuffer<'a>,
    facts: Covariant<'a, CapVec<Read>>,
    items: Covariant<'a, CapVec<ItemKey>>,
    declared: DeclaredList<'a>,
}

impl<'a> Scratch<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Scratch<'a> {
        Scratch {
            name: Covariant::new(CapVec::new(), alloc),
            made: EntryBuffer::new(CapVec::new(), alloc),
            facts: Covariant::new(CapVec::new(), alloc),
            items: Covariant::new(CapVec::new(), alloc),
            declared: DeclaredList::new_in(alloc),
        }
    }

    /// The entry bytes the maker made in the last [`Walk::one`], when its row's [`One::stepped`]
    /// is [`Stepped::Made`] or [`Stepped::Unkeyed`] (an unkeyed instance is not put: these bytes
    /// are the only copy of its record, and the caller serves them). Empty after a step that
    /// made nothing ([`Stepped::Found`], or a row already done); a made entry may itself be
    /// empty, so the caller tells the cases by `stepped`, never by the length.
    pub fn made(&self) -> &[u8] {
        &self.made
    }
}

/// Outcome of [`Walk::step_placed`]: either the placed row's verified content entry was found
/// in `store` and its declared edges were expanded into the walk, or the entry was absent
/// (e.g. evicted under disk-cap GC) and the row remains [`How::Waiting`] so the caller can drop
/// the stale placed entry and recompute it cleanly via [`Walk::one`] / [`Walk::begin`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PlacedStep {
    /// Entry was present in `store` (or the row was already [`How::Done`]); its declared edges
    /// are reached in the walk.
    Stepped(Stepped),
    /// Entry was absent from `store` (CAS cache miss); the row stays [`How::Waiting`] so the
    /// caller can self-heal by recomputing it cleanly instead of wedging the store.
    Evicted { key: CodeKey },
}

/// What one step ([`Walk::one`]) holds for its row.
#[derive(Clone, Copy, Debug)]
pub struct One<'w> {
    /// What was done for the row, its key in it when it has one (a step's row is never
    /// waiting, by this type).
    pub stepped: Stepped,
    /// The rows its entry declares, in the entry's order (an instance declared twice comes
    /// twice). A row may be old (reached before, perhaps already done) or new
    /// ([`How::Waiting`], nothing done for it).
    pub declared: &'w [u32],
}

impl<'a> Walk<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Walk<'a> {
        Walk {
            alloc,
            rows: WalkRows::new_in(alloc),
            depth_nodes: Covariant::new(CapVec::new(), alloc),
            arena: Covariant::new(CapVec::new(), alloc),
            edges: Covariant::new(CapVec::new(), alloc),
            slots: Covariant::new(CapVec::new(), alloc),
            recursion_limit: DEFAULT_RECURSION_LIMIT,
            most_name_items: 0,
            verified: 0,
            stale_reads: 0,
            edge_cache_hits: 0,
            placed_evictions: 0,
            first_moved: None,
        }
    }

    /// Number of rows expanded straight from [`WalkEdgeCache`] via
    /// [`Walk::begin_from_cached_edges`] with zero entry decoding and zero `verify_keyed` calls.
    pub fn edge_cache_hits(&self) -> usize {
        self.edge_cache_hits
    }

    /// Number of placed rows whose verified content key was absent from `store` during
    /// [`Walk::step_placed`] and returned [`PlacedStep::Evicted`] for clean recomputation.
    pub fn placed_evictions(&self) -> u64 {
        self.placed_evictions
    }

    /// The crate's `#![recursion_limit]` (rustc's limit on how deep one item instantiates
    /// itself down a chain of calls), for the rows reached from now on.
    pub fn set_recursion_limit(&mut self, limit: u32) {
        self.recursion_limit = limit;
    }

    /// Row `row`'s declarer: the row whose step first reached it; `None` for a root or absent row.
    pub fn declarer(&self, row: usize) -> Option<usize> {
        match *self.rows.declarer().get(row)? {
            NO_ROW => None,
            d => usize::try_from(d).ok(),
        }
    }

    /// The rows row `row`'s entry declares, in the entry's order; empty while it is
    /// [`How::Waiting`] or if the row is absent.
    pub fn declared(&self, row: usize) -> &[u32] {
        self.rows.declares().get(row).and_then(|&range| slice_range(self.edges.as_slice(), range)).unwrap_or(&[])
    }

    /// The row of the instance `symbol`, if the walk has reached it.
    pub fn row_of(&self, symbol: &Symbol) -> Option<usize> {
        if self.slots.is_empty() {
            return None;
        }
        self.find(symbol).ok()
    }

    /// The instance `entry` (its tabled fn and its instance name) reached as a root: its row,
    /// new and [`How::Waiting`] with nothing done for it, or the row it has. At most `most`
    /// instances in the table.
    pub fn root<E>(&mut self, entry: (ItemKey, &[u8]), most: usize) -> Result<usize, WalkError<E>> {
        self.reach(entry.0, entry.1, RowKind::Instance, most, NO_ROW)
    }

    /// Reaches an instance `entry` whose declarer is an already-walked row `declarer` (e.g., an
    /// extra callee discovered during export LTO) so [`local_enclosers_of`] can still trace the
    /// declarer chain for body-local functions.
    pub fn root_from<E>(&mut self, declarer: usize, entry: (ItemKey, &[u8]), most: usize) -> Result<usize, WalkError<E>> {
        if declarer >= self.rows.len() {
            return Err(WalkError::NotBegun { tabled: entry.0 });
        }
        let by = u32::try_from(declarer).map_err(|_| WalkError::Cap { most })?;
        self.reach(entry.0, entry.1, RowKind::Instance, most, by)
    }

    /// Reaches a `RowKind::Static` root (`item`) with nothing done for it yet, or returns its
    /// existing row.
    pub fn root_static<E>(&mut self, item: ItemKey, most: usize) -> Result<usize, WalkError<E>> {
        self.reach(item, &static_name(item), RowKind::Static, most, NO_ROW)
    }

    /// Reaches a `RowKind::ThreadLocal` root (`item`) with nothing done for it yet, or returns its
    /// existing row.
    pub fn root_thread_local<E>(&mut self, item: ItemKey, most: usize) -> Result<usize, WalkError<E>> {
        self.reach(item, &static_name(item), RowKind::ThreadLocal, most, NO_ROW)
    }

    /// Kind of row `row`, or [`RowKind::Instance`] for an absent row.
    pub fn kind(&self, row: usize) -> RowKind {
        self.rows.kinds().get(row).copied().unwrap_or(RowKind::Instance)
    }

    /// Instances reached.
    pub fn len(&self) -> usize {
        self.rows.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    /// The symbol, or all zeroes for an absent row.
    pub fn symbol(&self, row: usize) -> Symbol {
        self.rows.symbols().get(row).copied().unwrap_or(Symbol([0; 32]))
    }

    /// Row `row`'s key; `None` for absent, unkeyed or unstepped rows.
    pub fn key(&self, row: usize) -> Option<CodeKey> {
        match *self.rows.how().get(row)? {
            How::Done(stepped) => stepped.key(),
            How::Waiting | How::Making => None,
        }
    }

    /// The tabled fn, or a zero key for an absent row.
    pub fn tabled(&self, row: usize) -> ItemKey {
        self.rows.tabled().get(row).copied().unwrap_or(ItemKey(0))
    }

    /// The instance name, or empty for an absent row.
    pub fn name(&self, row: usize) -> &[u8] {
        self.rows.names().get(row).and_then(|&range| slice_range(self.arena.as_slice(), range)).unwrap_or(&[])
    }

    /// The step state, or [`How::Waiting`] for an absent row.
    pub fn how(&self, row: usize) -> How {
        self.rows.how().get(row).copied().unwrap_or(How::Waiting)
    }

    pub fn counts(&self) -> Counts {
        let longest_name = self.rows.names().iter().map(|&(_, len)| usize::try_from(len).unwrap_or(usize::MAX)).max().unwrap_or(0);
        let mut c = Counts {
            reached: self.len(),
            longest_name,
            most_name_items: self.most_name_items,
            arena: self.arena.len(),
            verified: self.verified,
            stale_reads: self.stale_reads,
            first_moved: self.first_moved,
            ..Counts::default()
        };
        for how in self.rows.how().iter() {
            match how {
                How::Waiting | How::Making => {}
                How::Done(Stepped::Found(_)) => c.found += 1,
                How::Done(Stepped::Made(_)) => c.made += 1,
                How::Done(Stepped::Unkeyed(Unkeyed::NoRecord)) => c.no_record += 1,
                How::Done(Stepped::Unkeyed(Unkeyed::Stale { .. })) => c.stale += 1,
            }
        }
        c
    }

    fn slot_of(symbol: &Symbol, mask: usize) -> usize {
        let mut first = [0u8; core::mem::size_of::<usize>()];
        for (dst, &byte) in first.iter_mut().zip(symbol.0.iter()) {
            *dst = byte;
        }
        usize::from_le_bytes(first) & mask
    }

    /// The row of `symbol`, or the empty slot it would take.
    fn find(&self, symbol: &Symbol) -> Result<usize, usize> {
        let mask = self.slots.len().saturating_sub(1);
        let symbols = self.rows.symbols();
        let mut at = Walk::slot_of(symbol, mask);
        loop {
            let Some(row) = self.slots.as_slice().get(at).and_then(|n| n.checked_sub(1)) else {
                return Err(at);
            };
            let row = usize::try_from(row).map_err(|_| at)?;
            if symbols.get(row) == Some(symbol) {
                return Ok(row);
            }
            at = (at + 1) & mask;
        }
    }

    /// The slots doubled (16 at first) and every row filed again.
    fn grow<E>(&mut self, most: usize) -> Result<(), WalkError<E>> {
        let len = self.slots.len().checked_mul(2).ok_or(WalkError::Cap { most })?.max(16);
        with alloc = self.alloc {
            self.slots = Covariant::new(CapVec::from_elem(0, len), self.alloc);
        }
        for (row, symbol) in self.rows.symbols().iter().enumerate() {
            if let Err(at) = self.find(symbol) {
                let slot = self.slots.as_mut_slice().get_mut(at).ok_or(WalkError::Cap { most })?;
                *slot = u32::try_from(row + 1).map_err(|_| WalkError::Cap { most })?;
            }
        }
        Ok(())
    }

    /// The item a fn instance row instantiates: its name's first 16 bytes (rustc's `def_id`).
    fn item_of(name: &[u8]) -> Option<ItemKey> {
        let mut wide = [0u8; 16];
        wide.copy_from_slice(name.get(..16)?);
        Some(ItemKey(u128::from_le_bytes(wide)))
    }

    /// Return the count of matching ancestors and the first bit distinguishing
    /// this key from its candidate leaf. At most 128 branches at any walk depth.
    fn depth_of(&self, item: ItemKey, mut at: usize) -> Option<(u32, u32)> {
        loop {
            match *self.depth_nodes.as_slice().get(at)? {
                DepthNode::Branch { bit, children: [left, right] } => at = if (item.0 >> bit) & 1 == 0 { left } else { right },
                DepthNode::Leaf(row) => {
                    let prior = Walk::item_of(self.name(row))?;
                    let split = (prior.0 ^ item.0).trailing_zeros();
                    let depth = if split == u128::BITS { self.rows.depth().get(row)?.checked_add(1)? } else { 0 };
                    return Some((depth, split));
                }
            }
        }
    }

    /// Copy only the branches above the new split, sharing the rest with the
    /// declarer. Equal keys replace the leaf after all existing branches.
    fn insert_depth(&mut self, at: usize, item: ItemKey, split: u32, leaf: usize) -> Option<usize> {
        let node = match *self.depth_nodes.as_slice().get(at)? {
            DepthNode::Branch { bit, children: [left, right] } if bit < split => {
                let children = if (item.0 >> bit) & 1 == 0 {
                    [self.insert_depth(left, item, split, leaf)?, right]
                } else {
                    [left, self.insert_depth(right, item, split, leaf)?]
                };
                DepthNode::Branch { bit, children }
            }
            DepthNode::Leaf(_) | DepthNode::Branch { .. } => {
                if split == u128::BITS {
                    return Some(leaf);
                }
                let children = if (item.0 >> split) & 1 == 0 { [leaf, at] } else { [at, leaf] };
                DepthNode::Branch { bit: split, children }
            }
        };
        let index = self.depth_nodes.len();
        with alloc = self.alloc {
            self.depth_nodes.push(node);
        }
        Some(index)
    }

    /// The instance `name` tabled as `tabled` (or the static `tabled`, named by [`static_name`]),
    /// reached from row `declarer` ([`NO_ROW`] for a root): a new row, or the one it has.
    fn reach<E>(&mut self, tabled: ItemKey, name: &[u8], kind: RowKind, most: usize, declarer: u32) -> Result<usize, WalkError<E>> {
        let declarer_fn = (declarer != NO_ROW)
            .then(|| usize::try_from(declarer).ok().and_then(|d| self.rows.tabled().get(d).copied()))
            .flatten();
        if name.len() > WALK_MOST_NAME {
            let mut heads = [None; 3];
            let mut slots = heads.iter_mut();
            // The first items, as far as the name lists; a name that does not list still names
            // its tabled fn and declarer, so its listing error is not the one reported.
            let _ = each_item(name, |item| {
                if let Some(slot) = slots.next() {
                    *slot = Some(item);
                }
            });
            return Err(WalkError::NameTooLarge { tabled, declarer: declarer_fn, bytes: name.len(), most: WALK_MOST_NAME, heads });
        }
        if self.rows.len() >= self.slots.len() / 2 {
            self.grow::<E>(most)?;
        }
        let symbol = match kind {
            RowKind::Instance => fn_symbol_of_name(name),
            RowKind::Static => static_symbol(tabled),
            RowKind::ThreadLocal => tls_symbol(tabled),
        };
        match self.find(&symbol) {
            Ok(row) if self.rows.tabled().get(row).copied() == Some(tabled) => Ok(row),
            Ok(row) => Err(WalkError::TwoTabled { symbol, first: self.tabled(row), second: tabled }),
            Err(_) if self.rows.len() >= most => Err(WalkError::Cap { most }),
            Err(_) if u32::try_from(self.arena.len().saturating_add(name.len())).is_err() => Err(WalkError::ArenaFull { tabled, bytes: self.arena.len(), adding: name.len() }),
            Err(at) => {
                let row = self.rows.len();
                let slot_value = u32::try_from(row + 1).map_err(|_| WalkError::Cap { most })?;
                let inherited = match declarer {
                    NO_ROW => None,
                    by => {
                        let index = usize::try_from(by).map_err(|_| WalkError::NotBegun { tabled })?;
                        *self.rows.depth_roots().get(index).ok_or(WalkError::NotBegun { tabled })?
                    }
                };
                let (depth, depth_root) = match (kind, Walk::item_of(name)) {
                    (RowKind::Instance, Some(item)) => {
                        let (depth, split) = match inherited {
                            Some(root) => self.depth_of(item, root).ok_or(WalkError::NotBegun { tabled })?,
                            None => (0, u128::BITS),
                        };
                        if depth > self.recursion_limit {
                            return Err(WalkError::RecursionLimit { tabled, item, declarer: declarer_fn, depth, limit: self.recursion_limit });
                        }
                        let leaf = self.depth_nodes.len();
                        with alloc = self.alloc {
                            self.depth_nodes.push(DepthNode::Leaf(row));
                        }
                        let root = match inherited {
                            Some(root) => self.insert_depth(root, item, split, leaf).ok_or(WalkError::NotBegun { tabled })?,
                            None => leaf,
                        };
                        (depth, Some(root))
                    }
                    (RowKind::Instance, None) | (RowKind::Static | RowKind::ThreadLocal, _) => (0, inherited),
                };
                let name_at = u32::try_from(self.arena.len()).unwrap_or(u32::MAX);
                let name_len = u32::try_from(name.len()).unwrap_or(u32::MAX);
                *self.slots.as_mut_slice().get_mut(at).ok_or(WalkError::Cap { most })? = slot_value;
                self.rows.push(WalkRow {
                    symbol,
                    tabled,
                    kind,
                    name: (name_at, name_len),
                    how: How::Waiting,
                    declares: (0, 0),
                    declarer,
                    depth,
                    depth_root,
                });
                with alloc = self.alloc {
                    self.arena.extend_from_slice(name);
                }
                Ok(row)
            }
        }
    }

    /// The walk from the instance `entry` (its tabled fn and its instance name; called again
    /// with another root, it goes on from what it holds): each instance keyed before any work,
    /// found in `store` or made by `make` and put, and what its entry declares reached in the
    /// entry's order. At most `most` instances. [`Walk::root`], then [`Walk::one`] over the
    /// rows from the root's in order until none is [`How::Waiting`].
    ///
    /// A walk with no gate: its maker takes the [`Fixture`] grant, so a maker whose grant is the
    /// gate's proof cannot be driven by it (blaze-cli run_parent.rs steps under the gate).
    #[cfg(any(test, feature = "testing"))]
    pub fn run<M: Make<Grant = Fixture>>(
        &mut self,
        entry: (ItemKey, &[u8]),
        ids: &dyn BodyIds,
        store: &mut dyn CodeStore,
        builder: &Builder,
        producer: &ProducerId<CodeBuilder>,
        make: &mut M,
        form: &dyn Form,
        most: usize,
    ) -> Result<(), WalkError<M::Error>> {
        let mut at = self.root(entry, most)?;
        let mut scratch = Scratch::new_in(self.alloc);
        let grant = Fixture(());
        while at < self.len() {
            if self.rows.how().get(at).copied() == Some(How::Waiting) {
                self.one(at, ids, store, builder, producer, make, &grant, form, most, &mut scratch)?;
            }
            at += 1;
        }
        Ok(())
    }

    /// ONE step of the walk, for row `row` alone (a row this walk gave: [`Walk::root`],
    /// [`Walk::row_of`] or a step's [`One::declared`]): the instance keyed from text and today's
    /// facts before any work, its entry found in `store` or made by `make` (and put when keyed),
    /// and each instance the entry declares reached as a row with nothing done for it. No other
    /// row is keyed, looked up or made.
    ///
    /// Idempotent: a row that is not [`How::Waiting`] answers what it holds, with no store, seam
    /// or maker call. After the step, [`Scratch::made`] holds the entry bytes when the
    /// instance was made. At most `most` instances in the table. On an error the row stays
    /// [`How::Waiting`] (a row its entry reached before the error stays reached).
    ///
    /// `grant` is the row's proof ([`Make::Grant`]), handed to the make unread: the caller made
    /// it from this row (blaze-cli run_parent.rs `Cleared`), so nothing here compares it.
    pub fn one<'w, M: Make>(
        &'w mut self,
        row: usize,
        ids: &dyn BodyIds,
        store: &mut dyn CodeStore,
        builder: &Builder,
        producer: &ProducerId<CodeBuilder>,
        make: &mut M,
        grant: &M::Grant,
        form: &dyn Form,
        most: usize,
        scratch: &mut Scratch<'a>,
    ) -> Result<One<'w>, WalkError<M::Error>> {
        scratch.made.clear();
        // The same three parts the pool drives apart (D194: begin and finish on the relay, the
        // make on a worker), here in one call: the seam test `split_steps_equal_one` holds the
        // two equal (rule 78).
        let pending = match self.start(row, ids, store, builder, producer, make, form, most, scratch)? {
            Began::Stepped(stepped) => return Ok(One { stepped, declared: self.declared(row) }),
            Began::Make(pending) => pending,
        };
        let Scratch { name, made, declared, .. } = scratch;
        if let Err(why) = pending.order.make(make, grant, name.as_slice(), made) {
            if let Some(slot) = self.rows.how_mut().get_mut(pending.row()) {
                *slot = How::Waiting;
            }
            return Err(why);
        }
        let artifact = make.take_poly_artifact();
        let stepped = self.end(pending, made.as_slice(), artifact.as_ref(), ids, store, form, most, declared)?;
        Ok(One { stepped, declared: self.declared(row) })
    }

    /// Publishes immutable canonical bytes or retains the exact target of a verified hit,
    /// re-materializing the verified bytes if GC swept the target after the snapshot was taken.
    pub fn publish_poly_artifact(
        store: &mut dyn CodeStore,
        class: CodeClass,
        artifact: &PolyCanonicalArtifact,
    ) -> Result<(), StoreError> {
        match artifact {
            PolyCanonicalArtifact::Publish { key, bytes } => {
                let content = crate::code_records::content_key(bytes.as_slice());
                store.put(class, content, bytes.as_slice())?;
                store.point(class, *key, content)
            }
            PolyCanonicalArtifact::Retain { key, target, bytes } => {
                if store.get(*target)?.is_none() {
                    store.put(class, *target, bytes.as_slice())?;
                }
                store.point(class, *key, *target)
            }
        }
    }

    /// The first part of [`Walk::one`] for row `row`, on the walk's thread: the instance keyed
    /// from text and today's facts, looked up in `store`; found, its declared rows are reached
    /// and the row is done ([`Begun::Stepped`]); not found (or unkeyed), the row is
    /// [`How::Making`] and its make is handed out ([`Begun::Make`]): the caller makes the entry
    /// (anywhere: [`Order::make`] with the row's name, [`Walk::name`]) and hands it to
    /// [`Walk::finish`], or gives the row back by [`Walk::abandon`]. A row done before answers
    /// what it holds, with no store or seam call; a row being made is refused
    /// ([`WalkError::Making`]). On an error the row stays [`How::Waiting`]. [`Scratch::made`] is
    /// not touched. A found entry with a read list is taken only when `verify`'s
    /// [`Make::verify`] says it holds; nothing is made here.
    pub fn begin<'w, M: Make>(
        &'w mut self,
        row: usize,
        ids: &dyn BodyIds,
        store: &mut dyn CodeStore,
        builder: &Builder,
        producer: &ProducerId<CodeBuilder>,
        verify: &mut M,
        form: &dyn Form,
        most: usize,
        scratch: &mut Scratch<'a>,
    ) -> Result<Begun<'w>, WalkError<M::Error>> {
        Ok(match self.start(row, ids, store, builder, producer, verify, form, most, scratch)? {
            Began::Stepped(stepped) => Begun::Stepped(One { stepped, declared: self.declared(row) }),
            Began::Make(pending) => Begun::Make(pending),
        })
    }

    /// Steps a `How::Waiting` row whose content key `key` was already verified for today's run
    /// (e.g. a placed `TodayGroup` or boot-image overlay row, Rule 74 `verify-once`): reads ONLY
    /// the entry's declared edges from `entry_under(store, key)` and expands them into `self` with
    /// **zero** key recomputation and **zero** `Make::verify` calls.
    ///
    /// If `key` is absent from `store` (a CAS cache miss, e.g. evicted under disk-cap GC), increments
    /// [`Walk::placed_evictions`] and returns `Ok(PlacedStep::Evicted { key })` while leaving `row`
    /// in [`How::Waiting`] so the caller can self-heal by recomputing it via [`Walk::one`] instead
    /// of permanently wedging the store. Real store I/O or corruption errors still propagate as
    /// `Err(WalkError::Store(_))`.
    pub fn step_placed<E>(
        &mut self,
        row: usize,
        key: CodeKey,
        store: &dyn CodeStore,
        form: &dyn Form,
        most: usize,
        scratch: &mut Scratch<'a>,
    ) -> Result<PlacedStep, WalkError<E>> {
        match self.rows.how().get(row).copied() {
            Some(How::Done(stepped)) => return Ok(PlacedStep::Stepped(stepped)),
            Some(How::Making) => {
                let tabled = self.rows.tabled().get(row).copied().unwrap_or(ItemKey(0));
                return Err(WalkError::Making { tabled });
            }
            Some(How::Waiting) => {}
            None => return Err(WalkError::NotBegun { tabled: ItemKey(0) }),
        }
        let tabled = self.rows.tabled().get(row).copied().unwrap_or(ItemKey(0));
        let Some((under, bytes)) = crate::code_records::entry_under(store, key).map_err(WalkError::Store)? else {
            self.placed_evictions = self.placed_evictions.saturating_add(1);
            return Ok(PlacedStep::Evicted { key });
        };
        scratch.declared.clear();
        let malformed = |why| WalkError::Entry { tabled, found: true, why };
        match form.code_entry(store, under, bytes).map_err(malformed)? {
            Some(view) => view.append_declared(&mut scratch.declared),
            None => form.declared(bytes, &mut scratch.declared),
        }.map_err(malformed)?;
        let stepped = Stepped::Found(under);
        self.reach_declared(row, stepped, most, &scratch.declared)?;
        Ok(PlacedStep::Stepped(stepped))
    }

    /// Incremental [`Walk::begin`] accelerated by a [`WalkEdgeCache`]: when row `row` is keyed,
    /// its store pointer resolves to a content digest `under`, and `edge_cache` holds
    /// `(symbol, under.0.0)`, expands row `row`'s reachability frontier in `O(deg)` directly from
    /// cached canonical [`CallEdges`] with **zero** `CodeStore::get`, **zero** entry decoding
    /// (`Form::reads` / `Form::declared`), and **zero** [`Make::verify_keyed`] calls.
    ///
    /// On any edge-cache miss or unkeyed row, runs the exact same lookup/verify/make path as
    /// [`Walk::begin`] without recomputing the row's key.
    #[expect(clippy::too_many_arguments, reason = "extends Walk::begin with the caller's WalkEdgeCache without breaking Walk::begin callers")]
    pub fn begin_from_cached_edges<'w, M: Make>(
        &'w mut self,
        row: usize,
        ids: &dyn BodyIds,
        store: &mut dyn CodeStore,
        builder: &Builder,
        producer: &ProducerId<CodeBuilder>,
        verify: &mut M,
        form: &dyn Form,
        edge_cache: &WalkEdgeCache<'_>,
        most: usize,
        scratch: &mut Scratch<'a>,
    ) -> Result<Begun<'w>, WalkError<M::Error>> {
        Ok(match self.start_from_cached_edges(row, ids, store, builder, producer, verify, form, edge_cache, most, scratch)? {
            Began::Stepped(stepped) => Begun::Stepped(One { stepped, declared: self.declared(row) }),
            Began::Make(pending) => Begun::Make(pending),
        })
    }

    /// [`Walk::begin_from_cached_edges`]'s work, returning [`Began`] with no borrow of `self`.
    #[expect(clippy::too_many_arguments, reason = "mirrors Walk::start with an added WalkEdgeCache parameter")]
    fn start_from_cached_edges<M: Make>(
        &mut self,
        row: usize,
        ids: &dyn BodyIds,
        store: &mut dyn CodeStore,
        builder: &Builder,
        producer: &ProducerId<CodeBuilder>,
        verify: &mut M,
        form: &dyn Form,
        edge_cache: &WalkEdgeCache<'_>,
        most: usize,
        scratch: &mut Scratch<'a>,
    ) -> Result<Began, WalkError<M::Error>> {
        match self.rows.how().get(row).copied() {
            Some(How::Done(stepped)) => return Ok(Began::Stepped(stepped)),
            Some(How::Making) => {
                let tabled = self.rows.tabled().get(row).copied().unwrap_or(ItemKey(0));
                return Err(WalkError::Making { tabled });
            }
            Some(How::Waiting) => {}
            None => return Err(WalkError::NotBegun { tabled: ItemKey(0) }),
        }
        let tabled = self.rows.tabled().get(row).copied().unwrap_or(ItemKey(0));
        let symbol = self.rows.symbols().get(row).copied().unwrap_or(Symbol([0u8; 32]));
        let keyed = self.key_row(row, ids, builder, producer, scratch)?;
        if let Ok(key) = keyed {
            if let Some(under) = store.pointed(key).map_err(WalkError::Store)? {
                if let Some(edges) = edge_cache.get(symbol, under.0.0) {
                    let stepped = Stepped::Found(under);
                    self.reach_cached_edges(row, stepped, most, edges)?;
                    self.edge_cache_hits = self.edge_cache_hits.saturating_add(1);
                    return Ok(Began::Stepped(stepped));
                }
            }
        }
        self.start_after_keyed(row, tabled, keyed, ids, store, verify, form, most, scratch)
    }

    /// Records the canonical sorted outgoing edges of completed, keyed row `row` (plus any
    /// vtable symbols referenced by its entry) into `cache` under `(symbol, content_digest)`.
    ///
    /// Returns `Ok(false)` if `row` is not yet done, is unkeyed, or is already indexed in `cache`.
    pub fn record_edges(
        &self,
        row: usize,
        vtables: &[Symbol],
        cache: &mut WalkEdgeCache<'_>,
        scratch: Alloc<'_>,
    ) -> Result<bool, EntryError> {
        let Some(content_key) = self.key(row) else {
            return Ok(false);
        };
        let Some(&symbol) = self.rows.symbols().get(row) else {
            return Ok(false);
        };
        let declared_rows = self.declared(row);
        let kinds = self.rows.kinds();
        let tabled_col = self.rows.tabled();
        let names = self.rows.names();
        let mut callees = with alloc = scratch {
            Covariant::new(CapVec::with_capacity(declared_rows.len()), scratch)
        };
        let mut statics = Covariant::new(CapVec::new(), scratch);
        let mut thread_locals = Covariant::new(CapVec::new(), scratch);
        for &child_u32 in declared_rows {
            let Ok(child) = usize::try_from(child_u32) else {
                continue;
            };
            let Some(&kind) = kinds.get(child) else {
                continue;
            };
            let Some(&child_tabled) = tabled_col.get(child) else {
                continue;
            };
            with alloc = scratch {
                match kind {
                    RowKind::Instance => {
                        if let Some(name_slice) = names.get(child).and_then(|&range| slice_range(self.arena.as_slice(), range)) {
                            callees.push((child_tabled, name_slice));
                        }
                    }
                    RowKind::Static => statics.push(child_tabled),
                    RowKind::ThreadLocal => thread_locals.push(child_tabled),
                }
            }
        }
        cache.insert(
            symbol,
            content_key.0.0,
            callees.as_slice(),
            statics.as_slice(),
            vtables,
            thread_locals.as_slice(),
            scratch,
        )
    }

    /// The last part of [`Walk::one`], on the walk's thread: `made` is the entry made for
    /// `pending`'s row ([`Order::make`]); it is put under the row's key when it has one, and
    /// the rows it declares are reached, in its order, with nothing done for them. On an error
    /// the row is [`How::Waiting`] again (a row reached before the error stays reached), as
    /// `one`'s.
    pub fn finish<'w, E>(
        &'w mut self,
        pending: Pending,
        made: &[u8],
        ids: &dyn BodyIds,
        store: &mut dyn CodeStore,
        form: &dyn Form,
        most: usize,
        scratch: &mut Scratch<'a>,
    ) -> Result<One<'w>, WalkError<E>> {
        self.finish_with_poly(pending, made, None, ids, store, form, most, scratch)
    }

    /// Finishes a split-phase make and publishes its optional canonical entry in the same class.
    #[expect(clippy::too_many_arguments, reason = "split-phase walk and its optional canonical code artifact")]
    pub fn finish_with_poly<'w, E>(
        &'w mut self,
        pending: Pending,
        made: &[u8],
        artifact: Option<&PolyCanonicalArtifact>,
        ids: &dyn BodyIds,
        store: &mut dyn CodeStore,
        form: &dyn Form,
        most: usize,
        scratch: &mut Scratch<'a>,
    ) -> Result<One<'w>, WalkError<E>> {
        let row = pending.row();
        let stepped = self.end(pending, made, artifact, ids, store, form, most, &mut scratch.declared)?;
        Ok(One { stepped, declared: self.declared(row) })
    }

    /// `pending`'s row given back with nothing made (its make failed, or the run stopped): the
    /// row is [`How::Waiting`] again, as after a refused `one`.
    pub fn abandon<E>(&mut self, pending: Pending) -> Result<(), WalkError<E>> {
        let row = self.begun(&pending)?;
        if let Some(slot) = self.rows.how_mut().get_mut(row) {
            *slot = How::Waiting;
        }
        Ok(())
    }

    /// `pending`'s row, when this walk began it for that fn and it is being made.
    fn begun<E>(&self, pending: &Pending) -> Result<usize, WalkError<E>> {
        let row = pending.row();
        let tabled = pending.order.tabled;
        match self.rows.how().get(row) {
            Some(How::Making) if self.rows.tabled().get(row) == Some(&tabled) => Ok(row),
            Some(How::Waiting | How::Making | How::Done(_)) | None => Err(WalkError::NotBegun { tabled }),
        }
    }

    /// Computes row `row`'s [`CodeKey`] (or [`Unkeyed`]) from `ids`, `builder`, and `producer`,
    /// populating `scratch.name`, `scratch.items`, and `scratch.facts` for subsequent lookup or
    /// classification (shared by [`Walk::start`] and [`Walk::begin_from_cached_edges`], Rule 30).
    fn key_row<E>(
        &mut self,
        row: usize,
        ids: &dyn BodyIds,
        builder: &Builder,
        producer: &ProducerId<CodeBuilder>,
        scratch: &mut Scratch<'a>,
    ) -> Result<Result<CodeKey, Unkeyed>, WalkError<E>> {
        let Scratch { name, made: _, facts, items, declared } = scratch;
        let tabled = self.rows.tabled().get(row).copied().unwrap_or(ItemKey(0));
        let symbol = self.rows.symbols().get(row).copied().unwrap_or(Symbol([0u8; 32]));
        name.clear();
        if let Some(slice) = self.rows.names().get(row).and_then(|&range| slice_range(self.arena.as_slice(), range)) {
            with alloc = name.get().1 {
                name.extend_from_slice(slice);
            }
        }
        let body = ids.body_check(tabled).ok_or(WalkError::NoBody { tabled })?;
        // Whether the instance has a key: its fn's BodyCheck record is there and every read of
        // it is today's.
        let mut unkeyed = if body.reads.is_empty() { Some(Unkeyed::NoRecord) } else { None };
        for read in body.reads {
            if unkeyed.is_none() && ids.today(&read.fact) != Some(read.digest) {
                unkeyed = Some(Unkeyed::Stale { fact: read.fact });
            }
        }
        declared.clear();
        // The instance's key, or why it has none: one value, so a keyed step always has its key.
        match unkeyed {
            Some(why) => Ok(Err(why)),
            None => {
                // The name's items, each once, before any fact is looked up: a name lists an
                // item once per distinct node (symbols.rs' forest), so `items` is at most the
                // name's bytes / 21 long, and `facts` is as long as the distinct items.
                items.clear();
                let alloc = items.get().1;
                with alloc = alloc {
                    each_item(name.as_slice(), |item| items.push(item)).map_err(|why| WalkError::Name { tabled, why })?;
                }
                items.sort_unstable();
                dedup_sorted(items);
                self.most_name_items = self.most_name_items.max(items.len());
                facts.clear();
                for &item in items.iter() {
                    with alloc = alloc {
                        facts.push(ids.crate_fact(item).ok_or(WalkError::NoCrateFact { tabled, item })?);
                    }
                }
                facts.sort_unstable();
                dedup_sorted(facts);
                Ok(Ok(record_key(symbol, &body, facts.as_slice(), builder, producer)))
            }
        }
    }

    /// Completes [`Walk::start`] or [`Walk::begin_from_cached_edges`] after `keyed` has been
    /// computed by [`Walk::key_row`].
    fn start_after_keyed<M: Make>(
        &mut self,
        row: usize,
        tabled: ItemKey,
        keyed: Result<CodeKey, Unkeyed>,
        ids: &dyn BodyIds,
        store: &mut dyn CodeStore,
        verify: &mut M,
        form: &dyn Form,
        most: usize,
        scratch: &mut Scratch<'a>,
    ) -> Result<Began, WalkError<M::Error>> {
        let Scratch { name, made: _, facts: _, items, declared } = scratch;
        // Found: through the key's pointer to its content key (a key of an older walk may hold
        // its entry itself), and taken only when its read list holds today (the module doc,
        // "The read list"). A list that moved: made again, as a missing entry is.
        let found = match keyed {
            Ok(key) => crate::code_records::entry_under(&*store, key).map_err(WalkError::Store)?
                .map(|(under, bytes)| (key, under, bytes)),
            Err(_) => None,
        };
        if let Some((key, under, bytes)) = found {
            let malformed = |why| WalkError::Entry { tabled, found: true, why };
            let decoded = form.code_entry(store, under, bytes).map_err(malformed)?;
            let rows = match decoded {
                Some(view) => view.reads_count(),
                None => form.reads(bytes).map_err(malformed)?,
            };
            let holds = match rows {
                0 => true,
                rows => match verify.verify_pinned(
                    key, under, tabled, name.as_slice(), bytes, decoded.map(|view| view.record.verified_bytes()),
                ).map_err(|why| WalkError::Verify { tabled, why })? {
                    None => return Err(WalkError::Unverified { tabled, rows }),
                    Some(Verdict::Holds) => {
                        self.verified += 1;
                        true
                    }
                    // `Needs` is answered inside the verifier (make_one.rs `verify_instance`);
                    // one handed back is a need it could not make: built again.
                    Some(moved @ (Verdict::Stale { .. } | Verdict::Needs { .. })) => {
                        self.stale_reads += 1;
                        self.first_moved.get_or_insert((tabled, moved));
                        false
                    }
                },
            };
            if holds {
                match decoded {
                    Some(view) => view.append_declared(declared),
                    None => form.declared(bytes, declared),
                }.map_err(malformed)?;
                let stepped = Stepped::Found(under);
                self.reach_declared(row, stepped, most, declared)?;
                return Ok(Began::Stepped(stepped));
            }
        }
        // The toolchain's when every item of its name is (`items` is the name's, filled when it
        // was keyed above), else the program's; an unkeyed entry is never put, so its class is
        // never read.
        let toolchain = keyed.is_ok() && !items.is_empty() && items.iter().all(|&item| ids.class(item) == CodeClass::Toolchain);
        let class = if toolchain { CodeClass::Toolchain } else { CodeClass::Program };
        let row_u32 = u32::try_from(row).map_err(|_| WalkError::Cap { most })?;
        let kind = self.rows.kinds().get(row).copied().unwrap_or(RowKind::Instance);
        let checked_body_digest = if keyed.is_ok() && kind == RowKind::Instance {
            let body = ids.body_check(tabled).ok_or(WalkError::NoBody { tabled })?;
            let mut digest = Hasher::new("blaze-ladder verified body check 1");
            digest.id(&body.key);
            digest.update(&blaze_own::Int::widen_to::<u64>(body.reads.len()).to_le_bytes());
            for read in body.reads {
                digest.update(&read.fact).update(&read.digest);
            }
            match ids.crate_fact(tabled) {
                Some(read) => digest.update(&[1]).update(&read.fact).update(&read.digest),
                None => digest.update(&[0]),
            };
            Some(digest.finish())
        } else {
            None
        };
        if let Some(slot) = self.rows.how_mut().get_mut(row) {
            *slot = How::Making;
        }
        Ok(Began::Make(Pending { row: row_u32, order: Order { tabled, kind, checked_body_digest }, keyed, class }))
    }

    /// [`Walk::begin`]'s work, its answer holding no borrow of the walk (so `one` may go on
    /// to the make after it).
    fn start<M: Make>(
        &mut self,
        row: usize,
        ids: &dyn BodyIds,
        store: &mut dyn CodeStore,
        builder: &Builder,
        producer: &ProducerId<CodeBuilder>,
        verify: &mut M,
        form: &dyn Form,
        most: usize,
        scratch: &mut Scratch<'a>,
    ) -> Result<Began, WalkError<M::Error>> {
        match self.rows.how().get(row).copied() {
            Some(How::Done(stepped)) => return Ok(Began::Stepped(stepped)),
            Some(How::Making) => {
                let tabled = self.rows.tabled().get(row).copied().unwrap_or(ItemKey(0));
                return Err(WalkError::Making { tabled });
            }
            Some(How::Waiting) => {}
            None => return Err(WalkError::NotBegun { tabled: ItemKey(0) }),
        }
        let tabled = self.rows.tabled().get(row).copied().unwrap_or(ItemKey(0));
        let keyed = self.key_row(row, ids, builder, producer, scratch)?;
        self.start_after_keyed(row, tabled, keyed, ids, store, verify, form, most, scratch)
    }

    /// Expands row `row`'s outgoing edges directly from cached [`CallEdges`] in `O(deg)` without
    /// touching `DeclaredList` or decoding any entry; rolls back `self.edges` on error.
    fn reach_cached_edges<E>(&mut self, row: usize, stepped: Stepped, most: usize, edges: CallEdges<'_>) -> Result<(), WalkError<E>> {
        let start = self.edges.len();
        let by = u32::try_from(row).map_err(|_| WalkError::Cap { most })?;
        for i in 0..edges.callees_len() {
            let Some((callee, callee_name)) = edges.callee(i) else {
                continue;
            };
            match self.reach(callee, callee_name, RowKind::Instance, most, by) {
                Ok(callee_row) => {
                    let callee_u32 = u32::try_from(callee_row).map_err(|_| {
                        self.edges.truncate(start);
                        WalkError::Cap { most }
                    })?;
                    with alloc = self.alloc {
                        self.edges.push(callee_u32);
                    }
                }
                Err(why) => {
                    self.edges.truncate(start);
                    return Err(why);
                }
            }
        }
        for &item in edges.statics() {
            match self.reach(item, &static_name(item), RowKind::Static, most, by) {
                Ok(static_row) => {
                    let static_u32 = u32::try_from(static_row).map_err(|_| {
                        self.edges.truncate(start);
                        WalkError::Cap { most }
                    })?;
                    with alloc = self.alloc {
                        self.edges.push(static_u32);
                    }
                }
                Err(why) => {
                    self.edges.truncate(start);
                    return Err(why);
                }
            }
        }
        for &item in edges.thread_locals() {
            match self.reach(item, &static_name(item), RowKind::ThreadLocal, most, by) {
                Ok(tls_row) => {
                    let tls_u32 = u32::try_from(tls_row).map_err(|_| {
                        self.edges.truncate(start);
                        WalkError::Cap { most }
                    })?;
                    with alloc = self.alloc {
                        self.edges.push(tls_u32);
                    }
                }
                Err(why) => {
                    self.edges.truncate(start);
                    return Err(why);
                }
            }
        }
        let start_u32 = u32::try_from(start).map_err(|_| {
            self.edges.truncate(start);
            WalkError::Cap { most }
        })?;
        let count_u32 = u32::try_from(self.edges.len().saturating_sub(start)).map_err(|_| {
            self.edges.truncate(start);
            WalkError::Cap { most }
        })?;
        if let Some(slot) = self.rows.declares_mut().get_mut(row) {
            *slot = (start_u32, count_u32);
        }
        if let Some(slot) = self.rows.how_mut().get_mut(row) {
            *slot = How::Done(stepped);
        }
        Ok(())
    }

    /// [`Walk::finish`]'s work: `made` read for its declared rows, put when keyed, the rows
    /// reached; on an error the row is waiting again.
    #[expect(clippy::too_many_arguments, reason = "walk completion uses the pending row, its outputs, and the walk's services")]
    fn end<E>(
        &mut self,
        pending: Pending,
        made: &[u8],
        artifact: Option<&PolyCanonicalArtifact>,
        ids: &dyn BodyIds,
        store: &mut dyn CodeStore,
        form: &dyn Form,
        most: usize,
        declared: &mut DeclaredList<'a>,
    ) -> Result<Stepped, WalkError<E>> {
        let row = self.begun(&pending)?;
        let Pending { order, keyed, mut class, .. } = pending;
        let tabled = order.tabled;
        declared.clear();
        // Put under its content key, and the instance's key pointed to it: an entry made again
        // because its read list moved has other bytes under the same instance key, which a put
        // under that key would refuse as two values (rule 21).
        let content = crate::code_records::content_key(made);
        let done = form
            .declared(made, declared)
            .map_err(|why| WalkError::Entry { tabled, found: false, why })
            .and_then(|()| {
                // An instance whose own name is all toolchain items can still declare a program
                // item (e.g. `alloc::alloc::alloc` calling a crate's `#[global_allocator]`
                // `__rust_alloc` shim, or `core::panicking` calling a custom `#[panic_handler]`).
                // Classify such entries as `Program` so they live under the program's root rather
                // than the toolchain's shared root.
                if class == CodeClass::Toolchain && !declared_all_toolchain(declared, ids) {
                    class = CodeClass::Program;
                }
                if let Ok(key) = keyed {
                    // Finish the canonical entry before exposing this instance's cache hit.
                    // If canonical publication fails, a retry must make the row again.
                    if let Some(artifact) = artifact {
                        Self::publish_poly_artifact(store, class, artifact).map_err(WalkError::Store)?;
                    }
                    store.put(class, content, made).map_err(WalkError::Store)?;
                    store.point(class, key, content).map_err(WalkError::Store)?;
                }
                Ok(())
            })
            .and_then(|()| {
                let stepped = match keyed {
                    Ok(_) => Stepped::Made(content),
                    Err(why) => Stepped::Unkeyed(why),
                };
                self.reach_declared(row, stepped, most, declared).map(|()| stepped)
            });
        if done.is_err() {
            if let Some(slot) = self.rows.how_mut().get_mut(row) {
                *slot = How::Waiting;
            }
        }
        done
    }

    /// Row `row` done as `stepped`: the rows `declared` names reached, in the entry's order; on
    /// a refusal the row's edges so far are dropped and its `How` is left as it was.
    fn reach_declared<E>(&mut self, row: usize, stepped: Stepped, most: usize, declared: &DeclaredList<'_>) -> Result<(), WalkError<E>> {
        let start = self.edges.len();
        let by = u32::try_from(row).map_err(|_| WalkError::Cap { most })?;
        let instances = (0..declared.len()).map(|i| {
            let (item, name) = declared.row(i);
            (item, RowKind::Instance, Some(name))
        });
        let statics = declared.statics().iter().map(|&item| (item, RowKind::Static, None));
        let tls = declared.thread_locals().iter().map(|&item| (item, RowKind::ThreadLocal, None));
        for (item, kind, name) in instances.chain(statics).chain(tls) {
            let reached = match name {
                Some(name) => self.reach(item, name, kind, most, by),
                None => self.reach(item, &static_name(item), kind, most, by),
            };
            match reached {
                Ok(callee_row) => {
                    let callee_u32 = u32::try_from(callee_row).map_err(|_| {
                        self.edges.truncate(start);
                        WalkError::Cap { most }
                    })?;
                    with alloc = self.alloc {
                        self.edges.push(callee_u32);
                    }
                }
                Err(why) => {
                    self.edges.truncate(start);
                    return Err(why);
                }
            }
        }
        let start_u32 = u32::try_from(start).unwrap_or(u32::MAX);
        let count_u32 = u32::try_from(self.edges.len().saturating_sub(start)).unwrap_or(u32::MAX);
        if let Some(slot) = self.rows.declares_mut().get_mut(row) {
            *slot = (start_u32, count_u32);
        }
        if let Some(slot) = self.rows.how_mut().get_mut(row) {
            *slot = How::Done(stepped);
        }
        Ok(())
    }
}

/// Returns `true` iff every declared callee (and its name's items), static, and thread-local in
/// `declared` belongs to a toolchain crate under `ids`.
fn declared_all_toolchain(declared: &DeclaredList<'_>, ids: &dyn BodyIds) -> bool {
    for i in 0..declared.len() {
        let (callee, callee_name) = declared.row(i);
        if !is_synthetic_item_key(callee) && ids.class(callee) != CodeClass::Toolchain {
            return false;
        }
        let mut all_toolchain = true;
        if each_item(callee_name, |item| {
            if ids.class(item) != CodeClass::Toolchain {
                all_toolchain = false;
            }
        })
        .is_err()
            || !all_toolchain
        {
            return false;
        }
    }
    declared.statics().iter().all(|&item| ids.class(item) == CodeClass::Toolchain)
        && declared.thread_locals().iter().all(|&item| ids.class(item) == CodeClass::Toolchain)
}

/// Maximum body-local keys and same-crate declarer enclosers tracked for one walked row
/// (`const_eval_select!` -> `is_null::runtime`, `thread_local!` closures, nested `fn`s).
pub const MAX_LOCAL_ENCLOSERS: usize = 8;

/// Body-local item keys (`LibKey::INNER` set) in a row's tabled key or generic arguments together
/// with their outermost-first same-crate declarer chain from [`Walk::declarer`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LocalEnclosers {
    pub locals: [ItemKey; MAX_LOCAL_ENCLOSERS],
    pub locals_len: usize,
    pub items: [ItemKey; MAX_LOCAL_ENCLOSERS],
    pub len: usize,
}

impl Default for LocalEnclosers {
    fn default() -> Self {
        Self {
            locals: [ItemKey(0); MAX_LOCAL_ENCLOSERS],
            locals_len: 0,
            items: [ItemKey(0); MAX_LOCAL_ENCLOSERS],
            len: 0,
        }
    }
}

impl LocalEnclosers {
    pub fn locals(&self) -> &[ItemKey] {
        self.locals.get(..self.locals_len).unwrap_or(&[])
    }

    pub fn enclosers(&self) -> &[ItemKey] {
        self.items.get(..self.len).unwrap_or(&[])
    }
}

/// Pure chain-walker backing [`local_enclosers_of`] (over [`Walk`]) (Rule 30).
///
/// Collects any body-local keys (`LibKey::INNER` set) in `tabled` or the encoded generic arguments
/// `name`, together with their outermost-first same-crate declarer chain walked via `parent_of`
/// starting from `start_row` (fast-path returns empty when no key is local).
pub fn local_enclosers_from(
    tabled: ItemKey,
    name: &[u8],
    mut parent_of: impl FnMut(usize) -> Option<(usize, ItemKey)>,
    start_row: usize,
) -> LocalEnclosers {
    let mut out = LocalEnclosers::default();
    let mut push_local = |k: ItemKey| {
        if crate::front2::program::lazy::typed::is_local(k) && !out.locals().contains(&k) {
            if let Some(slot) = out.locals.get_mut(out.locals_len) {
                *slot = k;
                out.locals_len += 1;
            }
        }
    };
    push_local(tabled);
    if !name.is_empty() {
        let _ = each_item(name, |k| push_local(k));
    }
    if out.locals_len == 0 {
        return out;
    }
    let mut cur = start_row;
    let mut hops = 0usize;
    while let Some((parent, parent_tabled)) = parent_of(cur) {
        hops += 1;
        if hops > MAX_LOCAL_ENCLOSERS * 2 || out.len >= MAX_LOCAL_ENCLOSERS {
            break;
        }
        let prefix = parent_tabled.0 >> 64;
        if out.locals().iter().any(|l| (l.0 >> 64) == prefix && *l != parent_tabled)
            && !out.enclosers().contains(&parent_tabled)
        {
            if let Some(slot) = out.items.get_mut(out.len) {
                *slot = parent_tabled;
                out.len += 1;
            }
        }
        cur = parent;
    }
    if let Some(slice) = out.items.get_mut(..out.len) {
        slice.reverse();
    }
    out
}

/// Collects any body-local keys (`LibKey::INNER` set) in `key` or the encoded generic arguments of
/// `row`, together with their outermost-first same-crate declarer chain from [`Walk::declarer`]
/// (fast-path returns empty in ~20 ns when no key is local).
pub fn local_enclosers_of(walk: &Walk<'_>, row: usize, key: ItemKey) -> LocalEnclosers {
    local_enclosers_from(
        key,
        walk.name(row),
        |r| walk.declarer(r).map(|p| (p, walk.tabled(p))),
        row,
    )
}

/// [`Walk::start`]'s answer: [`Begun`] with no borrow of the walk.
enum Began {
    Stepped(Stepped),
    Make(Pending),
}

#[cfg(test)]
mod tests {
    //! The walk over a model of a two-crate program (rule 8, each claim with its control). The
    //! model: crate `app` (`main`, `helper`, the struct `App`) and crate `lib` (`twice<T>`,
    //! `plain`, `leaf`); `main` calls `helper`, `twice::<App>` and `plain`; `twice` and `plain`
    //! call `leaf`. Five instances. An entry here is its declared rows alone ([`Toy`]).

    use super::{
        Alloc, Begun, BodyId, BodyIds, Builder, CALL_EDGES_MAGIC, CapVec, CodeBuilder, CodeClass,
        CodeKey, CodeStore, ContentId, Counts, Covariant, DeclaredList, EntryBuffer, EntryError,
        EntryForm, Fixture, Form, Grant, How, ItemKey, LIR_STUB_MAGIC, LirStubView, Make, NO_ROW,
        NameError, PlacedStep, PolyCanonicalArtifact, ProducerId, Read, ReadList, RowKind, Scratch,
        Stepped, StoreError, Symbol, Unkeyed, Verdict, Walk, WalkEdgeCache, WalkError, each_item,
        fn_symbol_of_name, instance_key, make_lir_stub_entry, record_key, static_name, static_symbol,
    };
    use crate::code_records::{MemoryStore, Settings};
    use blaze_emit::{Isa, Os};
    use blaze_toolchain::ToolchainId;
    use crate::code_records::reads::{ReadLog, ReadPlant};
    use crate::code_records::{Declared, VtableDatum};
    use blaze_code::datum::{Datum, Place};
    use blaze_typeck::PortableTys;

    use core::cell::Cell;


    const MAIN: u128 = 0xA001;
    const HELPER: u128 = 0xA002;
    const APP: u128 = 0xA0FF;
    const TWICE: u128 = 0xB001;
    const PLAIN: u128 = 0xB002;
    const LEAF: u128 = 0xB003;

    /// Each fn's callees: (fn, its one ADT argument).
    const CALLS: [(u128, &[(u128, Option<u128>)]); 5] =
        [(MAIN, &[(HELPER, None), (TWICE, Some(APP)), (PLAIN, None)]), (HELPER, &[]), (TWICE, &[(LEAF, None)]), (PLAIN, &[(LEAF, None)]), (LEAF, &[])];

    fn name_of<'a>(item: u128, arg: Option<u128>, alloc: Alloc<'a>) -> Covariant<'a, CapVec<u8>> {
        let mut out = Covariant::new(CapVec::new(), alloc);
        with alloc = alloc {
            out.extend_from_slice(&item.to_le_bytes());
            match arg {
                None => out.extend_from_slice(&0u32.to_le_bytes()),
                // One argument, one node (the ADT, no children), the argument's reference to it.
                Some(adt) => {
                    out.extend_from_slice(&1u32.to_le_bytes());
                    out.extend_from_slice(&1u32.to_le_bytes());
                    out.push(12);
                    out.extend_from_slice(&adt.to_le_bytes());
                    out.extend_from_slice(&0u32.to_le_bytes());
                    out.extend_from_slice(&0u32.to_le_bytes());
                }
            }
        }
        out
    }

    /// An entry that is its declared rows: per row the tabled fn (16), the name's length (4)
    /// and bytes.
    struct Toy;

    impl Form for Toy {
        fn declared(&self, entry: &[u8], out: &mut DeclaredList<'_>) -> Result<(), EntryError> {
            let mut at = 0;
            while at < entry.len() {
                let mut wide = [0u8; 16];
                wide.copy_from_slice(&entry[at..at + 16]);
                let len = u32::from_le_bytes([entry[at + 16], entry[at + 17], entry[at + 18], entry[at + 19]]);
                // The model's static row: its item, the length `u32::MAX`, no name.
                if len == u32::MAX {
                    out.push_static(ItemKey(u128::from_le_bytes(wide)));
                    at += 20;
                    continue;
                }
                let len = blaze_own::blaze_int::idx(len);
                out.push(ItemKey(u128::from_le_bytes(wide)), &entry[at + 20..at + 20 + len]);
                at += 20 + len;
            }
            Ok(())
        }
    }

    /// The maker: counts its calls (the model's `check_body` counter).
    struct Model<'a> {
        alloc: Alloc<'a>,
        calls: usize,
    }

    /// The model's grant: these tests drive [`Walk::one`] with no gate.
    const GRANT: Fixture = Fixture(());

    impl Make for Model<'_> {
        type Error = NameError;
        type Grant = Fixture;
        fn make(&mut self, _grant: &Fixture, tabled: ItemKey, _name: &[u8], entry: &mut EntryBuffer<'_>) -> Result<(), NameError> {
            self.calls += 1;
            let (_, callees) = CALLS.iter().find(|(f, _)| *f == tabled.0).ok_or(NameError::Tag { tag: 255, at: 0 })?;
            for &(callee, arg) in callees.iter() {
                let name = name_of(callee, arg, self.alloc);
                with alloc = entry.get().1 {
                    entry.extend_from_slice(&callee.to_le_bytes());
                    entry.extend_from_slice(&crate::must_ok(u32::try_from(name.len()), "instance name length fits u32").to_le_bytes());
                    entry.extend_from_slice(&name);
                }
            }
            Ok(())
        }

        fn make_static(&mut self, _grant: &Fixture, _item: ItemKey, _entry: &mut EntryBuffer<'_>) -> Result<(), NameError> {
            panic!("the five-instance model declares no static");
        }

        fn make_thread_local(&mut self, _grant: &Fixture, _item: ItemKey, _entry: &mut EntryBuffer<'_>) -> Result<(), NameError> {
            panic!("the five-instance model declares no thread-local");
        }
    }

    /// The statics model: `main` (crate `app`) names static `S` (crate `app`), whose value
    /// points at static `T` (crate `lib`). The maker counts its calls of each kind.
    struct StaticModel<'a> {
        fns: usize,
        statics: Covariant<'a, CapVec<ItemKey>>,
    }

    const S: u128 = 0xA0E1;
    const T: u128 = 0xB0E2;

    impl Make for StaticModel<'_> {
        type Error = NameError;
        type Grant = Fixture;
        fn make(&mut self, _grant: &Fixture, tabled: ItemKey, _name: &[u8], entry: &mut EntryBuffer<'_>) -> Result<(), NameError> {
            assert_eq!(tabled.0, MAIN, "the statics model has one fn");
            self.fns += 1;
            with alloc = entry.get().1 {
                entry.extend_from_slice(&S.to_le_bytes());
                entry.extend_from_slice(&u32::MAX.to_le_bytes());
            }
            Ok(())
        }

        fn make_static(&mut self, _grant: &Fixture, item: ItemKey, entry: &mut EntryBuffer<'_>) -> Result<(), NameError> {
            with alloc = self.statics.get().1 {
                self.statics.push(item);
            }
            if item.0 == S {
                with alloc = entry.get().1 {
                    entry.extend_from_slice(&T.to_le_bytes());
                    entry.extend_from_slice(&u32::MAX.to_le_bytes());
                }
            }
            Ok(())
        }

        fn make_thread_local(&mut self, _grant: &Fixture, _item: ItemKey, _entry: &mut EntryBuffer<'_>) -> Result<(), NameError> {
            panic!("the statics model declares no thread-local");
        }
    }

    /// The statics model's command side: each item's text version, one read of `app`'s scope.
    struct StaticIds {
        text: [(u128, u8); 3],
    }

    impl BodyIds for StaticIds {
        fn body_check(&self, item: ItemKey) -> Option<BodyId<'_>> {
            let &(_, version) = self.text.iter().find(|(k, _)| *k == item.0)?;
            let mut text = [0u8; 17];
            text[..16].copy_from_slice(&item.0.to_le_bytes());
            text[16] = version;
            Some(BodyId { key: ContentId::of("d106 test body", &text), reads: core::slice::from_ref(&STATIC_READ) })
        }

        /// Every fact of the model is unmoved: its digest is zero.
        fn today(&self, _fact: &[u8; 32]) -> Option<[u8; 32]> {
            Some([0; 32])
        }

        fn crate_fact(&self, item: ItemKey) -> Option<Read> {
            Some(Read { fact: crate_fact_name(item.0), digest: [0; 32] })
        }
    }

    /// `app`'s scope, unmoved (the one read each body of the statics model holds).
    const STATIC_READ: Read = Read { fact: [0xA0; 32], digest: [0; 32] };

    /// A static is a walk row of its own: keyed from its symbol (symbols.rs `static_symbol`),
    /// its initializer's BodyCheck key and its crate's fact; found on the second run; and an
    /// edit of its initializer makes that static's datum alone, never the code that names it
    /// (code names the static's word, not its value). Controls: an edit of `main` makes `main`
    /// alone; the static's symbol is not the fn symbol of its row name.
    /// Prints "d106 statics: first made 1+2; second found 3; S edited made S; main edited made main".
    #[test]
    fn a_static_is_a_row_keyed_from_its_initializer() {
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "the test's frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let mut store = MemoryStore::new_in(alloc);
        let producer = blaze_ids::producer::Producers::for_tests(b"d106 walk model").get::<CodeBuilder>();
        let run = |ids: &StaticIds, store: &mut MemoryStore<'_>| {
            let mut walk = Walk::new_in(alloc);
            let mut model = StaticModel { fns: 0, statics: Covariant::new(CapVec::new(), alloc) };
            let entry = name_of(MAIN, None, alloc);
            crate::must_ok(walk.run((ItemKey(MAIN), &entry), ids, store, &builder(), &producer, &mut model, &Toy, 64), "the statics model walks");
            let (statics, kinds) = with alloc = alloc {
                let mut kinds = Covariant::new(CapVec::new(), alloc);
                kinds.extend_from_iter((0..walk.len()).map(|r| (walk.kind(r), walk.symbol(r))));
                let mut statics = Covariant::new(CapVec::new(), alloc);
                statics.extend_from_iter(model.statics.iter().map(|k| k.0));
                (statics, kinds)
            };
            (walk.counts(), model.fns, statics, kinds)
        };
        let mut ids = StaticIds { text: [(MAIN, 0), (S, 0), (T, 0)] };
        let (first, fns, statics, kinds) = run(&ids, &mut store);
        assert_eq!((first.reached, first.made, fns), (3, 3, 1), "{first:?}");
        assert_eq!(statics.as_slice(), [S, T], "each static made once, in the walk's order");
        assert_eq!(kinds[1], (RowKind::Static, static_symbol(ItemKey(S))), "S's row is a static's, by its symbol");
        assert_eq!(kinds[2], (RowKind::Static, static_symbol(ItemKey(T))));
        assert_ne!(kinds[1].1, fn_symbol_of_name(&static_name(ItemKey(S))), "a static's symbol is not its row name's fn symbol");
        let (second, fns, statics, _) = run(&ids, &mut store);
        assert_eq!((second.found, second.made, fns, statics.len()), (3, 0, 0, 0), "{second:?}");
        ids.text[1].1 = 1;
        let (edited, fns, statics, _) = run(&ids, &mut store);
        assert_eq!((edited.found, edited.made, fns), (2, 1, 0), "{edited:?}");
        assert_eq!(statics.as_slice(), [S], "S's initializer edited: S's datum alone is made");
        ids.text[0].1 = 1;
        let (control, fns, statics, _) = run(&ids, &mut store);
        assert_eq!((control.found, control.made, fns, statics.len()), (2, 1, 1, 0), "main edited: main alone");
        println!("d106 statics: first made 1+2; second found 3; S edited made S; main edited made main");
    }

    /// The crate of a model item: `app`'s keys start 0xA0, `lib`'s 0xB0.
    fn crate_fact_name(item: u128) -> [u8; 32] {
        ContentId::of("d106 test crate", &[blaze_own::Int::truncate_to::<u8>(item >> 8)]).0
    }

    /// The command's side: each fn's text version, each crate's exports version, and the
    /// version of `lib`'s exports that `PLAIN`'s BodyCheck record saw (the stale case).
    struct Ids {
        /// (fn, the version of its text).
        text: [(u128, u8); 5],
        /// The exports version of `app` and of `lib`, today.
        exports: [u8; 2],
        /// Whether a body has a BodyCheck record.
        recorded: bool,
        /// The reads of every fn's record, made by `reads_of` at construction.
        reads: [[Read; 2]; 5],
    }

    fn exports_digest(version: u8) -> [u8; 32] {
        ContentId::of("d106 test exports", &[version]).0
    }

    impl Ids {
        /// Every body's record read both crates' scopes, except `helper`'s, which read `app`'s
        /// alone (its row holds that read twice: the walk takes the list as given, and the
        /// model keeps one row shape).
        fn new(exports: [u8; 2]) -> Ids {
            let app = Read { fact: crate_fact_name(MAIN), digest: exports_digest(exports[0]) };
            let lib = Read { fact: crate_fact_name(LEAF), digest: exports_digest(exports[1]) };
            let mut both = [app, lib];
            both.sort_unstable();
            Ids { text: [(MAIN, 0), (HELPER, 0), (TWICE, 0), (PLAIN, 0), (LEAF, 0)], exports, recorded: true, reads: [both, [app, app], both, both, both] }
        }

        fn row(&self, item: u128) -> Option<usize> {
            self.text.iter().position(|(f, _)| *f == item)
        }
    }

    impl BodyIds for Ids {
        fn body_check(&self, item: ItemKey) -> Option<BodyId<'_>> {
            let row = self.row(item.0)?;
            let mut text = [0u8; 17];
            text[..16].copy_from_slice(&item.0.to_le_bytes());
            text[16] = self.text[row].1;
            let reads: &[Read] = match (self.recorded, item.0 == HELPER) {
                (false, _) => &[],
                (true, true) => &self.reads[row][..1],
                (true, false) => &self.reads[row],
            };
            Some(BodyId { key: ContentId::of("d106 test body", &text), reads })
        }

        fn today(&self, fact: &[u8; 32]) -> Option<[u8; 32]> {
            if *fact == crate_fact_name(MAIN) {
                Some(exports_digest(self.exports[0]))
            } else if *fact == crate_fact_name(LEAF) {
                Some(exports_digest(self.exports[1]))
            } else {
                None
            }
        }

        fn crate_fact(&self, item: ItemKey) -> Option<Read> {
            let fact = crate_fact_name(item.0);
            self.today(&fact).map(|digest| Read { fact, digest })
        }
    }

    fn builder() -> Builder {
        Builder {
            isa: Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true },
            tier: crate::code_records::TierName::Reference,
            settings: Settings::baseline(blaze_build::OverflowChecks::On, blaze_build::Panic::Unwind),
            toolchain: ToolchainId([7; 32]),
            producer: blaze_ids::producer::Producers::for_tests(b"body ids test builder").get::<blaze_ids::producer::CodeBuilder>(),
            edition: crate::must_ok(edition::PackageEdition::of_manifest("2024"), "2024 is an edition"),
        }
    }

    /// One run of the model program over `store`: its counts and the maker's calls.
    fn run_once(ids: &Ids, store: &mut MemoryStore<'_>, alloc: blaze_own::Alloc<'_>) -> (Counts, usize) {
        let mut walk = Walk::new_in(alloc);
        let mut model = Model { alloc, calls: 0 };
        let entry = name_of(MAIN, None, alloc);
        let producer = blaze_ids::producer::Producers::for_tests(b"d106 walk model").get::<CodeBuilder>();
        crate::must_ok(walk.run((ItemKey(MAIN), &entry), ids, store, &builder(), &producer, &mut model, &Toy, 64), "the model program walks");
        (walk.counts(), model.calls)
    }

    /// The second run finds every record and makes nothing; the control (no BodyCheck records:
    /// the seam's answers dropped) makes every reached instance again over the SAME full store.
    /// Prints "d106 twice: first found 0 made 5 calls 5; second found 5 made 0 calls 0; control
    /// found 0 unkeyed 5 calls 5".
    #[test]
    fn a_second_run_finds_every_record_and_checks_no_body() {
        // The test's one allocator, made at its top: a frame, its memory from the OS.
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "the test's frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let mut store = MemoryStore::new_in(alloc);
        let ids = Ids::new([0, 0]);
        let (first, first_calls) = run_once(&ids, &mut store, alloc);
        let (second, second_calls) = run_once(&ids, &mut store, alloc);
        let mut dropped = Ids::new([0, 0]);
        dropped.recorded = false;
        let (control, control_calls) = run_once(&dropped, &mut store, alloc);
        println!(
            "d106 twice: first found {} made {} calls {}; second found {} made {} calls {}; control found {} unkeyed {} calls {}",
            first.found,
            first.made,
            first_calls,
            second.found,
            second.made,
            second_calls,
            control.found,
            control.no_record,
            control_calls
        );
        assert_eq!((first.reached, first.found, first.made, first_calls), (5, 0, 5, 5));
        assert_eq!((second.reached, second.found, second.made, second_calls), (5, 5, 0, 0));
        assert_eq!((control.reached, control.found, control.no_record, control_calls), (5, 0, 5, 5));
        assert_eq!(store.puts, 5, "the control put nothing");
    }

    /// One body's text edited between runs (`leaf`'s BodyCheck key moves; no export moves):
    /// exactly `leaf`'s one instance is made; its callers' records are found, since a caller
    /// reads its callee's head (in the crate's exports), never its body. Then `lib`'s exports
    /// move (a head edit): every body whose check read `lib`'s scope is made again (`main`,
    /// `twice`, `plain`, `leaf`) and `helper`, which read `app` alone, is found.
    /// Prints "d106 edit: body edit found 4 made 1 calls 1; head edit found 1 made 4 calls 4".
    #[test]
    fn an_edited_body_is_the_one_instance_made_again() {
        // The test's one allocator, made at its top: a frame, its memory from the OS.
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "the test's frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let mut store = MemoryStore::new_in(alloc);
        let mut ids = Ids::new([0, 0]);
        run_once(&ids, &mut store, alloc);
        ids.text[4].1 = 1;
        let (body, body_calls) = run_once(&ids, &mut store, alloc);
        let mut moved = Ids::new([0, 1]);
        moved.text[4].1 = 1;
        let (head, head_calls) = run_once(&moved, &mut store, alloc);
        println!("d106 edit: body edit found {} made {} calls {}; head edit found {} made {} calls {}", body.found, body.made, body_calls, head.found, head.made, head_calls);
        assert_eq!((body.found, body.made, body_calls), (4, 1, 1));
        assert_eq!((head.found, head.made, head_calls), (1, 4, 4));
    }

    /// A BodyCheck record whose read moved is not today's list: its instance is made, said
    /// ([`Unkeyed::Stale`] naming the fact), and NOT put; the rest are found. `plain`'s record
    /// here still holds `lib`'s old exports while the others' were made again.
    /// Prints "d106 stale: found 1 made 3 stale 1 puts +3".
    #[test]
    fn a_stale_body_check_is_made_and_never_put() {
        // The test's one allocator, made at its top: a frame, its memory from the OS.
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "the test's frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let mut store = MemoryStore::new_in(alloc);
        run_once(&Ids::new([0, 0]), &mut store, alloc);
        let before = store.puts;
        let old = Ids::new([0, 0]);
        let mut ids = Ids::new([0, 1]);
        ids.reads[3] = old.reads[3];
        let (counts, calls) = run_once(&ids, &mut store, alloc);
        println!("d106 stale: found {} made {} stale {} puts +{}", counts.found, counts.made, counts.stale, store.puts - before);
        assert_eq!((counts.found, counts.made, counts.stale, calls), (1, 3, 1, 4));
        assert_eq!(store.puts - before, 3);
    }

    /// The items of a name are listed without a ground table, and a tag the form never writes
    /// is refused by its byte.
    #[test]
    fn a_name_lists_its_items() {
        // The test's one allocator, made at its top: a frame, its memory from the OS.
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "the test's frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let mut name = name_of(TWICE, Some(APP), alloc);
        let mut items = Covariant::new(CapVec::new(), alloc);
        with alloc = alloc {
            crate::must_ok(each_item(&name, |item| items.push(item)), "a well-formed name");
        }
        assert_eq!(items.as_slice(), &[ItemKey(TWICE), ItemKey(APP)]);
        // The node's tag is at byte 24 (key 16, argument count 4, node count 4).
        name[24] = 99;
        assert_eq!(each_item(&name, |_| {}), Err(NameError::Tag { tag: 99, at: 24 }));
        name[24] = 12;
        // The argument's reference past the one node: refused, never read past.
        let last = name.len() - 4;
        name[last] = 1;
        assert_eq!(each_item(&name, |_| {}), Err(NameError::Ref { at: last }));
    }

    #[test]
    fn synthetic_name_keys_require_no_crate_fact() {
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "the test's frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let ids = Ids::new([0, 0]);
        let builder = builder();
        let producer = blaze_ids::producer::Producers::for_tests(b"synthetic name keys").get::<CodeBuilder>();
        let tabled = ItemKey(LEAF);
        let key = |name: &[u8]| instance_key(crate::symbols::fn_symbol_of_name(name), tabled, name, &ids, &builder, &producer, alloc);

        let mut items = Covariant::new(CapVec::new(), alloc);
        for synthetic in blaze_build::synthetic_item::FIXED_KEYS.iter().copied().chain([
            blaze_build::synthetic_item::witness_byval_foreign_key(0),
            blaze_build::synthetic_item::witness_byval_foreign_key(4),
            blaze_build::synthetic_item::witness_byval_foreign_key(u32::MAX),
        ]) {
            assert!(ids.crate_fact(synthetic).is_none());
            let tag = match synthetic {
                blaze_build::synthetic_item::WITNESS_LAYOUT_PRINCIPAL
                | blaze_build::synthetic_item::AUTO_ONLY_PRINCIPAL => 17,
                blaze_build::synthetic_item::OPAQUE_THIN_FOREIGN_KEY => 24,
                _ if blaze_build::synthetic_item::witness_byval_param_index(synthetic).is_some() => 24,
                _ => 13,
            };
            let mut synthetic_name = name_of(LEAF, Some(synthetic.0), alloc);
            synthetic_name[24] = tag;
            items.clear();
            with alloc = alloc {
                crate::must_ok(each_item(&synthetic_name, |item| items.push(item)), "synthetic argument name");
            }
            assert_eq!(items.as_slice(), &[ItemKey(LEAF)], "synthetic marker {synthetic:?} must not emit a crate fact");
            assert!(key(synthetic_name.as_slice()).is_some(), "could not key argument {synthetic:?}");

            let mut synthetic_head = name_of(synthetic.0, Some(LEAF), alloc);
            synthetic_head[24] = 13;
            assert!(key(synthetic_head.as_slice()).is_some(), "could not key head {synthetic:?}");
        }

        let mut real_foreign = name_of(LEAF, Some(0xC0FF), alloc);
        real_foreign[24] = 24;
        assert!(key(real_foreign.as_slice()).is_none(), "a real foreign type still requires its crate fact");

        // Encode the same layout-only bound used by witness-erased collections.
        let mut ground = PortableTys::new_in(alloc);
        let erased = crate::must_ok(ground.intern(blaze_typeck::PNode::Foreign(blaze_build::synthetic_item::witness_byval_foreign_key(0))), "intern erased witness parameter");
        let erased_args = crate::must_ok(ground.intern_list(&[erased]), "intern erased witness arguments");
        let bound = blaze_build::vtable::PolyWitnessBound {
            param_index: 0,
            principal: blaze_build::synthetic_item::WITNESS_LAYOUT_PRINCIPAL,
            args: blaze_typeck::List::EMPTY,
        };
        let witness = crate::must_ok(blaze_build::instance::witness_body_instance(tabled, erased_args, &[bound], &mut ground), "construct witness body instance");
        let mut encoded = Covariant::new(CapVec::new(), alloc);
        with alloc = alloc {
            crate::must_ok(crate::symbols::encode_instance_into(witness.item, witness.args, ground.view(), &mut encoded), "encode witness body");
        }
        assert!(key(encoded.as_slice()).is_some(), "could not key a layout-only witness body");
        let mut walk = Walk::new_in(alloc);
        let mut store = MemoryStore::new_in(alloc);
        let mut model = Model { alloc, calls: 0 };
        crate::must_ok(walk.run((tabled, encoded.as_slice()), &ids, &mut store, &builder, &producer, &mut model, &Toy, 64), "a layout-only witness body walks without a crate fact for its principal");
    }

    /// The polymorphic recursion model: `fn r<T>() { r::<(T,)>() }` (rustc: "reached the
    /// recursion limit while instantiating `r::<(((...,),),)>`"). `R` at depth `d` is named by
    /// `T` = `bool` in `d` one-tuples: in the forest, `d + 1` nodes.
    const R: u128 = 0xC001;

    /// The name of `r` at depth `depth` (symbols.rs' form, written by hand).
    fn r_name(depth: u32, out: &mut CapVec<u8>) using alloc: Alloc<'_> {
        out.extend_from_slice(&R.to_le_bytes());
        out.extend_from_slice(&1u32.to_le_bytes());
        out.extend_from_slice(&(depth + 1).to_le_bytes());
        // `bool`, no children.
        out.push(0);
        out.extend_from_slice(&0u32.to_le_bytes());
        // Each one-tuple of the node before it.
        for k in 1..=depth {
            out.push(7);
            out.extend_from_slice(&1u32.to_le_bytes());
            out.extend_from_slice(&(k - 1).to_le_bytes());
        }
        out.extend_from_slice(&depth.to_le_bytes());
    }

    #[test]
    fn recursion_depth_tracks_each_item_across_deep_chains_and_siblings() {
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "the test's frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let mut walk = Walk::new_in(alloc);
        let mut by = NO_ROW;
        // Each repeated item is 4096 declarers away. The first pair differs
        // only at bit 127, so later insertions must also split above old roots.
        for depth in 0..3u32 {
            for index in 0..4096u128 {
                let item = MAIN + (index >> 1) + ((index & 1) << 127);
                let name = name_of(item, Some(APP + u128::from(depth)), alloc);
                let before = walk.depth_nodes.len();
                let row = crate::must_ok(walk.reach::<NameError>(ItemKey(R), &name, RowKind::Instance, 16384, by), "chain");
                assert_eq!(walk.rows.depth()[row], depth);
                assert!(walk.depth_nodes.len() - before <= 129, "one leaf and at most one branch per bit");
                by = crate::must_ok(u32::try_from(row), "row index fits u32");
            }
        }
        // A second edge to the first instance cannot reparent it. Its new
        // descendants inherit the original snapshot through non-instance rows.
        let first = name_of(MAIN, Some(APP), alloc);
        assert_eq!(crate::must_ok(walk.root_from::<NameError>(blaze_own::blaze_int::idx(by), (ItemKey(R), &first), 16384), "revisit"), 0);
        assert_eq!(walk.declarer(0), None);
        let key = ItemKey(MAIN);
        let static_row = crate::must_ok(walk.reach::<NameError>(key, &static_name(key), RowKind::Static, 16384, 0), "static");
        let tls = crate::must_ok(walk.reach::<NameError>(key, &static_name(key), RowKind::ThreadLocal, 16384, crate::must_ok(u32::try_from(static_row), "static row index fits u32")), "tls");
        let sibling = name_of(MAIN, Some(LEAF), alloc);
        let row = crate::must_ok(walk.root_from::<NameError>(tls, (ItemKey(R), &sibling), 16384), "sibling");
        assert_eq!(walk.rows.depth()[row], 1);
    }

    /// The model's maker: `r` at depth `d` declares `r` at `d + 1`, while `d + 1 < stop`.
    struct RecModel<'a> {
        alloc: Alloc<'a>,
        stop: u32,
    }

    impl Make for RecModel<'_> {
        type Error = NameError;
        type Grant = Fixture;
        fn make(&mut self, _grant: &Fixture, tabled: ItemKey, name: &[u8], entry: &mut EntryBuffer<'_>) -> Result<(), NameError> {
            assert_eq!(tabled.0, R, "the recursion model has one fn");
            let depth = u32::from_le_bytes([name[20], name[21], name[22], name[23]]) - 1;
            if depth + 1 < self.stop {
                let mut callee = Covariant::new(CapVec::new(), self.alloc);
                with alloc = self.alloc {
                    r_name(depth + 1, &mut callee);
                }
                with alloc = entry.get().1 {
                    entry.extend_from_slice(&R.to_le_bytes());
                    entry.extend_from_slice(&crate::must_ok(u32::try_from(callee.len()), "recursive callee name length fits u32").to_le_bytes());
                    entry.extend_from_slice(&callee);
                }
            }
            Ok(())
        }

        fn make_static(&mut self, _grant: &Fixture, _item: ItemKey, _entry: &mut EntryBuffer<'_>) -> Result<(), NameError> {
            panic!("the recursion model declares no static");
        }

        fn make_thread_local(&mut self, _grant: &Fixture, _item: ItemKey, _entry: &mut EntryBuffer<'_>) -> Result<(), NameError> {
            panic!("the recursion model declares no thread-local");
        }
    }

    /// (c) Polymorphic recursion stops at the recursion limit with a typed error, rustc's
    /// words, the item and its declarer named: 128 by default, so `r` at depths 0..=128 are
    /// rows and depth 129 is refused (rustc's collector: a def's depth is the count of its
    /// instances above it, refused past the limit). CONTROLS: a raised limit (`#![recursion_limit
    /// = "200"]`) moves the stop to 201; a recursion that ends at depth 128 walks whole.
    #[test]
    fn polymorphic_recursion_stops_at_the_recursion_limit() {
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "the test's frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let ids = StaticIds { text: [(R, 0), (S, 0), (T, 0)] };
        let producer = model_producer();
        let walk_to = |limit: Option<u32>, stop: u32| {
            let mut store = MemoryStore::new_in(alloc);
            let mut walk = Walk::new_in(alloc);
            if let Some(limit) = limit {
                walk.set_recursion_limit(limit);
            }
            let mut model = RecModel { alloc, stop };
            let mut root = Covariant::new(CapVec::new(), alloc);
            with alloc = alloc {
                r_name(0, &mut root);
            }
            let ran = walk.run((ItemKey(R), &root), &ids, &mut store, &builder(), &producer, &mut model, &Toy, 1 << 16);
            (ran, walk.len())
        };
        let (ran, rows) = walk_to(None, u32::MAX);
        match ran {
            Err(WalkError::RecursionLimit { tabled, item, declarer, depth, limit }) => {
                assert_eq!((tabled, item, declarer, depth, limit), (ItemKey(R), ItemKey(R), Some(ItemKey(R)), 129, 128));
            }
            other => panic!("expected the recursion limit, got {other:?}"),
        }
        assert_eq!(rows, 129, "depths 0..=128 are rows");
        let shown = crate::format_covariant(alloc, format_args!("{}", WalkError::<NameError>::RecursionLimit { tabled: ItemKey(R), item: ItemKey(R), declarer: Some(ItemKey(R)), depth: 129, limit: 128 }));
        assert!(shown.starts_with("reached the recursion limit while instantiating fn 0xc001"), "{shown}");
        let (ran, rows) = walk_to(Some(200), u32::MAX);
        assert!(matches!(ran, Err(WalkError::RecursionLimit { depth: 201, limit: 200, .. })), "control: the crate's limit is the one read: {ran:?}");
        assert_eq!(rows, 201);
        let (ran, rows) = walk_to(None, 129);
        assert!(ran.is_ok(), "control: a recursion that ends at depth 128 walks whole: {ran:?}");
        assert_eq!(rows, 129);
        println!("names: r::<(T,)> recursion refused at depth 129 of limit 128, 201 of 200; ends at 128 whole");
    }

    fn model_producer() -> ProducerId<CodeBuilder> {
        blaze_ids::producer::Producers::for_tests(b"d106 walk model").get::<CodeBuilder>()
    }

    /// The rows not yet done, last first: the order the lazy tests ask in.
    fn last_waiting(walk: &Walk<'_>) -> Option<usize> {
        (0..walk.len()).rev().find(|&row| walk.how(row) == How::Waiting)
    }

    /// D124: one step for `main` alone makes `main` once and reaches its three callees as rows
    /// with nothing done for them: `helper`, `twice::<App>` and `plain` are `Waiting`, the maker
    /// was called once, the store holds one entry, and `leaf` (only their callee) is not in the
    /// table at all. The control is `root` alone: a row, no maker call, no put.
    #[test]
    fn one_step_makes_its_row_and_nothing_ahead() {
        // The test's one allocator, made at its top: a frame, its memory from the OS.
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "the test's frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let mut store = MemoryStore::new_in(alloc);
        let ids = Ids::new([0, 0]);
        let builder = builder();
        let producer = model_producer();
        let mut model = Model { alloc, calls: 0 };
        let entry = name_of(MAIN, None, alloc);
        let mut walk = Walk::new_in(alloc);
        let mut scratch = Scratch::new_in(alloc);
        let root = crate::must_ok(walk.root::<NameError>((ItemKey(MAIN), &entry), 64), "main is reached");
        assert_eq!((root, walk.len(), walk.how(root), model.calls, store.puts), (0, 1, How::Waiting, 0, 0), "a root is a row and nothing else");
        let one = crate::must_ok(walk.one(root, &ids, &mut store, &builder, &producer, &mut model, &GRANT, &Toy, 64, &mut scratch), "main is made");
        let declared = crate::must_ok(<[u32; 3]>::try_from(one.declared), "main declares three instances");
        let Stepped::Made(key) = one.stepped else { panic!("main was not made under a key: {:?}", one.stepped) };
        assert_eq!(walk.key(root), Some(key));
        assert_eq!(walk.how(root), How::Done(Stepped::Made(key)), "the row holds what the step answered");
        assert_eq!(declared.map(|row| walk.tabled(blaze_own::blaze_int::idx(row)).0), [HELPER, TWICE, PLAIN], "the entry's order");
        let twice = name_of(TWICE, Some(APP), alloc);
        assert_eq!(walk.name(blaze_own::blaze_int::idx(declared[1])), twice.as_slice(), "the second is twice::<App>");
        assert!(declared.iter().all(|&row| walk.how(blaze_own::blaze_int::idx(row)) == How::Waiting && walk.key(blaze_own::blaze_int::idx(row)).is_none()));
        assert_eq!((walk.len(), model.calls, store.puts, store.len()), (4, 1, 1, 1));
        let leaf = name_of(LEAF, None, alloc);
        assert_eq!(walk.row_of(&fn_symbol_of_name(&leaf)), None, "leaf is not reached: nothing walked ahead");
        assert_eq!(walk.row_of(&fn_symbol_of_name(&twice)), Some(blaze_own::blaze_int::idx(declared[1])));
    }

    /// D194's seam (rule 78): the walk driven apart, as the code pool drives it (every waiting
    /// row begun before any is finished, each make run apart from the walk by its own maker,
    /// the makes handed back last first), equals `Walk::one` in walk order: the same rows,
    /// each with the same `How` and key, the same declared rows in the entry's order, the same
    /// entry bytes in the store under each key, and as many makes. Keyed (every body has its
    /// record) and unkeyed (none has: each make is its own task, nothing put). Controls: a row
    /// being made is not begun again (`Making`); a pending handed to a walk that did not begin
    /// it is refused (`NotBegun`), never finished there.
    /// Prints "split_steps_equal_one: keyed 5 rows 5 makes; unkeyed 5 rows 5 makes".
    #[test]
    fn split_steps_equal_one() {
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "the test's frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let builder = builder();
        let producer = model_producer();
        let entry = name_of(MAIN, None, alloc);
        let mut printed = Covariant::new(blaze_own::cap::String::new(), alloc);
        for recorded in [true, false] {
            let mut ids = Ids::new([0, 0]);
            ids.recorded = recorded;

            let mut serial_store = MemoryStore::new_in(alloc);
            let mut serial_model = Model { alloc, calls: 0 };
            let mut serial = Walk::new_in(alloc);
            crate::must_ok(serial.run((ItemKey(MAIN), &entry), &ids, &mut serial_store, &builder, &producer, &mut serial_model, &Toy, 64), "the serial walk");

            let mut split_store = MemoryStore::new_in(alloc);
            let mut split_model = Model { alloc, calls: 0 };
            let mut split = Walk::new_in(alloc);
            let mut scratch = Scratch::new_in(alloc);
            crate::must_ok(split.root::<NameError>((ItemKey(MAIN), &entry), 64), "main is reached");
            loop {
                let mut wave = Covariant::new(CapVec::new(), alloc);
                for row in 0..split.len() {
                    if split.how(row) != How::Waiting {
                        continue;
                    }
                    let begun = crate::must_ok(split.begin(row, &ids, &mut split_store, &builder, &producer, &mut split_model, &Toy, 64, &mut scratch), "begun");
                    let pending = match begun {
                        Begun::Stepped(_) => continue,
                        Begun::Make(pending) => pending,
                    };
                    assert_eq!(split.how(row), How::Making);
                    let mut made = EntryBuffer::new(CapVec::new(), alloc);
                    crate::must_ok(pending.order().make(&mut split_model, &GRANT, split.name(row), &mut made), "made apart from the walk");
                    with alloc = alloc {
                        wave.push((pending, made));
                    }
                }
                let Some((first, _)) = wave.first() else { break };
                let again = split.begin(first.row(), &ids, &mut split_store, &builder, &producer, &mut split_model, &Toy, 64, &mut scratch);
                assert!(matches!(again, Err(WalkError::Making { .. })), "control: a row being made is begun again: {again:?}");
                while let Some((pending, made)) = wave.pop() {
                    crate::must_ok(split.finish::<NameError>(pending, &made, &ids, &mut split_store, &Toy, 64, &mut scratch), "finished");
                }
            }

            assert_eq!((split.len(), split_model.calls, split_store.puts), (serial.len(), serial_model.calls, serial_store.puts));
            let declared = |walk: &Walk<'_>, row: usize| {
                with alloc = alloc {
                    let mut out = Covariant::new(CapVec::new(), alloc);
                    out.extend_from_iter(walk.declared(row).iter().map(|&c| walk.symbol(blaze_own::blaze_int::idx(c))));
                    out
                }
            };
            for row in 0..serial.len() {
                let other = crate::must_some(split.row_of(&serial.symbol(row)), "the split walk reached every row the serial one did");
                assert_eq!(split.how(other), serial.how(row), "row {row}");
                assert_eq!(declared(&split, other).as_slice(), declared(&serial, row).as_slice(), "row {row}: the entry's order");
                match serial.key(row) {
                    Some(key) => assert_eq!(crate::must_ok(split_store.get(key), "read"), crate::must_ok(serial_store.get(key), "read"), "row {row}: one entry under one key"),
                    None => assert!(!recorded, "row {row}: a keyed model made an unkeyed row"),
                }
            }

            // Control: a pending of another walk's row is refused here, and this walk is
            // unchanged by it.
            let mut stranger = Walk::new_in(alloc);
            crate::must_ok(stranger.root::<NameError>((ItemKey(MAIN), &entry), 64), "main is reached");
            let mut empty = MemoryStore::new_in(alloc);
            let Begun::Make(foreign) = crate::must_ok(stranger.begin(0, &ids, &mut empty, &builder, &producer, &mut split_model, &Toy, 64, &mut scratch), "begun") else {
                panic!("an empty store found main");
            };
            let before = split.how(0);
            let refused = split.finish::<NameError>(foreign, &[], &ids, &mut split_store, &Toy, 64, &mut scratch).map(|one| one.stepped);
            assert!(matches!(refused, Err(WalkError::NotBegun { tabled: ItemKey(MAIN) })), "control: {refused:?}");
            assert_eq!(split.how(0), before);
            with alloc = alloc {
                crate::guarded::format_into(
                    &mut printed,
                    format_args!("{} {} rows {} makes; ", if recorded { "keyed" } else { "unkeyed" }, split.len(), split_model.calls),
                );
            }
        }
        println!("split_steps_equal_one: {}", printed.trim_end_matches("; "));
    }

    #[test]
    fn canonical_publication_failure_leaves_the_row_retryable() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let shared = heap.shared();
        let ids = Ids::new([0, 0]);
        let builder = builder();
        let producer = model_producer();
        let mut store = MemoryStore::new_in(alloc);
        let mut model = Model { alloc, calls: 0 };
        let mut walk = Walk::new_in(alloc);
        let mut scratch = Scratch::new_in(alloc);
        let entry = name_of(MAIN, None, alloc);
        let row = crate::must_ok(walk.root::<NameError>((ItemKey(MAIN), &entry), 64), "main is reached");
        let poly_key = CodeKey(ContentId::of("walk test", b"poly pointer"));
        let rejected = b"first canonical entry";
        let rejected_key = crate::code_records::content_key(rejected);
        crate::must_ok(store.put(CodeClass::Program, rejected_key, b"different bytes"), "plant a content collision");

        for bytes in [rejected.as_slice(), b"second canonical entry".as_slice()] {
            let Begun::Make(pending) = crate::must_ok(walk.begin(row, &ids, &mut store, &builder, &producer, &mut model, &Toy, 64, &mut scratch), "row started") else {
                panic!("a failed canonical publication must not expose an instance cache hit");
            };
            let instance_key = crate::must_some(pending.key(), "a keyed row");
            let mut made = EntryBuffer::new(CapVec::new(), alloc);
            crate::must_ok(pending.order().make(&mut model, &GRANT, walk.name(row), &mut made), "make the row");
            let artifact = PolyCanonicalArtifact::Publish {
                key: poly_key,
                bytes: crate::front2::program::lazy::shared::shared_bytes(bytes, shared),
            };
            let result = walk.finish_with_poly::<NameError>(pending, made.as_slice(), Some(&artifact), &ids, &mut store, &Toy, 64, &mut scratch);
            if bytes == rejected {
                assert!(matches!(result, Err(WalkError::Store(StoreError::TwoValues { key })) if key == rejected_key));
                assert_eq!(walk.how(row), How::Waiting);
                assert_eq!(crate::must_ok(store.pointed(instance_key), "read instance pointer"), None);
                assert_eq!(crate::must_ok(store.pointed(poly_key), "read canonical pointer"), None);
            } else {
                let one = crate::must_ok(result, "the retried row finishes");
                assert!(matches!(one.stepped, Stepped::Made(_)));
                assert_eq!(crate::must_ok(store.pointed(poly_key), "read canonical pointer"), Some(crate::code_records::content_key(bytes)));
            }
        }
        assert_eq!(model.calls, 2);
    }

    /// Asking the rows one at a time in another order, from two roots (`plain` first, then
    /// `main`; then always the last waiting row) ends with the table `run` from `main` makes:
    /// the same five symbols, each with the same tabled fn, name, key and how, each declaring
    /// the same symbols in the same order, the same maker calls, and a store with the same
    /// entries under the same keys. Row numbers differ (`plain` is row 0 here), and `main`'s
    /// step names `plain` as an old row.
    #[test]
    fn rows_asked_in_any_order_end_where_run_ends() {
        // The test's one allocator, made at its top: a frame, its memory from the OS.
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "the test's frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let ids = Ids::new([0, 0]);
        let builder = builder();
        let producer = model_producer();
        let main = name_of(MAIN, None, alloc);
        let plain = name_of(PLAIN, None, alloc);

        let mut eager_store = MemoryStore::new_in(alloc);
        let mut eager_model = Model { alloc, calls: 0 };
        let mut eager = Walk::new_in(alloc);
        crate::must_ok(eager.run((ItemKey(MAIN), &main), &ids, &mut eager_store, &builder, &producer, &mut eager_model, &Toy, 64), "the model program walks");

        let mut lazy_store = MemoryStore::new_in(alloc);
        let mut lazy_model = Model { alloc, calls: 0 };
        let mut lazy = Walk::new_in(alloc);
        let mut scratch = Scratch::new_in(alloc);
        assert_eq!(crate::must_ok(lazy.root::<NameError>((ItemKey(PLAIN), &plain), 64), "plain is reached"), 0);
        let main_row = crate::must_ok(lazy.root::<NameError>((ItemKey(MAIN), &main), 64), "main is reached");
        assert_eq!(main_row, 1);
        let one = crate::must_ok(lazy.one(main_row, &ids, &mut lazy_store, &builder, &producer, &mut lazy_model, &GRANT, &Toy, 64, &mut scratch), "main is made");
        assert_eq!(one.declared[2], 0, "main's step names plain's old row");
        let mut asked = 1;
        while let Some(row) = last_waiting(&lazy) {
            crate::must_ok(lazy.one(row, &ids, &mut lazy_store, &builder, &producer, &mut lazy_model, &GRANT, &Toy, 64, &mut scratch), "the row is done");
            asked += 1;
            assert!(asked <= 5, "five instances take five steps");
        }
        assert_eq!(asked, 5);
        assert_eq!((lazy.len(), lazy_model.calls), (eager.len(), eager_model.calls));
        assert_eq!(lazy.counts(), eager.counts());
        for row in 0..eager.len() {
            let symbol = eager.symbol(row);
            let other = crate::must_some(lazy.row_of(&symbol), "every instance run reached is reached");
            assert_eq!((lazy.tabled(other), lazy.name(other), lazy.key(other), lazy.how(other)), (eager.tabled(row), eager.name(row), eager.key(row), eager.how(row)));
            let eager_declared = eager.declared(row).iter().map(|&r| eager.symbol(blaze_own::blaze_int::idx(r)));
            let lazy_declared = lazy.declared(other).iter().map(|&r| lazy.symbol(blaze_own::blaze_int::idx(r)));
            assert!(eager_declared.eq(lazy_declared), "the same callees in the same order");
            let key = crate::must_some(eager.key(row), "every model instance is keyed");
            assert_eq!(crate::must_ok(lazy_store.get(key), "a memory store reads"), crate::must_ok(eager_store.get(key), "a memory store reads"));
        }
        assert_eq!((lazy_store.len(), lazy_store.puts), (eager_store.len(), eager_store.puts));
    }

    /// A step asked twice is one maker call and one put: the second answers the same how, key
    /// and declared rows, touches neither the maker nor the store, and leaves no made bytes in
    /// the scratch (it made nothing).
    #[test]
    fn a_row_asked_twice_is_made_once() {
        // The test's one allocator, made at its top: a frame, its memory from the OS.
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "the test's frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let mut store = MemoryStore::new_in(alloc);
        let ids = Ids::new([0, 0]);
        let builder = builder();
        let producer = model_producer();
        let mut model = Model { alloc, calls: 0 };
        let entry = name_of(MAIN, None, alloc);
        let mut walk = Walk::new_in(alloc);
        let mut scratch = Scratch::new_in(alloc);
        let root = crate::must_ok(walk.root::<NameError>((ItemKey(MAIN), &entry), 64), "main is reached");
        let first = crate::must_ok(walk.one(root, &ids, &mut store, &builder, &producer, &mut model, &GRANT, &Toy, 64, &mut scratch), "main is made");
        let first = (first.stepped, crate::must_ok(<[u32; 3]>::try_from(first.declared), "three callees"));
        let second = crate::must_ok(walk.one(root, &ids, &mut store, &builder, &producer, &mut model, &GRANT, &Toy, 64, &mut scratch), "main is held");
        let second = (second.stepped, crate::must_ok(<[u32; 3]>::try_from(second.declared), "three callees"));
        assert_eq!(first, second);
        assert_eq!((model.calls, store.puts, walk.len()), (1, 1, 4));
        assert!(scratch.made().is_empty(), "the second step made nothing");
        // A second root call for the same instance is its row, not a new one.
        assert_eq!(crate::must_ok(walk.root::<NameError>((ItemKey(MAIN), &entry), 64), "main is reached"), root);
    }

    /// Over a store that already holds every entry (a `run` before), asking each row one at a
    /// time makes nothing: every step is `Found`, the maker is never called, nothing is put,
    /// and the scratch holds no made bytes after any step.
    #[test]
    fn rows_over_a_full_store_make_nothing() {
        // The test's one allocator, made at its top: a frame, its memory from the OS.
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "the test's frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let mut store = MemoryStore::new_in(alloc);
        let ids = Ids::new([0, 0]);
        let (filled, _) = run_once(&ids, &mut store, alloc);
        assert_eq!((filled.made, store.puts), (5, 5));
        let builder = builder();
        let producer = model_producer();
        let mut model = Model { alloc, calls: 0 };
        let entry = name_of(MAIN, None, alloc);
        let mut walk = Walk::new_in(alloc);
        let mut scratch = Scratch::new_in(alloc);
        crate::must_ok(walk.root::<NameError>((ItemKey(MAIN), &entry), 64), "main is reached");
        let mut asked = 0;
        while let Some(row) = last_waiting(&walk) {
            let one = crate::must_ok(walk.one(row, &ids, &mut store, &builder, &producer, &mut model, &GRANT, &Toy, 64, &mut scratch), "the row is found");
            assert!(matches!(one.stepped, Stepped::Found(_)), "a row over a full store was not found: {:?}", one.stepped);
            assert!(scratch.made().is_empty(), "a found row makes no bytes");
            asked += 1;
            assert!(asked <= 5, "five instances take five steps");
        }
        assert_eq!((asked, walk.len(), walk.counts().found, model.calls, store.puts), (5, 5, 5, 0, 5));
    }

    /// An instance without a key (no BodyCheck record) is made and not put, and its entry is
    /// readable from the scratch: the bytes equal what the maker makes for `main`, and the
    /// store holds nothing. The control, keyed over another store: the scratch's bytes are the
    /// entry the store now holds under the row's key.
    #[test]
    fn an_unkeyed_instance_is_served_from_the_scratch() {
        // The test's one allocator, made at its top: a frame, its memory from the OS.
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "the test's frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let builder = builder();
        let producer = model_producer();
        let entry = name_of(MAIN, None, alloc);
        let mut expected = EntryBuffer::new(CapVec::new(), alloc);
        crate::must_ok(Model { alloc, calls: 0 }.make(&Fixture(()), ItemKey(MAIN), &entry, &mut expected), "main's entry");
        assert!(!expected.is_empty(), "main's entry declares its callees");

        let mut dropped = Ids::new([0, 0]);
        dropped.recorded = false;
        let mut store = MemoryStore::new_in(alloc);
        let mut model = Model { alloc, calls: 0 };
        let mut walk = Walk::new_in(alloc);
        let mut scratch = Scratch::new_in(alloc);
        let root = crate::must_ok(walk.root::<NameError>((ItemKey(MAIN), &entry), 64), "main is reached");
        let one = crate::must_ok(walk.one(root, &dropped, &mut store, &builder, &producer, &mut model, &GRANT, &Toy, 64, &mut scratch), "main is made");
        assert_eq!((one.stepped, one.stepped.key(), one.declared.len()), (Stepped::Unkeyed(Unkeyed::NoRecord), None, 3));
        assert_eq!(scratch.made(), expected.as_slice());
        assert_eq!((store.len(), store.puts, model.calls), (0, 0, 1));

        let ids = Ids::new([0, 0]);
        let mut keyed_store = MemoryStore::new_in(alloc);
        let mut keyed = Walk::new_in(alloc);
        let root = crate::must_ok(keyed.root::<NameError>((ItemKey(MAIN), &entry), 64), "main is reached");
        let one = crate::must_ok(keyed.one(root, &ids, &mut keyed_store, &builder, &producer, &mut model, &GRANT, &Toy, 64, &mut scratch), "main is made");
        let Stepped::Made(key) = one.stepped else { panic!("main was not made under a key: {:?}", one.stepped) };
        assert_eq!(crate::must_ok(keyed_store.get(key), "a memory store reads"), Some(scratch.made()));
        assert_eq!(scratch.made(), expected.as_slice());
    }

    /// A toolchain fn whose compiled entry declares a program item (e.g. `alloc::alloc::alloc`
    /// calling a workspace crate's `#[global_allocator]` `__rust_alloc` shim) must be stored
    /// under `CodeClass::Program` rather than `CodeClass::Toolchain`, while a toolchain fn whose
    /// declared callees are all toolchain items stays `CodeClass::Toolchain`.
    #[test]
    fn toolchain_fn_declaring_program_item_is_classified_as_program() {
        struct RecordingStore<'a> {
            inner: MemoryStore<'a>,
            put_classes: Covariant<'a, CapVec<(CodeKey, CodeClass)>>,
            point_classes: Covariant<'a, CapVec<(CodeKey, CodeClass)>>,
        }
        impl CodeStore for RecordingStore<'_> {
            fn get(&self, key: CodeKey) -> Result<Option<&[u8]>, StoreError> {
                self.inner.get(key)
            }
            fn put(&mut self, class: CodeClass, key: CodeKey, entry: &[u8]) -> Result<(), StoreError> {
                with alloc = self.put_classes.get().1 {
                    self.put_classes.push((key, class));
                }
                self.inner.put(class, key, entry)
            }
            fn pointed(&self, key: CodeKey) -> Result<Option<CodeKey>, StoreError> {
                self.inner.pointed(key)
            }
            fn point(&mut self, class: CodeClass, key: CodeKey, content: CodeKey) -> Result<(), StoreError> {
                with alloc = self.point_classes.get().1 {
                    self.point_classes.push((key, class));
                }
                self.inner.point(class, key, content)
            }
        }
        struct ClassIds {
            inner: Ids,
            toolchain_prefix: u128,
        }
        impl BodyIds for ClassIds {
            fn body_check(&self, item: ItemKey) -> Option<BodyId<'_>> {
                self.inner.body_check(item)
            }
            fn today(&self, fact: &[u8; 32]) -> Option<[u8; 32]> {
                self.inner.today(fact)
            }
            fn crate_fact(&self, item: ItemKey) -> Option<Read> {
                self.inner.crate_fact(item)
            }
            fn class(&self, item: ItemKey) -> CodeClass {
                if (item.0 >> 8) == self.toolchain_prefix { CodeClass::Toolchain } else { CodeClass::Program }
            }
        }

        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "the test's frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let builder = builder();
        let producer = model_producer();

        // Case 1: `MAIN` (0xA001) is Toolchain, `HELPER` (0xA002) is Toolchain, `PLAIN` (0xB002)
        // is Program; `MAIN` declares `PLAIN`, so `MAIN` must be downgraded to `CodeClass::Program`.
        let ids_mixed = ClassIds { inner: Ids::new([0, 0]), toolchain_prefix: 0xA0 };
        let entry = name_of(MAIN, None, alloc);
        let mut store = RecordingStore {
            inner: MemoryStore::new_in(alloc),
            put_classes: Covariant::new(CapVec::new(), alloc),
            point_classes: Covariant::new(CapVec::new(), alloc),
        };
        let mut model = Model { alloc, calls: 0 };
        let mut walk = Walk::new_in(alloc);
        let mut scratch = Scratch::new_in(alloc);
        let root = crate::must_ok(walk.root::<NameError>((ItemKey(MAIN), &entry), 64), "main reached");
        crate::must_ok(walk.one(root, &ids_mixed, &mut store, &builder, &producer, &mut model, &GRANT, &Toy, 64, &mut scratch), "main made");
        assert_eq!(store.put_classes.len(), 1);
        assert_eq!(store.put_classes[0].1, CodeClass::Program, "toolchain fn declaring program callee must be Program");
        assert_eq!(store.point_classes[0].1, CodeClass::Program, "pointer class must match Program");

        // Control: `PLAIN` (0xB002) and `LEAF` (0xB003) are both Toolchain; `PLAIN` declares only
        // `LEAF`, so `PLAIN` stays `CodeClass::Toolchain`.
        let ids_tool = ClassIds { inner: Ids::new([0, 0]), toolchain_prefix: 0xB0 };
        let plain_name = name_of(PLAIN, None, alloc);
        let mut tool_store = RecordingStore {
            inner: MemoryStore::new_in(alloc),
            put_classes: Covariant::new(CapVec::new(), alloc),
            point_classes: Covariant::new(CapVec::new(), alloc),
        };
        let mut walk_tool = Walk::new_in(alloc);
        let plain_root = crate::must_ok(walk_tool.root::<NameError>((ItemKey(PLAIN), &plain_name), 64), "plain reached");
        let Begun::Make(pending) = crate::must_ok(walk_tool.begin(plain_root, &ids_tool, &mut tool_store, &builder, &producer, &mut model, &Toy, 64, &mut scratch), "plain begun")
        else {
            panic!("empty store found plain");
        };
        let mut made = EntryBuffer::new(CapVec::new(), alloc);
        crate::must_ok(pending.order().make(&mut model, &GRANT, &plain_name, &mut made), "plain made");
        crate::must_ok(walk_tool.finish::<NameError>(pending, &made, &ids_tool, &mut tool_store, &Toy, 64, &mut scratch), "plain finished");
        assert_eq!(tool_store.put_classes.len(), 1);
        assert_eq!(tool_store.put_classes[0].1, CodeClass::Toolchain, "pure toolchain fn stays Toolchain");
        assert_eq!(tool_store.point_classes[0].1, CodeClass::Toolchain, "pure toolchain pointer stays Toolchain");
    }

    #[test]
    fn blzlrs01_lir_stub_round_trip_canonicalization_and_entry_form_dispatch() {

        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        // 1. Empty stub round-trips cleanly and dispatches via `EntryForm`.
        let empty_reads = ReadList::empty(alloc);
        let empty_bytes = crate::must_ok(make_lir_stub_entry(&mut [], &[], &[], &mut [], &mut [], &empty_reads, alloc), "encode empty BLZLRS01");
        assert!(empty_bytes.starts_with(LIR_STUB_MAGIC));
        let empty_view = crate::must_ok(LirStubView::read(empty_bytes.as_slice()), "decode empty BLZLRS01");
        assert_eq!(
            (
                empty_view.declared_count(),
                empty_view.direct_calls_count(),
                empty_view.vtables_count(),
                empty_view.reads_count(),
            ),
            (0, 0, 0, 0)
        );
        let mut form_out = DeclaredList::new_in(alloc);
        crate::must_ok(EntryForm.declared(empty_bytes.as_slice(), &mut form_out), "EntryForm::declared empty");
        assert!(form_out.is_empty());
        assert_eq!(crate::must_ok(EntryForm.reads(empty_bytes.as_slice()), "EntryForm::reads empty"), 0);

        // 2. Populated stub with unsorted/duplicate inputs canonicalizes and round-trips losslessly.
        let mut vt_datum_a = Datum::new_in(Place::ReadOnly, 8, alloc);
        with alloc = alloc { vt_datum_a.bytes.extend_from_slice(&[1, 2, 3, 4, 5, 6, 7, 8]); }
        let mut vt_bytes_a = crate::guarded::OwnedVec::new_in(alloc);
        crate::must_ok(vt_datum_a.seal(), "seal vt_a").encode(&mut (&mut *vt_bytes_a, alloc));

        let mut vt_datum_b = Datum::new_in(Place::ReadOnly, 8, alloc);
        with alloc = alloc { vt_datum_b.bytes.extend_from_slice(&[9, 8, 7, 6, 5, 4, 3, 2]); }
        let mut vt_bytes_b = crate::guarded::OwnedVec::new_in(alloc);
        crate::must_ok(vt_datum_b.seal(), "seal vt_b").encode(&mut (&mut *vt_bytes_b, alloc));

        let mut declared = [
            Declared { tabled: ItemKey(0x20), name: b"beta" },
            Declared { tabled: ItemKey(0x10), name: b"alpha" },
            Declared { tabled: ItemKey(0x10), name: b"alpha" },
        ];

        let statics = [ItemKey(0x300), ItemKey(0x100), ItemKey(0x300)];
        let tls = [ItemKey(0x400), ItemKey(0x200), ItemKey(0x200)];

        let sym_b = [0xBB; 32];
        let sym_a = [0xAA; 32];
        let mut direct_calls = [
            sym_b,
            sym_a,
            sym_b,
        ];

        let vt_sym_b = Symbol([0x22; 32]);
        let vt_sym_a = Symbol([0x11; 32]);
        let mut vtables = [
            VtableDatum { symbol: vt_sym_b, datum: vt_bytes_b.as_slice() },
            VtableDatum { symbol: vt_sym_a, datum: vt_bytes_a.as_slice() },
            VtableDatum { symbol: vt_sym_a, datum: vt_bytes_a.as_slice() },
        ];

        let log = ReadLog::new(ReadPlant::None, alloc);
        log.ask_foreign_fn(ItemKey(0x99), Some("puts"));
        log.ask_foreign_static(ItemKey(0x88), None);
        let mut ground = PortableTys::new_in(alloc);
        let read_list = crate::must_ok(log.seal(&mut ground, alloc), "seal read list");

        let stub = crate::must_ok(make_lir_stub_entry(
            &mut declared,
            &statics,
            &tls,
            &mut direct_calls,
            &mut vtables,
            &read_list,
            alloc,
        ), "encode populated BLZLRS01");

        let view = crate::must_ok(LirStubView::read(stub.as_slice()), "decode populated BLZLRS01");
        assert_eq!(view.declared_count(), 2);
        assert_eq!(view.direct_calls_count(), 2);
        assert_eq!(view.vtables_count(), 2);
        assert_eq!(view.reads_count(), 2);

        with alloc = alloc {
            let mut got_decl = Covariant::new(CapVec::new(), alloc);
            crate::must_ok(view.each_declared(|d| { got_decl.push((d.tabled, d.name)); Ok(()) }, |e| e), "each_declared");
            assert_eq!(got_decl.as_slice(), &[(ItemKey(0x10), &b"alpha"[..]), (ItemKey(0x20), &b"beta"[..])]);

            let mut got_statics = Covariant::new(CapVec::new(), alloc);
            view.each_static(|k| got_statics.push(k));
            assert_eq!(got_statics.as_slice(), &[ItemKey(0x100), ItemKey(0x300)]);

            let mut got_tls = Covariant::new(CapVec::new(), alloc);
            view.each_thread_local(|k| got_tls.push(k));
            assert_eq!(got_tls.as_slice(), &[ItemKey(0x200), ItemKey(0x400)]);

            let mut got_calls = Covariant::new(CapVec::new(), alloc);
            view.each_direct_call(|s| got_calls.push(s));
            assert_eq!(got_calls.as_slice(), &[sym_a, sym_b]);

            let mut got_vts = Covariant::new(CapVec::new(), alloc);
            crate::must_ok(view.each_vtable_bytes(|s, b| { got_vts.push((s, b)); Ok(()) }, |e| e), "each_vtable_bytes");
            assert_eq!(got_vts.as_slice(), &[(vt_sym_a, vt_bytes_a.as_slice()), (vt_sym_b, vt_bytes_b.as_slice())]);

            assert!(view.reads().map(|row| crate::must_ok(row, "read row")).eq(read_list.rows()));
        }

        // `EntryForm` dispatch extracts declared, statics, tls, and reads identically.
        form_out.clear();
        crate::must_ok(EntryForm.declared(stub.as_slice(), &mut form_out), "EntryForm::declared");
        assert_eq!(form_out.len(), 2);
        assert_eq!(form_out.row(0), (ItemKey(0x10), &b"alpha"[..]));
        assert_eq!(form_out.row(1), (ItemKey(0x20), &b"beta"[..]));
        assert_eq!(form_out.statics(), &[ItemKey(0x100), ItemKey(0x300)]);
        assert_eq!(form_out.thread_locals(), &[ItemKey(0x200), ItemKey(0x400)]);
        assert_eq!(crate::must_ok(EntryForm.reads(stub.as_slice()), "EntryForm::reads"), 2);

        // 3. Corruption, truncation, trailing bytes, and bad magic/form are refused (Rule 3).
        assert_eq!(LirStubView::read(&stub[..stub.len() - 1]).err(), Some(EntryError::Truncated { what: "LIR stub read-list answer" }));
        with alloc = alloc {
            let mut with_trailing = Covariant::new(CapVec::from_slice(stub.as_slice()), alloc);
            with_trailing.push(0);
            assert_eq!(LirStubView::read(with_trailing.as_slice()).err(), Some(EntryError::Trailing));
            let mut bad_magic = Covariant::new(CapVec::from_slice(stub.as_slice()), alloc);
            bad_magic[0] ^= 0xFF;
            assert_eq!(LirStubView::read(bad_magic.as_slice()).err(), Some(EntryError::Magic));
            let mut bad_form = Covariant::new(CapVec::from_slice(stub.as_slice()), alloc);
            bad_form[8] = bad_form[8].wrapping_add(1);
            assert!(matches!(LirStubView::read(bad_form.as_slice()).err(), Some(EntryError::Form { .. })));
        }
    }

    struct CountingStore<'a> {
        inner: MemoryStore<'a>,
        gets: Cell<usize>,
    }
    impl CodeStore for CountingStore<'_> {
        fn get(&self, key: CodeKey) -> Result<Option<&[u8]>, StoreError> {
            self.gets.set(self.gets.get() + 1);
            self.inner.get(key)
        }
        fn put(&mut self, class: CodeClass, key: CodeKey, bytes: &[u8]) -> Result<(), StoreError> {
            self.inner.put(class, key, bytes)
        }
        fn pointed(&self, key: CodeKey) -> Result<Option<CodeKey>, StoreError> {
            self.inner.pointed(key)
        }
        fn point(&mut self, class: CodeClass, key: CodeKey, content: CodeKey) -> Result<(), StoreError> {
            self.inner.point(class, key, content)
        }
    }

    struct VerifyingToy {
        declared_calls: Cell<usize>,
    }
    impl Form for VerifyingToy {
        fn declared(&self, entry: &[u8], out: &mut DeclaredList<'_>) -> Result<(), EntryError> {
            self.declared_calls.set(self.declared_calls.get() + 1);
            Toy.declared(entry, out)
        }
        fn reads(&self, _entry: &[u8]) -> Result<u32, EntryError> {
            Ok(1)
        }
    }

    struct VerifyingModel<'a> {
        inner: Model<'a>,
        verify_calls: usize,
    }
    impl Make for VerifyingModel<'_> {
        type Error = NameError;
        type Grant = Fixture;
        fn take_poly_artifact(&mut self) -> Option<PolyCanonicalArtifact> {
            self.inner.take_poly_artifact()
        }
        fn set_checked_body_digest(&mut self, digest: Option<ContentId>) {
            self.inner.set_checked_body_digest(digest);
        }
        fn make(&mut self, grant: &Fixture, tabled: ItemKey, name: &[u8], entry: &mut EntryBuffer<'_>) -> Result<(), NameError> {
            self.inner.make(grant, tabled, name, entry)
        }
        fn make_static(&mut self, grant: &Fixture, item: ItemKey, entry: &mut EntryBuffer<'_>) -> Result<(), NameError> {
            self.inner.make_static(grant, item, entry)
        }
        fn make_thread_local(&mut self, grant: &Fixture, item: ItemKey, entry: &mut EntryBuffer<'_>) -> Result<(), NameError> {
            self.inner.make_thread_local(grant, item, entry)
        }
        fn verify(&mut self, _tabled: ItemKey, _name: &[u8], _entry: &[u8]) -> Result<Option<Verdict>, NameError> {
            self.verify_calls += 1;
            Ok(Some(Verdict::Holds))
        }
    }

    #[test]
    fn walk_edge_cache_expands_unchanged_rows_without_decoding_or_verify_and_round_trips() {

        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let producer = blaze_ids::producer::Producers::for_tests(b"d106 walk edge cache").get::<CodeBuilder>();
        let bld = builder();

        // 1. Canonical sort/dedup + encode/decode round-trip + corruption rejection.
        let mut raw_cache = WalkEdgeCache::new_in(alloc);
        let sym_a = Symbol([0x11; 32]);
        let dig_a = [0xAA; 32];
        let vt_b = Symbol([0x99; 32]);
        let vt_a = Symbol([0x22; 32]);
        assert!(
            crate::must_ok(raw_cache.insert(
                    sym_a,
                    dig_a,
                    &[(ItemKey(2), b"beta"), (ItemKey(1), b"alpha"), (ItemKey(1), b"alpha")],
                    &[ItemKey(30), ItemKey(10), ItemKey(30)],
                    &[vt_b, vt_a, vt_b],
                    &[ItemKey(40), ItemKey(20), ItemKey(20)],
                    alloc,
                ), "insert edges")
        );
        // Duplicate (symbol, content_digest) is a no-op (content-addressed immutability).
        assert!(
            !crate::must_ok(raw_cache.insert(sym_a, dig_a, &[], &[], &[], &[], alloc), "duplicate insert")
        );
        let encoded = crate::must_ok(raw_cache.encode(alloc), "encode BLZCEG01");
        assert!(encoded.starts_with(CALL_EDGES_MAGIC));
        let decoded = crate::must_ok(WalkEdgeCache::decode(encoded.as_slice(), alloc), "decode BLZCEG01");
        assert_eq!(decoded.len(), 1);
        let edges = crate::must_some(decoded.get(sym_a, dig_a), "cached edges present");
        assert_eq!(edges.callees_len(), 2);
        assert_eq!(edges.callee(0), Some((ItemKey(1), &b"alpha"[..])));
        assert_eq!(edges.callee(1), Some((ItemKey(2), &b"beta"[..])));
        assert_eq!(edges.statics(), &[ItemKey(10), ItemKey(30)]);
        assert_eq!(edges.vtables(), &[vt_a, vt_b]);
        assert_eq!(edges.thread_locals(), &[ItemKey(20), ItemKey(40)]);
        assert_eq!(edges.degree(), 8);

        // Corruption / truncation / trailing refusal (Rule 3).
        assert_eq!(WalkEdgeCache::decode(&encoded[..encoded.len() - 1], alloc).err(), Some(EntryError::Truncated { what: "BLZCEG01 thread-locals" }));
        with alloc = alloc {
            let mut trailing = Covariant::new(CapVec::from_slice(encoded.as_slice()), alloc);
            trailing.push(0);
            assert_eq!(WalkEdgeCache::decode(trailing.as_slice(), alloc).err(), Some(EntryError::Trailing));
            let mut bad_magic = Covariant::new(CapVec::from_slice(encoded.as_slice()), alloc);
            bad_magic[0] ^= 0xFF;
            assert_eq!(WalkEdgeCache::decode(bad_magic.as_slice(), alloc).err(), Some(EntryError::Magic));
        }

        // 2. End-to-end incremental walk proving zero `store.get`, zero `Form::declared`, and zero
        //    `Make::verify_keyed` on cached rows, and single-row rebuild on 1-body edit!

        let mut store = CountingStore { inner: MemoryStore::new_in(alloc), gets: Cell::new(0) };
        let mut ids = Ids::new([0, 0]);
        let entry = name_of(MAIN, None, alloc);

        // Cold run: make all 5 instances and record their canonical outgoing edges.
        let mut edge_cache = WalkEdgeCache::new_in(alloc);
        {
            let mut walk = Walk::new_in(alloc);
            let mut model = VerifyingModel { inner: Model { alloc, calls: 0 }, verify_calls: 0 };
            let form = VerifyingToy { declared_calls: Cell::new(0) };
            let mut scratch = Scratch::new_in(alloc);
            let mut made = EntryBuffer::new(CapVec::new(), alloc);
            let mut at = crate::must_ok(walk.root::<NameError>((ItemKey(MAIN), &entry), 64), "root");
            while at < walk.len() {
                if walk.how(at) == How::Waiting {
                    match crate::must_ok(walk.begin_from_cached_edges(at, &ids, &mut store, &bld, &producer, &mut model, &form, &edge_cache, 64, &mut scratch), "cold begin")
                    {
                        Begun::Stepped(_) => {}
                        Begun::Make(pending) => {
                            made.clear();
                            crate::must_ok(pending.order().make(&mut model, &GRANT, walk.name(at), &mut made), "make");
                            crate::must_ok(walk.finish::<NameError>(pending, &made, &ids, &mut store, &form, 64, &mut scratch), "finish");
                        }
                    }
                    crate::must_ok(walk.record_edges(at, &[], &mut edge_cache, alloc), "record edges");
                }
                at += 1;
            }
            assert_eq!((walk.len(), model.inner.calls, walk.edge_cache_hits()), (5, 5, 0));
            assert_eq!(edge_cache.len(), 5);
        }

        // Round-trip the cache through `BLZCEG01` bytes before warm walk.
        let cache_bytes = crate::must_ok(edge_cache.encode(alloc), "encode walk edge cache");
        let reloaded_cache = crate::must_ok(WalkEdgeCache::decode(cache_bytes.as_slice(), alloc), "decode walk edge cache");

        // Warm walk: 0 store.get, 0 Form::declared, 0 verify_keyed, 0 make calls, 5 edge_cache_hits!
        store.gets.set(0);
        {
            let mut walk = Walk::new_in(alloc);
            let mut model = VerifyingModel { inner: Model { alloc, calls: 0 }, verify_calls: 0 };
            let form = VerifyingToy { declared_calls: Cell::new(0) };
            let mut scratch = Scratch::new_in(alloc);
            let mut at = crate::must_ok(walk.root::<NameError>((ItemKey(MAIN), &entry), 64), "root");
            while at < walk.len() {
                if walk.how(at) == How::Waiting {
                    let Begun::Stepped(one) = crate::must_ok(walk.begin_from_cached_edges(at, &ids, &mut store, &bld, &producer, &mut model, &form, &reloaded_cache, 64, &mut scratch), "warm begin")
                    else {
                        panic!("warm walk must hit WalkEdgeCache for every row");
                    };
                    assert!(matches!(one.stepped, Stepped::Found(_)));
                }
                at += 1;
            }
            assert_eq!(walk.len(), 5, "all 5 instances reached from WalkEdgeCache");
            assert_eq!(walk.edge_cache_hits(), 5);
            assert_eq!(store.gets.get(), 0, "zero CodeStore::get calls on edge-cache hits");
            assert_eq!(form.declared_calls.get(), 0, "zero Form::declared decoding on edge-cache hits");
            assert_eq!(model.verify_calls, 0, "zero Make::verify_keyed calls on edge-cache hits");
            assert_eq!(model.inner.calls, 0, "zero Make::make calls on warm walk");
        }

        // 1-body edit (`LEAF` edited): 4 unchanged rows expand from `WalkEdgeCache`, ONLY `LEAF` builds!
        ids.text[4].1 = 1;
        store.gets.set(0);
        {
            let mut walk = Walk::new_in(alloc);
            let mut model = VerifyingModel { inner: Model { alloc, calls: 0 }, verify_calls: 0 };
            let form = VerifyingToy { declared_calls: Cell::new(0) };
            let mut scratch = Scratch::new_in(alloc);
            let mut made = EntryBuffer::new(CapVec::new(), alloc);
            let mut at = crate::must_ok(walk.root::<NameError>((ItemKey(MAIN), &entry), 64), "root");
            while at < walk.len() {
                if walk.how(at) == How::Waiting {
                    match crate::must_ok(walk.begin_from_cached_edges(at, &ids, &mut store, &bld, &producer, &mut model, &form, &reloaded_cache, 64, &mut scratch), "edit begin")
                    {
                        Begun::Stepped(_) => {}
                        Begun::Make(pending) => {
                            made.clear();
                            crate::must_ok(pending.order().make(&mut model, &GRANT, walk.name(at), &mut made), "make edited leaf");
                            crate::must_ok(walk.finish::<NameError>(pending, &made, &ids, &mut store, &form, 64, &mut scratch), "finish edited leaf");
                        }
                    }
                }
                at += 1;
            }
            assert_eq!(walk.len(), 5);
            assert_eq!(walk.edge_cache_hits(), 4, "4 unchanged rows must expand straight from WalkEdgeCache");
            assert_eq!(model.inner.calls, 1, "only edited LEAF must rebuild");
            assert_eq!(model.verify_calls, 0, "zero verify_keyed calls on unchanged rows");
        }
    }

    /// Causal regression test (rule 23) for `Walk::step_placed` on an evicted CAS content key:
    ///
    /// 1. Cold run populates `store` and records `MAIN`'s verified content key.
    /// 2. Control: with the entry present, `step_placed` returns `PlacedStep::Stepped(Found(_))`
    ///    with `placed_evictions() == 0` and expands `MAIN`'s callees.
    /// 3. Eviction: simulating disk-cap GC removing `MAIN`'s content key from `store`,
    ///    `step_placed` returns `Ok(PlacedStep::Evicted { key })` (never wedging with
    ///    `Err(StoreError::Failed)`), increments `placed_evictions() == 1`, and leaves row 0 in
    ///    `How::Waiting`.
    /// 4. Recovery: recomputing row 0 via `Walk::one` restores the missing entry into `store`,
    ///    expands all callees, completes the entire 5-instance walk cleanly, and a subsequent
    ///    `step_placed` hits the restored entry with `placed_evictions() == 0`.
    #[test]
    fn step_placed_recovers_from_evicted_content_key_by_recomputing() {
        struct EvictableStore<'a> {
            inner: MemoryStore<'a>,
            evicted: Option<CodeKey>,
        }
        impl CodeStore for EvictableStore<'_> {
            fn get(&self, key: CodeKey) -> Result<Option<&[u8]>, StoreError> {
                if self.evicted == Some(key) {
                    return Ok(None);
                }
                self.inner.get(key)
            }
            fn put(&mut self, class: CodeClass, key: CodeKey, bytes: &[u8]) -> Result<(), StoreError> {
                if self.evicted == Some(key) {
                    self.evicted = None;
                }
                self.inner.put(class, key, bytes)
            }
            fn pointed(&self, key: CodeKey) -> Result<Option<CodeKey>, StoreError> {
                let target = self.inner.pointed(key)?;
                if target.is_some() && target == self.evicted {
                    return Ok(None);
                }
                Ok(target)
            }
            fn point(&mut self, class: CodeClass, key: CodeKey, content: CodeKey) -> Result<(), StoreError> {
                if self.evicted == Some(content) {
                    self.evicted = None;
                }
                self.inner.point(class, key, content)
            }
        }

        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let producer = blaze_ids::producer::Producers::for_tests(b"step_placed eviction recovery").get::<CodeBuilder>();
        let bld = builder();
        let ids = Ids::new([0, 0]);
        let entry = name_of(MAIN, None, alloc);

        let mut store = EvictableStore { inner: MemoryStore::new_in(alloc), evicted: None };

        // 1. Cold run populates `store` and captures `MAIN`'s verified content key.
        let main_content_key = {
            let mut walk = Walk::new_in(alloc);
            let mut model = Model { alloc, calls: 0 };
            crate::must_ok(walk.run((ItemKey(MAIN), &entry), &ids, &mut store, &bld, &producer, &mut model, &Toy, 64), "cold walk");
            assert_eq!(walk.len(), 5);
            crate::must_some(walk.key(0), "MAIN has a verified content key")
        };

        // 2. Control: with `main_content_key` present, `step_placed` expands `MAIN`'s callees.
        {
            let mut walk = Walk::new_in(alloc);
            let mut scratch = Scratch::new_in(alloc);
            let root = crate::must_ok(walk.root::<NameError>((ItemKey(MAIN), &entry), 64), "root");
            let outcome = crate::must_ok(walk.step_placed::<NameError>(root, main_content_key, &store, &Toy, 64, &mut scratch), "step_placed hit");
            assert_eq!(outcome, PlacedStep::Stepped(Stepped::Found(main_content_key)));
            assert_eq!(walk.placed_evictions(), 0);
            assert!(walk.len() > 1, "step_placed expands MAIN's declared callees");
        }

        // 3. Evict `main_content_key` from `store` (simulating disk-cap GC).
        store.evicted = Some(main_content_key);
        {
            let mut walk = Walk::new_in(alloc);
            let mut model = Model { alloc, calls: 0 };
            let mut scratch = Scratch::new_in(alloc);
            let root = crate::must_ok(walk.root::<NameError>((ItemKey(MAIN), &entry), 64), "root");
            let outcome = crate::must_ok(walk.step_placed::<NameError>(root, main_content_key, &store, &Toy, 64, &mut scratch), "evicted placed key must NOT abort with WalkError::Store");
            assert_eq!(outcome, PlacedStep::Evicted { key: main_content_key });
            assert_eq!(walk.placed_evictions(), 1, "eviction counter must be incremented");
            assert_eq!(walk.how(root), How::Waiting, "evicted row stays Waiting for clean recomputation");

            // 4. Self-heal by recomputing row 0 via `Walk::one`, then finish the walk cleanly!
            let stepped = crate::must_ok(walk.one(root, &ids, &mut store, &bld, &producer, &mut model, &GRANT, &Toy, 64, &mut scratch), "recompute evicted placed row")
                .stepped;
            assert_eq!(stepped, Stepped::Made(main_content_key));
            assert_eq!(model.calls, 1, "only the evicted row recomputed");
            assert!(walk.len() > 1, "recomputed row expands callees");
            let mut at = 1usize;
            while at < walk.len() {
                if walk.how(at) == How::Waiting {
                    crate::must_ok(walk.one(at, &ids, &mut store, &bld, &producer, &mut model, &GRANT, &Toy, 64, &mut scratch), "finish remaining cached rows");
                }
                at += 1;
            }
            assert_eq!(walk.len(), 5, "entire walk completes cleanly after self-healing");
            assert_eq!(model.calls, 1, "all 4 non-evicted callees remained cache hits");
        }

        // 5. Next run: `main_content_key` is restored in `store`, so `step_placed` hits again!
        {
            let mut walk = Walk::new_in(alloc);
            let mut scratch = Scratch::new_in(alloc);
            let root = crate::must_ok(walk.root::<NameError>((ItemKey(MAIN), &entry), 64), "root");
            let outcome = crate::must_ok(walk.step_placed::<NameError>(root, main_content_key, &store, &Toy, 64, &mut scratch), "step_placed hits restored key");
            assert_eq!(outcome, PlacedStep::Stepped(Stepped::Found(main_content_key)));
            assert_eq!(walk.placed_evictions(), 0);
        }
    }

    #[test]
    fn record_key_distinguishes_package_edition() {
        let sym = Symbol([0x3au8; 32]);
        let body = BodyId { key: ContentId([0x4bu8; 32]), reads: &[] };
        let producer = blaze_ids::producer::Producers::for_tests(b"edition key test").get::<CodeBuilder>();
        let mut b2021 = builder();
        b2021.edition = crate::must_ok(edition::PackageEdition::of_manifest("2021"), "2021 is an edition");
        let mut b2024 = builder();
        b2024.edition = crate::must_ok(edition::PackageEdition::of_manifest("2024"), "2024 is an edition");
        let k2021 = record_key(sym, &body, &[], &b2021, &producer);
        let k2024 = record_key(sym, &body, &[], &b2024, &producer);
        assert_ne!(k2021, k2024, "changing package edition must move body_ids::record_key");
        assert_eq!(k2024, record_key(sym, &body, &[], &b2024, &producer), "identical inputs must produce identical keys");
    }
}
