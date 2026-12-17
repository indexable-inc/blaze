//! Dependency BZAIR01 writeback and cached LIR capture, inlining, and Tier-1 emission.

use core::alloc::Allocator;
use core::sync::atomic::{AtomicUsize, Ordering};

use blaze_build::l1_tile::L1TileArena;
use blaze_code::record::{Symbol as CodeSymbol, TrapSource};
use blaze_core::{SharedMap, SharedSet, lock::Lock};
use blaze_tier::record::read as read_record;
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_hash::cap::{Map as CapMap, Set as CapSet};
use crate::guarded::{Guarded, Scratch, dedup_sorted, guard};
use blaze_ladder::body_ids::{DeclaredList, Grant};
use blaze_ladder::code_records::{
    Callee, CodeClass, CodeKey, EncodedRecord, ForeignStatic, InstanceNames, emit_code_record_for_machine,
};
use blaze_ladder::front2::builtins_shim::Routines;
use blaze_ladder::run::make_one::export_lto::{
    ExportLtoMachine, LtoProducerId, built_lir_cache_key, prepare_built_lir_in_place,
};
use blaze_ladder::run::make_one::{
    BuiltCallee, BuiltLir, Maker, RecordsProgram, Typing,
};
use blaze_lir::body::{Bodies, BodyId, DatumId, Target};
use blaze_lir::func::{RefId, RefKind};
use blaze_lir::inline::{InlinePolicy, NoWeights, inline_guided_with_cache};
use blaze_lir::summary::FnSummary;
use blaze_lir::{Op, View};
use blaze_mem::ArenaLocal;
use blaze_own::{Alloc, Arc, CachePadded, Headed, SharedAlloc, Vec};
use blaze_typeck::ItemKey;
use bstd::mem::Frame;

use crate::store::StoreSnapshot;

pub(crate) use blaze_ladder::run::make_one::export_lto::BUILT_LIR_CACHE_MAGIC;

/// Shared inputs to the pre-LTO and Tier-1 LIR cache key.
#[derive(Clone, Copy)]
pub(crate) struct LirKeyCtx<'a> {
    pub(crate) producer_digest: LtoProducerId,
    pub(crate) machine: ExportLtoMachine,
    pub(crate) symbol: CodeSymbol,
    pub(crate) body_key: [u8; 32],
    pub(crate) reads: &'a [blaze_ladder::body_ids::Read],
}

impl<'a> LirKeyCtx<'a> {
    #[inline]
    pub(crate) fn from_body(
        producer_digest: LtoProducerId,
        machine: ExportLtoMachine,
        symbol: CodeSymbol,
        body: blaze_ladder::body_ids::BodyId<'a>,
    ) -> Self {
        Self { producer_digest, machine, symbol, body_key: body.key.0, reads: body.reads }
    }

    /// Export supplies the stored entry's content key, runtime supplies the base code key.
    #[inline]
    pub(crate) fn key_for(&self, content_key: CodeKey) -> [u8; 32] {
        built_lir_cache_key(
            self.producer_digest,
            self.machine,
            self.symbol,
            content_key.0.0,
            self.body_key,
            self.reads,
        )
    }
}

/// Maximum distinct items tracked by the dependency AIR writeback claim set.
pub(crate) const MAX_DEP_AIR_ATTEMPTED: usize = 131_072;

/// Virtual reservation for the serial run maker's reusable LIR capture frame.
pub(crate) const LIR_SCRATCH_FRAME_RESERVE: usize = 8 << 30;

/// Committed-byte trim threshold for worker scratch frames reused across functions (Rule 18).
pub(crate) const SCRATCH_TRIM_ABOVE: usize = 32 << 20;
pub(crate) const SCRATCH_TRIM_KEEP: usize = 4 << 20;

/// Resets `frame` and trims committed backing pages above [`SCRATCH_TRIM_ABOVE`] back to
/// [`SCRATCH_TRIM_KEEP`] so transient peak allocations never linger across jobs (Rule 18).
#[inline]
pub(crate) fn reset_and_trim_scratch(frame: &mut Frame) {
    frame.reset();
    if frame.committed() > SCRATCH_TRIM_ABOVE {
        frame.trim(SCRATCH_TRIM_KEEP);
    }
}

/// Serial capture uses a reserved frame. Pool workers lend the same hot
/// slab to capture and optimization, releasing spills between stages.
pub(crate) trait LirScratch: Headed {
    fn recycle(&mut self);
}

impl LirScratch for Frame {
    fn recycle(&mut self) {
        reset_and_trim_scratch(self);
    }
}

impl LirScratch for L1TileArena {
    fn recycle(&mut self) {
        self.reset();
    }
}

#[derive(Clone, Copy)]
enum Ignore {
    SnapshotProbe,
    InvalidAirRecord,
    OptionalInline,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Self::SnapshotProbe => "dependency-air-snapshot: read-only snapshot lookup failed during writeback",
            Self::InvalidAirRecord => "dependency-air-record: published body failed BZAIR01 verification",
            Self::OptionalInline => "tier1-inline: splice failed, emit the verified original body",
        }
    }
}

/// Newly encoded `BZAIR01` Stage A record for a `core`/`std`/dependency item, produced on
/// a parallel worker off the coordinator thread for batched post-walk CAS persistence.
pub(crate) struct DepBodyIrRecord {
    pub key: blaze_cas::Key,
    pub class: CodeClass,
    pub bytes: Vec<u8, SharedAlloc<'static>>,
}

/// Atomically reserves `delta` units from `counter` without exceeding `limit` (Rule 18).
#[inline]
fn try_reserve_budget(counter: &AtomicUsize, delta: usize, limit: usize) -> bool {
    counter
        .fetch_update(Ordering::AcqRel, Ordering::Acquire, |cur| {
            let next = cur.checked_add(delta)?;
            (next <= limit).then_some(next)
        })
        .is_ok()
}

/// Per-build encoding claims for dependency and toolchain AIR records.
pub(crate) struct DepBodyIrPool {
    attempted: SharedSet<ItemKey, SharedAlloc<'static>>,
    attempted_count: CachePadded<AtomicUsize>,
}

impl DepBodyIrPool {
    pub(crate) fn new_in(shared: SharedAlloc<'static>) -> Self {
        Self {
            attempted: SharedSet::new_in("blaze code_pool: dep AIR writeback", shared),
            attempted_count: CachePadded::new(AtomicUsize::new(0)),
        }
    }

    fn try_claim(&self, item: ItemKey) -> bool {
        let pinned = self.attempted.pin();
        if pinned.contains(&item)
            || !try_reserve_budget(&self.attempted_count, 1, MAX_DEP_AIR_ATTEMPTED)
        {
            return false;
        }
        if pinned.insert(item) {
            true
        } else {
            self.attempted_count.fetch_sub(1, Ordering::AcqRel);
            false
        }
    }

    /// Keep a dependency's Stage A record. Existing program records are returned for
    /// rooting. Claim an absent record before lowering it into shared output storage.
    pub(crate) fn keep(
        &self,
        ids: crate::run_ids::IdsLookup<'_>,
        snapshot: &StoreSnapshot,
        tabled: ItemKey,
        encode: impl FnOnce() -> Option<Vec<u8, SharedAlloc<'static>>>,
    ) -> Option<DepBodyIrWriteback> {
        let (key, class) = ids.dep_body_ir_key(tabled)?;
        if !self.try_claim(tabled) {
            return None;
        }
        match snapshot.get(blaze_drive::Key(key.0)) {
            Ok(Some(bytes)) => {
                let check = blaze_drive::Name::new(blaze_drive::Kind::BodyCheck, key.0);
                if let Err(why) = crate::engine_body_record::open_stage_a(check, key, bytes) {
                    bstd::error::ignored(why, Ignore::InvalidAirRecord);
                    return None;
                }
                matches!(class, CodeClass::Program).then_some(DepBodyIrWriteback::Root(key))
            }
            Ok(None) => {
                let bytes = encode()?;
                Some(DepBodyIrWriteback::Put(DepBodyIrRecord { key, class, bytes }))
            }
            Err(why) => {
                bstd::error::ignored(why, Ignore::SnapshotProbe);
                None
            }
        }
    }
}

pub(crate) enum DepBodyIrWriteback {
    Root(blaze_cas::Key),
    Put(DepBodyIrRecord),
}

// ---------------------------------------------------------------------------
// Canonical `BLZLIR03` codec, capture, and Tier-1 opt emission
// ---------------------------------------------------------------------------

/// Encodes a verified, libm-prepared [`BuiltLir`] and its reached `declared` instances into the
/// canonical 16-byte-aligned `BLZLIR03` wire format via the one home in `blaze_ladder::export_lto`
/// (Rule 11, Rule 30). The ladder encoder grows the caller's allocator-generic output
/// directly so the worker can reuse its capacity across jobs.
pub(crate) fn encode_built_lir_in<A: Allocator, B: Allocator>(
    built: &BuiltLir<A>,
    declared: &DeclaredList<'_>,
    scratch: Alloc<'_>,
    out: &mut Vec<u8, B>,
) -> Option<()> {
    blaze_ladder::run::make_one::export_lto::encode_built_lir_with_declared_into(
        built,
        declared.len(),
        |i| declared.row(i),
        scratch,
        out,
    )
}

/// Decodes a 16-byte-aligned `BLZLIR03` cached LIR payload directly into a worker's bump
/// `Alloc<'a>` via the one home in `blaze_ladder::export_lto` (Rule 11, Rule 30).
pub(crate) fn decode_built_lir_in<'a>(bytes: &[u8], alloc: Alloc<'a>) -> Option<BuiltLir<Alloc<'a>>> {
    blaze_ladder::run::make_one::export_lto::decode_built_lir_body_in(bytes, alloc)
}

/// Lowers `(tabled, name)` through `maker` into a verified, libm-prepared `BLZLIR03` payload
/// inside `scratch_frame` (reset after use), writing the encoded bytes into `out`.
///
/// Rejects `NORETURN` functions and any lowering/verification failure cleanly (`false`).
pub(crate) fn capture_built_lir_in<'n, G, T, B: Allocator>(
    maker: &mut Maker<'n, G, T>,
    grant: &G,
    tabled: ItemKey,
    name: &[u8],
    machine: ExportLtoMachine,
    scratch_frame: &mut impl LirScratch,
    out: &mut Vec<u8, B>,
) -> bool
where
    G: Grant,
    T: Typing<RecordsProgram<'n>>,
{
    let ok = {
        let scratch = Alloc::of(&*scratch_frame);
        let mut declared = DeclaredList::new_in(scratch);
        match maker.build_lir_with_scratch(grant, tabled, name, Some(&mut declared), scratch, Some(scratch)) {
            Ok(mut built) => {
                let is_noreturn =
                    (built.func.view().head.attrs & blaze_lir::func::FnAttrs::NORETURN) != 0;
                if is_noreturn
                    || prepare_built_lir_in_place(&mut built, machine, scratch).is_err()
                    || blaze_lir::verify::verify_in(built.func.view(), scratch).is_err()
                {
                    false
                } else {
                    encode_built_lir_in(&built, &declared, scratch, out).is_some()
                        && !out.is_empty()
                }
            }
            Err(_) => false,
        }
    };
    scratch_frame.recycle();
    ok
}

/// Maximum total raw `BLZLIR03` bytes retained in [`BlzlirBodyCache`] for Tier-1 opt
/// cross-function inlining within one run (Rule 18).
pub(crate) const MAX_BLZLIR_BODY_CACHE_BYTES: usize = 32 << 20;

/// Maximum distinct callee symbols cached in [`BlzlirBodyCache`] (Rule 18).
pub(crate) const MAX_BLZLIR_BODY_CACHE_ENTRIES: usize = 8_192;

/// Maximum size of one callee `BLZLIR03` payload accepted into [`BlzlirBodyCache`] (Rule 18):
/// larger functions exceed [`TIER1_INLINE_POLICY`]'s `max_callee_insts` anyway.
pub(crate) const MAX_BLZLIR_CALLEE_BYTES: usize = 256 << 10;

/// Maximum distinct transitively reachable callees decoded into a worker's scratch frame during
/// one Tier-1 opt compile (Rule 18).
const MAX_TIER1_CALLEES_PER_FN: usize = 64;

/// Bounded Tier-1 opt cross-function inlining policy (`bstr`/`regex-automata`/`memchr` wrappers).
pub(crate) const TIER1_INLINE_POLICY: InlinePolicy = InlinePolicy {
    cost_threshold: 45,
    max_callee_insts: 128,
    hot_multiplier: 4,
    hot_weight_threshold: 10,
    max_depth: 4,
    max_growth: 512,
    allow_external_refs: true,
    allow_loops: true,
};

/// Immutable, zero-copy shared `BLZLIR03` payload entry inside [`BlzlirBodyCache`].
#[derive(Clone)]
pub(crate) struct CachedBlzlirEntry {
    /// BLAKE3 digest of `bytes` (contributes to Rule 21 opt cache keys when spliced).
    pub digest: [u8; 32],
    /// Immutable shared `BLZLIR03` wire bytes (`Arc::clone` only; zero duplicate deep-clones).
    pub bytes: Arc<Vec<u8, SharedAlloc<'static>>, SharedAlloc<'static>>,
}

/// Thread-safe, bounded, lock-free-read `BLZLIR03` body cache backed by [`SharedMap`]
/// (`blaze_reclaim` epoch reads with borrowed payloads during Tier-1 decoding) for Tier-1 opt
/// cross-function `inline_guided_with_cache` (Rules 11, 12, 18, 21, 25, 86).
pub(crate) struct BlzlirBodyCache {
    /// One cache per live run, shared by the cached-only and full JIT pools.
    pub(super) admission: Arc<super::sched::TierBudget, SharedAlloc<'static>>,
    entries: SharedMap<[u8; 32], CachedBlzlirEntry, SharedAlloc<'static>>,
    /// Serialize each symbol's budget check and publication without locking readers.
    writers: [CachePadded<Lock<()>>; 64],
    entry_count: CachePadded<AtomicUsize>,
    total_bytes: CachePadded<AtomicUsize>,
    max_bytes: usize,
    max_entries: usize,
    shared: SharedAlloc<'static>,
}

impl BlzlirBodyCache {
    pub(crate) fn new_in(shared: SharedAlloc<'static>) -> Self {
        Self::with_limits_in(MAX_BLZLIR_BODY_CACHE_BYTES, MAX_BLZLIR_BODY_CACHE_ENTRIES, shared)
    }

    pub(crate) fn with_limits_in(
        max_bytes: usize,
        max_entries: usize,
        shared: SharedAlloc<'static>,
    ) -> Self {
        Self {
            admission: Arc::new_in(super::sched::TierBudget::default(), shared),
            entries: SharedMap::new_in("blaze code_pool: tier1 blzlir body cache", shared),
            writers: core::array::from_fn(|_| {
                CachePadded::new(Lock::new("blaze code_pool: tier1 body admission", ()))
            }),
            entry_count: CachePadded::new(AtomicUsize::new(0)),
            total_bytes: CachePadded::new(AtomicUsize::new(0)),
            max_bytes,
            max_entries,
            shared,
        }
    }

    /// Inserts or refreshes immutable `BLZLIR03` bytes for `symbol`, enforcing explicit byte and
    /// entry caps (Rule 18). Returns `true` when the cache was updated.
    pub(crate) fn insert(&self, symbol: CodeSymbol, blzlir_bytes: &[u8]) -> bool {
        let new_len = blzlir_bytes.len();
        if new_len > MAX_BLZLIR_CALLEE_BYTES || !blzlir_bytes.starts_with(BUILT_LIR_CACHE_MAGIC) {
            return false;
        }
        let digest = blaze_blake3::hash(blzlir_bytes);
        // This probe only avoids copying a payload we can already reject.
        if let Some(existing) = self.entries.pin().get(&symbol.0) {
            if existing.digest == digest {
                return false;
            }
        } else if self.entry_count.load(Ordering::Relaxed) >= self.max_entries
            || self.total_bytes.load(Ordering::Relaxed).saturating_add(new_len) > self.max_bytes
        {
            return false;
        }
        // Allocate payload outside the shard writer lock (Rule 12).
        let mut copy = Vec::with_capacity_in(new_len, self.shared);
        copy.extend_from_slice(blzlir_bytes);
        let entry = CachedBlzlirEntry { digest, bytes: Arc::new_in(copy, self.shared) };

        let [prefix, ..] = symbol.0;
        let Some(writer) = self.writers.get(usize::from(prefix) % self.writers.len()) else {
            return false;
        };
        let _guard = writer.lock();
        let pinned = self.entries.pin();
        let current = pinned.get(&symbol.0);
        if current.is_some_and(|old| old.digest == digest) {
            return false;
        }
        if current.is_none() && !try_reserve_budget(&self.entry_count, 1, self.max_entries) {
            return false;
        }

        // Charge growth before publication and release shrinkage only afterwards,
        // so other shards never spend bytes still occupied by this entry.
        let prev_len = current.map_or(0, |old| old.bytes.len());
        let extra = new_len.saturating_sub(prev_len);
        if extra > 0 && !try_reserve_budget(&self.total_bytes, extra, self.max_bytes) {
            if current.is_none() {
                self.entry_count.fetch_sub(1, Ordering::AcqRel);
            }
            return false;
        }
        let _previous = pinned.insert(symbol.0, entry);
        if prev_len > new_len {
            self.total_bytes.fetch_sub(prev_len - new_len, Ordering::AcqRel);
        }
        true
    }

    /// Owned lookup for OSR, which keeps the payload after releasing the map pin.
    pub(crate) fn get(&self, symbol: CodeSymbol) -> Option<CachedBlzlirEntry> {
        let pinned = self.entries.pin();
        pinned.get(&symbol.0).cloned()
    }

    #[inline]
    pub(crate) fn contains(&self, symbol: CodeSymbol) -> bool {
        self.entries.pin().contains_key(&symbol.0)
    }

    #[cfg(test)]
    pub(crate) fn len(&self) -> usize {
        self.entry_count.load(Ordering::Acquire)
    }

    #[cfg(test)]
    pub(crate) fn total_bytes(&self) -> usize {
        self.total_bytes.load(Ordering::Acquire)
    }
}

const _: fn() = || {
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<DepBodyIrPool>();
    assert_send_sync::<BlzlirBodyCache>();
};

/// Fast O(1)-skip scan of a 16-byte-aligned `BLZLIR03` payload's `funcs` section (without
/// decoding `Func` or allocating!) to discover up to `limit` direct `BuiltCallee::Symbol` targets.
pub(crate) fn scan_blzlir_direct_callees(
    blzlir_bytes: &[u8],
    limit: usize,
    out: &mut blaze_own::cap::Vec<CodeSymbol>,
) using alloc: Alloc<'_> {
    if limit == 0 {
        return;
    }
    let Ok(view) = blaze_ladder::run::make_one::export_lto::BuiltLirView::open(blzlir_bytes) else {
        return;
    };
    view.scan_direct_callees(limit, |sym| out.push(sym));
}

/// Output of Tier-1 opt compilation with cross-function [`BlzlirBodyCache`] inlining.
#[derive(Clone, Copy)]
pub(crate) struct CompiledOpt<'t> {
    pub record_id: [u8; 32],
    pub code_bytes: &'t [u8],
    /// Deterministic sorted `(callee_symbol, blzlir_digest)` pairs for every callee spliced into
    /// this function by `inline_guided_with_cache` (Rule 21 cache-key inputs).
    pub inlined_callees: &'t [([u8; 32], [u8; 32])],
}

struct DecodedBlzlirCallee<'a> {
    sym: CodeSymbol,
    digest: [u8; 32],
    built: BuiltLir<Alloc<'a>>,
}

/// Frame-scoped, read-only [`Bodies`] provider over decoded `BLZLIR03` callees from
/// [`BlzlirBodyCache`] for Tier-1 opt `inline_guided_with_cache` (Rules 11, 18, 25).
struct BlzlirBodies<'r, 'a> {
    root_id: BodyId,
    root: &'r BuiltLir<Alloc<'a>>,
    callees: Scratch<'a, DecodedBlzlirCallee<'a>>,
    by_id: Guarded<'a, CapMap<BodyId, usize>>,
}

impl<'r, 'a> BlzlirBodies<'r, 'a> {
    fn build(
        root_sym: CodeSymbol,
        root: &'r BuiltLir<Alloc<'a>>,
        cache: &BlzlirBodyCache,
        machine: ExportLtoMachine,
        scratch: Alloc<'a>,
        is_stopped: &dyn Fn() -> bool,
    ) -> Self {
        with alloc = scratch {
            let root_id = BodyId(root_sym.0);
            let mut callees = Scratch::new();
            let mut by_id = guard(CapMap::with_capacity(16), alloc);
            let mut visited = guard(CapSet::with_capacity(32), alloc);
            visited.0.insert(root_sym.0);

            // Bounded BFS over direct `BuiltCallee::Symbol` edges up to `TIER1_INLINE_POLICY.max_depth`.
            let mut frontier = Scratch::new();
            for callee in root.funcs.iter() {
                let BuiltCallee::Symbol(sym) = *callee else { continue };
                if visited.0.insert(sym.0) {
                    frontier.push((sym, 1));
                }
            }
            let mut head = 0usize;
            while head < frontier.len() && callees.len() < MAX_TIER1_CALLEES_PER_FN {
                if is_stopped() {
                    break;
                }
                let (sym, depth) = frontier[head];
                head += 1;
                // Borrow one immutable version through decode. Release the epoch before
                // preparing or verifying the body, without touching its Arc count.
                let (digest, mut decoded) = {
                    let pinned = cache.entries.pin();
                    let Some(entry) = pinned.get(&sym.0) else {
                        continue;
                    };
                    let Some(decoded) = decode_built_lir_in(entry.bytes.as_slice(), scratch) else {
                        continue;
                    };
                    (entry.digest, decoded)
                };
                if !decoded.func.view().data_positions.is_empty() {
                    continue;
                }
                if prepare_built_lir_in_place(&mut decoded, machine, scratch).is_err()
                    || blaze_lir::verify::verify_in(decoded.func.view(), scratch).is_err()
                {
                    continue;
                }
                if depth < TIER1_INLINE_POLICY.max_depth {
                    for next in decoded.funcs.iter() {
                        let BuiltCallee::Symbol(next_sym) = *next else { continue };
                        if visited.0.insert(next_sym.0) {
                            frontier.push((next_sym, depth.saturating_add(1)));
                        }
                    }
                }
                let idx = callees.len();
                callees.push(DecodedBlzlirCallee { sym, digest, built: decoded });
                by_id.0.insert(BodyId(sym.0), idx);
            }

            Self { root_id, root, callees, by_id }
        }
    }

    #[inline]
    fn built_of(&self, id: BodyId) -> Option<&BuiltLir<Alloc<'a>>> {
        if id == self.root_id {
            return Some(self.root);
        }
        let &idx = self.by_id.0.get(&id)?;
        self.callees.get(idx).map(|c| &c.built)
    }
}

fn synthetic_c_callee_id(cname: &str) -> BodyId {
    let mut h = blaze_ids::Hasher::new("blaze code_pool blzlir c callee 1");
    h.part(cname.as_bytes());
    BodyId(h.finish().0)
}

fn synthetic_item_datum_id(domain: &'static str, item: ItemKey) -> DatumId {
    let mut h = blaze_ids::Hasher::new(domain);
    h.part(&item.0.to_le_bytes());
    DatumId(h.finish().0)
}

impl Bodies for BlzlirBodies<'_, '_> {
    fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
        let src = self.built_of(from)?;
        let rec = src.func.view().refs.get(reference.index())?;
        if RefKind::from_word(rec.kind) != Some(RefKind::Func) {
            return None;
        }
        let place = usize::try_from(rec.place).ok()?;
        let BuiltCallee::Symbol(sym) = *src.funcs.get(place)? else {
            return None;
        };
        let cid = BodyId(sym.0);
        let &cidx = self.by_id.0.get(&cid)?;
        self.callees.get(cidx).map(|c| (cid, c.built.func.view()))
    }

    fn target(&self, from: BodyId, reference: RefId) -> Option<Target> {
        let src = self.built_of(from)?;
        let rec = src.func.view().refs.get(reference.index())?;
        let kind = RefKind::from_word(rec.kind)?;
        let place = usize::try_from(rec.place).ok()?;
        match kind {
            RefKind::Func => match *src.funcs.get(place)? {
                BuiltCallee::Symbol(sym) => Some(Target::Func(BodyId(sym.0))),
                BuiltCallee::C { start, len } => {
                    let st = usize::try_from(start).ok()?;
                    let end = st.checked_add(usize::try_from(len).ok()?)?;
                    let cname = core::str::from_utf8(src.c_text.get(st..end)?).ok()?;
                    Some(Target::Func(synthetic_c_callee_id(cname)))
                }
            },
            RefKind::Static => {
                let item = *src.statics.get(place)?;
                Some(Target::Datum(synthetic_item_datum_id("blaze code_pool blzlir static 1", item)))
            }
            RefKind::Vtable => {
                let vsym = *src.vtables.get(place)?;
                Some(Target::Datum(DatumId(vsym.0)))
            }
            RefKind::Tls => {
                let item = *src.tls.get(place)?;
                Some(Target::Datum(synthetic_item_datum_id("blaze code_pool blzlir tls 1", item)))
            }
            RefKind::Data => None,
        }
    }

    fn body(&self, id: BodyId) -> Option<View<'_>> {
        self.built_of(id).map(|b| b.func.view())
    }
}

fn put_at_place<T: Copy>(vec: &mut blaze_own::cap::Vec<T>, place: usize, val: T, fill: T) -> Option<()> using alloc: Alloc<'_> {
    if place >= vec.len() {
        let len = place.checked_add(1)?;
        if vec.try_reserve(len - vec.len()).is_err() {
            return None;
        }
        vec.resize(len, fill);
    }
    *vec.as_mut_slice().get_mut(place)? = val;
    Some(())
}

fn resolve_built_callee<'b, 'a>(
    built: &'b BuiltLir<Alloc<'a>>,
    place: usize,
) -> Option<Callee<'b>> {
    match *built.funcs.get(place)? {
        BuiltCallee::Symbol(sym) => Some(Callee::Symbol(sym)),
        BuiltCallee::C { start, len } => {
            let st = usize::try_from(start).ok()?;
            let end = st.checked_add(usize::try_from(len).ok()?)?;
            let cname = core::str::from_utf8(built.c_text.get(st..end)?).ok()?;
            Some(Callee::C(cname))
        }
    }
}

fn emit_opt_code_record_with_cache_in<'a>(
    root_symbol: CodeSymbol,
    blzlir_bytes: &[u8],
    body_cache: Option<&BlzlirBodyCache>,
    machine: ExportLtoMachine,
    scratch: Alloc<'a>,
    is_stopped: &dyn Fn() -> bool,
) -> Option<([u8; 32], EncodedRecord<'a>, Scratch<'a, ([u8; 32], [u8; 32])>)> {
    if is_stopped() {
        return None;
    }
    let mut built = decode_built_lir_in(blzlir_bytes, scratch)?;
    if is_stopped() {
        return None;
    }
    prepare_built_lir_in_place(&mut built, machine, scratch).ok()?;
    if is_stopped() {
        return None;
    }
    let verified_pre = blaze_lir::verify::verify_in(built.func.view(), scratch).ok()?;
    if is_stopped() {
        return None;
    }

    let orig_unreachables = verified_pre
        .view()
        .ops
        .iter()
        .filter(|&&op| Op::from_byte(op) == Some(Op::Unreachable))
        .count();

    // Cross-function Tier-1 opt inlining through bounded `BLZLIR03`-backed `BlzlirBodies`.
    // Declared before `funcs`/`c_statics` so any borrowed C symbol slices from spliced callees
    // strictly outlive `funcs`/`c_statics` across `emit_code_record_for_machine`.
    let bodies_opt = body_cache
        .map(|cache| BlzlirBodies::build(root_symbol, &built, cache, machine, scratch, is_stopped))
        .filter(|b| !b.callees.is_empty());
    if is_stopped() {
        return None;
    }

    with alloc = scratch {
        let mut funcs = Scratch::with_capacity(built.funcs.len());
        for place in 0..built.funcs.len() {
            funcs.push(resolve_built_callee(&built, place)?);
        }
        let mut statics = Scratch::with_capacity(built.statics.len());
        statics.extend_from_slice(built.statics.as_slice());
        let mut c_statics = Scratch::with_capacity(built.c_statics.len());
        for cs in built.c_statics.iter() {
            let st = usize::try_from(cs.start).ok()?;
            let end = st.checked_add(usize::try_from(cs.len).ok()?)?;
            let cname = core::str::from_utf8(built.c_text.get(st..end)?).ok()?;
            c_statics.push(ForeignStatic { item: cs.item, name: cname, weak: cs.weak });
        }
        let mut vtables = Scratch::with_capacity(built.vtables.len());
        vtables.extend_from_slice(built.vtables.as_slice());
        let mut tls = Scratch::with_capacity(built.tls.len());
        tls.extend_from_slice(built.tls.as_slice());

        let mut inlined_callees = Scratch::new();
        let mut inlined_func: Option<blaze_lir::Func<Alloc<'a>>> = None;

        if let Some(ref bodies) = bodies_opt {
            let mut summaries: Map<BodyId, FnSummary, FixedState, Alloc<'a>> = Map::new(MapOpts {
                hasher: FixedState,
                alloc: scratch,
                capacity: Some(bodies.callees.len().saturating_add(1)),
            });
            if is_stopped() {
                return None;
            }
            let guided = match inline_guided_with_cache(
                verified_pre.view(),
                BodyId(root_symbol.0),
                bodies,
                &NoWeights,
                TIER1_INLINE_POLICY,
                &mut summaries,
                scratch,
            ) {
                Ok(guided) => Some(guided),
                Err(why) => {
                    bstd::error::ignored(why, Ignore::OptionalInline);
                    None
                }
            };
            if is_stopped() {
                return None;
            }
            if let Some(guided) = guided.filter(|g| !g.read.is_empty()) {
                let mut import_ok = true;
                for imp in guided.imported_refs.iter() {
                    let Some(kind) = RefKind::from_word(imp.rec.kind) else {
                        import_ok = false;
                        break;
                    };
                    let Ok(place) = usize::try_from(imp.rec.place) else {
                        import_ok = false;
                        break;
                    };
                    let Some(src_built) = bodies.built_of(imp.source_body) else {
                        import_ok = false;
                        break;
                    };
                    let Some(src_rec) = src_built.func.view().refs.get(imp.source_ref.index()) else {
                        import_ok = false;
                        break;
                    };
                    if RefKind::from_word(src_rec.kind) != Some(kind) {
                        import_ok = false;
                        break;
                    }
                    let Ok(src_place) = usize::try_from(src_rec.place) else {
                        import_ok = false;
                        break;
                    };
                    match kind {
                        RefKind::Func => {
                            let Some(callee) = resolve_built_callee(src_built, src_place) else {
                                import_ok = false;
                                break;
                            };
                            put_at_place(&mut funcs, place, callee, Callee::Symbol(CodeSymbol([0; 32])))?;
                        }
                        RefKind::Static => {
                            let Some(&item) = src_built.statics.get(src_place) else {
                                import_ok = false;
                                break;
                            };
                            put_at_place(&mut statics, place, item, ItemKey(0))?;
                            for cs in src_built.c_statics.iter() {
                                if cs.item == item && !c_statics.iter().any(|e| e.item == item) {
                                    let Some(st) = usize::try_from(cs.start).ok() else {
                                        import_ok = false;
                                        break;
                                    };
                                    let Some(end) = usize::try_from(cs.len).ok().and_then(|l| st.checked_add(l)) else {
                                        import_ok = false;
                                        break;
                                    };
                                    let Some(cname) = src_built.c_text.get(st..end).and_then(|b| core::str::from_utf8(b).ok()) else {
                                        import_ok = false;
                                        break;
                                    };
                                    c_statics.push(ForeignStatic { item, name: cname, weak: cs.weak });
                                }
                            }
                            if !import_ok {
                                break;
                            }
                        }
                        RefKind::Vtable => {
                            let Some(&vsym) = src_built.vtables.get(src_place) else {
                                import_ok = false;
                                break;
                            };
                            put_at_place(&mut vtables, place, vsym, CodeSymbol([0; 32]))?;
                        }
                        RefKind::Tls => {
                            let Some(&item) = src_built.tls.get(src_place) else {
                                import_ok = false;
                                break;
                            };
                            put_at_place(&mut tls, place, item, ItemKey(0))?;
                        }
                        RefKind::Data => {
                            import_ok = false;
                            break;
                        }
                    }
                }
                if import_ok {
                    // Never seal spliced code with a partial dependency key.
                    for &read_id in guided.read.iter() {
                        let &cidx = bodies.by_id.0.get(&read_id)?;
                        let c = bodies.callees.get(cidx)?;
                        inlined_callees.push((c.sym.0, c.digest));
                    }
                    inlined_callees.sort_unstable();
                    dedup_sorted(&mut inlined_callees);
                    inlined_func = Some(guided.func);
                } else {
                    // Restore original tables cleanly if an imported ref failed resolution.
                    funcs.truncate(built.funcs.len());
                    statics.truncate(built.statics.len());
                    c_statics.truncate(built.c_statics.len());
                    vtables.truncate(built.vtables.len());
                    tls.truncate(built.tls.len());
                }
            }
        }

        if is_stopped() {
            return None;
        }
        let verified = match inlined_func.as_ref() {
            Some(f) => blaze_lir::verify::verify_in(f.view(), scratch).ok()?,
            None => verified_pre,
        };
        let post_unreachables = verified
            .view()
            .ops
            .iter()
            .filter(|&&op| Op::from_byte(op) == Some(Op::Unreachable))
            .count();
        let traps: &[TrapSource] =
            if inlined_callees.is_empty() && orig_unreachables == post_unreachables {
                built.traps.as_slice()
            } else {
                &[]
            };

        let names = InstanceNames {
            funcs: funcs.as_slice(),
            statics: statics.as_slice(),
            c_statics: c_statics.as_slice(),
            vtables: vtables.as_slice(),
            tls: tls.as_slice(),
        };
        // After emission starts, always finish sealing the record for the drain.
        if is_stopped() {
            return None;
        }
        let (code, extra_declared) = emit_code_record_for_machine(
            verified,
            &names,
            Routines::NONE,
            traps,
            machine,
            scratch,
        )
        .ok()?;
        if !extra_declared.is_empty() {
            return None;
        }
        let _view = read_record(code.as_slice()).ok()?;
        let record_id = blaze_blake3::hash(code.as_slice());
        Some((record_id, code, inlined_callees))
    }
}

/// Compiles a cached `BLZLIR03` payload to a sealed opt `CodeRecord` for `machine` inside the
/// worker's resettable `worker_frame`, optionally inlining cross-function callees from
/// `body_cache` via `blaze_lir::inline::inline_guided_with_cache` and returning the exact sorted
/// `inlined_callees` (`(callee_symbol, blzlir_digest)`) for Rule 21 cache keying.
pub(crate) fn compile_blzlir_to_opt_with_cache_in<'t>(
    symbol: CodeSymbol,
    blzlir_bytes: &[u8],
    body_cache: Option<&BlzlirBodyCache>,
    machine: ExportLtoMachine,
    worker_frame: &mut impl LirScratch,
    out_arena: &ArenaLocal<'t>,
    is_stopped: &dyn Fn() -> bool,
) -> Option<CompiledOpt<'t>> {
    let result = {
        emit_opt_code_record_with_cache_in(
            symbol,
            blzlir_bytes,
            body_cache,
            machine,
            Alloc::of(&*worker_frame),
            is_stopped,
        )
        .map(|(record_id, code, inlined)| {
            let code_bytes: &'t [u8] = out_arena.alloc_slice_copy(code.as_slice());
            let inlined_callees: &'t [([u8; 32], [u8; 32])] = if inlined.is_empty() {
                &[]
            } else {
                out_arena.alloc_slice_copy(inlined.as_slice())
            };
            CompiledOpt { record_id, code_bytes, inlined_callees }
        })
    };
    worker_frame.recycle();
    result
}

/// Compiles a cached `BLZLIR03` payload to a sealed opt `CodeRecord` for `machine` inside the
/// worker's resettable `worker_frame`, copying only the finished record bytes into `out_arena`.
///
/// Supports both position-free and positioned (`view.positions() > 0`) functions; late-bound
/// `core::panic::Location` `values` are resolved by the parent via `for_publication` before
/// shipping `TierUpReady` or embedding in `BZEX01`.
///
/// Returns `None` if legalization requires extra undeclared soft-float symbols.
#[cfg(test)]
pub(crate) fn compile_blzlir_to_opt_in<'t>(
    blzlir_bytes: &[u8],
    machine: ExportLtoMachine,
    worker_frame: &mut Frame,
    out_arena: &ArenaLocal<'t>,
) -> Option<([u8; 32], &'t [u8])> {
    compile_blzlir_to_opt_with_cache_in(
        CodeSymbol([0; 32]),
        blzlir_bytes,
        None,
        machine,
        worker_frame,
        out_arena,
        &|| false,
    )
    .map(|c| (c.record_id, c.code_bytes))
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;

    use super::{
        Alloc, Arc, AtomicUsize, BUILT_LIR_CACHE_MAGIC, BlzlirBodyCache, BuiltCallee, BuiltLir,
        CodeSymbol, DeclaredList, DepBodyIrPool, ItemKey, L1TileArena, Ordering, Scratch, Vec,
        compile_blzlir_to_opt_with_cache_in, decode_built_lir_in, encode_built_lir_in, read_record,
        scan_blzlir_direct_callees,
    };

    #[test]
    fn replacement_must_fit_before_the_old_body_is_displaced() {
        let cache = BlzlirBodyCache::with_limits_in(24, 2, heap().shared());
        let first = CodeSymbol([1; 32]);
        let second = CodeSymbol([2; 32]);
        let mut large = [0u8; 16];
        large[..8].copy_from_slice(BUILT_LIR_CACHE_MAGIC);
        assert!(cache.insert(first, BUILT_LIR_CACHE_MAGIC));
        assert!(cache.insert(second, &large));
        assert!(!cache.insert(first, &large));
        assert!(cache.get(first).is_some_and(|hit| hit.bytes.as_slice() == BUILT_LIR_CACHE_MAGIC));
        assert_eq!(cache.total_bytes(), 24);
        assert!(cache.insert(second, BUILT_LIR_CACHE_MAGIC));
        assert!(cache.insert(first, &large));
        assert_eq!((cache.len(), cache.total_bytes()), (2, 24));
    }

    #[test]
    fn sharded_dep_pool_and_blzlir_cache_handle_concurrent_access_and_exact_caps() {
        let shared = heap().shared();
        let pool = Arc::new_in(DepBodyIrPool::new_in(shared), shared);
        let cache = Arc::new_in(BlzlirBodyCache::with_limits_in(4096, 64, shared), shared);
        let workers = 8usize;
        let keys_per_round = 128usize;
        let claims = AtomicUsize::new(0);

        // Interleave simulated workers across all 64 shards without spawning OS threads (D72).
        for k in 0..keys_per_round {
            for t in 0..workers {
                let item = ItemKey((bstd::int::Cast::<usize, u128>::widen(k)).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x55AA);
                if pool.try_claim(item) {
                    claims.fetch_add(1, Ordering::Relaxed);
                }

                let sym = CodeSymbol(blaze_blake3::hash(&k.to_le_bytes()));
                let mut payload = [0u8; 24];
                payload[..8].copy_from_slice(BUILT_LIR_CACHE_MAGIC);
                payload[8..16].copy_from_slice(&(bstd::int::Cast::<usize, u64>::widen(k)).to_le_bytes());
                payload[16..24].copy_from_slice(&(bstd::int::Cast::<usize, u64>::widen(t & 1)).to_le_bytes());
                let _ = cache.insert(sym, &payload);
                if let Some(hit) = cache.get(sym) {
                    assert!(hit.bytes.as_slice().starts_with(BUILT_LIR_CACHE_MAGIC));
                    assert!(hit.digest == blaze_blake3::hash(hit.bytes.as_slice()));
                }
            }
        }

        assert!(claims.load(Ordering::Acquire) == keys_per_round, "each key must be claimed exactly once");
        assert!(cache.len() <= 64, "entry cap must hold across 64 shards: got {}", cache.len());
        assert!(cache.total_bytes() <= 4096, "byte cap must hold across 64 shards: got {}", cache.total_bytes());
        assert!(cache.len() == 64, "cache should fill to exact entry cap");
        assert!(cache.total_bytes() == 64 * 24, "total bytes must match exact inserted entries");
    }

    #[test]
    fn decode_built_lir_rejects_bad_magic_and_truncated_input() {
        let alloc = heap().alloc();
        assert!(decode_built_lir_in(b"", alloc).is_none());
        assert!(decode_built_lir_in(b"NOTLIR02\0\0\0\0\0\0\0\0", alloc).is_none());
        assert!(decode_built_lir_in(BUILT_LIR_CACHE_MAGIC, alloc).is_none());
    }

    #[test]
    fn blzlir_body_cache_enforces_bounds_and_inlines_cross_function_callee_in_tier1_opt() {
        use blaze_lir::{
            BlockKind, Flags, Op, Ty,
            builder::{Builder as LirBuilder, Full, Param, Variadic},
            func::{Conv, RefKind},
        };
        use blaze_mem::Arena;

        let shared = heap().shared();
        let alloc = heap().alloc();
        let machine = crate::own_process::portable_opt_machine(blaze_emit::Isa {
            arch: blaze_emit::Arch::Arm64,
            os: blaze_emit::Os::MacOs,
            lse: true,
        });

        let sym_caller = CodeSymbol(blaze_blake3::hash(b"tier1_opt_test::caller"));
        let sym_helper = CodeSymbol(blaze_blake3::hash(b"tier1_opt_test::helper"));

        let encode_one = |func: blaze_lir::Func<Alloc<'static>>, funcs: &[BuiltCallee]| {
            let mut funcs_v = Vec::with_capacity_in(funcs.len(), alloc);
            funcs_v.extend_from_slice(funcs);
            let built = BuiltLir {
                func,
                funcs: funcs_v,
                statics: Vec::new_in(alloc),
                c_statics: Vec::new_in(alloc),
                vtables: Vec::new_in(alloc),
                vtable_data: Vec::new_in(alloc),
                tls: Vec::new_in(alloc),
                traps: Vec::new_in(alloc),
                c_text: Vec::new_in(alloc),
            };
            let declared = DeclaredList::new_in(alloc);
            let mut out = Vec::new_in(alloc);
            encode_built_lir_in(&built, &declared, alloc, &mut out).expect("encode BLZLIR03");
            out
        };

        // helper_v1(x: i64) -> i64 { x * 7 + 3 }
        let build_helper = |mul_k: u64, add_k: u64| {
            let mut b = LirBuilder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let cm = b.iconst(Ty::I64, u128::from(mul_k));
            let p = b.binary(Op::Mul, Flags::NONE, x, cm);
            let ca = b.iconst(Ty::I64, u128::from(add_k));
            let r = b.binary(Op::Add, Flags::NONE, p, ca);
            b.ret(&[r]);
            encode_one(b.finish_checked().unwrap(), &[])
        };

        // caller(x: i64) -> i64 { helper(x) + 1 }
        let caller_blzlir = {
            let mut b = LirBuilder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let h_ref = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let h = b.call(Flags::NONE, h_ref, sig, &[x]);
            let c1 = b.iconst(Ty::I64, 1);
            let out = b.binary(Op::Add, Flags::NONE, h, c1);
            b.ret(&[out]);
            encode_one(b.finish_checked().unwrap(), &[BuiltCallee::Symbol(sym_helper)])
        };

        let helper_v1 = build_helper(7, 3);
        let helper_v2 = build_helper(11, 9);
        assert_ne!(helper_v1.as_slice(), helper_v2.as_slice());

        // Verify fast O(1)-skip direct callee scanner sees `sym_helper`.
        let mut scanned = with alloc = alloc { Scratch::new() };
        with alloc = alloc { scan_blzlir_direct_callees(caller_blzlir.as_slice(), 8, &mut scanned); }
        assert_eq!(scanned.as_slice(), &[sym_helper]);

        // Verify Rule 18 byte/entry bounds and zero-clone Arc sharing in `BlzlirBodyCache`.
        let tiny_cache = BlzlirBodyCache::with_limits_in(helper_v1.len(), 1, shared);
        assert!(tiny_cache.insert(sym_helper, helper_v1.as_slice()));
        assert!(!tiny_cache.insert(sym_caller, caller_blzlir.as_slice()), "cap must reject over-budget insert");
        assert_eq!(tiny_cache.len(), 1);
        assert_eq!(tiny_cache.total_bytes(), helper_v1.len());
        let e1 = tiny_cache.get(sym_helper).expect("present");
        let e2 = tiny_cache.get(sym_helper).expect("present");
        assert!(Arc::ptr_eq(&e1.bytes, &e2.bytes), "lookups must share immutable Arc bytes with zero deep-clone");

        // Compile `caller` WITHOUT cache -> keeps external call to `sym_helper`, empty `inlined_callees`.
        let mut wf = L1TileArena::new();
        let arena = Arena::new(bstd::mem::Tag::Other);
        let local = arena.local();

        // Inject guest exit after decode. No emitter work or partial record may escape,
        // and the next job below must be able to reuse the same scratch frame.
        let checks = core::cell::Cell::new(0);
        let cancelled = compile_blzlir_to_opt_with_cache_in(
            sym_caller, caller_blzlir.as_slice(), None, machine, &mut wf, &local,
            &|| {
                checks.set(checks.get() + 1);
                checks.get() >= 2
            },
        );
        assert_eq!(checks.get(), 2);
        assert!(cancelled.is_none());

        let isolated = compile_blzlir_to_opt_with_cache_in(
            sym_caller,
            caller_blzlir.as_slice(),
            None,
            machine,
            &mut wf,
            &local,
            &|| false,
        )
        .expect("isolated Tier-1 opt compile succeeds");
        assert!(isolated.inlined_callees.is_empty());
        let isolated_view = read_record(isolated.code_bytes).expect("valid RecordView");
        assert!(isolated_view.targets() >= 1, "isolated compile must keep call target to helper");

        // Compile `caller` WITH cache containing `helper_v1` -> inlines `helper_v1` completely!
        let cache = BlzlirBodyCache::new_in(shared);
        assert!(cache.insert(sym_helper, helper_v1.as_slice()));
        let inlined_v1 = compile_blzlir_to_opt_with_cache_in(
            sym_caller,
            caller_blzlir.as_slice(),
            Some(&cache),
            machine,
            &mut wf,
            &local,
            &|| false,
        )
        .expect("cross-function Tier-1 opt compile succeeds");
        let expected_v1_digest = blaze_blake3::hash(helper_v1.as_slice());
        assert_eq!(inlined_v1.inlined_callees, &[(sym_helper.0, expected_v1_digest)]);
        let inlined_v1_view = read_record(inlined_v1.code_bytes).expect("valid RecordView");
        assert_eq!(
            inlined_v1_view.targets(),
            0,
            "inlined Tier-1 opt caller must have zero remaining external call targets"
        );

        // Refresh cache with edited `helper_v2` -> `inlined_callees` digest AND `record_id` MUST change (Rule 21)!
        assert!(cache.insert(sym_helper, helper_v2.as_slice()));
        let inlined_v2 = compile_blzlir_to_opt_with_cache_in(
            sym_caller,
            caller_blzlir.as_slice(),
            Some(&cache),
            machine,
            &mut wf,
            &local,
            &|| false,
        )
        .expect("recompiled cross-function Tier-1 opt succeeds");
        let expected_v2_digest = blaze_blake3::hash(helper_v2.as_slice());
        assert_ne!(expected_v1_digest, expected_v2_digest);
        assert_eq!(inlined_v2.inlined_callees, &[(sym_helper.0, expected_v2_digest)]);
        assert_ne!(
            inlined_v1.record_id, inlined_v2.record_id,
            "edited callee body must yield distinct opt CodeRecord bytes"
        );
    }
}
