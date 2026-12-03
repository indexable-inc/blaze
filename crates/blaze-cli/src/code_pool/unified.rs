//! Unified `BZIR01` fast-path lowering, `DepBodyIrPool`, `BLZLIR02` LIR capture/codec, and
//! `compile_blzlir_to_sota_in` SOTA emission (Rules 3, 11, 16, 18, 25, 30, 51).
//!
//! Replaces the duplicated `BZIR01` and `BLZLIR02` helpers previously scattered across
//! `run_parent.rs`, `build/walk_cache.rs`, and `own_process.rs` with ONE canonical home.

use core::alloc::Allocator;
use core::sync::atomic::{AtomicUsize, Ordering};

use blaze_code::record::{CodeView, Subject, Symbol as CodeSymbol, TrapKind, TrapSource};
use blaze_hash::{FixedState, Map, MapOpts, Set, SetOpts};
use blaze_ladder::body_ids::{DeclaredList, Grant, make_lir_stub_entry};
use blaze_ladder::code_records::{
    Builder, Callee, CodeClass, ForeignStatic, InstanceNames, emit_code_record_for_machine,
};
use blaze_ladder::code_records::reads::ReadList;
use blaze_ladder::front2::builtins_shim::Routines;
use blaze_ladder::front2::program::lazy::SharedLazyFrontHandle;
use blaze_ladder::front2::program::lazy::shared::{SharedBytes, SingleflightClaim};
use blaze_ladder::front2::source::{NamesSource as _, Records};
use blaze_ladder::run::make_one::export_lto::{
    ExportLtoMachine, encode_built_lir, prepare_built_lir_in_place,
};
use blaze_ladder::run::make_one::{
    BuiltCallee, BuiltForeignStatic, BuiltLir, EmitMode, Maker, RecordsProgram, Typing,
};
use blaze_lir::body::{Bodies, BodyId, DatumId, Target};
use blaze_lir::func::{RefId, RefKind};
use blaze_lir::inline::{InlinePolicy, NoWeights, inline_guided_with_cache};
use blaze_lir::summary::FnSummary;
use blaze_lir::{Op, View};
use blaze_mem::ArenaLocal;
use blaze_own::{AVec, Alloc, Arc, Erased, SharedAlloc, Vec};
use blaze_typeck::ItemKey;
use bstd::mem::Frame;
use bstd::sync::CachePadded;

use crate::engine_body_record::SyncTypedFrom;
use crate::run_parent::{
    UnifiedFastPathStats, collect_unified_head_keys, lookup_verified_unified,
    open_extended_head_from_bzfz, probe_cas_extended_head, try_lower_unified_built_lir,
    try_lower_unified_code_entry,
};
use crate::store::StoreSnapshot;

/// Canonical `BLZLIR02` pre-LTO / Tier-1 cached LIR magic (imported from `blaze_ladder::run::make_one::export_lto`).
pub(crate) use blaze_ladder::run::make_one::export_lto::BUILT_LIR_CACHE_MAGIC as BLZLIR02_MAGIC;

/// Maximum in-memory newly encoded dep/toolchain `BZIR01` payload bytes retained for same-build
/// reuse across workers and LTO before spilling only to post-walk CAS persistence (Rule 18).
const MAX_INMEM_DEP_BZIR_BYTES: usize = 64 << 20;

/// Maximum distinct `ItemKey`s tracked in [`DepBodyIrPool`]'s single-attempt dedup set (Rule 18).
pub(crate) const MAX_DEP_BZIR_ATTEMPTED: usize = 131_072;

/// Virtual reservation for a transient `UnifiedCatalog` assembly frame (64 MiB virtual; untouched
/// pages cost zero RSS).
pub(crate) const UNIFIED_CATALOG_FRAME_RESERVE: usize = 64 << 20;

/// Virtual reservation for a reusable per-worker `MonoWorker` bump frame (2 GiB virtual, matching
/// `build/lto.rs::EXPORT_LTO_WORKER_FRAME`; untouched pages cost zero RSS).
pub(crate) const UNIFIED_MONO_FRAME_RESERVE: usize = 2 << 30;

/// Virtual reservation for a reusable per-worker `prepare_built_lir_in_place` scratch frame
/// (2 GiB virtual; untouched pages cost zero RSS).
pub(crate) const UNIFIED_SCRATCH_FRAME_RESERVE: usize = 2 << 30;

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

/// Why `unified.rs` intentionally ignores a non-fatal fast-path probe error.
#[derive(Clone, Copy)]
enum Ignore {
    /// Optional snapshot probe failed on the `BZIR01` fast path; falls back to legacy `Maker`.
    SnapshotProbe,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::SnapshotProbe => {
                "snapshot-probe: optional BZIR01/BZHV snapshot probe failed; falling back to standard Maker path"
            }
        }
    }
}

/// Optional zero-copy snapshot probe for `BZIR01` / `BZHV` fast-path reuse.
#[inline]
pub(crate) fn snapshot_probe<'s>(
    snapshot: &'s StoreSnapshot,
    key: blaze_drive::Key,
) -> Option<&'s [u8]> {
    match snapshot.get(key) {
        Ok(bytes) => bytes,
        Err(why) => {
            bstd::error::ignored(why, Ignore::SnapshotProbe);
            None
        }
    }
}

/// Newly encoded `BZIR01` unified body IR record for a `core`/`std`/dependency item, produced on
/// a parallel worker off the coordinator thread for batched post-walk CAS persistence.
pub(crate) struct DepBodyIrRecord {
    pub key: blaze_cas::Key,
    pub class: CodeClass,
    pub bytes: Vec<u8, SharedAlloc<'static>>,
}

/// Number of 128-byte cache-line-padded shards for hot parallel code-pool tables (power of two so
/// shard selection is a single bitmask with zero false sharing across 18–128 cores; Rules 12, 86).
const CODE_POOL_SHARDS: usize = 64;

#[inline]
fn shard_of_item_key(key: ItemKey) -> usize {
    // High 64 bits are crate prefix; low 64 bits are item hash.
    let lo = key.0 as u64;
    ((lo as usize) ^ ((lo >> 8) as usize) ^ ((lo >> 16) as usize)) & (CODE_POOL_SHARDS - 1)
}

#[inline]
fn shard_of_symbol(sym: CodeSymbol) -> usize {
    (usize::from(sym.0[0])
        ^ (usize::from(sym.0[1]) << 1)
        ^ (usize::from(sym.0[8]) << 2)
        ^ (usize::from(sym.0[16]) << 3))
        & (CODE_POOL_SHARDS - 1)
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

/// Atomically replaces `old_val` with `new_val` in `counter` without exceeding `limit` (Rule 18).
#[inline]
fn try_adjust_budget(counter: &AtomicUsize, old_val: usize, new_val: usize, limit: usize) -> bool {
    counter
        .fetch_update(Ordering::AcqRel, Ordering::Acquire, |cur| {
            let next = cur.saturating_sub(old_val).checked_add(new_val)?;
            (next <= limit).then_some(next)
        })
        .is_ok()
}

struct DepBodyIrShard {
    attempted: Set<ItemKey, FixedState, SharedAlloc<'static>>,
    bytes: Map<ItemKey, Arc<Vec<u8, SharedAlloc<'static>>, SharedAlloc<'static>>, FixedState, SharedAlloc<'static>>,
}

/// Thread-safe, bounded, 64-way cache-line-padded sharded per-build cache and single-attempt gate
/// for newly encoded `core`/`std`/dep `BZIR01` unified body IR records so parallel workers encode
/// each missing `ItemKey` at most once and immediately share verified `BZIR01` bytes with sibling
/// workers and LTO (Rules 11, 12, 16, 18, 25, 86).
pub(crate) struct DepBodyIrPool {
    shards: Vec<CachePadded<blaze_core::lock::ReadLock<DepBodyIrShard>>, SharedAlloc<'static>>,
    attempted_count: CachePadded<AtomicUsize>,
    total_bytes: CachePadded<AtomicUsize>,
    shared: SharedAlloc<'static>,
}

impl DepBodyIrPool {
    pub(crate) fn new_in(shared: SharedAlloc<'static>) -> Self {
        let mut shards = Vec::with_capacity_in(CODE_POOL_SHARDS, shared);
        for _ in 0..CODE_POOL_SHARDS {
            shards.push(CachePadded::new(blaze_core::lock::ReadLock::new(
                "blaze code_pool: dep bzir01 pool",
                DepBodyIrShard {
                    attempted: Set::new(SetOpts { hasher: FixedState, alloc: shared, capacity: None }),
                    bytes: Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: None }),
                },
            )));
        }
        Self {
            shards,
            attempted_count: CachePadded::new(AtomicUsize::new(0)),
            total_bytes: CachePadded::new(AtomicUsize::new(0)),
            shared,
        }
    }

    /// Claims one-shot encoding ownership for `item`; returns `false` if already attempted or at cap.
    pub(crate) fn try_claim(&self, item: ItemKey) -> bool {
        let shard = &self.shards[shard_of_item_key(item)];
        {
            let guard = shard.read();
            if guard.attempted.contains(&item) {
                return false;
            }
        }
        if self.attempted_count.load(Ordering::Relaxed) >= MAX_DEP_BZIR_ATTEMPTED {
            return false;
        }
        let mut guard = shard.write();
        if guard.attempted.contains(&item) {
            return false;
        }
        if !try_reserve_budget(&self.attempted_count, 1, MAX_DEP_BZIR_ATTEMPTED) {
            return false;
        }
        guard.attempted.insert(item)
    }

    /// Publishes verified `BZIR01` bytes for `item` into the bounded in-memory pool for same-build
    /// reuse across subsequent monomorphizations and LTO rows.
    pub(crate) fn insert_bytes(&self, item: ItemKey, data: &[u8]) {
        let shard = &self.shards[shard_of_item_key(item)];
        {
            let guard = shard.read();
            if guard.bytes.contains_key(&item) {
                return;
            }
        }
        if self.total_bytes.load(Ordering::Relaxed).saturating_add(data.len()) > MAX_INMEM_DEP_BZIR_BYTES {
            return;
        }
        // Allocate payload outside the shard write lock (Rule 12).
        let mut copy = Vec::with_capacity_in(data.len(), self.shared);
        copy.extend_from_slice(data);
        let arc = Arc::new_in(copy, self.shared);

        let mut guard = shard.write();
        if guard.bytes.contains_key(&item) {
            return;
        }
        if !try_reserve_budget(&self.total_bytes, data.len(), MAX_INMEM_DEP_BZIR_BYTES) {
            return;
        }
        guard.bytes.insert(item, arc);
    }

    /// Returns a zero-copy shared handle to a newly encoded `BZIR01` buffer for `item`, if cached.
    pub(crate) fn get(
        &self,
        item: ItemKey,
    ) -> Option<Arc<Vec<u8, SharedAlloc<'static>>, SharedAlloc<'static>>> {
        let shard = &self.shards[shard_of_item_key(item)];
        let guard = shard.read();
        guard.bytes.get(&item).map(Arc::clone)
    }
}

/// Result of probing the Pillar #1 `UnifiedCatalog` / `MonoWorker` (`BZIR01`) fast path before
/// falling through to legacy `Order::make`.
pub(crate) enum UnifiedMakeOutcome {
    /// Not handled by the `BZIR01` fast path; proceed with `Order::make`.
    Fallback,
    /// Handled by the `BZIR01` fast path (`entry` populated, optional captured `BLZLIR02`).
    Made { captured_lir: Option<Vec<u8, SharedAlloc<'static>>> },
}

/// Reusable per-worker resettable frames for `BZIR01` unified lowering (Rule 11, 18).
#[derive(Default)]
pub(crate) struct UnifiedScratch {
    pub fn_frame: Option<Frame>,
    pub scratch_frame: Option<Frame>,
}

impl UnifiedScratch {
    #[inline]
    pub(crate) const fn new() -> Self {
        Self { fn_frame: None, scratch_frame: None }
    }

    #[inline]
    pub(crate) fn reset_and_trim(&mut self) {
        if let Some(f) = self.fn_frame.as_mut() {
            reset_and_trim_scratch(f);
        }
        if let Some(f) = self.scratch_frame.as_mut() {
            reset_and_trim_scratch(f);
        }
    }
}

/// Probes `shared_front` non-blockingly for a cached `BZFZ`/`BZHV` frozen head containing an
/// extended `BZHV` [`HeadView`](blaze_ladder::front2::head_record::HeadView) for `item` (never
/// holding a singleflight claim on miss).
pub(crate) fn probe_shared_extended_head<'n>(
    shared_front: &SharedLazyFrontHandle,
    records: &'n Records<'n>,
    item: ItemKey,
) -> Option<SharedBytes> {
    use blaze_ladder::front2::heads::Want;
    use blaze_ladder::front2::tables::head::want_bytes;

    let lib = records.key_beginning(item.0.to_be_bytes())?;
    for want in [Want::Fn(lib), Want::Adt(lib), Want::Head(lib)] {
        let key = want_bytes(want);
        if !shared_front.contains_head(&key) {
            continue;
        }
        match shared_front.claim_or_wait_head(&key, core::time::Duration::ZERO) {
            SingleflightClaim::Hit(bytes) | SingleflightClaim::WaitedHit(bytes) => {
                if open_extended_head_from_bzfz(bytes.as_slice(), item).is_some() {
                    return Some(bytes);
                }
            }
            SingleflightClaim::Claimed => {
                shared_front.abandon_head_claim(&key);
            }
            SingleflightClaim::TimedOut => {}
        }
    }
    None
}

/// ONE canonical Pillar #1 `UnifiedCatalog` / `MonoWorker` (`BZIR01`) fast path shared across
/// snapshot-backed parallel workers (`build/walk`, `own_process`) and `Lent`-backed serial
/// makers (`run_parent::VerifiedRunMaker`) (Rule 30).
#[expect(
    clippy::too_many_arguments,
    reason = "canonical BZIR01 fast path over CAS reader, optional dep pool, optional shared front, builder, and reusable frames"
)]
pub(crate) fn try_make_unified_with_cas<'m, 'n>(
    ids: crate::run_ids::IdsLookup<'_>,
    answer_records: &dyn crate::engine_run_answer::Records,
    mut get_cas: impl FnMut(blaze_drive::Key) -> Option<&'m [u8]>,
    dep_bzir_pool: Option<&DepBodyIrPool>,
    shared_heads: Option<(&SharedLazyFrontHandle, &'n Records<'n>)>,
    builder: &Builder,
    lto_machine: Option<ExportLtoMachine>,
    emit_mode: EmitMode,
    scratch: &mut UnifiedScratch,
    tabled: ItemKey,
    name: &[u8],
    entry: &mut AVec<'_, u8>,
    shared: SharedAlloc<'static>,
    stats: &mut UnifiedFastPathStats,
    hit_program_bzir: &mut Option<blaze_cas::Key>,
) -> UnifiedMakeOutcome {
    let pooled_ir = dep_bzir_pool.and_then(|pool| pool.get(tabled));
    let ir = if let Some(found) = lookup_verified_unified(ids, answer_records, tabled, &mut get_cas) {
        if let Some((ir_key, CodeClass::Program)) = ids.dep_body_ir_key(tabled) {
            *hit_program_bzir = Some(ir_key);
        }
        found
    } else if let Some(arc) = pooled_ir.as_ref()
        && let Ok(opened) = blaze_body::unified::open(arc.as_slice())
        && opened.owner() == tabled
    {
        opened
    } else {
        stats.record_fallback();
        return UnifiedMakeOutcome::Fallback;
    };

    let Ok(cat_frame) = Frame::with_reserve(UNIFIED_CATALOG_FRAME_RESERVE, bstd::mem::Tag::Other)
    else {
        stats.record_fallback();
        return UnifiedMakeOutcome::Fallback;
    };
    let cat_erased = Erased::new(&cat_frame);
    let cat_alloc = cat_erased.handle();
    let mut head_keys: AVec<'_, ItemKey> = Vec::new_in(cat_alloc);
    collect_unified_head_keys(ir, &mut head_keys);

    let mut owned_heads: AVec<'_, (ItemKey, SharedBytes)> = Vec::new_in(cat_alloc);
    let mut cat_builder = blaze_ladder::unified::UnifiedCatalogBuilder::new_in(cat_alloc);
    cat_builder.add_verified_body(ir);
    for &hk in head_keys.iter() {
        if let Some(head) = probe_cas_extended_head(ids, answer_records, hk, &mut get_cas) {
            cat_builder.add_head_view(hk, head);
        } else if let Some((sf, recs)) = shared_heads
            && let Some(shared_bytes) = probe_shared_extended_head(sf, recs, hk)
        {
            owned_heads.push((hk, shared_bytes));
        }
    }
    for (hk, bytes) in owned_heads.iter() {
        if let Some(head) = open_extended_head_from_bzfz(bytes.as_slice(), *hk) {
            cat_builder.add_head_view(*hk, head);
        }
    }
    let Ok(catalog) = cat_builder.build() else {
        stats.record_fallback();
        return UnifiedMakeOutcome::Fallback;
    };

    let fn_frame = match scratch.fn_frame.as_mut() {
        Some(f) => f,
        None => {
            let Ok(f) = Frame::with_reserve(UNIFIED_MONO_FRAME_RESERVE, bstd::mem::Tag::Other)
            else {
                stats.record_fallback();
                return UnifiedMakeOutcome::Fallback;
            };
            scratch.fn_frame.insert(f)
        }
    };

    match emit_mode {
        EmitMode::Full => {
            let made =
                try_lower_unified_code_entry(&catalog, builder, fn_frame, tabled, name, entry, stats);
            reset_and_trim_scratch(fn_frame);
            if made {
                UnifiedMakeOutcome::Made { captured_lir: None }
            } else {
                UnifiedMakeOutcome::Fallback
            }
        }
        EmitMode::LirOnly => {
            let Some(machine) = lto_machine else {
                stats.record_fallback();
                return UnifiedMakeOutcome::Fallback;
            };
            let built = try_lower_unified_built_lir(
                &catalog,
                builder.settings,
                fn_frame,
                tabled,
                name,
                shared,
                stats,
            );
            reset_and_trim_scratch(fn_frame);
            let Some(mut built) = built else {
                return UnifiedMakeOutcome::Fallback;
            };
            let sf = match scratch.scratch_frame.as_mut() {
                Some(f) => f,
                None => match Frame::with_reserve(UNIFIED_SCRATCH_FRAME_RESERVE, bstd::mem::Tag::Other) {
                    Ok(f) => scratch.scratch_frame.insert(f),
                    Err(_) => {
                        stats.record_fallback();
                        return UnifiedMakeOutcome::Fallback;
                    }
                },
            };
            sf.reset();
            let prep_res = {
                let sc_erased = Erased::new(&*sf);
                prepare_built_lir_in_place(&mut built, machine, sc_erased.handle())
            };
            reset_and_trim_scratch(sf);
            if prep_res.is_err() {
                stats.record_fallback();
                return UnifiedMakeOutcome::Fallback;
            }
            let Some(encoded_lir) = encode_built_lir(&built, &[], shared) else {
                stats.record_fallback();
                return UnifiedMakeOutcome::Fallback;
            };
            let out_alloc = *entry.allocator();
            let mut empty_decl = Vec::new_in(out_alloc);
            let mut empty_calls = Vec::new_in(out_alloc);
            let mut empty_vtables = Vec::new_in(out_alloc);
            let empty_reads = ReadList::empty(out_alloc);
            let Ok(stub) = make_lir_stub_entry(
                &mut empty_decl,
                &[],
                &[],
                &mut empty_calls,
                &mut empty_vtables,
                &empty_reads,
                out_alloc,
            ) else {
                stats.record_fallback();
                return UnifiedMakeOutcome::Fallback;
            };
            entry.clear();
            entry.extend_from_slice(stub.as_slice());
            UnifiedMakeOutcome::Made { captured_lir: Some(encoded_lir) }
        }
    }
}

/// Snapshot-backed [`try_make_unified_with_cas`] entry point for parallel workers and `build/walk`.
#[expect(
    clippy::too_many_arguments,
    reason = "snapshot-backed unified BZIR01 fast path forwarding to try_make_unified_with_cas"
)]
pub(crate) fn try_make_unified<'n>(
    sync_typed: SyncTypedFrom<'_>,
    snapshot: &StoreSnapshot,
    dep_bzir_pool: Option<&DepBodyIrPool>,
    shared_front: &SharedLazyFrontHandle,
    records: &'n Records<'n>,
    builder: &Builder,
    lto_machine: Option<ExportLtoMachine>,
    emit_mode: EmitMode,
    scratch: &mut UnifiedScratch,
    tabled: ItemKey,
    name: &[u8],
    entry: &mut AVec<'_, u8>,
    shared: SharedAlloc<'static>,
    stats: &mut UnifiedFastPathStats,
    hit_program_bzir: &mut Option<blaze_cas::Key>,
) -> UnifiedMakeOutcome {
    try_make_unified_with_cas(
        sync_typed.ids,
        sync_typed.records,
        |key| snapshot_probe(snapshot, key),
        dep_bzir_pool,
        Some((shared_front, records)),
        builder,
        lto_machine,
        emit_mode,
        scratch,
        tabled,
        name,
        entry,
        shared,
        stats,
        hit_program_bzir,
    )
}

/// Encodes a missing `core`/`std`/dependency `BZIR01` unified body IR record off the coordinator
/// thread via `maker.encode_bzir01_in`, claiming one-shot ownership in `dep_bzir_pool`.
pub(crate) fn maybe_encode_dep_body_ir<'w, G, T>(
    sync_typed: SyncTypedFrom<'_>,
    snapshot: &StoreSnapshot,
    dep_bzir_pool: &DepBodyIrPool,
    maker: &mut Maker<'w, G, T>,
    tabled: ItemKey,
    shared: SharedAlloc<'static>,
    hit_program_bzir: &mut Option<blaze_cas::Key>,
) -> Option<DepBodyIrRecord>
where
    G: Grant,
    T: Typing<RecordsProgram<'w>>,
{
    let (ir_key, class) = sync_typed.ids.dep_body_ir_key(tabled)?;
    if snapshot_probe(snapshot, blaze_drive::Key(ir_key.0)).is_some() {
        if matches!(class, CodeClass::Program) {
            *hit_program_bzir = Some(ir_key);
        }
        return None;
    }
    if !dep_bzir_pool.try_claim(tabled) {
        return None;
    }
    let bytes = maker.encode_bzir01_in(tabled, shared)?;
    dep_bzir_pool.insert_bytes(tabled, bytes.as_slice());
    Some(DepBodyIrRecord { key: ir_key, class, bytes })
}

// ---------------------------------------------------------------------------
// Canonical `BLZLIR02` codec, capture, and Tier-1 SOTA emission
// ---------------------------------------------------------------------------

fn trap_kind_to_byte(kind: TrapKind) -> u8 {
    match kind {
        TrapKind::MatchNoArm => 0,
        TrapKind::LetElse => 1,
        TrapKind::NeverValue => 2,
        TrapKind::AfterDivergingCall => 3,
        TrapKind::Intrinsic => 4,
        TrapKind::Discriminant => 5,
        TrapKind::SliceLength => 6,
        TrapKind::NoreturnAsm => 7,
        TrapKind::BodyEnd => 8,
        TrapKind::AfterPanic => 9,
    }
}

fn trap_kind_from_byte(byte: u8) -> Option<TrapKind> {
    match byte {
        0 => Some(TrapKind::MatchNoArm),
        1 => Some(TrapKind::LetElse),
        2 => Some(TrapKind::NeverValue),
        3 => Some(TrapKind::AfterDivergingCall),
        4 => Some(TrapKind::Intrinsic),
        5 => Some(TrapKind::Discriminant),
        6 => Some(TrapKind::SliceLength),
        7 => Some(TrapKind::NoreturnAsm),
        8 => Some(TrapKind::BodyEnd),
        9 => Some(TrapKind::AfterPanic),
        _ => None,
    }
}

/// Encodes a verified, libm-prepared [`BuiltLir`] and its reached `declared` instances into the
/// canonical `BLZLIR02` wire format (byte-identical to `blaze_ladder::export_lto::encode_built_lir`),
/// allocating only in `scratch` and `out` (Rule 11).
pub(crate) fn encode_built_lir_in<A: Allocator>(
    built: &BuiltLir<A>,
    declared: &DeclaredList<'_>,
    scratch: Alloc<'_>,
    out: &mut AVec<'_, u8>,
) -> Option<()> {
    #[inline]
    fn push_u32(buf: &mut AVec<'_, u8>, v: u32) {
        buf.extend_from_slice(&v.to_le_bytes());
    }
    #[inline]
    fn push_u64(buf: &mut AVec<'_, u8>, v: u64) {
        buf.extend_from_slice(&v.to_le_bytes());
    }
    #[inline]
    fn push_u128(buf: &mut AVec<'_, u8>, v: u128) {
        buf.extend_from_slice(&v.to_le_bytes());
    }
    #[inline]
    fn push_len(buf: &mut AVec<'_, u8>, len: usize) -> Option<()> {
        let len_u32 = u32::try_from(len).ok()?;
        buf.extend_from_slice(&len_u32.to_le_bytes());
        Some(())
    }

    out.clear();
    let func_bytes = blaze_lir::persist::to_bytes_in(&built.func.view(), scratch);
    let est = 64usize
        .saturating_add(func_bytes.len())
        .saturating_add(built.funcs.len().saturating_mul(33))
        .saturating_add(built.statics.len().saturating_mul(16))
        .saturating_add(built.c_statics.len().saturating_mul(25))
        .saturating_add(built.vtables.len().saturating_mul(32))
        .saturating_add(built.tls.len().saturating_mul(16))
        .saturating_add(built.traps.len().saturating_mul(112))
        .saturating_add(built.c_text.len())
        .saturating_add(declared.len().saturating_mul(48));
    out.reserve(est);
    out.extend_from_slice(BLZLIR02_MAGIC);
    // 8-byte length after 8-byte magic places `func_bytes` at offset 16 (matching `blaze_format::ALIGN`).
    push_u64(out, u64::try_from(func_bytes.len()).ok()?);
    out.extend_from_slice(func_bytes.as_slice());

    push_len(out, built.funcs.len())?;
    for f in built.funcs.iter() {
        match *f {
            BuiltCallee::Symbol(sym) => {
                out.push(0);
                out.extend_from_slice(&sym.0);
            }
            BuiltCallee::C { start, len } => {
                out.push(1);
                push_u32(out, start);
                push_u32(out, len);
            }
        }
    }

    push_len(out, built.statics.len())?;
    for &item in built.statics.iter() {
        push_u128(out, item.0);
    }

    push_len(out, built.c_statics.len())?;
    for cs in built.c_statics.iter() {
        push_u128(out, cs.item.0);
        push_u32(out, cs.start);
        push_u32(out, cs.len);
        out.push(u8::from(cs.weak));
    }

    push_len(out, built.vtables.len())?;
    for &vsym in built.vtables.iter() {
        out.extend_from_slice(&vsym.0);
    }

    push_len(out, built.vtable_data.len())?;
    for (vsym, bytes) in built.vtable_data.iter() {
        out.extend_from_slice(&vsym.0);
        push_len(out, bytes.len())?;
        out.extend_from_slice(bytes.as_slice());
    }

    push_len(out, built.tls.len())?;
    for &item in built.tls.iter() {
        push_u128(out, item.0);
    }

    push_len(out, built.traps.len())?;
    for t in built.traps.iter() {
        push_u32(out, t.ordinal);
        out.push(trap_kind_to_byte(t.kind));
        match t.site {
            Some((item, at)) => {
                out.push(1);
                push_u128(out, item);
                push_u32(out, at);
            }
            None => out.push(0),
        }
        match t.subject {
            Some(subj) => {
                out.push(1);
                push_u128(out, subj.item);
                push_u32(out, subj.count);
                for &d in subj.discriminants.iter() {
                    push_u64(out, d);
                }
            }
            None => out.push(0),
        }
    }

    push_len(out, built.c_text.len())?;
    out.extend_from_slice(built.c_text.as_slice());

    push_len(out, declared.len())?;
    for i in 0..declared.len() {
        let (item, name) = declared.row(i);
        push_u128(out, item.0);
        push_len(out, name.len())?;
        out.extend_from_slice(name);
    }
    Some(())
}

struct LirReader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> LirReader<'a> {
    #[inline]
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, at: 0 }
    }

    #[inline]
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let end = self.at.checked_add(n)?;
        let slice = self.bytes.get(self.at..end)?;
        self.at = end;
        Some(slice)
    }

    #[inline]
    fn u8(&mut self) -> Option<u8> {
        self.take(1)?.first().copied()
    }

    #[inline]
    fn u32(&mut self) -> Option<u32> {
        let raw: [u8; 4] = self.take(4)?.try_into().ok()?;
        Some(u32::from_le_bytes(raw))
    }

    #[inline]
    fn u64(&mut self) -> Option<u64> {
        let raw: [u8; 8] = self.take(8)?.try_into().ok()?;
        Some(u64::from_le_bytes(raw))
    }

    #[inline]
    fn u128(&mut self) -> Option<u128> {
        let raw: [u8; 16] = self.take(16)?.try_into().ok()?;
        Some(u128::from_le_bytes(raw))
    }

    #[inline]
    fn len(&mut self) -> Option<usize> {
        usize::try_from(self.u32()?).ok()
    }

    #[inline]
    fn sym(&mut self) -> Option<CodeSymbol> {
        let raw: [u8; 32] = self.take(32)?.try_into().ok()?;
        Some(CodeSymbol(raw))
    }

    #[inline]
    fn at_end(&self) -> bool {
        self.at == self.bytes.len()
    }
}

/// Decodes a `BLZLIR02` cached LIR payload directly into a worker's bump `Alloc<'a>` (Rule 11).
pub(crate) fn decode_built_lir_in<'a>(bytes: &[u8], alloc: Alloc<'a>) -> Option<BuiltLir<Alloc<'a>>> {
    let mut r = LirReader::new(bytes);
    if r.take(8)? != BLZLIR02_MAGIC {
        return None;
    }
    let func_len = usize::try_from(r.u64()?).ok()?;
    let func_bytes = r.take(func_len)?;
    let func = blaze_lir::persist::read_to_func_in(func_bytes, alloc).ok()?;

    let funcs_len = r.len()?;
    let mut funcs: AVec<'a, BuiltCallee> = Vec::with_capacity_in(funcs_len, alloc);
    for _ in 0..funcs_len {
        match r.u8()? {
            0 => funcs.push(BuiltCallee::Symbol(r.sym()?)),
            1 => {
                let start = r.u32()?;
                let len = r.u32()?;
                funcs.push(BuiltCallee::C { start, len });
            }
            _ => return None,
        }
    }

    let statics_len = r.len()?;
    let mut statics: AVec<'a, ItemKey> = Vec::with_capacity_in(statics_len, alloc);
    for _ in 0..statics_len {
        statics.push(ItemKey(r.u128()?));
    }

    let c_statics_len = r.len()?;
    let mut c_statics: AVec<'a, BuiltForeignStatic> = Vec::with_capacity_in(c_statics_len, alloc);
    for _ in 0..c_statics_len {
        let item = ItemKey(r.u128()?);
        let start = r.u32()?;
        let len = r.u32()?;
        let weak = match r.u8()? {
            0 => false,
            1 => true,
            _ => return None,
        };
        c_statics.push(BuiltForeignStatic { item, start, len, weak });
    }

    let vtables_len = r.len()?;
    let mut vtables: AVec<'a, CodeSymbol> = Vec::with_capacity_in(vtables_len, alloc);
    for _ in 0..vtables_len {
        vtables.push(r.sym()?);
    }

    let vtable_data_len = r.len()?;
    let mut vtable_data: AVec<'a, (CodeSymbol, AVec<'a, u8>)> =
        Vec::with_capacity_in(vtable_data_len, alloc);
    for _ in 0..vtable_data_len {
        let vsym = r.sym()?;
        let dlen = r.len()?;
        let dbytes = r.take(dlen)?;
        let mut copy: AVec<'a, u8> = Vec::with_capacity_in(dlen, alloc);
        copy.extend_from_slice(dbytes);
        vtable_data.push((vsym, copy));
    }

    let tls_len = r.len()?;
    let mut tls: AVec<'a, ItemKey> = Vec::with_capacity_in(tls_len, alloc);
    for _ in 0..tls_len {
        tls.push(ItemKey(r.u128()?));
    }

    let traps_len = r.len()?;
    let mut traps: AVec<'a, TrapSource> = Vec::with_capacity_in(traps_len, alloc);
    for _ in 0..traps_len {
        let ordinal = r.u32()?;
        let kind = trap_kind_from_byte(r.u8()?)?;
        let site = match r.u8()? {
            0 => None,
            1 => Some((r.u128()?, r.u32()?)),
            _ => return None,
        };
        let subject = match r.u8()? {
            0 => None,
            1 => {
                let item = r.u128()?;
                let count = r.u32()?;
                let mut discriminants = [0u64; 8];
                for d in discriminants.iter_mut() {
                    *d = r.u64()?;
                }
                Some(Subject { item, count, discriminants })
            }
            _ => return None,
        };
        traps.push(TrapSource { ordinal, kind, site, subject });
    }

    let c_text_len = r.len()?;
    let c_text_slice = r.take(c_text_len)?;
    let mut c_text: AVec<'a, u8> = Vec::with_capacity_in(c_text_len, alloc);
    c_text.extend_from_slice(c_text_slice);

    // Validate trailing declared-instance rows framing (`BLZLIR02`).
    let declared_len = r.len()?;
    for _ in 0..declared_len {
        let _item = r.u128()?;
        let nlen = r.len()?;
        let _name = r.take(nlen)?;
    }
    if !r.at_end() {
        return None;
    }

    Some(BuiltLir { func, funcs, statics, c_statics, vtables, vtable_data, tls, traps, c_text })
}

/// Lowers `(tabled, name)` through `maker` into a verified, libm-prepared `BLZLIR02` payload
/// inside `scratch_frame` (reset before and after use), writing the encoded bytes into `out`.
///
/// Rejects `NORETURN` functions and any lowering/verification failure cleanly (`false`).
pub(crate) fn capture_built_lir_in<'n, G, T>(
    maker: &mut Maker<'n, G, T>,
    grant: &G,
    tabled: ItemKey,
    name: &[u8],
    machine: ExportLtoMachine,
    scratch_frame: &mut Frame,
    out: &mut AVec<'_, u8>,
) -> bool
where
    G: Grant,
    T: Typing<RecordsProgram<'n>>,
{
    scratch_frame.reset();
    let ok = {
        let scratch_erased = Erased::new(&*scratch_frame);
        let scratch = scratch_erased.handle();
        let mut declared = DeclaredList::new_in(scratch);
        match maker.build_lir_with_reach_in(grant, tabled, name, Some(&mut declared), scratch) {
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
    reset_and_trim_scratch(scratch_frame);
    ok
}

/// Maximum total raw `BLZLIR02` bytes retained in [`BlzlirBodyCache`] for Tier-1 SOTA
/// cross-function inlining within one run (Rule 18).
pub(crate) const MAX_BLZLIR_BODY_CACHE_BYTES: usize = 32 << 20;

/// Maximum distinct callee symbols cached in [`BlzlirBodyCache`] (Rule 18).
pub(crate) const MAX_BLZLIR_BODY_CACHE_ENTRIES: usize = 8_192;

/// Maximum size of one callee `BLZLIR02` payload accepted into [`BlzlirBodyCache`] (Rule 18):
/// larger functions exceed [`TIER1_INLINE_POLICY`]'s `max_callee_insts` anyway.
pub(crate) const MAX_BLZLIR_CALLEE_BYTES: usize = 256 << 10;

/// Maximum distinct transitively reachable callees decoded into a worker's scratch frame during
/// one Tier-1 SOTA compile (Rule 18).
const MAX_TIER1_CALLEES_PER_FN: usize = 64;

/// Bounded Tier-1 SOTA cross-function inlining policy (`bstr`/`regex-automata`/`memchr` wrappers).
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

/// Immutable, zero-copy shared `BLZLIR02` payload entry inside [`BlzlirBodyCache`].
#[derive(Clone)]
pub(crate) struct CachedBlzlirEntry {
    /// BLAKE3 digest of `bytes` (contributes to Rule 21 SOTA cache keys when spliced).
    pub digest: [u8; 32],
    /// Immutable shared `BLZLIR02` wire bytes (`Arc::clone` only; zero duplicate deep-clones).
    pub bytes: Arc<Vec<u8, SharedAlloc<'static>>, SharedAlloc<'static>>,
}

type BlzlirShardMap = Map<[u8; 32], CachedBlzlirEntry, FixedState, SharedAlloc<'static>>;

/// Thread-safe, bounded, 64-way cache-line-padded sharded `BLZLIR02` body cache backing Tier-1
/// SOTA cross-function `inline_guided_with_cache` (Rules 11, 12, 18, 21, 25, 86).
pub(crate) struct BlzlirBodyCache {
    shards: Vec<CachePadded<blaze_core::lock::ReadLock<BlzlirShardMap>>, SharedAlloc<'static>>,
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
        let mut shards = Vec::with_capacity_in(CODE_POOL_SHARDS, shared);
        for _ in 0..CODE_POOL_SHARDS {
            shards.push(CachePadded::new(blaze_core::lock::ReadLock::new(
                "blaze code_pool: tier1 blzlir body cache",
                Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: None }),
            )));
        }
        Self {
            shards,
            entry_count: CachePadded::new(AtomicUsize::new(0)),
            total_bytes: CachePadded::new(AtomicUsize::new(0)),
            max_bytes,
            max_entries,
            shared,
        }
    }

    /// Inserts or refreshes immutable `BLZLIR02` bytes for `symbol`, enforcing explicit byte and
    /// entry caps (Rule 18). Returns `true` when the cache was updated.
    pub(crate) fn insert(&self, symbol: CodeSymbol, blzlir_bytes: &[u8]) -> bool {
        if blzlir_bytes.len() > MAX_BLZLIR_CALLEE_BYTES || !blzlir_bytes.starts_with(BLZLIR02_MAGIC) {
            return false;
        }
        let digest = blaze_blake3::hash(blzlir_bytes);
        let shard = &self.shards[shard_of_symbol(symbol)];
        {
            let guard = shard.read();
            if let Some(existing) = guard.get(&symbol.0) {
                if existing.digest == digest {
                    return false;
                }
            } else if self.entry_count.load(Ordering::Relaxed) >= self.max_entries
                || self.total_bytes.load(Ordering::Relaxed).saturating_add(blzlir_bytes.len()) > self.max_bytes
            {
                return false;
            }
        }
        // Allocate payload outside the shard write lock (Rule 12).
        let mut copy = Vec::with_capacity_in(blzlir_bytes.len(), self.shared);
        copy.extend_from_slice(blzlir_bytes);
        let entry = CachedBlzlirEntry { digest, bytes: Arc::new_in(copy, self.shared) };

        let mut guard = shard.write();
        if let Some(existing) = guard.get(&symbol.0) {
            if existing.digest == digest {
                return false;
            }
            let prev_len = existing.bytes.len();
            if !try_adjust_budget(&self.total_bytes, prev_len, blzlir_bytes.len(), self.max_bytes) {
                return false;
            }
            guard.insert(symbol.0, entry);
            return true;
        }
        if !try_reserve_budget(&self.entry_count, 1, self.max_entries) {
            return false;
        }
        if !try_reserve_budget(&self.total_bytes, blzlir_bytes.len(), self.max_bytes) {
            self.entry_count.fetch_sub(1, Ordering::AcqRel);
            return false;
        }
        guard.insert(symbol.0, entry);
        true
    }

    /// Zero-copy lookup returning a shared `Arc` handle to the cached `BLZLIR02` bytes and digest.
    pub(crate) fn get(&self, symbol: CodeSymbol) -> Option<CachedBlzlirEntry> {
        let shard = &self.shards[shard_of_symbol(symbol)];
        let guard = shard.read();
        guard.get(&symbol.0).cloned()
    }

    #[inline]
    pub(crate) fn contains(&self, symbol: CodeSymbol) -> bool {
        let shard = &self.shards[shard_of_symbol(symbol)];
        shard.read().contains_key(&symbol.0)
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

/// Fast O(1)-skip scan of a `BLZLIR02` payload's `funcs` table (without decoding `Func`!) to
/// discover up to `limit` direct `BuiltCallee::Symbol` targets for pre-warming [`BlzlirBodyCache`].
pub(crate) fn scan_blzlir_direct_callees(
    blzlir_bytes: &[u8],
    limit: usize,
    out: &mut AVec<'_, CodeSymbol>,
) {
    if limit == 0 {
        return;
    }
    let mut r = LirReader::new(blzlir_bytes);
    let Some(magic) = r.take(8) else {
        return;
    };
    if magic != BLZLIR02_MAGIC {
        return;
    }
    let Some(func_len_u64) = r.u64() else {
        return;
    };
    let Ok(func_len) = usize::try_from(func_len_u64) else {
        return;
    };
    if r.take(func_len).is_none() {
        return;
    }
    let Some(funcs_len) = r.len() else {
        return;
    };
    for _ in 0..funcs_len {
        let Some(tag) = r.u8() else {
            return;
        };
        match tag {
            0 => {
                let Some(sym) = r.sym() else {
                    return;
                };
                if out.len() < limit {
                    out.push(sym);
                } else {
                    return;
                }
            }
            1 => {
                if r.u32().is_none() || r.u32().is_none() {
                    return;
                }
            }
            _ => return,
        }
    }
}

/// Output of Tier-1 SOTA compilation with cross-function [`BlzlirBodyCache`] inlining.
#[derive(Clone, Copy)]
pub(crate) struct CompiledSota<'t> {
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

/// Frame-scoped, read-only [`Bodies`] provider over decoded `BLZLIR02` callees from
/// [`BlzlirBodyCache`] for Tier-1 SOTA `inline_guided_with_cache` (Rules 11, 18, 25).
struct BlzlirBodies<'r, 'a> {
    root_id: BodyId,
    root: &'r BuiltLir<Alloc<'a>>,
    callees: AVec<'a, DecodedBlzlirCallee<'a>>,
    by_id: Map<BodyId, usize, FixedState, Alloc<'a>>,
}

impl<'r, 'a> BlzlirBodies<'r, 'a> {
    fn build(
        root_sym: CodeSymbol,
        root: &'r BuiltLir<Alloc<'a>>,
        cache: &BlzlirBodyCache,
        machine: ExportLtoMachine,
        scratch: Alloc<'a>,
    ) -> Self {
        let root_id = BodyId(root_sym.0);
        let mut callees: AVec<'a, DecodedBlzlirCallee<'a>> = Vec::new_in(scratch);
        let mut by_id: Map<BodyId, usize, FixedState, Alloc<'a>> = Map::new(MapOpts {
            hasher: FixedState,
            alloc: scratch,
            capacity: Some(16),
        });
        let mut visited: Set<[u8; 32], FixedState, Alloc<'a>> = Set::new(SetOpts {
            hasher: FixedState,
            alloc: scratch,
            capacity: Some(32),
        });
        visited.insert(root_sym.0);

        // Bounded BFS over direct `BuiltCallee::Symbol` edges up to `TIER1_INLINE_POLICY.max_depth`.
        let mut frontier: AVec<'a, (CodeSymbol, u8)> = Vec::new_in(scratch);
        for callee in root.funcs.iter() {
            if let BuiltCallee::Symbol(sym) = *callee
                && visited.insert(sym.0)
            {
                frontier.push((sym, 1));
            }
        }
        let mut head = 0usize;
        while head < frontier.len() && callees.len() < MAX_TIER1_CALLEES_PER_FN {
            let (sym, depth) = frontier[head];
            head += 1;
            let Some(entry) = cache.get(sym) else {
                continue;
            };
            let Some(mut decoded) = decode_built_lir_in(entry.bytes.as_slice(), scratch) else {
                continue;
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
                    if let BuiltCallee::Symbol(next_sym) = *next
                        && visited.insert(next_sym.0)
                    {
                        frontier.push((next_sym, depth.saturating_add(1)));
                    }
                }
            }
            let idx = callees.len();
            callees.push(DecodedBlzlirCallee { sym, digest: entry.digest, built: decoded });
            by_id.insert(BodyId(sym.0), idx);
        }

        Self { root_id, root, callees, by_id }
    }

    #[inline]
    fn built_of(&self, id: BodyId) -> Option<&BuiltLir<Alloc<'a>>> {
        if id == self.root_id {
            return Some(self.root);
        }
        let &idx = self.by_id.get(&id)?;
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
        let &cidx = self.by_id.get(&cid)?;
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

fn put_at_place<T: Copy>(vec: &mut AVec<'_, T>, place: usize, val: T, fill: T) {
    if place >= vec.len() {
        vec.resize(place + 1, fill);
    }
    vec[place] = val;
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

fn emit_sota_code_record_with_cache_in<'a>(
    root_symbol: CodeSymbol,
    blzlir_bytes: &[u8],
    body_cache: Option<&BlzlirBodyCache>,
    machine: ExportLtoMachine,
    scratch: Alloc<'a>,
) -> Option<([u8; 32], AVec<'a, u8>, AVec<'a, ([u8; 32], [u8; 32])>)> {
    let mut built = decode_built_lir_in(blzlir_bytes, scratch)?;
    prepare_built_lir_in_place(&mut built, machine, scratch).ok()?;
    let verified_pre = blaze_lir::verify::verify_in(built.func.view(), scratch).ok()?;

    let orig_unreachables = verified_pre
        .view()
        .ops
        .iter()
        .filter(|&&op| Op::from_byte(op) == Some(Op::Unreachable))
        .count();

    // Cross-function Tier-1 SOTA inlining through bounded `BLZLIR02`-backed `BlzlirBodies`.
    // Declared before `funcs`/`c_statics` so any borrowed C symbol slices from spliced callees
    // strictly outlive `funcs`/`c_statics` across `emit_code_record_for_machine`.
    let bodies_opt = body_cache
        .map(|cache| BlzlirBodies::build(root_symbol, &built, cache, machine, scratch))
        .filter(|b| !b.callees.is_empty());

    let mut funcs: AVec<'a, Callee<'_>> = Vec::with_capacity_in(built.funcs.len(), scratch);
    for place in 0..built.funcs.len() {
        funcs.push(resolve_built_callee(&built, place)?);
    }
    let mut statics: AVec<'a, ItemKey> = Vec::with_capacity_in(built.statics.len(), scratch);
    statics.extend_from_slice(built.statics.as_slice());
    let mut c_statics: AVec<'a, ForeignStatic<'_>> =
        Vec::with_capacity_in(built.c_statics.len(), scratch);
    for cs in built.c_statics.iter() {
        let st = usize::try_from(cs.start).ok()?;
        let end = st.checked_add(usize::try_from(cs.len).ok()?)?;
        let cname = core::str::from_utf8(built.c_text.get(st..end)?).ok()?;
        c_statics.push(ForeignStatic { item: cs.item, name: cname, weak: cs.weak });
    }
    let mut vtables: AVec<'a, CodeSymbol> = Vec::with_capacity_in(built.vtables.len(), scratch);
    vtables.extend_from_slice(built.vtables.as_slice());
    let mut tls: AVec<'a, ItemKey> = Vec::with_capacity_in(built.tls.len(), scratch);
    tls.extend_from_slice(built.tls.as_slice());

    let mut inlined_callees: AVec<'a, ([u8; 32], [u8; 32])> = Vec::new_in(scratch);
    let mut inlined_func: Option<blaze_lir::Func<Alloc<'a>>> = None;

    if let Some(ref bodies) = bodies_opt {
        let mut summaries: Map<BodyId, FnSummary, FixedState, Alloc<'a>> = Map::new(MapOpts {
            hasher: FixedState,
            alloc: scratch,
            capacity: Some(bodies.callees.len().saturating_add(1)),
        });
        if let Ok(guided) = inline_guided_with_cache(
            verified_pre.view(),
            BodyId(root_symbol.0),
            bodies,
            &NoWeights,
            TIER1_INLINE_POLICY,
            &mut summaries,
            scratch,
        ) && !guided.read.is_empty()
        {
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
                        put_at_place(&mut funcs, place, callee, Callee::Symbol(CodeSymbol([0; 32])));
                    }
                    RefKind::Static => {
                        let Some(&item) = src_built.statics.get(src_place) else {
                            import_ok = false;
                            break;
                        };
                        put_at_place(&mut statics, place, item, ItemKey(0));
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
                        put_at_place(&mut vtables, place, vsym, CodeSymbol([0; 32]));
                    }
                    RefKind::Tls => {
                        let Some(&item) = src_built.tls.get(src_place) else {
                            import_ok = false;
                            break;
                        };
                        put_at_place(&mut tls, place, item, ItemKey(0));
                    }
                    RefKind::Data => {
                        import_ok = false;
                        break;
                    }
                }
            }
            if import_ok {
                for &read_id in guided.read.iter() {
                    if let Some(&cidx) = bodies.by_id.get(&read_id)
                        && let Some(c) = bodies.callees.get(cidx)
                    {
                        inlined_callees.push((c.sym.0, c.digest));
                    }
                }
                inlined_callees.sort_unstable();
                inlined_callees.dedup();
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
    let _view = CodeView::read(code.as_slice()).ok()?;
    let record_id = blaze_blake3::hash(code.as_slice());
    Some((record_id, code, inlined_callees))
}

fn emit_sota_code_record_in<'a>(
    blzlir_bytes: &[u8],
    machine: ExportLtoMachine,
    scratch: Alloc<'a>,
) -> Option<([u8; 32], AVec<'a, u8>)> {
    emit_sota_code_record_with_cache_in(CodeSymbol([0; 32]), blzlir_bytes, None, machine, scratch)
        .map(|(record_id, code, _)| (record_id, code))
}

/// Compiles a cached `BLZLIR02` payload to a sealed SOTA `CodeRecord` for `machine` inside the
/// worker's resettable `worker_frame`, optionally inlining cross-function callees from
/// `body_cache` via `blaze_lir::inline::inline_guided_with_cache` and returning the exact sorted
/// `inlined_callees` (`(callee_symbol, blzlir_digest)`) for Rule 21 cache keying.
pub(crate) fn compile_blzlir_to_sota_with_cache_in<'t>(
    symbol: CodeSymbol,
    blzlir_bytes: &[u8],
    body_cache: Option<&BlzlirBodyCache>,
    machine: ExportLtoMachine,
    worker_frame: &mut Frame,
    out_arena: &ArenaLocal<'t>,
) -> Option<CompiledSota<'t>> {
    worker_frame.reset();
    let result = {
        let erased = Erased::new(&*worker_frame);
        emit_sota_code_record_with_cache_in(
            symbol,
            blzlir_bytes,
            body_cache,
            machine,
            erased.handle(),
        )
        .map(|(record_id, code, inlined)| {
            let code_bytes: &'t [u8] = out_arena.alloc_slice_copy(code.as_slice());
            let inlined_callees: &'t [([u8; 32], [u8; 32])] = if inlined.is_empty() {
                &[]
            } else {
                out_arena.alloc_slice_copy(inlined.as_slice())
            };
            CompiledSota { record_id, code_bytes, inlined_callees }
        })
    };
    reset_and_trim_scratch(worker_frame);
    result
}

/// Compiles a cached `BLZLIR02` payload to a sealed SOTA `CodeRecord` for `machine` inside the
/// worker's resettable `worker_frame`, copying only the finished record bytes into `out_arena`.
///
/// Supports both position-free and positioned (`view.positions() > 0`) functions; late-bound
/// `core::panic::Location` `values` are resolved by the parent via `for_publication` before
/// shipping `TierUpReady` or embedding in `BZBI01`.
///
/// Returns `None` if legalization requires extra undeclared soft-float symbols.
pub(crate) fn compile_blzlir_to_sota_in<'t>(
    blzlir_bytes: &[u8],
    machine: ExportLtoMachine,
    worker_frame: &mut Frame,
    out_arena: &ArenaLocal<'t>,
) -> Option<([u8; 32], &'t [u8])> {
    compile_blzlir_to_sota_with_cache_in(
        CodeSymbol([0; 32]),
        blzlir_bytes,
        None,
        machine,
        worker_frame,
        out_arena,
    )
    .map(|c| (c.record_id, c.code_bytes))
}

/// Variant of [`compile_blzlir_to_sota_in`] returning owned record bytes in `SharedAlloc<'static>`.
#[allow(dead_code, reason = "available for callers persisting SOTA records without a TierUp Arena")]
pub(crate) fn compile_blzlir_to_sota_shared(
    blzlir_bytes: &[u8],
    machine: ExportLtoMachine,
    worker_frame: &mut Frame,
    shared: SharedAlloc<'static>,
) -> Option<([u8; 32], Vec<u8, SharedAlloc<'static>>)> {
    worker_frame.reset();
    let result = {
        let erased = Erased::new(&*worker_frame);
        emit_sota_code_record_in(blzlir_bytes, machine, erased.handle()).map(|(record_id, code)| {
            let mut owned = Vec::with_capacity_in(code.len(), shared);
            owned.extend_from_slice(code.as_slice());
            (record_id, owned)
        })
    };
    reset_and_trim_scratch(worker_frame);
    result
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;

    use super::*;

    #[test]
    fn dep_body_ir_pool_claims_once_and_shares_bytes() {
        let shared = heap().shared();
        let pool = DepBodyIrPool::new_in(shared);
        let item = ItemKey(0x1234_5678);

        assert!(pool.try_claim(item), "first claim succeeds");
        assert!(!pool.try_claim(item), "second claim is deduplicated");
        assert!(pool.get(item).is_none());

        pool.insert_bytes(item, b"BZIR01-payload");
        let got = pool.get(item).expect("cached bytes");
        assert_eq!(got.as_slice(), b"BZIR01-payload");

        // Re-inserting another payload for the same item is a no-op.
        pool.insert_bytes(item, b"other");
        let got2 = pool.get(item).expect("still original bytes");
        assert_eq!(got2.as_slice(), b"BZIR01-payload");
    }

    #[test]
    fn sharded_dep_pool_and_blzlir_cache_handle_concurrent_access_and_exact_caps() {
        use std::sync::Barrier;

        let shared = heap().shared();
        let pool = Arc::new_in(DepBodyIrPool::new_in(shared), shared);
        let cache = Arc::new_in(BlzlirBodyCache::with_limits_in(4096, 64, shared), shared);
        let threads = 8usize;
        let keys_per_round = 128usize;
        let claims = AtomicUsize::new(0);
        let barrier = Barrier::new(threads);

        std::thread::scope(|scope| {
            for t in 0..threads {
                let p = Arc::clone(&pool);
                let c = Arc::clone(&cache);
                let b = &barrier;
                let claims_ref = &claims;
                scope.spawn(move || {
                    b.wait();
                    for k in 0..keys_per_round {
                        let item = ItemKey((k as u128).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x55AA);
                        if p.try_claim(item) {
                            claims_ref.fetch_add(1, Ordering::Relaxed);
                            p.insert_bytes(item, b"BZIR01-sharded");
                        }
                        if let Some(got) = p.get(item) {
                            assert_eq!(got.as_slice(), b"BZIR01-sharded");
                        }

                        let sym = CodeSymbol(blaze_blake3::hash(&k.to_le_bytes()));
                        let mut payload = [0u8; 24];
                        payload[..8].copy_from_slice(BLZLIR02_MAGIC);
                        payload[8..16].copy_from_slice(&(k as u64).to_le_bytes());
                        payload[16..24].copy_from_slice(&((t & 1) as u64).to_le_bytes());
                        let _ = c.insert(sym, &payload);
                        if let Some(hit) = c.get(sym) {
                            assert!(hit.bytes.as_slice().starts_with(BLZLIR02_MAGIC));
                            assert_eq!(hit.digest, blaze_blake3::hash(hit.bytes.as_slice()));
                        }
                    }
                });
            }
        });

        assert_eq!(claims.load(Ordering::Acquire), keys_per_round, "each key must be claimed exactly once");
        assert!(cache.len() <= 64, "entry cap must hold across 64 shards: got {}", cache.len());
        assert!(cache.total_bytes() <= 4096, "byte cap must hold across 64 shards: got {}", cache.total_bytes());
        assert_eq!(cache.len(), 64, "cache should fill to exact entry cap");
        assert_eq!(cache.total_bytes(), 64 * 24, "total bytes must match exact inserted entries");
    }

    #[test]
    fn decode_built_lir_rejects_bad_magic_and_truncated_input() {
        let alloc = heap().alloc();
        assert!(decode_built_lir_in(b"", alloc).is_none());
        assert!(decode_built_lir_in(b"NOTLIR02\0\0\0\0\0\0\0\0", alloc).is_none());
        assert!(decode_built_lir_in(b"BLZLIR02\x01\0\0", alloc).is_none());
    }

    #[test]
    fn blzlir_body_cache_enforces_bounds_and_inlines_cross_function_callee_in_tier1_sota() {
        use blaze_lir::{
            BlockKind, Flags, Op, Ty,
            builder::{Builder as LirBuilder, Full, Param, Variadic},
            func::{Conv, RefKind},
        };
        use blaze_mem::Arena;

        let shared = heap().shared();
        let alloc = heap().alloc();
        let machine = crate::own_process::portable_sota_machine(blaze_emit::Isa {
            os: blaze_emit::Os::MacOs,
            lse: true,
        });

        let sym_caller = CodeSymbol(blaze_blake3::hash(b"tier1_sota_test::caller"));
        let sym_helper = CodeSymbol(blaze_blake3::hash(b"tier1_sota_test::helper"));

        let encode_one = |func: blaze_lir::Func<Alloc<'static>>, funcs: &[BuiltCallee]| -> AVec<'static, u8> {
            let mut funcs_v: AVec<'static, BuiltCallee> = Vec::with_capacity_in(funcs.len(), alloc);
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
            encode_built_lir_in(&built, &declared, alloc, &mut out).expect("encode BLZLIR02");
            out
        };

        // helper_v1(x: i64) -> i64 { x * 7 + 3 }
        let build_helper = |mul_k: u64, add_k: u64| -> AVec<'static, u8> {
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
        let mut scanned: AVec<'_, CodeSymbol> = Vec::new_in(alloc);
        scan_blzlir_direct_callees(caller_blzlir.as_slice(), 8, &mut scanned);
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
        let mut wf = Frame::new(bstd::mem::Tag::Other).expect("worker frame");
        let arena = Arena::new(bstd::mem::Tag::Other);
        let local = arena.local();

        let isolated = compile_blzlir_to_sota_with_cache_in(
            sym_caller,
            caller_blzlir.as_slice(),
            None,
            machine,
            &mut wf,
            &local,
        )
        .expect("isolated Tier-1 SOTA compile succeeds");
        assert!(isolated.inlined_callees.is_empty());
        let isolated_view = CodeView::read(isolated.code_bytes).expect("valid CodeView");
        assert!(isolated_view.targets() >= 1, "isolated compile must keep call target to helper");

        // Compile `caller` WITH cache containing `helper_v1` -> inlines `helper_v1` completely!
        let cache = BlzlirBodyCache::new_in(shared);
        assert!(cache.insert(sym_helper, helper_v1.as_slice()));
        let inlined_v1 = compile_blzlir_to_sota_with_cache_in(
            sym_caller,
            caller_blzlir.as_slice(),
            Some(&cache),
            machine,
            &mut wf,
            &local,
        )
        .expect("cross-function Tier-1 SOTA compile succeeds");
        let expected_v1_digest = blaze_blake3::hash(helper_v1.as_slice());
        assert_eq!(inlined_v1.inlined_callees, &[(sym_helper.0, expected_v1_digest)]);
        let inlined_v1_view = CodeView::read(inlined_v1.code_bytes).expect("valid CodeView");
        assert_eq!(
            inlined_v1_view.targets(),
            0,
            "inlined Tier-1 SOTA caller must have zero remaining external call targets"
        );

        // Refresh cache with edited `helper_v2` -> `inlined_callees` digest AND `record_id` MUST change (Rule 21)!
        assert!(cache.insert(sym_helper, helper_v2.as_slice()));
        let inlined_v2 = compile_blzlir_to_sota_with_cache_in(
            sym_caller,
            caller_blzlir.as_slice(),
            Some(&cache),
            machine,
            &mut wf,
            &local,
        )
        .expect("recompiled cross-function Tier-1 SOTA succeeds");
        let expected_v2_digest = blaze_blake3::hash(helper_v2.as_slice());
        assert_ne!(expected_v1_digest, expected_v2_digest);
        assert_eq!(inlined_v2.inlined_callees, &[(sym_helper.0, expected_v2_digest)]);
        assert_ne!(
            inlined_v1.record_id, inlined_v2.record_id,
            "edited callee body must yield distinct SOTA CodeRecord bytes"
        );
    }
}
