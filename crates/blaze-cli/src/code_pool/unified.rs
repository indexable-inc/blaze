//! Unified `BZIR01` fast-path lowering, `DepBodyIrPool`, `BLZLIR02` LIR capture/codec, and
//! `compile_blzlir_to_sota_in` SOTA emission (Rules 3, 11, 16, 18, 25, 30, 51).
//!
//! Replaces the duplicated `BZIR01` and `BLZLIR02` helpers previously scattered across
//! `run_parent.rs`, `build/walk_cache.rs`, and `own_process.rs` with ONE canonical home.

use core::alloc::Allocator;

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
use blaze_mem::ArenaLocal;
use blaze_own::{AVec, Alloc, Arc, Erased, SharedAlloc, Vec};
use blaze_typeck::ItemKey;
use bstd::mem::Frame;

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

struct DepBodyIrPoolInner {
    attempted: Set<ItemKey, FixedState, SharedAlloc<'static>>,
    bytes: Map<ItemKey, Arc<Vec<u8, SharedAlloc<'static>>, SharedAlloc<'static>>, FixedState, SharedAlloc<'static>>,
    total_bytes: usize,
}

/// Thread-safe, bounded per-build cache and single-attempt gate for newly encoded `core`/`std`/dep
/// `BZIR01` unified body IR records so parallel workers encode each missing `ItemKey` at most once
/// and immediately share verified `BZIR01` bytes with sibling workers and LTO (Rules 11, 16, 18, 25).
pub(crate) struct DepBodyIrPool {
    inner: blaze_core::lock::ReadLock<DepBodyIrPoolInner>,
    shared: SharedAlloc<'static>,
}

impl DepBodyIrPool {
    pub(crate) fn new_in(shared: SharedAlloc<'static>) -> Self {
        Self {
            inner: blaze_core::lock::ReadLock::new(
                "blaze code_pool: dep bzir01 pool",
                DepBodyIrPoolInner {
                    attempted: Set::new(SetOpts { hasher: FixedState, alloc: shared, capacity: Some(1024) }),
                    bytes: Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: Some(1024) }),
                    total_bytes: 0,
                },
            ),
            shared,
        }
    }

    /// Claims one-shot encoding ownership for `item`; returns `false` if already attempted or at cap.
    pub(crate) fn try_claim(&self, item: ItemKey) -> bool {
        {
            let guard = self.inner.read();
            if guard.attempted.contains(&item) || guard.attempted.len() >= MAX_DEP_BZIR_ATTEMPTED {
                return false;
            }
        }
        let mut guard = self.inner.write();
        if guard.attempted.len() >= MAX_DEP_BZIR_ATTEMPTED {
            return false;
        }
        guard.attempted.insert(item)
    }

    /// Publishes verified `BZIR01` bytes for `item` into the bounded in-memory pool for same-build
    /// reuse across subsequent monomorphizations and LTO rows.
    pub(crate) fn insert_bytes(&self, item: ItemKey, data: &[u8]) {
        let mut guard = self.inner.write();
        if guard.bytes.contains_key(&item) {
            return;
        }
        let next_total = guard.total_bytes.saturating_add(data.len());
        if next_total > MAX_INMEM_DEP_BZIR_BYTES {
            return;
        }
        let mut copy = Vec::with_capacity_in(data.len(), self.shared);
        copy.extend_from_slice(data);
        guard.bytes.insert(item, Arc::new_in(copy, self.shared));
        guard.total_bytes = next_total;
    }

    /// Returns a zero-copy shared handle to a newly encoded `BZIR01` buffer for `item`, if cached.
    pub(crate) fn get(
        &self,
        item: ItemKey,
    ) -> Option<Arc<Vec<u8, SharedAlloc<'static>>, SharedAlloc<'static>>> {
        let guard = self.inner.read();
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

fn emit_sota_code_record_in<'a>(
    blzlir_bytes: &[u8],
    machine: ExportLtoMachine,
    scratch: Alloc<'a>,
) -> Option<([u8; 32], AVec<'a, u8>)> {
    let mut built = decode_built_lir_in(blzlir_bytes, scratch)?;
    prepare_built_lir_in_place(&mut built, machine, scratch).ok()?;
    let verified = blaze_lir::verify::verify_in(built.func.view(), scratch).ok()?;

    let c_text = built.c_text.as_slice();
    let mut funcs: AVec<'_, Callee<'_>> = Vec::with_capacity_in(built.funcs.len(), scratch);
    for callee in built.funcs.iter() {
        match *callee {
            BuiltCallee::Symbol(sym) => funcs.push(Callee::Symbol(sym)),
            BuiltCallee::C { start, len } => {
                let st = usize::try_from(start).ok()?;
                let end = st.checked_add(usize::try_from(len).ok()?)?;
                let cname = core::str::from_utf8(c_text.get(st..end)?).ok()?;
                funcs.push(Callee::C(cname));
            }
        }
    }
    let mut c_statics: AVec<'_, ForeignStatic<'_>> =
        Vec::with_capacity_in(built.c_statics.len(), scratch);
    for cs in built.c_statics.iter() {
        let st = usize::try_from(cs.start).ok()?;
        let end = st.checked_add(usize::try_from(cs.len).ok()?)?;
        let cname = core::str::from_utf8(c_text.get(st..end)?).ok()?;
        c_statics.push(ForeignStatic { item: cs.item, name: cname, weak: cs.weak });
    }
    let names = InstanceNames {
        funcs: funcs.as_slice(),
        statics: built.statics.as_slice(),
        c_statics: c_statics.as_slice(),
        vtables: built.vtables.as_slice(),
        tls: built.tls.as_slice(),
    };
    let (code, extra_declared) = emit_code_record_for_machine(
        verified,
        &names,
        Routines::NONE,
        built.traps.as_slice(),
        machine,
        scratch,
    )
    .ok()?;
    if !extra_declared.is_empty() {
        return None;
    }
    let _view = CodeView::read(code.as_slice()).ok()?;
    let record_id = blaze_blake3::hash(code.as_slice());
    Some((record_id, code))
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
    worker_frame.reset();
    let result = {
        let erased = Erased::new(&*worker_frame);
        emit_sota_code_record_in(blzlir_bytes, machine, erased.handle()).map(|(record_id, code)| {
            let persisted: &'t [u8] = out_arena.alloc_slice_copy(code.as_slice());
            (record_id, persisted)
        })
    };
    reset_and_trim_scratch(worker_frame);
    result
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
    fn decode_built_lir_rejects_bad_magic_and_truncated_input() {
        let alloc = heap().alloc();
        assert!(decode_built_lir_in(b"", alloc).is_none());
        assert!(decode_built_lir_in(b"NOTLIR02\0\0\0\0\0\0\0\0", alloc).is_none());
        assert!(decode_built_lir_in(b"BLZLIR02\x01\0\0", alloc).is_none());
    }
}
