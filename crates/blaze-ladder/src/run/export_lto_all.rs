//! Whole-program all-crate bottom-up content-addressed ThinLTO for `blaze build --release`.
//!
//! Covers every reached `RowKind::Instance` (`Workspace`, `Locked`, and `Toolchain`) with no
//! workspace-only seeding restriction or fixed BFS body cap:
//!
//! 1. **Zero-LIR-decode direct call graph**: extracts direct `SiteKind::Call` (and AArch64 tail
//!    `br x16`) edges across EVERY non-stub reached `RowKind::Instance` (`Workspace`, `Locked`
//!    third-party crates, and `Toolchain` `core`/`alloc`/`std`) from existing `HomeCodeStore`
//!    `CodeView` records, and runs deterministic iterative Tarjan SCC decomposition into
//!    reverse-topological (callees-first) wavefront levels.
//! 2. **Bottom-up Merkle SCC cache (`BLZOLT01` in `Namespace::LOCAL`)**: every SCC's key folds
//!    `(schema, producer, host machine, inline policy, size bounds, soft-float routines, SCC
//!    members' `(symbol, lir_key, is_workspace, persisted_pgo)`, sorted cross-SCC direct callees'
//!    `lto_key`)`. Unchanged `core`/`alloc`/`std`/third-party/workspace SCCs hit `BLZOLT01`
//!    directly with **zero** `BLZLIR02` decode, **zero** `simplify_body`, **zero** inlining,
//!    **zero** emission, and **zero** heap copy of emitted `CodeRecord`s!
//! 3. **Bounded streaming wavefront batches + caller-refcounted `InlineBody` frontier**: missed
//!    SCCs in each wavefront level are processed in bounded batches (`<= 4096` bodies), fetching
//!    missing `BuiltLir`s in parallel via [`ExportLirBuilder`], moving `Func` without cloning,
//!    inlining against self-contained lower-SCC `InlineBody`s, emitting with host-ISA opt +
//!    bottom-up IPRA, writing `BLZOLT01` straight to `Namespace::LOCAL`, and evicting finished
//!    `InlineBody`s once their callers complete (with a 128 MiB cap and lazy reload from mmap).

use blaze_code::datum::{DatumView, OWN_DATUM};
use blaze_code::record::{CodeView, SiteKind, Space, Symbol, Target as CodeTarget};
use blaze_emit::{
    AbiFnInput, CallConvKind, CallMode, EmitError, InternalFastRole, Named, Names,
    OptRecordAbiOpts, Optimizer, Outside, RecordEmitError, RoutinePlaces, ScratchOrder,
    ZeroAbiOpts, can_use_internal_fast_a64, plan_module_abi,
};
use blaze_hash::{FixedState, Map, MapOpts, Set, SetOpts};
use blaze_lir::{
    Block, BlockKind, Flags, Op, Ty,
    body::{Bodies, BodyId, DatumId, Target},
    func::{FnAttrs, Inline, ParamKind, RefId, RefKind, RefRec, SigId},
    inline::{
        ImportedRef, InlineError, InlinePolicy, NoWeights, inline_guided_with_cache,
    },
    lto::{
        DagReadyHeap, LtoNodeWatch, LtoRunner, ModuleBody, OptimizedBody, SccOrder,
        lto_optimize_module_par_with_watch, tarjan_sccs,
    },
    pgo::{BodyWeight, PgoSiteTable, SiteEntry},
    simplify::{
        SimplifyError,
        devirt::{
            DirectTarget, IndirectTarget, direct_devirt, find_direct_func_addr_site,
            find_vtable_load_site, sig_fingerprint, speculative_devirt,
        },
        simplify_linear,
    },
    summary::FnSummary,
    verify,
};
use blaze_own::{AVec, Alloc, BrandedAlloc, LinearGuard, SharedAlloc, Vec, with_brand};
use blaze_tier::record::{
    Declare as TierDeclare, DeclaredKind as TierDeclaredKind, Declares as TierDeclares,
    MAGIC as BZCODE10_MAGIC, RelocKind, declare as declare_bzcode10, encode as encode_bzcode10,
    read as read_bzcode10, seal_x86_64,
};
use blaze_tier::{Arch, CallClobbers, Machine, Reg, RegSet, Tier as TierTrait, TierError};
use blaze_typeck::ItemKey;

use super::{
    AotTierPolicy, BodyHeat, BuiltCallee, BuiltForeignStatic, BuiltLir, ByteReader, DeclaredRow,
    ExportLtoCache, ExportLtoError, ExportLtoOpts, ExportLtoTimes, HotCandidate, HotTier,
    LoopHeat, LtoBodyOut, Maker, NoPgoBehavior, ParLtoErr, RecordsProgram, SymIndexMap, Typing,
    compute_loop_heat, decode_built_lir, encode_built_lir, find_body_idx,
    has_normal_return, is_zero_call_leaf, lower_ieee_libm_calls, push_len, push_u32, push_u64,
    push_u128, push_vtable_datum, put_at, should_expand_non_seed, should_keep_non_seed,
    EXPORT_PGO_PROFILE_DOMAIN, HOT_CALLER_HEAT_DIV, HOT_LEAF_THRESHOLD, MAX_IMPORT_HOPS,
    MAX_LOOP_DEPTH_EXP, PGO_DECAY_DEN, PGO_DECAY_NUM, STATIC_STRAIGHT_LINE_WEIGHT,
};
use crate::body_ids::{Grant, Walk};
use crate::code_records::{Callee, CodeRecordError, InstanceNames, Routed, emit_code_record_for_machine_with_abi};
use crate::front2::builtins_shim::{BoundRef, Routines};
use crate::run::make_one::func_needs_soft_float;
use crate::symbols::{static_symbol, tls_symbol};

/// Magic + format version for bottom-up Merkle-keyed per-SCC post-LTO records (`Namespace::LOCAL`).
pub const LTO_SCC_CACHE_MAGIC: &[u8; 8] = b"BLZOLT01";
/// Hash domain for deterministic bottom-up Tarjan SCC LTO keys (Rule 21, Rule 25).
/// Bumped to v7 after closing cross-SCC/non-`adj` inlining, devirt, Zero-ABI, IPRA, and
/// `force_emitted` `InlineBody` Rule-21 leaks (`#3076`), plus hashing PGO indirect sites.
const EXPORT_LTO_SCC_KEY_DOMAIN: &str = "blaze v2 export lto scc 7";
/// Hash domain for deriving one SCC member's `BLZOLT01` store key from its SCC key.
const EXPORT_LTO_MEMBER_KEY_DOMAIN: &str = "blaze v2 export lto member 1";
/// Hash domain for deriving a distinct `BLZOLT01` store key when an LIR-only row is force-emitted
/// despite normally being skipped (cold/oversized), avoiding `TwoValues` collisions (Rule 21)
/// with a `CachedLtoStatus::Skipped` tombstone written under the regular member key.
const EXPORT_LTO_FORCE_EMIT_KEY_DOMAIN: &str = "blaze v2 export lto force emit 1";

/// Returns `true` iff `(from_node -> to_node)` is a sorted direct-call edge in the CSR call graph
/// `adj` hashed by [`compute_scc_lto_keys`] (Rule 21: O(log deg), zero allocations).
#[inline]
fn has_adj_edge(adj_offsets: &[u32], adj: &[u32], from_node: usize, to_node: usize) -> bool {
    let Ok(target_u32) = u32::try_from(to_node) else {
        return false;
    };
    let start = usize::try_from(adj_offsets.get(from_node).copied().unwrap_or(0)).unwrap_or(0);
    let end = usize::try_from(adj_offsets.get(from_node.saturating_add(1)).copied().unwrap_or(0))
        .unwrap_or(start);
    adj.get(start..end).is_some_and(|edges| edges.binary_search(&target_u32).is_ok())
}

/// Returns `true` iff `to_node` is reachable from `from_node` in `adj` within `max_hops` edges
/// (`max_hops == 1` reduces to [`has_adj_edge`]), proving `to_node`'s `lto_key` is transitively
/// hashed into `from_node`'s Merkle `BLZOLT01` key (Rule 21). Bounded, zero heap allocation.
fn is_adj_reachable(
    adj_offsets: &[u32],
    adj: &[u32],
    from_node: usize,
    to_node: usize,
    max_hops: u8,
) -> bool {
    if has_adj_edge(adj_offsets, adj, from_node, to_node) {
        return true;
    }
    if max_hops <= 1 {
        return false;
    }
    let mut stack: [(usize, u8); 64] = [(0, 0); 64];
    let mut sp = 0usize;
    let start = usize::try_from(adj_offsets.get(from_node).copied().unwrap_or(0)).unwrap_or(0);
    let end = usize::try_from(adj_offsets.get(from_node.saturating_add(1)).copied().unwrap_or(0))
        .unwrap_or(start);
    for &next_u32 in adj.get(start..end).unwrap_or(&[]) {
        if let Ok(next) = usize::try_from(next_u32)
            && next != from_node
            && sp < stack.len()
        {
            stack[sp] = (next, max_hops - 1);
            sp += 1;
        }
    }
    while sp > 0 {
        sp -= 1;
        let (cur, rem) = stack[sp];
        if has_adj_edge(adj_offsets, adj, cur, to_node) {
            return true;
        }
        if rem <= 1 {
            continue;
        }
        let s = usize::try_from(adj_offsets.get(cur).copied().unwrap_or(0)).unwrap_or(0);
        let e = usize::try_from(adj_offsets.get(cur.saturating_add(1)).copied().unwrap_or(0))
            .unwrap_or(s);
        for &next_u32 in adj.get(s..e).unwrap_or(&[]) {
            if let Ok(next) = usize::try_from(next_u32)
                && next != cur
                && next != from_node
                && sp < stack.len()
            {
                stack[sp] = (next, rem - 1);
                sp += 1;
            }
        }
    }
    false
}

fn force_emit_lto_key(lto_key: [u8; 32]) -> [u8; 32] {
    let mut h = blaze_ids::Hasher::new(EXPORT_LTO_FORCE_EMIT_KEY_DOMAIN);
    h.update(&lto_key);
    h.finish().0
}

/// Maximum bodies processed together in one wavefront batch so peak RAM stays flat even on
/// 780k-function binaries (Rule 18, Rule 50).
const WAVEFRONT_BATCH_BODIES: usize = 4096;
/// Maximum in-memory bytes of cached `InlineBody`s held in the active wavefront frontier before
/// evicting already-persisted entries (which reload lazily from `BLZOLT01` if a higher caller needs
/// them).
const MAX_FRONTIER_INLINE_BYTES: usize = 128 << 20;

const HEAT_FLAG_ELIGIBLE: u8 = 1 << 0;
const HEAT_FLAG_CAN_CALLER_BONUS: u8 = 1 << 1;
const HEAT_FLAG_IS_HOT_LEAF: u8 = 1 << 2;
const HEAT_FLAG_HAS_OWN_HEAT: u8 = 1 << 3;
const HEAT_FLAG_HAS_INLINE_BODY: u8 = 1 << 4;

/// Demand-driven batch `BuiltLir` builder seam for whole-program export LTO (Rule 14, Rule 78).
///
/// Unit tests and direct callers may lower missing rows sequentially via [`MakerLirBuilder`];
/// production CLI export (`NoFallbackLirBuilder`) fails with [`ExportLtoError::MissingBuiltLir`]
/// because `export_walk` persists every keyed `BLZLIR02` atomically before its `BLZLRS01` stub
/// and supplies unkeyed rows via [`ExportLtoCache::unkeyed_lir`] (Rule 3).
pub trait ExportLirBuilder {
    fn build_lir_batch(
        &mut self,
        rows: &[usize],
        machine: Machine,
        shared: SharedAlloc<'static>,
        alloc: Alloc<'_>,
    ) -> Result<
        Vec<(BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>), SharedAlloc<'static>>,
        ExportLtoError,
    >;

    fn prepare_routines(&self) -> Result<Option<BoundRef<'_>>, CodeRecordError>;
}

/// Sequential [`ExportLirBuilder`] backed directly by a single-threaded [`Maker`].
pub struct MakerLirBuilder<'w, 'm, 'n, G: Grant, T: Typing<RecordsProgram<'n>>, F> {
    walk: &'w Walk<'w>,
    maker: &'m mut Maker<'n, G, T>,
    grant_for: F,
}

impl<'w, 'm, 'n, G: Grant, T: Typing<RecordsProgram<'n>>, F: FnMut(ItemKey) -> Option<G>>
    MakerLirBuilder<'w, 'm, 'n, G, T, F>
{
    pub fn new(walk: &'w Walk<'w>, maker: &'m mut Maker<'n, G, T>, grant_for: F) -> Self {
        Self { walk, maker, grant_for }
    }
}

impl<'w, 'm, 'n, G: Grant, T: Typing<RecordsProgram<'n>>, F: FnMut(ItemKey) -> Option<G>> ExportLirBuilder
    for MakerLirBuilder<'w, 'm, 'n, G, T, F>
{
    fn build_lir_batch(
        &mut self,
        rows: &[usize],
        machine: Machine,
        shared: SharedAlloc<'static>,
        alloc: Alloc<'_>,
    ) -> Result<
        Vec<(BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>), SharedAlloc<'static>>,
        ExportLtoError,
    > {
        let mut out = Vec::with_capacity_in(rows.len(), shared);
        let mut lto_decl = crate::body_ids::DeclaredList::new_in(alloc);
        for &row in rows {
            let tabled = self.walk.tabled(row);
            let symbol = self.walk.symbol(row);
            let name = self.walk.name(row);
            let Some(grant) = (self.grant_for)(tabled) else {
                return Err(ExportLtoError::NotRunnable { symbol: symbol.0, tabled });
            };
            let enclosers = crate::body_ids::local_enclosers_of(self.walk, row, tabled);
            if !enclosers.locals().is_empty() {
                self.maker.prepare_local(enclosers.locals(), enclosers.enclosers());
            }
            lto_decl.clear();
            let mut built = self
                .maker
                .build_lir_with_reach_in(&grant, tabled, name, Some(&mut lto_decl), shared)
                .map_err(|error| ExportLtoError::BuildLir { symbol: symbol.0, error })?;
            let mut declared: Vec<DeclaredRow, SharedAlloc<'static>> =
                Vec::with_capacity_in(lto_decl.len(), shared);
            for idx in 0..lto_decl.len() {
                let (decl_tabled, decl_name) = lto_decl.row(idx);
                let mut copied = Vec::with_capacity_in(decl_name.len(), shared);
                copied.extend_from_slice(decl_name);
                declared.push((decl_tabled, copied));
            }
            if lower_ieee_libm_calls(&mut built, machine, alloc) {
                verify(built.func.view())
                    .map_err(|error| ExportLtoError::Verify { symbol: symbol.0, error })?;
            }
            out.push((built, declared));
        }
        Ok(out)
    }

    fn prepare_routines(&self) -> Result<Option<BoundRef<'_>>, CodeRecordError> {
        self.maker.prepare_routines()
    }
}

/// Checks whether the 4-byte AArch64 instruction at `off` in `code` is `br x16` (`0xd61f_0200`),
/// identifying GOT-slot direct tail calls (`SiteKind::Load` followed by `br x16`).
#[inline]
fn is_arm64_br_x16(code: &[u8], off: u32) -> bool {
    let Ok(at) = usize::try_from(off) else {
        return false;
    };
    let Some(bytes) = code.get(at..at.saturating_add(4)) else {
        return false;
    };
    let Ok(arr) = <[u8; 4]>::try_from(bytes) else {
        return false;
    };
    u32::from_le_bytes(arr) == blaze_code::a64::BR_X16
}

/// Checks whether the 4-byte AArch64 instruction at `off` in `code` is `blr x16` (`0xd63f_0200`),
/// identifying GOT-slot direct calls (`GotPage21` + `GotPageOff12` followed by `blr x16`).
#[inline]
fn is_arm64_blr_x16(code: &[u8], off: u32) -> bool {
    let Ok(at) = usize::try_from(off) else {
        return false;
    };
    let Some(bytes) = code.get(at..at.saturating_add(4)) else {
        return false;
    };
    let Ok(arr) = <[u8; 4]>::try_from(bytes) else {
        return false;
    };
    u32::from_le_bytes(arr) == blaze_code::a64::BLR_X16
}

/// Checks whether the byte immediately preceding an x86-64 `Pc32` displacement at `disp_at` is
/// direct `call rel32` (`0xe8`) or direct tail `jmp rel32` (`0xe9`).
#[inline]
fn is_x64_call_or_jmp_rel32(code: &[u8], disp_at: u32) -> bool {
    let Ok(at) = usize::try_from(disp_at) else {
        return false;
    };
    let Some(op_at) = at.checked_sub(1) else {
        return false;
    };
    matches!(code.get(op_at).copied(), Some(0xe8 | 0xe9))
}

/// Checks whether the two bytes immediately preceding an x86-64 `GotPc32` displacement at `disp_at`
/// are `call [rip+disp32]` (`0xff 0x15`) or tail `jmp [rip+disp32]` (`0xff 0x25`), excluding
/// `mov r64, [rip+disp32]` (`FuncAddr`) loads so function pointers do not introduce false cycles.
#[inline]
fn is_x64_call_or_jmp_rip_got(code: &[u8], disp_at: u32) -> bool {
    let Ok(at) = usize::try_from(disp_at) else {
        return false;
    };
    let Some(op_at) = at.checked_sub(2) else {
        return false;
    };
    matches!(code.get(op_at..at), Some([0xff, 0x15] | [0xff, 0x25]))
}

/// Extracts sorted, deduplicated direct-call target node indices from a sealed `bzcode10` or
/// `CodeRecord` slice without decoding `BuiltLir` or introducing false vtable/`FuncAddr` cycles.
pub fn extract_direct_calls(
    code_record_bytes: &[u8],
    arch: Arch,
    node_by_sym: &Map<[u8; 32], usize, FixedState, SharedAlloc<'static>>,
    out: &mut AVec<'_, u32>,
) {
    out.clear();
    if code_record_bytes.starts_with(&BZCODE10_MAGIC) {
        let Ok(view) = read_bzcode10(code_record_bytes) else {
            return;
        };
        let code = view.code();
        let targets_len = view.targets();
        for i in 0..view.relocs() {
            let reloc = view.reloc(i);
            if reloc.in_relro {
                continue;
            }
            let is_direct_call = match reloc.kind {
                RelocKind::Branch26 => true,
                RelocKind::GotPage21 => {
                    arch != Arch::Arm64
                        || is_arm64_blr_x16(code, reloc.at.saturating_add(8))
                        || is_arm64_br_x16(code, reloc.at.saturating_add(8))
                }
                RelocKind::Pc32 => is_x64_call_or_jmp_rel32(code, reloc.at),
                RelocKind::GotPc32 => is_x64_call_or_jmp_rip_got(code, reloc.at),
                RelocKind::Page21 | RelocKind::PageOff12 { .. } | RelocKind::GotPageOff12 | RelocKind::Abs64 => false,
            };
            if !is_direct_call {
                continue;
            }
            let Ok(t_idx) = usize::try_from(reloc.target) else {
                continue;
            };
            if t_idx >= targets_len {
                continue;
            }
            let target = view.target(t_idx);
            if target.space != Space::Func {
                continue;
            }
            if let Some(&node_idx) = node_by_sym.get(&target.symbol.0)
                && let Ok(node_u32) = u32::try_from(node_idx)
            {
                out.push(node_u32);
            }
        }
        out.sort_unstable();
        out.dedup();
        return;
    }
    let Ok(view) = CodeView::read(code_record_bytes) else {
        return;
    };
    let code = view.code();
    let targets_len = view.targets();
    for i in 0..view.sites() {
        let site = view.site(i);
        let is_direct_call = match site.kind {
            SiteKind::Call => true,
            SiteKind::Load => arch != Arch::Arm64 || is_arm64_br_x16(code, site.at.saturating_add(8)),
            SiteKind::Relro => false,
        };
        if !is_direct_call {
            continue;
        }
        let Ok(t_idx) = usize::try_from(site.target) else {
            continue;
        };
        if t_idx >= targets_len {
            continue;
        }
        let target = view.target(t_idx);
        if target.space != Space::Func {
            continue;
        }
        if let Some(&node_idx) = node_by_sym.get(&target.symbol.0)
            && let Ok(node_u32) = u32::try_from(node_idx)
        {
            out.push(node_u32);
        }
    }
    out.sort_unstable();
    out.dedup();
}

/// Target declarer for sealing native `bzcode10` records emitted by `Optimizer::for_export()`
/// inside all-crate LTO (e.g. `Arch::X86_64` direct `Pc32` AOT export).
struct ExportLtoDeclares<'m, 'd, 'f> {
    decl_map: &'m Map<Symbol, (ItemKey, &'d [u8]), FixedState, Alloc<'f>>,
    static_by_sym: &'m Map<Symbol, ItemKey, FixedState, Alloc<'f>>,
    tls_by_sym: &'m Map<Symbol, ItemKey, FixedState, Alloc<'f>>,
    tls_getter: Symbol,
    tls_desc: Symbol,
}

impl TierDeclares for ExportLtoDeclares<'_, '_, '_> {
    fn declared(&self, t: CodeTarget) -> Option<TierDeclare<'_>> {
        match t.space {
            Space::Func => {
                if t.symbol == self.tls_getter {
                    Some(TierDeclare { kind: TierDeclaredKind::TlsGetter, item: 0, name: &[] })
                } else if let Some(&(item, name)) = self.decl_map.get(&t.symbol)
                    && !name.is_empty()
                {
                    Some(TierDeclare { kind: TierDeclaredKind::Instance, item: item.0, name })
                } else {
                    Some(TierDeclare { kind: TierDeclaredKind::Instance, item: 0, name: b"fn" })
                }
            }
            Space::Static => {
                if t.symbol == self.tls_desc {
                    Some(TierDeclare { kind: TierDeclaredKind::TlsDescriptor, item: 0, name: &[] })
                } else {
                    let item = self.static_by_sym.get(&t.symbol).map_or(0, |k| k.0);
                    Some(TierDeclare { kind: TierDeclaredKind::Static, item, name: &[] })
                }
            }
            Space::Vtable => Some(TierDeclare { kind: TierDeclaredKind::Vtable, item: 0, name: b"vt" }),
            Space::Tls => {
                let item = self.tls_by_sym.get(&t.symbol).map_or(0, |k| k.0);
                Some(TierDeclare { kind: TierDeclaredKind::ThreadLocal, item, name: &[] })
            }
            Space::Outside | Space::WeakOutside => None,
        }
    }
}

fn tier_err_to_code_record(err: TierError) -> CodeRecordError {
    match err {
        TierError::NoName { of, .. } => CodeRecordError::Emit(RecordEmitError::NoSymbol { of }),
        TierError::TooLarge { what, .. } => {
            CodeRecordError::Emit(RecordEmitError::Emit(EmitError::TooLarge { what }))
        }
        TierError::Refused { what, .. } => {
            CodeRecordError::Emit(RecordEmitError::Emit(EmitError::Record { why: what }))
        }
        TierError::Machine { .. } => {
            CodeRecordError::Emit(RecordEmitError::Emit(EmitError::Record {
                why: "target machine not supported by optimizer tier",
            }))
        }
        TierError::Table { .. } => {
            CodeRecordError::Emit(RecordEmitError::Emit(EmitError::Record {
                why: "optimizer tier table error",
            }))
        }
        TierError::Record { .. } => {
            CodeRecordError::Emit(RecordEmitError::Emit(EmitError::Record {
                why: "optimizer tier produced invalid bzcode10 record",
            }))
        }
        TierError::Pass { .. } => {
            CodeRecordError::Emit(RecordEmitError::Emit(EmitError::Record {
                why: "optimizer mid-end pass failed",
            }))
        }
        TierError::PassBrokeVerify { .. } => {
            CodeRecordError::Emit(RecordEmitError::Emit(EmitError::Record {
                why: "optimizer mid-end pass broke LIR verification",
            }))
        }
    }
}

/// Outcome of one optimized row returned by [`optimize_export_all_par_cached`].
pub enum LtoRowResult {
    /// Post-LTO `BLZOLT01` record is persisted in `Namespace::LOCAL` under `cache_key`; the
    /// caller borrows its sealed `CodeRecord` and `vtable_data` zero-copy at link time (Rule 51).
    Cached {
        row: usize,
        symbol: Symbol,
        cache_key: [u8; 32],
        inlined_bodies: usize,
    },
    /// Unkeyed row whose post-LTO record could not be cached; kept inline in heap memory.
    Inline(LtoBodyOut),
}

/// Output of [`optimize_export_all_par_cached`].
pub struct ExportAllLtoOut<'a> {
    /// Optimized rows replacing their baseline `HomeCodeStore` entries in the exported binary.
    pub rows: Vec<LtoRowResult, SharedAlloc<'static>>,
    /// Any `Space::Func` targets referenced by post-LTO records or vtables not yet in `Walk`.
    pub extra_walk_instances: Vec<(usize, ItemKey, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>>,
    /// Any `Space::Static` targets referenced by post-LTO records or vtables not yet in `Walk`.
    pub extra_walk_statics: Vec<ItemKey, SharedAlloc<'static>>,
    /// Any `Space::Tls` targets referenced by post-LTO records not yet in `Walk`.
    pub extra_walk_tls: Vec<ItemKey, SharedAlloc<'static>>,
    /// Hot module symbols ranked hottest-first for `blaze_export::Profile::hot`.
    pub hot_symbols: AVec<'a, Symbol>,
    /// Deterministic BLAKE3 digest for `blaze_export::Profile::digest`.
    pub profile_digest: [u8; 32],
    /// Total eligible functions inspected across all crates.
    pub total_eligible: usize,
    /// Total non-skipped functions emitted through LTO.
    pub optimized_bodies: usize,
    /// Total callee bodies spliced across all optimized functions.
    pub total_inlined: usize,
    /// Tarjan SCCs whose canonical `BLZOLT01` digest hit the store in `O(|SCC|)` with zero LIR
    /// decoding, zero PGO/CHA/inlining, and zero Zero-ABI / opt emission.
    pub cached_sccs: usize,
    /// Tarjan SCCs that missed `BLZOLT01` and entered LIR lowering, ThinLTO, and opt emission.
    pub rebuilt_sccs: usize,
    /// Fine-grained sub-phase timings and cache hit/miss counts.
    pub times: ExportLtoTimes,
}

/// Status byte of a `BLZOLT01` per-SCC post-LTO record.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CachedLtoStatus {
    /// Cold, noreturn, or oversized function kept at its baseline `HomeCodeStore` record.
    Skipped,
    /// Function optimized and emitted into a host-ISA sealed `CodeRecord`.
    Optimized,
}

/// Zero-copy borrowed view over a `BLZOLT01` record's header and payload slices (Rule 51).
pub struct CachedLtoView<'b> {
    pub status: CachedLtoStatus,
    pub clobbers: CallClobbers,
    pub inlined_bodies: u32,
    pub eligible: bool,
    pub can_receive_caller_bonus: bool,
    pub is_hot_leaf: bool,
    pub has_own_heat: bool,
    pub has_inline_body: bool,
    pub own_score: u64,
    pub pgo_body_weight: u64,
    pub record: &'b [u8],
    vtable_section: &'b [u8],
    vtable_count: usize,
    extra_declared_section: &'b [u8],
    extra_declared_count: usize,
    target_func_decls_section: &'b [u8],
    target_func_decls_count: usize,
    target_statics_section: &'b [u8],
    target_statics_count: usize,
    target_tls_section: &'b [u8],
    target_tls_count: usize,
    hot_callees_section: &'b [u8],
    hot_callees_count: usize,
    inline_body_bytes: Option<&'b [u8]>,
}

impl<'b> CachedLtoView<'b> {
    /// Iterates every `(vtable_symbol, datum_bytes)` slice carried by this record without allocating.
    pub fn each_vtable<E>(&self, mut f: impl FnMut(Symbol, &'b [u8]) -> Result<(), E>) -> Result<(), E> {
        let mut r = ByteReader::new(self.vtable_section);
        for _ in 0..self.vtable_count {
            let Some(sym) = r.sym() else { break };
            let Some(len) = r.len() else { break };
            let Some(bytes) = r.take(len) else { break };
            f(sym, bytes)?;
        }
        Ok(())
    }

    /// Iterates every soft-float `extra_declared` `(ItemKey, name_bytes)` pair without allocating.
    pub fn each_extra_declared(&self, mut f: impl FnMut(ItemKey, &'b [u8])) {
        let mut r = ByteReader::new(self.extra_declared_section);
        for _ in 0..self.extra_declared_count {
            let Some(item) = r.u128() else { break };
            let Some(len) = r.len() else { break };
            let Some(name) = r.take(len) else { break };
            f(ItemKey(item), name);
        }
    }

    /// Iterates every `Space::Func` declaration `(ItemKey, name_bytes)` needed by `record`/`vtable_data`.
    pub fn each_target_func_decl(&self, mut f: impl FnMut(ItemKey, &'b [u8])) {
        let mut r = ByteReader::new(self.target_func_decls_section);
        for _ in 0..self.target_func_decls_count {
            let Some(item) = r.u128() else { break };
            let Some(len) = r.len() else { break };
            let Some(name) = r.take(len) else { break };
            f(ItemKey(item), name);
        }
    }

    /// Iterates every `Space::Static` `ItemKey` referenced by `record`/`vtable_data`.
    pub fn each_target_static(&self, mut f: impl FnMut(ItemKey)) {
        let mut r = ByteReader::new(self.target_statics_section);
        for _ in 0..self.target_statics_count {
            let Some(item) = r.u128() else { break };
            f(ItemKey(item));
        }
    }

    /// Iterates every `Space::Tls` `ItemKey` referenced by `record`.
    pub fn each_target_tls(&self, mut f: impl FnMut(ItemKey)) {
        let mut r = ByteReader::new(self.target_tls_section);
        for _ in 0..self.target_tls_count {
            let Some(item) = r.u128() else { break };
            f(ItemKey(item));
        }
    }

    /// Iterates every post-LTO direct non-cold callee symbol recorded for 1-hop hot-caller ranking.
    pub fn each_hot_callee(&self, mut f: impl FnMut(Symbol)) {
        let mut r = ByteReader::new(self.hot_callees_section);
        for _ in 0..self.hot_callees_count {
            let Some(sym) = r.sym() else { break };
            f(sym);
        }
    }
}

fn skip_len_prefixed_sym_section<'b>(r: &mut ByteReader<'b>, count: usize) -> Option<&'b [u8]> {
    let start = r.at;
    for _ in 0..count {
        let _ = r.sym()?;
        let len = r.len()?;
        let _ = r.take(len)?;
    }
    r.bytes.get(start..r.at)
}

fn skip_len_prefixed_item_section<'b>(r: &mut ByteReader<'b>, count: usize) -> Option<&'b [u8]> {
    let start = r.at;
    for _ in 0..count {
        let _ = r.u128()?;
        let len = r.len()?;
        let _ = r.take(len)?;
    }
    r.bytes.get(start..r.at)
}

/// Zero-copy validates and decodes a `BLZOLT01` record into a [`CachedLtoView`].
/// Returns `None` on any magic mismatch, truncation, or trailing garbage (Rule 3).
pub fn decode_lto_scc_header(bytes: &[u8]) -> Option<CachedLtoView<'_>> {
    let mut r = ByteReader::new(bytes);
    if r.take(8)? != LTO_SCC_CACHE_MAGIC {
        return None;
    }
    let status = match r.u8()? {
        0 => CachedLtoStatus::Skipped,
        1 => CachedLtoStatus::Optimized,
        _ => return None,
    };
    let clobbers = CallClobbers { clobbered: RegSet(r.u64()?) };
    let inlined_bodies = r.u32()?;
    let heat_flags = r.u8()?;
    let own_score = r.u64()?;
    let pgo_body_weight = r.u64()?;

    let eligible = (heat_flags & HEAT_FLAG_ELIGIBLE) != 0;
    let can_receive_caller_bonus = (heat_flags & HEAT_FLAG_CAN_CALLER_BONUS) != 0;
    let is_hot_leaf = (heat_flags & HEAT_FLAG_IS_HOT_LEAF) != 0;
    let has_own_heat = (heat_flags & HEAT_FLAG_HAS_OWN_HEAT) != 0;
    let has_inline_body = (heat_flags & HEAT_FLAG_HAS_INLINE_BODY) != 0;

    if status == CachedLtoStatus::Skipped {
        if !r.at_end() || has_inline_body {
            return None;
        }
        return Some(CachedLtoView {
            status,
            clobbers,
            inlined_bodies,
            eligible,
            can_receive_caller_bonus,
            is_hot_leaf,
            has_own_heat,
            has_inline_body: false,
            own_score,
            pgo_body_weight,
            record: &[],
            vtable_section: &[],
            vtable_count: 0,
            extra_declared_section: &[],
            extra_declared_count: 0,
            target_func_decls_section: &[],
            target_func_decls_count: 0,
            target_statics_section: &[],
            target_statics_count: 0,
            target_tls_section: &[],
            target_tls_count: 0,
            hot_callees_section: &[],
            hot_callees_count: 0,
            inline_body_bytes: None,
        });
    }

    let rec_len = r.len()?;
    let record = r.take(rec_len)?;

    let vtable_count = r.len()?;
    let vtable_section = skip_len_prefixed_sym_section(&mut r, vtable_count)?;

    let extra_declared_count = r.len()?;
    let extra_declared_section = skip_len_prefixed_item_section(&mut r, extra_declared_count)?;

    let target_func_decls_count = r.len()?;
    let target_func_decls_section = skip_len_prefixed_item_section(&mut r, target_func_decls_count)?;

    let target_statics_count = r.len()?;
    let target_statics_section = r.take(target_statics_count.checked_mul(16)?)?;

    let target_tls_count = r.len()?;
    let target_tls_section = r.take(target_tls_count.checked_mul(16)?)?;

    let hot_callees_count = r.len()?;
    let hot_callees_section = r.take(hot_callees_count.checked_mul(32)?)?;

    let inline_len = r.len()?;
    let inline_body_bytes = if has_inline_body {
        if inline_len == 0 {
            return None;
        }
        Some(r.take(inline_len)?)
    } else {
        if inline_len != 0 {
            return None;
        }
        None
    };

    if !r.at_end() {
        return None;
    }

    Some(CachedLtoView {
        status,
        clobbers,
        inlined_bodies,
        eligible,
        can_receive_caller_bonus,
        is_hot_leaf,
        has_own_heat,
        has_inline_body,
        own_score,
        pgo_body_weight,
        record,
        vtable_section,
        vtable_count,
        extra_declared_section,
        extra_declared_count,
        target_func_decls_section,
        target_func_decls_count,
        target_statics_section,
        target_statics_count,
        target_tls_section,
        target_tls_count,
        hot_callees_section,
        hot_callees_count,
        inline_body_bytes,
    })
}

/// Self-contained post-LTO inlineable body stored in the active wavefront frontier and optionally
/// embedded in `BLZOLT01` for incremental cache-hit inlining. All `imported_refs` are already
/// flattened into its own reference tables, so callers resolve imports in 1 hop with zero
/// transitive chains across dropped batches.
struct InlineBody {
    func: blaze_lir::Func<SharedAlloc<'static>>,
    funcs: Vec<BuiltCallee, SharedAlloc<'static>>,
    statics: Vec<ItemKey, SharedAlloc<'static>>,
    c_statics: Vec<BuiltForeignStatic, SharedAlloc<'static>>,
    vtables: Vec<Symbol, SharedAlloc<'static>>,
    vtable_data: Vec<(Symbol, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>>,
    tls: Vec<ItemKey, SharedAlloc<'static>>,
    c_text: Vec<u8, SharedAlloc<'static>>,
    declared: Vec<DeclaredRow, SharedAlloc<'static>>,
    approx_bytes: usize,
}

impl InlineBody {
    fn callee_at(&self, place: u32) -> Option<Callee<'_>> {
        let idx = usize::try_from(place).ok()?;
        match *self.funcs.get(idx)? {
            BuiltCallee::Symbol(sym) => Some(Callee::Symbol(sym)),
            BuiltCallee::C { start, len } => self.c_str(start, len).map(Callee::C),
        }
    }

    fn c_str(&self, start: u32, len: u32) -> Option<&str> {
        let s = usize::try_from(start).ok()?;
        let l = usize::try_from(len).ok()?;
        let bytes = self.c_text.get(s..s.checked_add(l)?)?;
        core::str::from_utf8(bytes).ok()
    }

    fn foreign_static(&self, item: ItemKey) -> Option<(&str, bool)> {
        let cs = self.c_statics.iter().find(|cs| cs.item == item)?;
        let name = self.c_str(cs.start, cs.len)?;
        Some((name, cs.weak))
    }

    fn estimate_bytes(&self) -> usize {
        self.func
            .ops
            .len()
            .saturating_mul(16)
            .saturating_add(self.func.extra.len().saturating_mul(4))
            .saturating_add(self.funcs.len().saturating_mul(36))
            .saturating_add(self.vtable_data.iter().map(|(_, b)| b.len() + 40).sum::<usize>())
            .saturating_add(self.declared.iter().map(|(_, n)| n.len() + 32).sum::<usize>())
            .saturating_add(self.c_text.len())
            .saturating_add(256)
    }
}

fn encode_inline_body(body: &InlineBody, alloc: SharedAlloc<'static>) -> Option<Vec<u8, SharedAlloc<'static>>> {
    let func_bytes = blaze_lir::persist::to_bytes_in(&body.func.view(), alloc);
    let est = 64usize
        .saturating_add(func_bytes.len())
        .saturating_add(body.funcs.len().saturating_mul(33))
        .saturating_add(body.statics.len().saturating_mul(16))
        .saturating_add(body.c_statics.len().saturating_mul(25))
        .saturating_add(body.vtables.len().saturating_mul(32))
        .saturating_add(body.tls.len().saturating_mul(16))
        .saturating_add(body.c_text.len())
        .saturating_add(body.declared.len().saturating_mul(48));
    let mut out: Vec<u8, SharedAlloc<'static>> = Vec::with_capacity_in(est, alloc);
    push_len(&mut out, func_bytes.len())?;
    out.extend_from_slice(func_bytes.as_slice());

    push_len(&mut out, body.funcs.len())?;
    for f in body.funcs.iter() {
        match *f {
            BuiltCallee::Symbol(sym) => {
                out.push(0);
                out.extend_from_slice(&sym.0);
            }
            BuiltCallee::C { start, len } => {
                out.push(1);
                push_u32(&mut out, start);
                push_u32(&mut out, len);
            }
        }
    }
    push_len(&mut out, body.statics.len())?;
    for &item in body.statics.iter() {
        push_u128(&mut out, item.0);
    }
    push_len(&mut out, body.c_statics.len())?;
    for cs in body.c_statics.iter() {
        push_u128(&mut out, cs.item.0);
        push_u32(&mut out, cs.start);
        push_u32(&mut out, cs.len);
        out.push(u8::from(cs.weak));
    }
    push_len(&mut out, body.vtables.len())?;
    for &vsym in body.vtables.iter() {
        out.extend_from_slice(&vsym.0);
    }
    push_len(&mut out, body.vtable_data.len())?;
    for (vsym, bytes) in body.vtable_data.iter() {
        out.extend_from_slice(&vsym.0);
        push_len(&mut out, bytes.len())?;
        out.extend_from_slice(bytes.as_slice());
    }
    push_len(&mut out, body.tls.len())?;
    for &item in body.tls.iter() {
        push_u128(&mut out, item.0);
    }
    push_len(&mut out, body.c_text.len())?;
    out.extend_from_slice(body.c_text.as_slice());
    push_len(&mut out, body.declared.len())?;
    for (item, name) in body.declared.iter() {
        push_u128(&mut out, item.0);
        push_len(&mut out, name.len())?;
        out.extend_from_slice(name.as_slice());
    }
    Some(out)
}

fn decode_inline_body(bytes: &[u8], alloc: SharedAlloc<'static>) -> Option<InlineBody> {
    let mut r = ByteReader::new(bytes);
    let func_len = r.len()?;
    let func_slice = r.take(func_len)?;
    // Copy into a 16-byte-aligned `u128` backing buffer so `blaze_format::open_as` always sees
    // `blaze_format::ALIGN` alignment regardless of `inline_body_bytes` offset in `BLZOLT01`.
    let words = func_len.div_ceil(16);
    let mut aligned: Vec<u128, SharedAlloc<'static>> = Vec::with_capacity_in(words, alloc);
    aligned.resize(words, 0u128);
    // Safe byte copy into aligned `u128` storage without `unsafe`: pack 16-byte chunks via LE.
    for (wi, chunk) in func_slice.chunks(16).enumerate() {
        let mut buf = [0u8; 16];
        if let Some(dst) = buf.get_mut(..chunk.len()) {
            dst.copy_from_slice(chunk);
        }
        if let Some(slot) = aligned.get_mut(wi) {
            *slot = u128::from_le_bytes(buf);
        }
    }
    let func = {
        let aligned_bytes = aligned_u128_as_bytes(aligned.as_slice(), func_len)?;
        blaze_lir::persist::read_to_func_in(aligned_bytes, alloc).ok()?
    };

    let funcs_len = r.len()?;
    let mut funcs: Vec<BuiltCallee, SharedAlloc<'static>> = Vec::with_capacity_in(funcs_len, alloc);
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
    let mut statics: Vec<ItemKey, SharedAlloc<'static>> = Vec::with_capacity_in(statics_len, alloc);
    for _ in 0..statics_len {
        statics.push(ItemKey(r.u128()?));
    }
    let c_statics_len = r.len()?;
    let mut c_statics: Vec<BuiltForeignStatic, SharedAlloc<'static>> =
        Vec::with_capacity_in(c_statics_len, alloc);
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
    let mut vtables: Vec<Symbol, SharedAlloc<'static>> = Vec::with_capacity_in(vtables_len, alloc);
    for _ in 0..vtables_len {
        vtables.push(r.sym()?);
    }
    let vtable_data_len = r.len()?;
    let mut vtable_data: Vec<(Symbol, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>> =
        Vec::with_capacity_in(vtable_data_len, alloc);
    for _ in 0..vtable_data_len {
        let vsym = r.sym()?;
        let dlen = r.len()?;
        let dbytes = r.take(dlen)?;
        let mut copy: Vec<u8, SharedAlloc<'static>> = Vec::with_capacity_in(dlen, alloc);
        copy.extend_from_slice(dbytes);
        vtable_data.push((vsym, copy));
    }
    let tls_len = r.len()?;
    let mut tls: Vec<ItemKey, SharedAlloc<'static>> = Vec::with_capacity_in(tls_len, alloc);
    for _ in 0..tls_len {
        tls.push(ItemKey(r.u128()?));
    }
    let c_text_len = r.len()?;
    let c_text_slice = r.take(c_text_len)?;
    let mut c_text: Vec<u8, SharedAlloc<'static>> = Vec::with_capacity_in(c_text_len, alloc);
    c_text.extend_from_slice(c_text_slice);

    let declared_len = r.len()?;
    let mut declared: Vec<DeclaredRow, SharedAlloc<'static>> = Vec::with_capacity_in(declared_len, alloc);
    for _ in 0..declared_len {
        let item = ItemKey(r.u128()?);
        let nlen = r.len()?;
        let nslice = r.take(nlen)?;
        let mut name: Vec<u8, SharedAlloc<'static>> = Vec::with_capacity_in(nlen, alloc);
        name.extend_from_slice(nslice);
        declared.push((item, name));
    }
    if !r.at_end() {
        return None;
    }

    let mut ib = InlineBody {
        func,
        funcs,
        statics,
        c_statics,
        vtables,
        vtable_data,
        tls,
        c_text,
        declared,
        approx_bytes: 0,
    };
    ib.approx_bytes = ib.estimate_bytes();
    Some(ib)
}

#[inline]
fn aligned_u128_as_bytes(words: &[u128], byte_len: usize) -> Option<&[u8]> {
    if byte_len > words.len().checked_mul(16)? {
        return None;
    }
    // SAFETY: `words` is a valid initialized `[u128]` slice, `u8` has alignment 1 and no invalid
    // bit patterns, and `byte_len <= words.len() * 16`.
    let raw = unsafe { core::slice::from_raw_parts(words.as_ptr().cast::<u8>(), byte_len) };
    Some(raw)
}

fn encode_lto_scc_skipped(alloc: SharedAlloc<'static>) -> Vec<u8, SharedAlloc<'static>> {
    let mut out: Vec<u8, SharedAlloc<'static>> = Vec::with_capacity_in(40, alloc);
    out.extend_from_slice(LTO_SCC_CACHE_MAGIC);
    out.push(0); // Skipped
    push_u64(&mut out, CallClobbers::C_ABI_ARM64.clobbered.0);
    push_u32(&mut out, 0); // inlined_bodies
    out.push(0); // heat_flags
    push_u64(&mut out, 0); // own_score
    push_u64(&mut out, 0); // pgo_body_weight
    out
}

/// Byte offset of the 8-byte `CallClobbers` mask in an encoded `BLZOLT01` record
/// (8-byte magic + 1-byte status).
const LTO_SCC_CLOBBERS_OFFSET: usize = 9;

#[inline]
fn patch_lto_scc_clobbers(encoded: &mut [u8], clobbers: CallClobbers) {
    if let Some(dst) = encoded.get_mut(LTO_SCC_CLOBBERS_OFFSET..LTO_SCC_CLOBBERS_OFFSET + 8) {
        dst.copy_from_slice(&clobbers.clobbered.0.to_le_bytes());
    }
}

/// RAII active-row tracker for [`super::LtoProgressSink`] used across both B4 (ThinLTO/ColdFast)
/// and B5 (opt/Fast emission) so live worker counts stay honest throughout the entire LTO stage.
struct LtoRowProgressGuard<'s> {
    sink: Option<&'s dyn super::LtoProgressSink>,
    slot: Option<usize>,
    completed: bool,
}

impl Drop for LtoRowProgressGuard<'_> {
    fn drop(&mut self) {
        if let Some(sink) = self.sink {
            sink.end_row(self.slot, self.completed);
        }
    }
}

/// Bridges [`blaze_lir::lto::LtoNodeWatch`] onto [`super::LtoProgressSink`] for hot-batch nodes
/// during `lto_optimize_module_par_with_watch` (marks slots active without incrementing final
/// emitted-row count until B5 finishes).
struct ProgressLtoNodeWatch<'s, 'r> {
    sink: Option<&'s dyn super::LtoProgressSink>,
    node_rows: &'r [usize],
}

impl LtoNodeWatch for ProgressLtoNodeWatch<'_, '_> {
    fn begin_node(&self, idx: usize) -> Option<usize> {
        let sink = self.sink?;
        let &row = self.node_rows.get(idx)?;
        sink.begin_row(row)
    }

    fn end_node(&self, slot: Option<usize>) {
        if let Some(sink) = self.sink {
            sink.end_row(slot, false);
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "encodes every field of a BLZOLT01 post-LTO record directly without intermediate copies")]
fn encode_lto_scc_optimized(
    clobbers: CallClobbers,
    inlined_bodies: u32,
    heat: BodyHeat,
    pgo_body_weight: u64,
    record: &[u8],
    vtable_data: &[(Symbol, Vec<u8, SharedAlloc<'static>>)],
    extra_declared: &[(ItemKey, Vec<u8, SharedAlloc<'static>>)],
    target_func_decls: &[DeclaredRow],
    target_statics: &[ItemKey],
    target_tls: &[ItemKey],
    hot_callees: &[Symbol],
    inline_body: Option<&InlineBody>,
    alloc: SharedAlloc<'static>,
) -> Option<Vec<u8, SharedAlloc<'static>>> {
    let inline_bytes = match inline_body {
        Some(ib) => Some(encode_inline_body(ib, alloc)?),
        None => None,
    };
    let mut heat_flags = 0u8;
    if heat.eligible {
        heat_flags |= HEAT_FLAG_ELIGIBLE;
    }
    if heat.can_receive_caller_bonus {
        heat_flags |= HEAT_FLAG_CAN_CALLER_BONUS;
    }
    if heat.is_hot_leaf {
        heat_flags |= HEAT_FLAG_IS_HOT_LEAF;
    }
    if heat.has_own_heat {
        heat_flags |= HEAT_FLAG_HAS_OWN_HEAT;
    }
    if inline_bytes.is_some() {
        heat_flags |= HEAT_FLAG_HAS_INLINE_BODY;
    }

    let est = 64usize
        .saturating_add(record.len())
        .saturating_add(vtable_data.iter().map(|(_, b)| b.len() + 36).sum::<usize>())
        .saturating_add(extra_declared.iter().map(|(_, n)| n.len() + 20).sum::<usize>())
        .saturating_add(target_func_decls.iter().map(|(_, n)| n.len() + 20).sum::<usize>())
        .saturating_add(target_statics.len().saturating_mul(16))
        .saturating_add(target_tls.len().saturating_mul(16))
        .saturating_add(hot_callees.len().saturating_mul(32))
        .saturating_add(inline_bytes.as_ref().map_or(0, Vec::len));
    let mut out: Vec<u8, SharedAlloc<'static>> = Vec::with_capacity_in(est, alloc);
    out.extend_from_slice(LTO_SCC_CACHE_MAGIC);
    out.push(1); // Optimized
    push_u64(&mut out, clobbers.clobbered.0);
    push_u32(&mut out, inlined_bodies);
    out.push(heat_flags);
    push_u64(&mut out, heat.own_score);
    push_u64(&mut out, pgo_body_weight);

    push_len(&mut out, record.len())?;
    out.extend_from_slice(record);

    push_len(&mut out, vtable_data.len())?;
    for (vsym, bytes) in vtable_data.iter() {
        out.extend_from_slice(&vsym.0);
        push_len(&mut out, bytes.len())?;
        out.extend_from_slice(bytes.as_slice());
    }

    push_len(&mut out, extra_declared.len())?;
    for (item, name) in extra_declared.iter() {
        push_u128(&mut out, item.0);
        push_len(&mut out, name.len())?;
        out.extend_from_slice(name.as_slice());
    }

    push_len(&mut out, target_func_decls.len())?;
    for (item, name) in target_func_decls.iter() {
        push_u128(&mut out, item.0);
        push_len(&mut out, name.len())?;
        out.extend_from_slice(name.as_slice());
    }

    push_len(&mut out, target_statics.len())?;
    for &item in target_statics.iter() {
        push_u128(&mut out, item.0);
    }

    push_len(&mut out, target_tls.len())?;
    for &item in target_tls.iter() {
        push_u128(&mut out, item.0);
    }

    push_len(&mut out, hot_callees.len())?;
    for &sym in hot_callees.iter() {
        out.extend_from_slice(&sym.0);
    }

    match inline_bytes {
        Some(ref ib) => {
            push_len(&mut out, ib.len())?;
            out.extend_from_slice(ib.as_slice());
        }
        None => {
            push_u32(&mut out, 0);
        }
    }
    Some(out)
}

fn hash_policy_and_opts(
    h: &mut blaze_ids::Hasher,
    producer: [u8; 32],
    opts: &ExportLtoOpts<'_>,
    bound_routines: Option<BoundRef<'_>>,
) {
    h.update(LTO_SCC_CACHE_MAGIC);
    h.update(&blaze_lir::persist::SCHEMA.0.0);
    h.update(&producer);
    let arch_byte: u8 = match opts.machine.arch {
        Arch::Arm64 => 1,
        Arch::X86_64 => 2,
        Arch::Nvptx64 => 3,
        Arch::Amdgpu => 4,
    };
    let os_byte: u8 = match opts.machine.os {
        blaze_tier::Os::MacOs => 1,
        blaze_tier::Os::Linux => 2,
        blaze_tier::Os::Device => 3,
    };
    h.update(&[arch_byte, os_byte]);
    h.update(&opts.machine.features.to_le_bytes());
    h.update(&u64::try_from(opts.max_callee_insts).unwrap_or(u64::MAX).to_le_bytes());
    h.update(&u64::try_from(opts.max_always_inline_insts).unwrap_or(u64::MAX).to_le_bytes());
    h.update(&u64::try_from(opts.max_caller_insts).unwrap_or(u64::MAX).to_le_bytes());
    let p = opts.policy;
    h.update(&p.cost_threshold.to_le_bytes());
    h.update(&p.max_callee_insts.to_le_bytes());
    h.update(&p.hot_multiplier.to_le_bytes());
    h.update(&p.hot_weight_threshold.to_le_bytes());
    h.update(&p.max_depth.to_le_bytes());
    h.update(&p.max_growth.to_le_bytes());
    h.update(&[u8::from(p.allow_external_refs), u8::from(p.allow_loops)]);
    let has_pgo = opts.pgo_bytes.is_some();
    match opts.tier_policy.resolve(has_pgo) {
        AotTierPolicy::PgoGated { min_pgo_weight, promote_unprofiled_loops, without_pgo } => {
            h.update(&[0u8]);
            h.update(&min_pgo_weight.to_le_bytes());
            h.update(&[
                u8::from(promote_unprofiled_loops),
                match without_pgo {
                    NoPgoBehavior::OptAll => 0u8,
                    NoPgoBehavior::StaticLoopsOnly => 1u8,
                    NoPgoBehavior::FastOnly => 2u8,
                },
            ]);
        }
        AotTierPolicy::OptAll => {
            h.update(&[1u8]);
        }
    }
    h.update(&[u8::from(has_pgo)]);
    match bound_routines {
        Some(bound) => {
            h.update(&[1]);
            bound.hash_into(h);
        }
        None => {
            h.update(&[0]);
        }
    }
}

/// Packed per-node boolean flags for whole-program export LTO (7 `AVec<bool>`s -> 1 `u8` column).
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
struct NodeFlags(u8);

impl NodeFlags {
    const EMPTY: Self = Self(0);
    const WORKSPACE: u8 = 1 << 0;
    const TOOLCHAIN: u8 = 1 << 1;
    const LIR_ONLY: u8 = 1 << 2;
    const EMITTED: u8 = 1 << 3;
    const ROOT: u8 = 1 << 4;
    const EXTERNAL_REF: u8 = 1 << 5;
    const HAS_INLINE_BODY: u8 = 1 << 6;

    #[inline]
    const fn has(self, bit: u8) -> bool {
        (self.0 & bit) != 0
    }

    #[inline]
    fn set(&mut self, bit: u8) {
        self.0 |= bit;
    }

    #[inline]
    fn set_to(&mut self, bit: u8, on: bool) {
        if on {
            self.0 |= bit;
        } else {
            self.0 &= !bit;
        }
    }
}

blaze_own::soa! {
    unmanaged
    /// Single-slab per-node table for whole-program export LTO (collapses 12 per-node `AVec`s,
    /// including 7 `AVec<bool>`s packed into [`NodeFlags`], into one 6-column `UnmanagedSoa`).
    #[derive(Clone, Copy)]
    struct NodeRow, NodeTable, NodeRowRef {
        symbol: Symbol => symbols / symbols_mut,
        lir_key: Option<[u8; 32]> => lir_keys / lir_keys_mut,
        clobbers: CallClobbers => clobbers / clobbers_mut,
        scc: u32 => sccs / sccs_mut,
        remaining_callers: u32 => remaining_callers / remaining_callers_mut,
        flags: NodeFlags => flags / flags_mut,
    }
}

/// Push-only sink recovering extra walk targets discovered during export LTO (Rule 3, Rule 91).
struct ExtraWalkSink<'w, 'wa, 'a> {
    walk: &'w Walk<'wa>,
    tls_getter: Symbol,
    tls_desc: Symbol,
    shared: SharedAlloc<'static>,
    seen_inst: Set<Symbol, FixedState, Alloc<'a>>,
    seen_static: Set<Symbol, FixedState, Alloc<'a>>,
    seen_tls: Set<Symbol, FixedState, Alloc<'a>>,
    instances: Vec<(usize, ItemKey, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>>,
    statics: Vec<ItemKey, SharedAlloc<'static>>,
    tls: Vec<ItemKey, SharedAlloc<'static>>,
}

impl<'w, 'wa, 'a> ExtraWalkSink<'w, 'wa, 'a> {
    fn new_in(
        walk: &'w Walk<'wa>,
        tls_getter: Symbol,
        tls_desc: Symbol,
        shared: SharedAlloc<'static>,
        alloc: Alloc<'a>,
    ) -> Self {
        Self {
            walk,
            tls_getter,
            tls_desc,
            shared,
            seen_inst: Set::new(SetOpts { hasher: FixedState, alloc, capacity: Some(64) }),
            seen_static: Set::new(SetOpts { hasher: FixedState, alloc, capacity: Some(32) }),
            seen_tls: Set::new(SetOpts { hasher: FixedState, alloc, capacity: Some(16) }),
            instances: Vec::new_in(shared),
            statics: Vec::new_in(shared),
            tls: Vec::new_in(shared),
        }
    }

    fn record_func_checked(
        &mut self,
        declarer_row: usize,
        fsym: Symbol,
        tabled: ItemKey,
        name_slice: &[u8],
    ) {
        if self.walk.row_of(&fsym).is_none()
            && fsym != self.tls_getter
            && self.seen_inst.insert(fsym)
        {
            let mut copied = Vec::with_capacity_in(name_slice.len(), self.shared);
            copied.extend_from_slice(name_slice);
            self.instances.push((declarer_row, tabled, copied));
        }
    }

    fn record_func(&mut self, declarer_row: usize, tabled: ItemKey, name_slice: &[u8]) {
        let fsym = crate::symbols::fn_symbol_of_name(name_slice);
        self.record_func_checked(declarer_row, fsym, tabled, name_slice);
    }

    fn record_func_with_sym(
        &mut self,
        declarer_row: usize,
        sym: Symbol,
        tabled: ItemKey,
        name_slice: &[u8],
    ) {
        if self.seen_inst.insert(sym) {
            let mut copied = Vec::with_capacity_in(name_slice.len(), self.shared);
            copied.extend_from_slice(name_slice);
            self.instances.push((declarer_row, tabled, copied));
        }
    }

    fn has_instance(&self, sym: &Symbol) -> bool {
        self.seen_inst.contains(sym)
    }

    fn record_static(&mut self, item: ItemKey) {
        let ssym = static_symbol(item);
        if self.walk.row_of(&ssym).is_none()
            && ssym != self.tls_desc
            && self.seen_static.insert(ssym)
        {
            self.statics.push(item);
        }
    }

    fn record_static_with_sym(&mut self, sym: Symbol, item: ItemKey) {
        if self.seen_static.insert(sym) {
            self.statics.push(item);
        }
    }

    fn has_static(&self, sym: &Symbol) -> bool {
        self.seen_static.contains(sym)
    }

    fn record_tls(&mut self, item: ItemKey) {
        let tsym = tls_symbol(item);
        if self.walk.row_of(&tsym).is_none() && self.seen_tls.insert(tsym) {
            self.tls.push(item);
        }
    }

    fn record_tls_with_sym(&mut self, sym: Symbol, item: ItemKey) {
        if self.seen_tls.insert(sym) {
            self.tls.push(item);
        }
    }

    fn has_tls(&self, sym: &Symbol) -> bool {
        self.seen_tls.contains(sym)
    }

    fn into_parts(
        self,
    ) -> (
        Vec<(usize, ItemKey, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>>,
        Vec<ItemKey, SharedAlloc<'static>>,
        Vec<ItemKey, SharedAlloc<'static>>,
    ) {
        (self.instances, self.statics, self.tls)
    }
}

/// Push-only PGO / hot-symbol ranking log accumulated across cached hits and emitted batches
/// (Rule 91).
struct PgoLog<'a> {
    body_heats: AVec<'a, BodyHeat>,
    pgo_weight_rows: AVec<'a, (Symbol, u64)>,
    hot_call_edges: AVec<'a, (Symbol, Symbol)>,
}

impl<'a> PgoLog<'a> {
    fn with_capacity_in(cap: usize, alloc: Alloc<'a>) -> Self {
        Self {
            body_heats: Vec::with_capacity_in(cap, alloc),
            pgo_weight_rows: Vec::with_capacity_in(cap, alloc),
            hot_call_edges: Vec::new_in(alloc),
        }
    }

    fn record_body(&mut self, heat: BodyHeat, pgo_body_weight: u64) {
        let sym = heat.symbol;
        self.body_heats.push(heat);
        self.pgo_weight_rows.push((sym, pgo_body_weight));
    }

    fn record_hot_edge(&mut self, caller: Symbol, callee: Symbol) {
        self.hot_call_edges.push((caller, callee));
    }
}

/// Computes deterministic bottom-up Merkle `lto_key`s for every SCC in `sccs` (Rule 21, Rule 25).
#[expect(clippy::too_many_arguments, reason = "bottom-up Merkle key computation over SCC graph, node table, options, routines, and persisted PGO")]
fn compute_scc_lto_keys<'a>(
    nodes: &NodeTable<'_>,
    adj_offsets: &[u32],
    adj: &[u32],
    sccs: &blaze_lir::lto::SccOrder<Alloc<'a>>,
    producer: Option<[u8; 32]>,
    opts: &ExportLtoOpts<'_>,
    bound_routines: Option<BoundRef<'_>>,
    persisted_pgo: Option<&PgoSiteTable<SharedAlloc<'static>>>,
    alloc: Alloc<'a>,
) -> AVec<'a, Option<[u8; 32]>> {
    let num_nodes = nodes.len();
    let node_symbols = nodes.symbols();
    let node_lir_keys = nodes.lir_keys();
    let node_sccs = nodes.sccs();
    let node_flags = nodes.flags();
    let mut lto_keys: AVec<'a, Option<[u8; 32]>> = Vec::with_capacity_in(num_nodes, alloc);
    lto_keys.resize(num_nodes, None);
    let Some(producer) = producer else {
        return lto_keys;
    };

    let mut base_hasher = blaze_ids::Hasher::new(EXPORT_LTO_SCC_KEY_DOMAIN);
    hash_policy_and_opts(&mut base_hasher, producer, opts, bound_routines);
    let base_digest = base_hasher.finish().0;

    let mut members: AVec<'a, (Symbol, [u8; 32], u8, usize)> = Vec::new_in(alloc);
    let mut ext_callees: AVec<'a, (Symbol, [u8; 32])> = Vec::new_in(alloc);

    for scc_idx in 0..sccs.len() {
        let comp = sccs.component(scc_idx);
        members.clear();
        ext_callees.clear();
        let mut all_keyed = true;

        for &node_u32 in comp {
            let Ok(u) = usize::try_from(node_u32) else {
                all_keyed = false;
                break;
            };
            let Some(Some(lk)) = node_lir_keys.get(u).copied() else {
                all_keyed = false;
                break;
            };
            let sym = node_symbols.get(u).copied().unwrap_or(Symbol([0u8; 32]));
            let flags = node_flags.get(u).copied();
            let is_ws = flags.is_some_and(|f| f.has(NodeFlags::WORKSPACE));
            let is_root = flags.is_some_and(|f| f.has(NodeFlags::ROOT));
            let has_ext = flags.map_or(true, |f| f.has(NodeFlags::EXTERNAL_REF));
            let member_flags =
                u8::from(is_ws) | (u8::from(is_root) << 1) | (u8::from(has_ext) << 2);
            members.push((sym, lk, member_flags, u));

            let start = usize::try_from(adj_offsets.get(u).copied().unwrap_or(0)).unwrap_or(0);
            let end = usize::try_from(adj_offsets.get(u.saturating_add(1)).copied().unwrap_or(0))
                .unwrap_or(start);
            for &callee_u32 in adj.get(start..end).unwrap_or(&[]) {
                let Ok(v) = usize::try_from(callee_u32) else {
                    all_keyed = false;
                    break;
                };
                if usize::try_from(node_sccs.get(v).copied().unwrap_or(0)).unwrap_or(0) == scc_idx {
                    continue;
                }
                let Some(Some(ck)) = lto_keys.get(v).copied() else {
                    all_keyed = false;
                    break;
                };
                let csym = node_symbols.get(v).copied().unwrap_or(Symbol([0u8; 32]));
                ext_callees.push((csym, ck));
            }
            if !all_keyed {
                break;
            }
        }
        if !all_keyed {
            continue;
        }

        members.sort_unstable_by(|a, b| a.0.0.cmp(&b.0.0));
        ext_callees.sort_unstable_by(|a, b| a.0.0.cmp(&b.0.0));
        ext_callees.dedup_by(|a, b| a.0 == b.0);

        let mut h = blaze_ids::Hasher::new(EXPORT_LTO_SCC_KEY_DOMAIN);
        h.update(&base_digest);
        h.update(&u64::try_from(members.len()).unwrap_or(u64::MAX).to_le_bytes());
        for &(sym, lk, member_flags, _) in members.iter() {
            h.update(&sym.0);
            h.update(&lk);
            h.update(&[member_flags]);
            let (bw, sites_slice, indirect_slice) = match persisted_pgo {
                Some(pgo) => {
                    let bid = BodyId(sym.0);
                    let bw = pgo.body_weight(bid);
                    let sites = pgo.site_entries();
                    let start = sites.partition_point(|s| s.caller < bid);
                    let mut end = start;
                    while sites.get(end).is_some_and(|s| s.caller == bid) {
                        end += 1;
                    }
                    (bw, sites.get(start..end).unwrap_or(&[]), pgo.indirect_sites_for(bid))
                }
                None => (0u64, &[][..], &[][..]),
            };
            h.update(&bw.to_le_bytes());
            h.update(&u64::try_from(sites_slice.len()).unwrap_or(u64::MAX).to_le_bytes());
            for s in sites_slice {
                h.update(&s.site_inst.to_le_bytes());
                h.update(&s.weight.to_le_bytes());
            }
            h.update(&u64::try_from(indirect_slice.len()).unwrap_or(u64::MAX).to_le_bytes());
            for ind in indirect_slice {
                h.update(&ind.site_inst.to_le_bytes());
                h.update(&ind.total_count.to_le_bytes());
                for t in ind.top_targets {
                    h.update(&t.target.0);
                    h.update(&t.count.to_le_bytes());
                }
            }
        }
        h.update(&u64::try_from(ext_callees.len()).unwrap_or(u64::MAX).to_le_bytes());
        for &(csym, ck) in ext_callees.iter() {
            h.update(&csym.0);
            h.update(&ck);
        }
        let scc_digest = h.finish().0;

        for &(sym, _, _, u) in members.iter() {
            let mut mh = blaze_ids::Hasher::new(EXPORT_LTO_MEMBER_KEY_DOMAIN);
            mh.update(&scc_digest);
            mh.update(&sym.0);
            if let Some(slot) = lto_keys.get_mut(u) {
                *slot = Some(mh.finish().0);
            }
        }
    }

    lto_keys
}

struct BatchOrigin {
    node_idx: usize,
    row: usize,
    symbol: Symbol,
    is_workspace: bool,
    is_toolchain: bool,
    /// `true` iff this row was kept only because it is an `LirOnly` stub without a baseline
    /// `HomeCodeStore` `CodeRecord` (`!normal_keep && is_lir_only`). Persisted under
    /// [`force_emit_lto_key`] and reports conservative [`CallClobbers::C_ABI_ARM64`] so higher
    /// SCCs stay bit-identical to `Full` mode and `BLZOLT01` never hits `TwoValues` (Rule 21).
    force_emitted: bool,
    lto_key: Option<[u8; 32]>,
    orig_unreachables: usize,
    orig_refs: Vec<RefRec, SharedAlloc<'static>>,
    funcs: Vec<BuiltCallee, SharedAlloc<'static>>,
    statics: Vec<ItemKey, SharedAlloc<'static>>,
    c_statics: Vec<BuiltForeignStatic, SharedAlloc<'static>>,
    vtables: Vec<Symbol, SharedAlloc<'static>>,
    vtable_data: Vec<(Symbol, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>>,
    tls: Vec<ItemKey, SharedAlloc<'static>>,
    traps: Vec<blaze_code::record::TrapSource, SharedAlloc<'static>>,
    c_text: Vec<u8, SharedAlloc<'static>>,
    declared: Vec<DeclaredRow, SharedAlloc<'static>>,
}

impl BatchOrigin {
    fn callee_at(&self, place: u32) -> Option<Callee<'_>> {
        let idx = usize::try_from(place).ok()?;
        match *self.funcs.get(idx)? {
            BuiltCallee::Symbol(sym) => Some(Callee::Symbol(sym)),
            BuiltCallee::C { start, len } => self.c_str(start, len).map(Callee::C),
        }
    }

    fn c_str(&self, start: u32, len: u32) -> Option<&str> {
        let s = usize::try_from(start).ok()?;
        let l = usize::try_from(len).ok()?;
        let bytes = self.c_text.get(s..s.checked_add(l)?)?;
        core::str::from_utf8(bytes).ok()
    }

    fn foreign_static(&self, item: ItemKey) -> Option<(&str, bool)> {
        let cs = self.c_statics.iter().find(|cs| cs.item == item)?;
        let name = self.c_str(cs.start, cs.len)?;
        Some((name, cs.weak))
    }
}

/// Classifies whether a single function body qualifies for full ThinLTO + Zero-ABI +
/// `EmitProfile::Opt` (`true`) or takes the fast cold-tier path (`EmitProfile::Fast`, `false`).
///
/// Pure and deterministic (Rule 21, Rule 25): depends only on `view`'s attributes/loops,
/// `policy`, and the body's own persisted PGO weight (`persisted_pgo_weight`).
/// - Under `AotTierPolicy::pgo_gated_default()` with NO PGO profile (`persisted_pgo_weight.is_none()`),
///   `without_pgo == NoPgoBehavior::OptAll` promotes every non-`#[cold]`, non-`#[noreturn]` body
///   to full ThinLTO + `EmitProfile::Opt` (Rule 3, Rule 16).
/// - Under partial PGO (`persisted_pgo_weight.is_some()`), missing/zero PGO (`Some(0)`) promotes
///   static loops and `#[inline(always)]` bodies when `promote_unprofiled_loops` is set.
fn classify_body_hot_opt(
    view: blaze_lir::View<'_>,
    policy: AotTierPolicy,
    persisted_pgo_weight: Option<u64>,
    loop_heat: LoopHeat,
) -> bool {
    let is_cold = (view.head.attrs & FnAttrs::COLD) != 0;
    let is_noreturn = (view.head.attrs & FnAttrs::NORETURN) != 0;
    if is_cold || is_noreturn {
        return false;
    }
    match policy.resolve(persisted_pgo_weight.is_some()) {
        AotTierPolicy::OptAll => true,
        AotTierPolicy::PgoGated {
            min_pgo_weight,
            promote_unprofiled_loops,
            without_pgo,
        } => match persisted_pgo_weight {
            Some(w) if w >= min_pgo_weight => true,
            Some(0) if promote_unprofiled_loops => {
                loop_heat.max_depth > 0 || FnAttrs(view.head.attrs).inline() == Inline::Always
            }
            Some(_) => false,
            None => match without_pgo {
                NoPgoBehavior::OptAll => true,
                NoPgoBehavior::StaticLoopsOnly => {
                    loop_heat.max_depth > 0 || FnAttrs(view.head.attrs).inline() == Inline::Always
                }
                NoPgoBehavior::FastOnly => false,
            },
        },
    }
}

/// Classifies every body in the current wavefront batch for opt vs Fast-tier codegen,
/// returning `(batch_hot, pre_loop_heats)` in exact `0..bn` order (Rule 21, Rule 25).
///
/// Resolves `policy.resolve(persisted_pgo.is_some())` first so unprofiled default builds
/// (`NoPgoBehavior::OptAll`) promote every non-`#[cold]`, non-`#[noreturn]` body without paying
/// redundant `compute_loop_heat` or same-SCC promotion scans.
/// Under active `PgoGated` tiering, treats missing/zero PGO (`pgo_w == 0`) as unprofiled and
/// promotes 1-hop direct callees within the same SCC of any hot body (strictly SCC-local so
/// `compute_scc_lto_keys` covers every input).
#[expect(clippy::too_many_arguments, reason = "pre-batch tiered hot/cold classification over mod_bodies, origins, SCC table, policy, persisted PGO, runner, and allocators")]
fn classify_batch_hot_opt<'a, R: LtoRunner>(
    mod_bodies: &[ModuleBody<SharedAlloc<'static>>],
    batch_origins: &[BatchOrigin],
    batch_by_sym: &SymIndexMap,
    node_sccs: &[u32],
    policy: AotTierPolicy,
    persisted_pgo: Option<&PgoSiteTable<SharedAlloc<'static>>>,
    shared: SharedAlloc<'static>,
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<(AVec<'a, bool>, AVec<'a, Option<LoopHeat>>), ExportLtoError> {
    let bn = mod_bodies.len().min(batch_origins.len());
    let mut batch_hot: AVec<'a, bool> = Vec::with_capacity_in(bn, alloc);
    let mut pre_loop_heats: AVec<'a, Option<LoopHeat>> = Vec::with_capacity_in(bn, alloc);
    if bn == 0 {
        return Ok((batch_hot, pre_loop_heats));
    }

    let effective_policy = policy.resolve(persisted_pgo.is_some());
    let need_static_loops = match effective_policy {
        AotTierPolicy::OptAll => false,
        AotTierPolicy::PgoGated { promote_unprofiled_loops, without_pgo, .. } => {
            if persisted_pgo.is_some() {
                promote_unprofiled_loops
            } else {
                without_pgo == NoPgoBehavior::StaticLoopsOnly
            }
        }
    };

    if need_static_loops {
        let min_pgo_weight = match effective_policy {
            AotTierPolicy::PgoGated { min_pgo_weight, .. } => min_pgo_weight,
            AotTierPolicy::OptAll => 0,
        };
        let per_body = runner
            .par_map(bn, shared, |b_idx, scratch| {
                let (Some(mb), Some(orig)) = (mod_bodies.get(b_idx), batch_origins.get(b_idx)) else {
                    return (false, None);
                };
                let view = mb.func.view();
                let is_cold = (view.head.attrs & FnAttrs::COLD) != 0;
                let is_noreturn = (view.head.attrs & FnAttrs::NORETURN) != 0;
                if is_cold || is_noreturn {
                    return (false, Some(LoopHeat { max_depth: 0, loop_blocks: 0 }));
                }
                let pgo_w = persisted_pgo.map(|pgo| pgo.body_weight(BodyId(orig.symbol.0)));
                if pgo_w.is_some_and(|w| w >= min_pgo_weight) {
                    return (true, None);
                }
                if pgo_w.unwrap_or(0) > 0 {
                    return (false, None);
                }
                if FnAttrs(view.head.attrs).inline() == Inline::Always {
                    return (true, None);
                }
                let lh = compute_loop_heat(view, scratch);
                let hot = classify_body_hot_opt(view, effective_policy, pgo_w, lh);
                (hot, Some(lh))
            })
            .map_err(ExportLtoError::Optimize)?;
        for (hot, lh) in per_body {
            batch_hot.push(hot);
            pre_loop_heats.push(lh);
        }
    } else {
        let zero_heat = LoopHeat { max_depth: 0, loop_blocks: 0 };
        for b_idx in 0..bn {
            let hot = match (mod_bodies.get(b_idx), batch_origins.get(b_idx)) {
                (Some(mb), Some(orig)) => {
                    let pgo_w = persisted_pgo.map(|pgo| pgo.body_weight(BodyId(orig.symbol.0)));
                    classify_body_hot_opt(mb.func.view(), effective_policy, pgo_w, zero_heat)
                }
                _ => false,
            };
            batch_hot.push(hot);
            pre_loop_heats.push(None);
        }
    }

    // Under active `PgoGated`, also promote 1-hop direct callees within the SAME SCC of any hot body
    // (deterministic set-union; all same-SCC LIR keys and PGO weights are already folded into
    // `scc_digest` by `compute_scc_lto_keys`, Rule 21).
    if matches!(effective_policy, AotTierPolicy::PgoGated { .. }) {
        let mut promoted: AVec<'a, bool> = Vec::with_capacity_in(bn, alloc);
        promoted.resize(bn, false);
        for b_idx in 0..bn {
            if !batch_hot.get(b_idx).copied().unwrap_or(false) {
                continue;
            }
            let Some(orig) = batch_origins.get(b_idx) else {
                continue;
            };
            let my_scc = node_sccs.get(orig.node_idx).copied();
            for callee in orig.funcs.iter() {
                if let BuiltCallee::Symbol(csym) = *callee
                    && let Some(c_bidx) = find_body_idx(batch_by_sym, csym.0)
                    && !batch_hot.get(c_bidx).copied().unwrap_or(false)
                    && let Some(c_orig) = batch_origins.get(c_bidx)
                    && node_sccs.get(c_orig.node_idx).copied() == my_scc
                    && let Some(c_mb) = mod_bodies.get(c_bidx)
                {
                    let attrs = c_mb.func.view().head.attrs;
                    if (attrs & (FnAttrs::COLD | FnAttrs::NORETURN)) == 0
                        && let Some(slot) = promoted.get_mut(c_bidx)
                    {
                        *slot = true;
                    }
                }
            }
        }
        for (dst, &p) in batch_hot.iter_mut().zip(promoted.iter()) {
            if p {
                *dst = true;
            }
        }
    }

    Ok((batch_hot, pre_loop_heats))
}

/// Trivial leaf inlining policy for straight-line `ColdFast` helpers and `InlineBody`s:
/// splices tiny (`<= 16`-inst) loop-free leaves and tiny `#[inline(always)]` leaves
/// (e.g. `u64::wrapping_mul`, `NonNull::as_ptr`, `ptr::add`) before linear simplification,
/// eliminating out-of-line leaf calls and shrinking `InlineBody`s before callers inspect them.
const COLD_LEAF_INLINE_POLICY: InlinePolicy = InlinePolicy {
    cost_threshold: 16,
    max_callee_insts: 16,
    hot_multiplier: 1,
    hot_weight_threshold: u64::MAX,
    max_depth: 3,
    max_growth: 128,
    allow_external_refs: true,
    allow_loops: false,
};

#[inline]
fn inline_err_to_simplify(error: InlineError) -> SimplifyError {
    match error {
        InlineError::Build(e) => SimplifyError::Build(e),
        InlineError::Verify(e) => SimplifyError::Verify(e),
        InlineError::Refused { inst, what } => SimplifyError::Refused { inst, what },
    }
}

/// One post-B4 batch body: either full ThinLTO-optimized (`Hot`, emitted with `EmitProfile::Opt`)
/// or trivial-leaf-inlined + linearly simplified (`ColdFast`, emitted with `EmitProfile::Fast`).
enum BatchLtoBody {
    Hot(OptimizedBody<SharedAlloc<'static>>),
    ColdFast {
        func: blaze_lir::Func<SharedAlloc<'static>>,
        imported_refs: Vec<ImportedRef, SharedAlloc<'static>>,
        inlined_bodies: usize,
    },
}

impl BatchLtoBody {
    #[inline]
    fn view(&self) -> blaze_lir::View<'_> {
        match self {
            BatchLtoBody::Hot(opt) => opt.func.view(),
            BatchLtoBody::ColdFast { func, .. } => func.view(),
        }
    }

    #[inline]
    fn imported_refs(&self) -> &[ImportedRef] {
        match self {
            BatchLtoBody::Hot(opt) => opt.imported_refs.as_slice(),
            BatchLtoBody::ColdFast { imported_refs, .. } => imported_refs.as_slice(),
        }
    }

    #[inline]
    fn inlined_count(&self) -> usize {
        match self {
            BatchLtoBody::Hot(opt) => opt.read.len(),
            BatchLtoBody::ColdFast { inlined_bodies, .. } => *inlined_bodies,
        }
    }
}

trait HasLirView {
    fn lir_view(&self) -> blaze_lir::View<'_>;

    #[inline]
    fn is_hot_tier(&self) -> bool {
        true
    }
}

impl HasLirView for OptimizedBody<SharedAlloc<'static>> {
    #[inline]
    fn lir_view(&self) -> blaze_lir::View<'_> {
        self.func.view()
    }
}

impl HasLirView for BatchLtoBody {
    #[inline]
    fn lir_view(&self) -> blaze_lir::View<'_> {
        self.view()
    }

    #[inline]
    fn is_hot_tier(&self) -> bool {
        matches!(self, BatchLtoBody::Hot(_))
    }
}

/// `Bodies + Sync` overlay combining the current wavefront batch's pre-LTO ref tables with the
/// already-optimized self-contained lower-SCC `InlineBody` frontier.
///
/// Strictly enforces Rule-21 Merkle isolation (`#3076`):
/// - intra-batch callees are visible ONLY within the caller's own Tarjan SCC (`node_sccs`), never
///   across unrelated SCCs that happen to share a Kahn batch;
/// - lower-SCC `frontier` callees are visible ONLY when reachable via `adj` (the exact call-graph
///   edges hashed into `compute_scc_lto_keys`).
struct LtoFrontierBodies<'b> {
    batch_origins: &'b [BatchOrigin],
    batch_by_sym: &'b SymIndexMap,
    node_by_sym: &'b SymIndexMap,
    node_sccs: &'b [u32],
    adj_offsets: &'b [u32],
    adj: &'b [u32],
    max_adj_hops: u8,
    /// `Some(&func)` for cold batch bodies bypassed around `lto_optimize_module_par`, so any
    /// same-SCC hot caller can still read (and inline) them without seeing `empty_func`.
    cold_batch_funcs: &'b [Option<blaze_lir::Func<SharedAlloc<'static>>>],
    /// When `false` (used by `ColdFast` trivial leaf inlining), intra-batch symbols return `None`
    /// so cold helpers inline strictly from finalized lower-SCC `frontier` `InlineBody`s.
    allow_intra_batch: bool,
    frontier: &'b Map<[u8; 32], InlineBody, FixedState, SharedAlloc<'static>>,
    empty_func: &'b blaze_lir::Func<SharedAlloc<'static>>,
}

impl Bodies for LtoFrontierBodies<'_> {
    fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, blaze_lir::View<'_>)> {
        if let Some(caller_idx) = find_body_idx(self.batch_by_sym, from.0) {
            let caller = self.batch_origins.get(caller_idx)?;
            let rec = caller.orig_refs.get(reference.index())?;
            if RefKind::from_word(rec.kind)? != RefKind::Func {
                return None;
            }
            let place = usize::try_from(rec.place).ok()?;
            let BuiltCallee::Symbol(callee_sym) = *caller.funcs.get(place)? else {
                return None;
            };
            if let Some(callee_bidx) = find_body_idx(self.batch_by_sym, callee_sym.0) {
                if !self.allow_intra_batch {
                    return None;
                }
                let callee_orig = self.batch_origins.get(callee_bidx)?;
                if self.node_sccs.get(caller.node_idx) != self.node_sccs.get(callee_orig.node_idx) {
                    return None;
                }
                if let Some(Some(cold_func)) = self.cold_batch_funcs.get(callee_bidx) {
                    return Some((BodyId(callee_sym.0), cold_func.view()));
                }
                // `ParModuleBodies` / `ModuleBodies` / `SccLocalBodies` override this view with
                // `module[idx].func.view()`, and `build_module_call_graph` only checks `id_to_index`.
                return Some((BodyId(callee_sym.0), self.empty_func.view()));
            }
            let callee_node = find_body_idx(self.node_by_sym, callee_sym.0)?;
            if !has_adj_edge(self.adj_offsets, self.adj, caller.node_idx, callee_node) {
                return None;
            }
            let ib = self.frontier.get(&callee_sym.0)?;
            return Some((BodyId(callee_sym.0), ib.func.view()));
        }
        let caller = self.frontier.get(&from.0)?;
        let caller_node = find_body_idx(self.node_by_sym, from.0)?;
        let rec = caller.func.view().refs.get(reference.index())?;
        if RefKind::from_word(rec.kind)? != RefKind::Func {
            return None;
        }
        let place = usize::try_from(rec.place).ok()?;
        let BuiltCallee::Symbol(callee_sym) = *caller.funcs.get(place)? else {
            return None;
        };
        let callee_node = find_body_idx(self.node_by_sym, callee_sym.0)?;
        if !is_adj_reachable(
            self.adj_offsets,
            self.adj,
            caller_node,
            callee_node,
            self.max_adj_hops,
        ) {
            return None;
        }
        let ib = self.frontier.get(&callee_sym.0)?;
        Some((BodyId(callee_sym.0), ib.func.view()))
    }

    fn target(&self, from: BodyId, reference: RefId) -> Option<Target> {
        if let Some(caller_idx) = find_body_idx(self.batch_by_sym, from.0) {
            let caller = self.batch_origins.get(caller_idx)?;
            let rec = caller.orig_refs.get(reference.index())?;
            let kind = RefKind::from_word(rec.kind)?;
            let place = usize::try_from(rec.place).ok()?;
            return match kind {
                RefKind::Func => match *caller.funcs.get(place)? {
                    BuiltCallee::Symbol(sym) => Some(Target::Func(BodyId(sym.0))),
                    BuiltCallee::C { .. } => None,
                },
                RefKind::Static => {
                    let &item = caller.statics.get(place)?;
                    if caller.foreign_static(item).is_some() {
                        None
                    } else {
                        Some(Target::Datum(DatumId(static_symbol(item).0)))
                    }
                }
                RefKind::Vtable => {
                    let &sym = caller.vtables.get(place)?;
                    Some(Target::Datum(DatumId(sym.0)))
                }
                RefKind::Tls => {
                    let &item = caller.tls.get(place)?;
                    Some(Target::Datum(DatumId(tls_symbol(item).0)))
                }
                RefKind::Data => None,
            };
        }
        let caller = self.frontier.get(&from.0)?;
        let rec = caller.func.view().refs.get(reference.index())?;
        let kind = RefKind::from_word(rec.kind)?;
        let place = usize::try_from(rec.place).ok()?;
        match kind {
            RefKind::Func => match *caller.funcs.get(place)? {
                BuiltCallee::Symbol(sym) => Some(Target::Func(BodyId(sym.0))),
                BuiltCallee::C { .. } => None,
            },
            RefKind::Static => {
                let &item = caller.statics.get(place)?;
                if caller.foreign_static(item).is_some() {
                    None
                } else {
                    Some(Target::Datum(DatumId(static_symbol(item).0)))
                }
            }
            RefKind::Vtable => {
                let &sym = caller.vtables.get(place)?;
                Some(Target::Datum(DatumId(sym.0)))
            }
            RefKind::Tls => {
                let &item = caller.tls.get(place)?;
                Some(Target::Datum(DatumId(tls_symbol(item).0)))
            }
            RefKind::Data => None,
        }
    }

    fn body(&self, id: BodyId) -> Option<blaze_lir::View<'_>> {
        if self.allow_intra_batch
            && let Some(b_idx) = find_body_idx(self.batch_by_sym, id.0)
            && let Some(Some(cold_func)) = self.cold_batch_funcs.get(b_idx)
        {
            return Some(cold_func.view());
        }
        self.frontier.get(&id.0).map(|ib| ib.func.view())
    }
}

/// Backing slice for `ColdFast` body views passed into [`optimize_cold_fast_bodies_par`].
#[derive(Clone, Copy)]
enum ColdFuncSource<'a> {
    All(&'a [ModuleBody<SharedAlloc<'static>>]),
    Filtered(&'a [Option<blaze_lir::Func<SharedAlloc<'static>>>]),
}

impl ColdFuncSource<'_> {
    #[inline]
    fn view(&self, b_idx: usize) -> Option<blaze_lir::View<'_>> {
        match *self {
            Self::All(s) => s.get(b_idx).map(|mb| mb.func.view()),
            Self::Filtered(s) => s.get(b_idx).and_then(Option::as_ref).map(blaze_lir::Func::view),
        }
    }
}

/// Runs trivial leaf inlining (`COLD_LEAF_INLINE_POLICY`: `<= 16`-inst loop-free leaves & tiny
/// `#[inline(always)]` leaves) + linear simplification (`simplify_linear`: SROA + `prop` + `dead`
/// + `coalesce_cfg`) in parallel over non-`#[cold]`, non-`#[noreturn]` `ColdFast` bodies.
///
/// Returns one entry per `cold_indices` slot: `Some(BatchLtoBody::ColdFast { .. })` when
/// optimized, or `None` when untouched (`#[cold]`/`#[noreturn]`, keeping the caller's original
/// `Func` with zero extra copy).
#[expect(clippy::too_many_arguments, reason = "parallel ColdFast trivial-leaf inline + linear simplify over cold slice, origins, adj graph, frontier, progress sink, alloc, and runner")]
fn optimize_cold_fast_bodies_par<R: LtoRunner>(
    cold_indices: &[usize],
    source: ColdFuncSource<'_>,
    batch_origins: &[BatchOrigin],
    batch_by_sym: &SymIndexMap,
    node_by_sym: &SymIndexMap,
    node_sccs: &[u32],
    adj_offsets: &[u32],
    adj: &[u32],
    frontier: &Map<[u8; 32], InlineBody, FixedState, SharedAlloc<'static>>,
    empty_func: &blaze_lir::Func<SharedAlloc<'static>>,
    progress: Option<&dyn super::LtoProgressSink>,
    shared: SharedAlloc<'static>,
    runner: &R,
) -> Result<Vec<Option<BatchLtoBody>, SharedAlloc<'static>>, ExportLtoError> {
    if cold_indices.is_empty() {
        return Ok(Vec::new_in(shared));
    }
    let bodies_overlay = LtoFrontierBodies {
        batch_origins,
        batch_by_sym,
        node_by_sym,
        node_sccs,
        adj_offsets,
        adj,
        max_adj_hops: COLD_LEAF_INLINE_POLICY.max_depth.saturating_add(1),
        cold_batch_funcs: &[],
        allow_intra_batch: false,
        frontier,
        empty_func,
    };
    let bodies_ref = &bodies_overlay;
    let per_cold = runner
        .par_map(cold_indices.len(), shared, |pos, scratch| -> Result<Option<BatchLtoBody>, SimplifyError> {
            let Some(&b_idx) = cold_indices.get(pos) else {
                return Ok(None);
            };
            let (Some(orig), Some(view)) = (batch_origins.get(b_idx), source.view(b_idx)) else {
                return Ok(None);
            };
            if (view.head.attrs & (FnAttrs::COLD | FnAttrs::NORETURN)) != 0 {
                return Ok(None);
            }
            let _progress_guard = LtoRowProgressGuard {
                sink: progress,
                slot: progress.and_then(|s| s.begin_row(orig.row)),
                completed: false,
            };
            let has_direct_call = !frontier.is_empty()
                && (0..view.len()).any(|i| matches!(view.op(i), Op::Call | Op::Invoke));
            let (simplified, imported_refs, inlined_bodies) = if has_direct_call {
                let mut local_sums: Map<BodyId, FnSummary, FixedState, Alloc<'_>> = Map::new(MapOpts {
                    hasher: FixedState,
                    alloc: scratch,
                    capacity: None,
                });
                let inlined = inline_guided_with_cache(
                    view,
                    BodyId(orig.symbol.0),
                    bodies_ref,
                    &NoWeights,
                    COLD_LEAF_INLINE_POLICY,
                    &mut local_sums,
                    scratch,
                )
                .map_err(inline_err_to_simplify)?;
                let inlined_bodies = inlined.read.len();
                let mut imp_shared: Vec<ImportedRef, SharedAlloc<'static>> =
                    Vec::with_capacity_in(inlined.imported_refs.len(), shared);
                imp_shared.extend_from_slice(inlined.imported_refs.as_slice());
                let simplified = simplify_linear(inlined.func.view(), scratch)?;
                (simplified, imp_shared, inlined_bodies)
            } else {
                let simplified = simplify_linear(view, scratch)?;
                (simplified, Vec::new_in(shared), 0usize)
            };
            Ok(Some(BatchLtoBody::ColdFast {
                func: simplified.view().to_func_in(shared),
                imported_refs,
                inlined_bodies,
            }))
        })
        .map_err(ExportLtoError::Optimize)?;
    let mut out = Vec::with_capacity_in(per_cold.len(), shared);
    for item in per_cold {
        out.push(item.map_err(ExportLtoError::Optimize)?);
    }
    Ok(out)
}

enum RefOriginSource<'b> {
    Batch(&'b BatchOrigin, RefRec),
    Frontier(&'b InlineBody, RefRec),
}

/// Resolves an `ImportedRef` from a batch body through intra-batch SCC layers to either a batch
/// origin or a self-contained lower-SCC `InlineBody`.
fn resolve_batch_or_frontier_ref<'b>(
    start_idx: usize,
    start_ref: RefId,
    lto_bodies: &[BatchLtoBody],
    batch_origins: &'b [BatchOrigin],
    batch_by_sym: &SymIndexMap,
    frontier: &'b Map<[u8; 32], InlineBody, FixedState, SharedAlloc<'static>>,
) -> Result<RefOriginSource<'b>, ParLtoErr> {
    let start_sym = batch_origins.get(start_idx).map_or([0u8; 32], |o| o.symbol.0);
    let mut cur_batch: Option<usize> = Some(start_idx);
    let mut cur_frontier: Option<&'b InlineBody> = None;
    let mut cur_ref = start_ref;

    for _ in 0..=MAX_IMPORT_HOPS {
        if let Some(ib) = cur_frontier {
            let Some(&rec) = ib.func.view().refs.get(cur_ref.index()) else {
                return Err(ParLtoErr::BadRef { symbol: start_sym, what: "frontier RefId", ref_id: cur_ref.0 });
            };
            return Ok(RefOriginSource::Frontier(ib, rec));
        }
        let Some(cur_idx) = cur_batch else {
            return Err(ParLtoErr::BadRef { symbol: start_sym, what: "empty ref origin", ref_id: cur_ref.0 });
        };
        let Some(opt) = lto_bodies.get(cur_idx) else {
            return Err(ParLtoErr::BadRef { symbol: start_sym, what: "LTO body index", ref_id: cur_ref.0 });
        };
        let imp_refs = opt.imported_refs();
        if let Ok(pos) = imp_refs.binary_search_by_key(&cur_ref, |r| r.caller_ref)
            && let Some(imp) = imp_refs.get(pos)
        {
            if let Some(next_idx) = find_body_idx(batch_by_sym, imp.source_body.0) {
                cur_batch = Some(next_idx);
                cur_ref = imp.source_ref;
                continue;
            }
            if let Some(ib) = frontier.get(&imp.source_body.0) {
                cur_batch = None;
                cur_frontier = Some(ib);
                cur_ref = imp.source_ref;
                continue;
            }
            return Err(ParLtoErr::UnresolvedImport { symbol: start_sym, source: imp.source_body.0 });
        }
        let Some(orig) = batch_origins.get(cur_idx) else {
            return Err(ParLtoErr::BadRef { symbol: start_sym, what: "origin body index", ref_id: cur_ref.0 });
        };
        let Some(&rec) = orig.orig_refs.get(cur_ref.index()) else {
            return Err(ParLtoErr::BadRef { symbol: start_sym, what: "origin RefId", ref_id: cur_ref.0 });
        };
        return Ok(RefOriginSource::Batch(orig, rec));
    }
    Err(ParLtoErr::ImportCycle { symbol: start_sym })
}

#[must_use = "false: the record is not in the cache, and `on_bytes` never ran"]
fn cache_get_slice_or_copy<C: ExportLtoCache>(
    cache: &C,
    key: [u8; 32],
    shared: SharedAlloc<'static>,
    mut on_bytes: impl FnMut(&[u8]),
) -> bool {
    if let Some(hit) = cache.get_slice_with(key, &mut on_bytes) {
        return hit;
    }
    if let Some(owned) = cache.get(key, shared) {
        on_bytes(owned.as_slice());
        true
    } else {
        false
    }
}

/// Loads the transitive closure (bounded by `max_depth`) of lower-SCC `InlineBody`s reachable from
/// `seed_syms`, gathering raw `BLZOLT01` inline-body payloads per BFS wave and decoding all missing
/// `InlineBody`s in parallel across `runner` (Rule 16).
#[expect(clippy::too_many_arguments, reason = "bounded parallel lazy frontier loader threading cache, runner, symbol index, CSR adj, node flags, frontier map, and byte cap")]
fn ensure_frontier_inline_bodies<C: ExportLtoCache, R: LtoRunner>(
    seed_syms: &[Symbol],
    max_depth: u32,
    node_by_sym: &SymIndexMap,
    node_symbols: &[Symbol],
    node_sccs: &[u32],
    adj_offsets: &[u32],
    adj: &[u32],
    node_flags: &[NodeFlags],
    node_lto_keys: &[Option<[u8; 32]>],
    frontier: &mut Map<[u8; 32], InlineBody, FixedState, SharedAlloc<'static>>,
    frontier_bytes: &mut usize,
    cache: &C,
    runner: &R,
    shared: SharedAlloc<'static>,
    alloc: Alloc<'_>,
) -> Result<(), ExportLtoError> {
    let mut wave: AVec<'_, Symbol> = Vec::with_capacity_in(seed_syms.len(), alloc);
    let mut next_wave: AVec<'_, Symbol> = Vec::new_in(alloc);
    let mut seen: Set<[u8; 32], FixedState, Alloc<'_>> =
        Set::new(SetOpts { hasher: FixedState, alloc, capacity: Some(seed_syms.len().saturating_mul(2)) });
    for &sym in seed_syms {
        if seen.insert(sym.0) {
            wave.push(sym);
        }
    }

    for depth in 0..=max_depth {
        if wave.is_empty() {
            break;
        }
        // Gather raw `inline_body_bytes` for all cache-backed misses in this BFS wave on the main
        // thread (fast zero-copy header check + compact byte slice copy), then decode all of them
        // in parallel across `runner`.
        let mut to_decode: Vec<(Symbol, [u8; 32], Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>> =
            Vec::new_in(shared);
        let mut present_syms: AVec<'_, Symbol> = Vec::with_capacity_in(wave.len(), alloc);

        for &sym in wave.iter() {
            let Some(node_idx) = find_body_idx(node_by_sym, sym.0) else {
                continue;
            };
            let flags = node_flags.get(node_idx).copied().unwrap_or(NodeFlags::EMPTY);
            if !flags.has(NodeFlags::HAS_INLINE_BODY) {
                continue;
            }
            if frontier.contains_key(&sym.0) {
                present_syms.push(sym);
                continue;
            }
            let Some(Some(lto_key)) = node_lto_keys.get(node_idx).copied() else {
                continue;
            };
            let is_tc = flags.has(NodeFlags::TOOLCHAIN);
            let mut raw_res: Option<Result<Vec<u8, SharedAlloc<'static>>, ExportLtoError>> = None;
            let hit = cache_get_slice_or_copy(cache, lto_key, shared, |bytes| {
                let res = decode_lto_scc_header(bytes)
                    .and_then(|hdr| hdr.inline_body_bytes)
                    .map(|ib| {
                        let mut copy = Vec::with_capacity_in(ib.len(), shared);
                        copy.extend_from_slice(ib);
                        copy
                    })
                    .ok_or(ExportLtoError::CorruptCache { what: "BLZOLT01 InlineBody", key: lto_key });
                raw_res = Some(res);
            });
            if hit {
                cache.touch_with_class(is_tc, lto_key);
                if let Some(res) = raw_res {
                    to_decode.push((sym, lto_key, res?));
                }
            }
        }

        if !to_decode.is_empty() {
            let raw_slice = to_decode.as_slice();
            let decoded_vec = runner
                .par_map(raw_slice.len(), shared, |i, _scratch| -> Result<(Symbol, InlineBody), [u8; 32]> {
                    let Some((sym, key, raw)) = raw_slice.get(i) else {
                        return Err([0u8; 32]);
                    };
                    let Some(ib) = decode_inline_body(raw.as_slice(), shared) else {
                        return Err(*key);
                    };
                    Ok((*sym, ib))
                })
                .map_err(ExportLtoError::Optimize)?;
            drop(to_decode);
            for item in decoded_vec {
                let (sym, ib) = item.map_err(|key| ExportLtoError::CorruptCache {
                    what: "BLZOLT01 InlineBody",
                    key,
                })?;
                *frontier_bytes = frontier_bytes.saturating_add(ib.approx_bytes);
                frontier.insert(sym.0, ib);
                present_syms.push(sym);
            }
        }

        if depth < max_depth {
            next_wave.clear();
            for &sym in present_syms.iter() {
                let Some(node_idx) = find_body_idx(node_by_sym, sym.0) else {
                    continue;
                };
                let my_scc = node_sccs.get(node_idx).copied();
                let start = usize::try_from(adj_offsets.get(node_idx).copied().unwrap_or(0)).unwrap_or(0);
                let end = usize::try_from(adj_offsets.get(node_idx.saturating_add(1)).copied().unwrap_or(0))
                    .unwrap_or(start);
                for &callee_u32 in adj.get(start..end).unwrap_or(&[]) {
                    if let Ok(callee_idx) = usize::try_from(callee_u32)
                        && node_sccs.get(callee_idx).copied() != my_scc
                        && let Some(&next_sym) = node_symbols.get(callee_idx)
                        && seen.insert(next_sym.0)
                    {
                        next_wave.push(next_sym);
                    }
                }
            }
            core::mem::swap(&mut wave, &mut next_wave);
        }
    }
    Ok(())
}

/// Checks if a post-LTO body is eligible to be inlined into higher-SCC callers.
#[inline]
fn is_inlineable_post_lto(view: blaze_lir::View<'_>, opts: &ExportLtoOpts<'_>) -> bool {
    if !should_expand_non_seed(view.head.attrs) {
        return false;
    }
    let inline_attr = FnAttrs(view.head.attrs).inline();
    if inline_attr == Inline::Never {
        return false;
    }
    let max_hot_inline = usize::try_from(opts.policy.max_callee_insts)
        .unwrap_or(256)
        .saturating_mul(usize::try_from(opts.policy.hot_multiplier).unwrap_or(4))
        .max(opts.max_always_inline_insts);
    view.len() <= max_hot_inline
}

/// Builds a batch-local `PgoSiteTable` from static per-body estimates merged with any persisted
/// `BPG1` weights for the bodies in `mod_bodies`.
fn build_batch_pgo_par<R: LtoRunner>(
    mod_bodies: &[ModuleBody<SharedAlloc<'static>>],
    persisted_pgo: Option<&PgoSiteTable<SharedAlloc<'static>>>,
    shared: SharedAlloc<'static>,
    runner: &R,
) -> Result<PgoSiteTable<SharedAlloc<'static>>, ExportLtoError> {
    let static_pgo = PgoSiteTable::<SharedAlloc<'static>>::estimate_static_par(mod_bodies, shared, runner)
        .map_err(ExportLtoError::Optimize)?;
    let Some(persisted) = persisted_pgo else {
        return Ok(static_pgo);
    };
    let mut sub_sites: Vec<SiteEntry, SharedAlloc<'static>> = Vec::new_in(shared);
    let mut sub_bodies: Vec<BodyWeight, SharedAlloc<'static>> = Vec::new_in(shared);
    let mut sub_indirect: Vec<blaze_lir::pgo::IndirectSiteEntry, SharedAlloc<'static>> =
        Vec::new_in(shared);
    let all_sites = persisted.site_entries();
    let all_bodies = persisted.body_entries();
    for mb in mod_bodies.iter() {
        if let Ok(bi) = all_bodies.binary_search_by_key(&mb.id, |b| b.body)
            && let Some(&entry) = all_bodies.get(bi)
        {
            sub_bodies.push(entry);
        }
        let start = all_sites.partition_point(|s| s.caller < mb.id);
        let mut i = start;
        while let Some(&entry) = all_sites.get(i).filter(|s| s.caller == mb.id) {
            sub_sites.push(entry);
            i += 1;
        }
        sub_indirect.extend_from_slice(persisted.indirect_sites_for(mb.id));
    }
    if sub_sites.is_empty() && sub_bodies.is_empty() && sub_indirect.is_empty() {
        return Ok(static_pgo);
    }
    let sub_persisted = PgoSiteTable::new_with_indirect_in(
        sub_sites.as_slice(),
        sub_bodies.as_slice(),
        sub_indirect.as_slice(),
        1,
        shared,
    );
    Ok(sub_persisted.merge_decayed(&static_pgo, PGO_DECAY_NUM, PGO_DECAY_DEN, shared))
}

/// Canonical `RefKind::Func` word (`RefKind::from_word(0) == Some(RefKind::Func)`).
const REF_KIND_FUNC_WORD: u32 = 0;

/// Ensures `callee_sym` has a `RefKind::Func` entry in `mb.func.refs` and `orig.orig_refs` /
/// `orig.funcs`, returning its `RefId` (or `None` if no declaration is available to keep `BLZOLT01`
/// Rule-3 self-contained).
fn ensure_batch_callee_ref(
    mb: &mut ModuleBody<SharedAlloc<'static>>,
    orig: &mut BatchOrigin,
    callee_sym: Symbol,
    decl_lookup: &(ItemKey, &[u8]),
    shared: SharedAlloc<'static>,
) -> Option<RefId> {
    for (idx, rec) in orig.orig_refs.iter().enumerate() {
        if RefKind::from_word(rec.kind) != Some(RefKind::Func) {
            continue;
        }
        if let Some(Callee::Symbol(sym)) = orig.callee_at(rec.place)
            && sym == callee_sym
        {
            return u32::try_from(idx).ok().map(RefId);
        }
    }

    let place = u32::try_from(orig.funcs.len()).ok()?;
    let ref_idx = u32::try_from(mb.func.refs.len()).ok()?;
    if mb.func.refs.len() != orig.orig_refs.len() {
        return None;
    }
    let rec = RefRec { place, kind: REF_KIND_FUNC_WORD };
    orig.funcs.push(BuiltCallee::Symbol(callee_sym));
    orig.orig_refs.push(rec);
    mb.func.refs.push(rec);
    let has_decl = orig
        .declared
        .iter()
        .any(|(_, n)| crate::symbols::fn_symbol_of_name(n.as_slice()) == callee_sym);
    if !has_decl {
        let mut copy = Vec::with_capacity_in(decl_lookup.1.len(), shared);
        copy.extend_from_slice(decl_lookup.1);
        orig.declared.push((decl_lookup.0, copy));
    }
    Some(RefId(ref_idx))
}

/// Looks up a `(ItemKey, name_bytes)` declaration for `sym` strictly from the current SCC's
/// `batch_origins` or its Merkle-hashed `adj` external callees in `frontier` (Rule 21: never
/// consults unrelated `walk` rows or unkeyed `frontier` entries).
fn find_callee_decl<'a>(
    sym: Symbol,
    batch_origins: &'a [BatchOrigin],
    scc_members: &[usize],
    adj_callee_syms: &[Symbol],
    frontier: &'a Map<[u8; 32], InlineBody, FixedState, SharedAlloc<'static>>,
) -> Option<(ItemKey, &'a [u8])> {
    for &m in scc_members {
        if let Some(orig) = batch_origins.get(m) {
            for (t, n) in orig.declared.iter() {
                if crate::symbols::fn_symbol_of_name(n.as_slice()) == sym {
                    return Some((*t, n.as_slice()));
                }
            }
        }
    }
    if adj_callee_syms.binary_search_by(|s| s.0.cmp(&sym.0)).is_ok()
        && let Some(ib) = frontier.get(&sym.0)
    {
        for (t, n) in ib.declared.iter() {
            if crate::symbols::fn_symbol_of_name(n.as_slice()) == sym {
                return Some((*t, n.as_slice()));
            }
        }
    }
    None
}

/// SCC-pure, deterministic whole-program CHA + vtable + PGO devirtualization over the current
/// wavefront batch BEFORE `lto_optimize_module_par`.
///
/// For each body containing a non-cold `Op::CallIndirect`, collects ONLY SCC-local + Merkle-hashed
/// `adj` external-callee `frontier` vtables and address-taken functions (100% invariant under
/// `BLZOLT01` cache hits/misses and cross-worktree builds, Rule 21 & Rule 25):
/// 1. Direct (`Op::Call`, zero guard) for `Op::FuncAddr` and concrete `Op::DataAddr(vtable)` slot
///    loads resolved from `vtable_data` `DatumView`s.
/// 2. Guarded mono/bimorphic `speculative_devirt` (with exact `ptr_addr(fp) == ptr_addr(callee)`
///    guard + cold `CallIndirect` fallback) for dynamic vtable loads and signature-matched
///    address-taken candidates.
#[expect(clippy::too_many_arguments, reason = "SCC-pure devirt over mod_bodies, batch_origins, SCC/adj graph, hot mask, frontier, and allocators")]
fn devirt_batch_cha_and_vtable<'a>(
    mod_bodies: &mut [ModuleBody<SharedAlloc<'static>>],
    batch_origins: &mut [BatchOrigin],
    batch_by_sym: &SymIndexMap,
    node_symbols: &[Symbol],
    node_scc: &[u32],
    adj_offsets: &[u32],
    adj: &[u32],
    batch_hot: &[bool],
    frontier: &Map<[u8; 32], InlineBody, FixedState, SharedAlloc<'static>>,
    shared: SharedAlloc<'static>,
    alloc: Alloc<'a>,
) -> Result<(), ExportLtoError> {
    let bn = mod_bodies.len().min(batch_origins.len());
    if bn == 0 {
        return Ok(());
    }

    // Fast path: skip all work when no hot body in this batch has a non-cold `Op::CallIndirect`.
    let mut any_indirect = false;
    for b_idx in 0..bn {
        if !batch_hot.get(b_idx).copied().unwrap_or(false) {
            continue;
        }
        if let Some(mb) = mod_bodies.get(b_idx) {
            let v = mb.func.view();
            if (0..v.len()).any(|i| {
                v.op(i) == Op::CallIndirect
                    && !Flags(v.flags.get(i).copied().unwrap_or(0)).contains(Flags::COLD)
            }) {
                any_indirect = true;
                break;
            }
        }
    }
    if !any_indirect {
        return Ok(());
    }

    // Precompute per-body signature fingerprints and SCC ids in the batch for exact CHA matching
    // (avoiding borrowing `batch_origins` inside `lookup_sig_fp` across in-place ref mutations).
    let mut batch_sig_fps: AVec<'a, Option<u64>> = Vec::with_capacity_in(bn, alloc);
    let mut batch_sccs: AVec<'a, Option<u32>> = Vec::with_capacity_in(bn, alloc);
    for b_idx in 0..bn {
        let fp = mod_bodies
            .get(b_idx)
            .and_then(|mb| sig_fingerprint(mb.func.view(), SigId(mb.func.view().head.sig)));
        batch_sig_fps.push(fp);
        let scc_id = batch_origins
            .get(b_idx)
            .and_then(|o| node_scc.get(o.node_idx).copied());
        batch_sccs.push(scc_id);
    }

    // Pre-index batch members by SCC in `O(bn)` so each indirect-call site looks up its SCC
    // peers in `O(|SCC|)` instead of scanning all `bn` batch origins (`O(bn^2)`).
    let mut scc_member_map: Map<u32, AVec<'a, usize>, FixedState, Alloc<'a>> =
        Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(bn) });
    for (m, o) in batch_origins.iter().take(bn).enumerate() {
        if let Some(&scc_id) = node_scc.get(o.node_idx) {
            scc_member_map
                .entry(scc_id)
                .or_insert_with(|| Vec::new_in(alloc))
                .push(m);
        }
    }

    let mut exact_vt_slots: AVec<'a, (Symbol, i32, Symbol)> = Vec::new_in(alloc);
    let mut dyn_vt_slots: AVec<'a, (i32, Symbol)> = Vec::new_in(alloc);
    let mut addr_taken_by_sig: AVec<'a, (u64, Symbol)> = Vec::new_in(alloc);
    let mut adj_callee_syms: AVec<'a, Symbol> = Vec::new_in(alloc);

    for b_idx in 0..bn {
        if !batch_hot.get(b_idx).copied().unwrap_or(false) {
            continue;
        }
        let has_indirect = mod_bodies.get(b_idx).is_some_and(|mb| {
            let v = mb.func.view();
            (0..v.len()).any(|i| {
                v.op(i) == Op::CallIndirect
                    && !Flags(v.flags.get(i).copied().unwrap_or(0)).contains(Flags::COLD)
            })
        });
        if !has_indirect {
            continue;
        }
        let Some(my_scc) = batch_origins
            .get(b_idx)
            .and_then(|o| node_scc.get(o.node_idx).copied())
        else {
            continue;
        };

        let scc_members: &[usize] = scc_member_map
            .get(&my_scc)
            .map_or(&[], Vec::as_slice);

        // Collect sorted, deduplicated cross-SCC `adj` callees of this SCC (the exact external
        // symbols hashed by `compute_scc_lto_keys`, Rule 21).
        adj_callee_syms.clear();
        for &m in scc_members.iter() {
            let Some(m_orig) = batch_origins.get(m) else {
                continue;
            };
            let start = usize::try_from(adj_offsets.get(m_orig.node_idx).copied().unwrap_or(0)).unwrap_or(0);
            let end = usize::try_from(adj_offsets.get(m_orig.node_idx.saturating_add(1)).copied().unwrap_or(0))
                .unwrap_or(start);
            for &callee_u32 in adj.get(start..end).unwrap_or(&[]) {
                if let Ok(callee_idx) = usize::try_from(callee_u32)
                    && node_scc.get(callee_idx).copied() != Some(my_scc)
                    && let Some(&csym) = node_symbols.get(callee_idx)
                {
                    adj_callee_syms.push(csym);
                }
            }
        }
        adj_callee_syms.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        adj_callee_syms.dedup();

        exact_vt_slots.clear();
        dyn_vt_slots.clear();
        addr_taken_by_sig.clear();

        let absorb_vtable = |vsym: Symbol,
                             vt_bytes: &[u8],
                             exact_out: &mut AVec<'a, (Symbol, i32, Symbol)>,
                             dyn_out: &mut AVec<'a, (i32, Symbol)>| {
            let Ok(dv) = DatumView::read(vt_bytes) else {
                return;
            };
            let tlen = dv.targets();
            for wi in 0..dv.words() {
                let word = dv.word(wi);
                if word.target == OWN_DATUM || word.addend != 0 {
                    continue;
                }
                let Ok(t_idx) = usize::try_from(word.target) else {
                    continue;
                };
                if t_idx >= tlen {
                    continue;
                }
                let target = dv.target(t_idx);
                if target.space != Space::Func {
                    continue;
                }
                if let Ok(off) = i32::try_from(word.at) {
                    exact_out.push((vsym, off, target.symbol));
                    if off >= 24 && (off & 7) == 0 {
                        dyn_out.push((off, target.symbol));
                    }
                }
            }
        };

        let lookup_sig_fp = |sym: Symbol| -> Option<u64> {
            if let Some(bi) = find_body_idx(batch_by_sym, sym.0)
                && batch_sccs.get(bi).copied().flatten() == Some(my_scc)
            {
                return batch_sig_fps.get(bi).copied().flatten();
            }
            if adj_callee_syms.binary_search_by(|s| s.0.cmp(&sym.0)).is_ok() {
                return frontier
                    .get(&sym.0)
                    .and_then(|ib| sig_fingerprint(ib.func.view(), SigId(ib.func.view().head.sig)));
            }
            None
        };

        for &csym in adj_callee_syms.iter() {
            if let Some(ib) = frontier.get(&csym.0) {
                for (vsym, bytes) in ib.vtable_data.iter() {
                    absorb_vtable(*vsym, bytes.as_slice(), &mut exact_vt_slots, &mut dyn_vt_slots);
                }
            }
        }
        for &m in scc_members.iter() {
            let Some(m_orig) = batch_origins.get(m) else {
                continue;
            };
            for (vsym, bytes) in m_orig.vtable_data.iter() {
                absorb_vtable(*vsym, bytes.as_slice(), &mut exact_vt_slots, &mut dyn_vt_slots);
            }
            if let Some(m_mb) = mod_bodies.get(m) {
                let mv = m_mb.func.view();
                for inst in 0..mv.len() {
                    if mv.op(inst) == Op::FuncAddr
                        && let Some(&rw) = mv.data.get(inst)
                        && let Some(rec) = m_orig.orig_refs.get(RefId(rw).index())
                        && RefKind::from_word(rec.kind) == Some(RefKind::Func)
                        && let Some(Callee::Symbol(fsym)) = m_orig.callee_at(rec.place)
                        && let Some(fp) = lookup_sig_fp(fsym)
                    {
                        addr_taken_by_sig.push((fp, fsym));
                    }
                }
                for reloc in mv.data_relocs {
                    if let Some(rec) = m_orig.orig_refs.get(RefId(reloc.target).index())
                        && RefKind::from_word(rec.kind) == Some(RefKind::Func)
                        && let Some(Callee::Symbol(fsym)) = m_orig.callee_at(rec.place)
                        && let Some(fp) = lookup_sig_fp(fsym)
                    {
                        addr_taken_by_sig.push((fp, fsym));
                    }
                }
            }
        }

        exact_vt_slots.sort_unstable_by(|a, b| a.0.0.cmp(&b.0.0).then_with(|| a.1.cmp(&b.1)).then_with(|| a.2.0.cmp(&b.2.0)));
        exact_vt_slots.dedup();
        dyn_vt_slots.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.0.cmp(&b.1.0)));
        dyn_vt_slots.dedup();
        addr_taken_by_sig.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.0.cmp(&b.1.0)));
        addr_taken_by_sig.dedup();

        // Phase 1: Plan direct unguarded targets (`FuncAddr` and concrete known-vtable slot loads).
        let mut direct_ready: AVec<'a, DirectTarget> = Vec::new_in(alloc);
        let mut direct_syms: AVec<'a, (u32, SigId, Symbol)> = Vec::new_in(alloc);
        {
            let Some(mb) = mod_bodies.get(b_idx) else { continue };
            let Some(orig) = batch_origins.get(b_idx) else { continue };
            let view = mb.func.view();
            for inst in 0..view.len() {
                if view.op(inst) != Op::CallIndirect {
                    continue;
                }
                let Ok(inst_u32) = u32::try_from(inst) else { continue };
                if let Some((callee_ref, sig_id)) = find_direct_func_addr_site(view, inst) {
                    direct_ready.push(DirectTarget::new(inst_u32, callee_ref, sig_id));
                    continue;
                }
                if let Some((Some(vt_ref), off, sig_id)) = find_vtable_load_site(view, inst)
                    && let Some(vrec) = orig.orig_refs.get(vt_ref.index())
                    && RefKind::from_word(vrec.kind) == Some(RefKind::Vtable)
                    && let Ok(vplace) = usize::try_from(vrec.place)
                    && let Some(&vsym) = orig.vtables.get(vplace)
                {
                    let start = exact_vt_slots.partition_point(|e| (e.0.0, e.1) < (vsym.0, off));
                    if let Some(&(ev_sym, ev_off, callee_sym)) = exact_vt_slots.get(start)
                        && ev_sym == vsym
                        && ev_off == off
                    {
                        direct_syms.push((inst_u32, sig_id, callee_sym));
                    }
                }
            }
        }
        // Resolve declarations for `direct_syms` before mutating `batch_origins[b_idx]`.
        let mut resolved_direct: AVec<'a, (u32, SigId, Symbol, ItemKey, Vec<u8, SharedAlloc<'static>>)> =
            Vec::new_in(alloc);
        for &(inst_u32, sig_id, callee_sym) in direct_syms.iter() {
            if let Some((tabled, name_bytes)) =
                find_callee_decl(callee_sym, batch_origins, scc_members, adj_callee_syms.as_slice(), frontier)
            {
                let mut name_copy = Vec::with_capacity_in(name_bytes.len(), shared);
                name_copy.extend_from_slice(name_bytes);
                resolved_direct.push((inst_u32, sig_id, callee_sym, tabled, name_copy));
            }
        }
        if let (Some(mb), Some(orig)) = (mod_bodies.get_mut(b_idx), batch_origins.get_mut(b_idx)) {
            for (inst_u32, sig_id, callee_sym, tabled, name_copy) in resolved_direct.iter() {
                if let Some(callee_ref) = ensure_batch_callee_ref(
                    mb,
                    orig,
                    *callee_sym,
                    &(*tabled, name_copy.as_slice()),
                    shared,
                ) {
                    direct_ready.push(DirectTarget::new(*inst_u32, callee_ref, *sig_id));
                }
            }
            if !direct_ready.is_empty() {
                let dev = direct_devirt(mb.func.view(), direct_ready.as_slice(), alloc)
                    .map_err(ExportLtoError::Optimize)?;
                if dev.stats.sites_devirtualized > 0 {
                    mb.func = dev.func.view().to_func_in(shared);
                }
            }
        }

        // Phase 2: Guarded mono/bimorphic `speculative_devirt` for remaining non-cold indirect
        // calls (dynamic vtable slot loads + signature-matched CHA candidates).
        let mut guarded_syms: AVec<'a, (u32, SigId, Symbol, Option<Symbol>)> = Vec::new_in(alloc);
        {
            let Some(mb) = mod_bodies.get(b_idx) else { continue };
            let view = mb.func.view();
            for inst in 0..view.len() {
                if view.op(inst) != Op::CallIndirect
                    || Flags(view.flags.get(inst).copied().unwrap_or(0)).contains(Flags::COLD)
                {
                    continue;
                }
                let Ok(inst_u32) = u32::try_from(inst) else { continue };
                let Some(es) = view.data.get(inst).and_then(|&d| usize::try_from(d).ok()) else { continue };
                let Some(&sig_word) = view.extra.get(es.saturating_add(1)) else { continue };
                let sig_id = SigId(sig_word);
                let Some(call_sig_fp) = sig_fingerprint(view, sig_id) else { continue };

                // Try dynamic vtable slot match first (filtering candidates by signature when known).
                if let Some((None, off, _)) = find_vtable_load_site(view, inst) {
                    let start = dyn_vt_slots.partition_point(|e| e.0 < off);
                    let mut end = start;
                    while dyn_vt_slots.get(end).is_some_and(|e| e.0 == off) {
                        end += 1;
                    }
                    let mut matched: [Option<Symbol>; 3] = [None; 3];
                    let mut mlen = 0usize;
                    for &(_, csym) in dyn_vt_slots.get(start..end).unwrap_or(&[]) {
                        if let Some(cfp) = lookup_sig_fp(csym)
                            && cfp != call_sig_fp
                        {
                            continue;
                        }
                        if let Some(slot) = matched.get_mut(mlen) {
                            *slot = Some(csym);
                            mlen += 1;
                        } else {
                            mlen = 3;
                            break;
                        }
                    }
                    if mlen == 1
                        && let Some(c1) = matched[0]
                    {
                        guarded_syms.push((inst_u32, sig_id, c1, None));
                        continue;
                    }
                    if mlen == 2
                        && let (Some(c1), Some(c2)) = (matched[0], matched[1])
                    {
                        guarded_syms.push((inst_u32, sig_id, c1, Some(c2)));
                        continue;
                    }
                }

                // Fallback: signature-matched SCC address-taken candidates (1 or 2 targets).
                let start = addr_taken_by_sig.partition_point(|e| e.0 < call_sig_fp);
                let mut end = start;
                while addr_taken_by_sig.get(end).is_some_and(|e| e.0 == call_sig_fp) {
                    end += 1;
                }
                let count = end.saturating_sub(start);
                if count == 1
                    && let Some(&(_, c1)) = addr_taken_by_sig.get(start)
                {
                    guarded_syms.push((inst_u32, sig_id, c1, None));
                } else if count == 2
                    && let (Some(&(_, c1)), Some(&(_, c2))) =
                        (addr_taken_by_sig.get(start), addr_taken_by_sig.get(start + 1))
                {
                    guarded_syms.push((inst_u32, sig_id, c1, Some(c2)));
                }
            }
        }
        if guarded_syms.is_empty() {
            continue;
        }
        let mut resolved_guarded: AVec<
            'a,
            (
                u32,
                SigId,
                Symbol,
                ItemKey,
                Vec<u8, SharedAlloc<'static>>,
                Option<(Symbol, ItemKey, Vec<u8, SharedAlloc<'static>>)>,
            ),
        > = Vec::new_in(alloc);
        for &(inst_u32, sig_id, c1, c2_opt) in guarded_syms.iter() {
            let Some((t1, n1)) =
                find_callee_decl(c1, batch_origins, scc_members, adj_callee_syms.as_slice(), frontier)
            else {
                continue;
            };
            let mut copy1 = Vec::with_capacity_in(n1.len(), shared);
            copy1.extend_from_slice(n1);
            let second = c2_opt.and_then(|c2| {
                let (t2, n2) =
                    find_callee_decl(c2, batch_origins, scc_members, adj_callee_syms.as_slice(), frontier)?;
                let mut copy2 = Vec::with_capacity_in(n2.len(), shared);
                copy2.extend_from_slice(n2);
                Some((c2, t2, copy2))
            });
            resolved_guarded.push((inst_u32, sig_id, c1, t1, copy1, second));
        }
        if let (Some(mb), Some(orig)) = (mod_bodies.get_mut(b_idx), batch_origins.get_mut(b_idx)) {
            let mut targets: AVec<'a, IndirectTarget> = Vec::with_capacity_in(resolved_guarded.len(), alloc);
            for (inst_u32, sig_id, c1, t1, n1, second) in resolved_guarded.iter() {
                let Some(r1) = ensure_batch_callee_ref(mb, orig, *c1, &(*t1, n1.as_slice()), shared) else {
                    continue;
                };
                if let Some((c2, t2, n2)) = second
                    && let Some(r2) = ensure_batch_callee_ref(mb, orig, *c2, &(*t2, n2.as_slice()), shared)
                {
                    targets.push(IndirectTarget::bimorphic(*inst_u32, r1, 50, r2, 50, *sig_id));
                } else {
                    targets.push(IndirectTarget::monomorphic(*inst_u32, r1, *sig_id, 100));
                }
            }
            if !targets.is_empty() {
                let dev = speculative_devirt(mb.func.view(), targets.as_slice(), 80, alloc)
                    .map_err(ExportLtoError::Optimize)?;
                if dev.stats.sites_devirtualized > 0 {
                    mb.func = dev.func.view().to_func_in(shared);
                }
            }
        }
    }

    Ok(())
}

/// Estimates caller live-register pressure `(gpr_pressure, fp_pressure)` from post-LTO LIR before
/// emission so [`plan_module_abi`] assigns register-avoidance [`ScratchOrder`]s to callees.
fn estimate_caller_live_pressure(view: blaze_lir::View<'_>) -> (RegSet, RegSet) {
    const SCRATCH_GPRS: [u8; 7] = [9, 10, 11, 12, 13, 14, 15];
    const SCRATCH_FPS: [u8; 13] = [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28];

    let mut last_call: Option<usize> = None;
    for inst in 0..view.len() {
        if matches!(
            view.op(inst),
            Op::Call
                | Op::Invoke
                | Op::CallIndirect
                | Op::InvokeIndirect
                | Op::TailCall
                | Op::TailCallIndirect
        ) {
            last_call = Some(inst);
        }
    }
    let Some(last_call_idx) = last_call else {
        return (RegSet::EMPTY, RegSet::EMPTY);
    };

    let mut gpr_args = 0usize;
    let mut fp_args = 0usize;
    let mut gpr_temps = 0usize;
    let mut fp_temps = 0usize;
    let entry_params = view.params(Block(0));
    for inst in 0..last_call_idx {
        let Some(&ty_raw) = view.tys.get(inst) else {
            break;
        };
        let ty = Ty(ty_raw);
        if ty == Ty::NONE {
            continue;
        }
        if matches!(view.op(inst), Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide) {
            continue;
        }
        let is_entry_param = inst >= entry_params.start && inst < entry_params.end;
        if ty.is_float() || ty.is_vector() {
            if is_entry_param {
                fp_args += 1;
            } else {
                fp_temps += 1;
            }
        } else if is_entry_param {
            gpr_args += 1;
        } else {
            gpr_temps += 1;
        }
    }

    let mut gpr_set = RegSet::EMPTY;
    for &r in SCRATCH_GPRS.get(..gpr_temps.min(4)).unwrap_or(&[]) {
        gpr_set = gpr_set.with(Reg(r));
    }
    for r in 0..u8::try_from(gpr_args.min(4)).unwrap_or(0) {
        gpr_set = gpr_set.with(Reg(r));
    }
    let mut fp_set = RegSet::EMPTY;
    for &v in SCRATCH_FPS.get(..fp_temps.min(6)).unwrap_or(&[]) {
        fp_set = fp_set.with(Reg(32 + v));
    }
    for v in 0..u8::try_from(fp_args.min(4)).unwrap_or(0) {
        fp_set = fp_set.with(Reg(32 + v));
    }
    (gpr_set, fp_set)
}

/// Returns `true` iff `view`'s own signature passes strictly more than 8 GPR arguments or strictly
/// more than 8 FP/NEON arguments (the only case where `InternalFast` saves stack argument traffic
/// over AAPCS64).
fn has_wide_abi_args(view: blaze_lir::View<'_>) -> bool {
    let Some(sig) = view.sigs.get(usize::try_from(view.head.sig).unwrap_or(usize::MAX)) else {
        return false;
    };
    let Some(first) = usize::try_from(sig.first).ok() else {
        return false;
    };
    let Some(end) = first.checked_add(usize::from(sig.params)) else {
        return false;
    };
    let params = view.sig_params.get(first..end).unwrap_or(&[]);
    let mut gpr = 0u16;
    let mut fp = 0u16;
    for p in params {
        let kind = ParamKind::from_byte(p.kind).unwrap_or(ParamKind::Value);
        if kind == ParamKind::Sret {
            continue;
        }
        let ty = Ty(p.ty);
        if kind == ParamKind::Value && (ty.is_float() || ty.is_vector()) {
            fp = fp.saturating_add(1);
        } else {
            gpr = gpr.saturating_add(1);
        }
    }
    gpr > 8 || fp > 8
}

/// Lightweight [`Names`] adapter over post-LTO batch bodies for [`can_use_internal_fast_a64`]
/// eligibility verification prior to parallel emission.
struct BatchAbiNames<'b> {
    b_idx: usize,
    lto_slice: &'b [BatchLtoBody],
    origins: &'b [BatchOrigin],
    batch_by_sym: &'b SymIndexMap,
    frontier: &'b Map<[u8; 32], InlineBody, FixedState, SharedAlloc<'static>>,
}

impl<'b> Names for BatchAbiNames<'b> {
    fn name(&self, of: Outside) -> Option<Named<'_>> {
        let (want_kind, want_place) = match of {
            Outside::Func(p) => (RefKind::Func, p),
            Outside::Static(p) => (RefKind::Static, p),
            Outside::Vtable(p) => (RefKind::Vtable, p),
            Outside::Tls(p) => (RefKind::Tls, p),
            Outside::TlsGetter => return Some(Named::Symbol(crate::symbols::tls_getter_symbol())),
            Outside::TlsDesc => return Some(Named::Symbol(crate::symbols::tls_desc_symbol())),
        };
        let opt = self.lto_slice.get(self.b_idx)?;
        let ref_idx = opt.view().refs.iter().position(|r| {
            RefKind::from_word(r.kind) == Some(want_kind) && r.place == want_place
        })?;
        let ref_id = RefId(u32::try_from(ref_idx).ok()?);
        let resolved = resolve_batch_or_frontier_ref(
            self.b_idx,
            ref_id,
            self.lto_slice,
            self.origins,
            self.batch_by_sym,
            self.frontier,
        )
        .ok()?;
        let src_place = match resolved {
            RefOriginSource::Batch(_, rec) | RefOriginSource::Frontier(_, rec) => {
                usize::try_from(rec.place).ok()?
            }
        };
        match want_kind {
            RefKind::Func => {
                let callee = match resolved {
                    RefOriginSource::Batch(src, rec) => src.callee_at(rec.place)?,
                    RefOriginSource::Frontier(src, rec) => src.callee_at(rec.place)?,
                };
                Some(match callee {
                    Callee::Symbol(s) => Named::Symbol(s),
                    Callee::C(cname) => Named::C(cname),
                })
            }
            RefKind::Static => {
                let (item, foreign) = match resolved {
                    RefOriginSource::Batch(src, _) => {
                        let &it = src.statics.get(src_place)?;
                        (it, src.foreign_static(it))
                    }
                    RefOriginSource::Frontier(src, _) => {
                        let &it = src.statics.get(src_place)?;
                        (it, src.foreign_static(it))
                    }
                };
                Some(match foreign {
                    Some((cname, true)) => Named::WeakC(cname),
                    Some((cname, false)) => Named::C(cname),
                    None => Named::Symbol(static_symbol(item)),
                })
            }
            RefKind::Vtable => {
                let vsym = match resolved {
                    RefOriginSource::Batch(src, _) => src.vtables.get(src_place).copied()?,
                    RefOriginSource::Frontier(src, _) => src.vtables.get(src_place).copied()?,
                };
                Some(Named::Symbol(vsym))
            }
            RefKind::Tls => {
                let item = match resolved {
                    RefOriginSource::Batch(src, _) => src.tls.get(src_place).copied()?,
                    RefOriginSource::Frontier(src, _) => src.tls.get(src_place).copied()?,
                };
                Some(Named::Symbol(tls_symbol(item)))
            }
            RefKind::Data => None,
        }
    }

    fn routines(&self) -> RoutinePlaces {
        RoutinePlaces::NONE
    }
}

/// Per-batch Zero-ABI decisions derived from [`plan_module_abi`] for AArch64 emission.
#[derive(Clone, Copy)]
struct BatchFnAbiDecision {
    scratch_order: Option<ScratchOrder>,
    preserve_all_cold: bool,
    internal_fast: bool,
}

/// Runs [`plan_module_abi`] once over the post-LTO batch for AArch64, producing:
/// - interprocedural caller-avoidance [`ScratchOrder`]s,
/// - `ColdPreserveAll` flags for eligible internal cold helpers (100% AAPCS64 arg-compatible),
/// - strictly SCC-closed, `misel`-verified `InternalFast` flags for wide-argument (`> 8` GPR or
///   `> 8` FP) helpers whose every caller in the entire program lives in the same SCC and passes
///   `can_use_internal_fast_a64(..., Caller)`.
#[expect(clippy::too_many_arguments, reason = "Zero-ABI module planning over post-LTO batch, walk, external-ref proof, hot mask, frontier, and machine")]
fn plan_batch_zero_abi<'a>(
    walk: &Walk<'_>,
    lto_slice: &[BatchLtoBody],
    origins_slice: &[BatchOrigin],
    batch_by_sym: &SymIndexMap,
    frontier: &Map<[u8; 32], InlineBody, FixedState, SharedAlloc<'static>>,
    node_sccs: &[u32],
    node_flags: &[NodeFlags],
    batch_hot: &[bool],
    machine: Machine,
    alloc: Alloc<'a>,
) -> AVec<'a, BatchFnAbiDecision> {
    let bn = lto_slice.len().min(origins_slice.len());
    let mut decisions: AVec<'a, BatchFnAbiDecision> = Vec::with_capacity_in(bn, alloc);
    let any_hot = batch_hot.iter().take(bn).any(|&h| h);
    if bn == 0 || !any_hot || machine.arch != Arch::Arm64 {
        for _ in 0..bn {
            decisions.push(BatchFnAbiDecision {
                scratch_order: None,
                preserve_all_cold: false,
                internal_fast: false,
            });
        }
        return decisions;
    }

    let same_scc = |src_b: usize, dst_b: usize| -> bool {
        let Some(src_orig) = origins_slice.get(src_b) else { return false };
        let Some(dst_orig) = origins_slice.get(dst_b) else { return false };
        node_sccs.get(src_orig.node_idx) == node_sccs.get(dst_orig.node_idx)
    };

    let resolve_batch_callee = |b_idx: usize, ref_id: RefId| -> Option<usize> {
        let resolved = resolve_batch_or_frontier_ref(
            b_idx,
            ref_id,
            lto_slice,
            origins_slice,
            batch_by_sym,
            frontier,
        )
        .ok()?;
        let callee = match resolved {
            RefOriginSource::Batch(src, rec) => src.callee_at(rec.place)?,
            RefOriginSource::Frontier(src, rec) => src.callee_at(rec.place)?,
        };
        let Callee::Symbol(csym) = callee else {
            return None;
        };
        let target_b = find_body_idx(batch_by_sym, csym.0)?;
        same_scc(b_idx, target_b).then_some(target_b)
    };

    // 1. Build intra-SCC call edges, intra-SCC caller lists, and address-taken flags
    //    (strictly isolated per Tarjan SCC so unrelated SCCs sharing a Kahn batch never affect
    //    each other's ABI decisions, Rule 21).
    let mut direct_callees: AVec<'a, AVec<'a, usize>> = Vec::with_capacity_in(bn, alloc);
    let mut intra_callers: AVec<'a, AVec<'a, usize>> = Vec::with_capacity_in(bn, alloc);
    let mut address_taken: AVec<'a, bool> = Vec::with_capacity_in(bn, alloc);
    for _ in 0..bn {
        direct_callees.push(Vec::new_in(alloc));
        intra_callers.push(Vec::new_in(alloc));
        address_taken.push(false);
    }

    for b_idx in 0..bn {
        let Some(opt) = lto_slice.get(b_idx) else { continue };
        let Some(orig) = origins_slice.get(b_idx) else { continue };
        let view = opt.view();

        for (_, vt_bytes) in orig.vtable_data.iter() {
            if let Ok(dv) = DatumView::read(vt_bytes.as_slice()) {
                for ti in 0..dv.targets() {
                    let t = dv.target(ti);
                    if t.space == Space::Func
                        && let Some(target_b) = find_body_idx(batch_by_sym, t.symbol.0)
                        && same_scc(b_idx, target_b)
                        && let Some(slot) = address_taken.get_mut(target_b)
                    {
                        *slot = true;
                    }
                }
            }
        }

        for inst in 0..view.len() {
            match view.op(inst) {
                Op::Call | Op::Invoke | Op::TailCall => {
                    if let Some(es) = view.data.get(inst).and_then(|&d| usize::try_from(d).ok())
                        && let Some(&rw) = view.extra.get(es)
                        && let Some(c_bidx) = resolve_batch_callee(b_idx, RefId(rw))
                    {
                        if let Some(row) = direct_callees.get_mut(b_idx) {
                            row.push(c_bidx);
                        }
                        if let Some(callers) = intra_callers.get_mut(c_bidx) {
                            callers.push(b_idx);
                        }
                    }
                }
                Op::FuncAddr => {
                    if let Some(&rw) = view.data.get(inst)
                        && let Some(t_bidx) = resolve_batch_callee(b_idx, RefId(rw))
                        && let Some(slot) = address_taken.get_mut(t_bidx)
                    {
                        *slot = true;
                    }
                }
                _ => {}
            }
        }
        for reloc in view.data_relocs {
            if let Some(t_bidx) = resolve_batch_callee(b_idx, RefId(reloc.target))
                && let Some(slot) = address_taken.get_mut(t_bidx)
            {
                *slot = true;
            }
        }
    }
    for row in direct_callees.iter_mut() {
        row.sort_unstable();
        row.dedup();
    }
    for row in intra_callers.iter_mut() {
        row.sort_unstable();
        row.dedup();
    }

    // 2. Assemble `AbiFnInput`s and run `blaze_emit::plan_module_abi`.
    const EMPTY_CALLEES: &[usize] = &[];
    let mut abi_inputs: AVec<'a, AbiFnInput<'_>> = Vec::with_capacity_in(bn, alloc);
    for b_idx in 0..bn {
        let Some(opt) = lto_slice.get(b_idx) else { break };
        let Some(orig) = origins_slice.get(b_idx) else { break };
        let view = opt.view();
        let is_hot_opt = batch_hot.get(b_idx).copied().unwrap_or(false);
        let is_root = walk.declarer(orig.row).is_none();
        // Cold bodies stay on standard C/Rust AAPCS64 ABI (`is_exported = true`), zero custom ABI mismatch.
        let is_exported = is_root || orig.force_emitted || !is_hot_opt;
        let is_addr_taken = address_taken.get(b_idx).copied().unwrap_or(false);
        let is_cold = (view.head.attrs & FnAttrs::COLD) != 0;
        let callees = direct_callees.get(b_idx).map_or(EMPTY_CALLEES, Vec::as_slice);
        let (gpr_pressure, fp_pressure) = if is_hot_opt {
            estimate_caller_live_pressure(view)
        } else {
            (RegSet::EMPTY, RegSet::EMPTY)
        };
        abi_inputs.push(AbiFnInput {
            view,
            is_exported,
            address_taken: is_addr_taken,
            is_cold,
            direct_callees: callees,
            caller_live_pressure_gprs: gpr_pressure,
            caller_live_pressure_fps: fp_pressure,
        });
    }
    let abi_plan = plan_module_abi(abi_inputs.as_slice(), ZeroAbiOpts::arm64_export(), alloc);

    // 3. Confirm `InternalFast` ONLY for strictly SCC-closed wide-arg hot helpers whose callee and
    //    every intra-SCC hot caller pass `can_use_internal_fast_a64` (zero ABI mismatch!).
    for b_idx in 0..bn {
        let is_hot_opt = batch_hot.get(b_idx).copied().unwrap_or(false);
        if !is_hot_opt {
            decisions.push(BatchFnAbiDecision {
                scratch_order: None,
                preserve_all_cold: false,
                internal_fast: false,
            });
            continue;
        }
        let Some(plan) = abi_plan.plans.get(b_idx) else {
            decisions.push(BatchFnAbiDecision {
                scratch_order: None,
                preserve_all_cold: false,
                internal_fast: false,
            });
            continue;
        };
        let Some(orig) = origins_slice.get(b_idx) else {
            decisions.push(BatchFnAbiDecision {
                scratch_order: None,
                preserve_all_cold: false,
                internal_fast: false,
            });
            continue;
        };
        let Some(opt) = lto_slice.get(b_idx) else {
            decisions.push(BatchFnAbiDecision {
                scratch_order: None,
                preserve_all_cold: false,
                internal_fast: false,
            });
            continue;
        };
        let scratch_order = Some(ScratchOrder {
            gpr: plan.scratch_gpr_order,
            fp: plan.scratch_fp_order,
        });
        let preserve_all_cold =
            !orig.force_emitted && plan.conv == CallConvKind::ColdPreserveAll;

        let mut internal_fast = false;
        let has_ext_ref = node_flags
            .get(orig.node_idx)
            .map_or(true, |f| f.has(NodeFlags::EXTERNAL_REF));
        let is_addr_taken = address_taken.get(b_idx).copied().unwrap_or(true);
        let callers = intra_callers.get(b_idx).map_or(EMPTY_CALLEES, Vec::as_slice);
        if !orig.force_emitted
            && !has_ext_ref
            && !is_addr_taken
            && !callers.is_empty()
            && matches!(plan.conv, CallConvKind::InternalFast | CallConvKind::PinnedScc)
            && has_wide_abi_args(opt.view())
        {
            let callee_names = BatchAbiNames {
                b_idx,
                lto_slice,
                origins: origins_slice,
                batch_by_sym,
                frontier,
            };
            if can_use_internal_fast_a64(
                opt.view(),
                &callee_names,
                machine,
                InternalFastRole::Callee,
            ) {
                let all_callers_ok = callers.iter().all(|&caller_b| {
                    if !batch_hot.get(caller_b).copied().unwrap_or(false) {
                        return false;
                    }
                    let Some(caller_opt) = lto_slice.get(caller_b) else {
                        return false;
                    };
                    let caller_names = BatchAbiNames {
                        b_idx: caller_b,
                        lto_slice,
                        origins: origins_slice,
                        batch_by_sym,
                        frontier,
                    };
                    can_use_internal_fast_a64(
                        caller_opt.view(),
                        &caller_names,
                        machine,
                        InternalFastRole::Caller,
                    )
                });
                if all_callers_ok {
                    internal_fast = true;
                }
            }
        }

        decisions.push(BatchFnAbiDecision {
            scratch_order,
            preserve_all_cold,
            internal_fast,
        });
    }

    decisions
}

/// Ranks hot symbols across all optimized bodies from precomputed [`BodyHeat`]s and post-LTO
/// direct call edges (deterministic: hot leaves first, then 1-hop callers, then other hot bodies; Rule 25).
fn rank_hot_symbols_from_heats<'a, 's>(
    body_heats: &[BodyHeat],
    call_edges: &[(Symbol, Symbol)],
    alloc: Alloc<'a>,
    scratch: Alloc<'s>,
) -> AVec<'a, Symbol> {
    let n = body_heats.len();
    let mut sym_index: Map<[u8; 32], usize, FixedState, Alloc<'s>> =
        Map::new(MapOpts { hasher: FixedState, alloc: scratch, capacity: Some(n) });
    for (idx, info) in body_heats.iter().enumerate() {
        sym_index.insert(info.symbol.0, idx);
    }

    let mut hot_edges: AVec<'s, (usize, usize)> = Vec::new_in(scratch);
    for &(caller_sym, callee_sym) in call_edges.iter() {
        if caller_sym == callee_sym {
            continue;
        }
        let Some(&caller_idx) = sym_index.get(&caller_sym.0) else {
            continue;
        };
        let Some(&callee_idx) = sym_index.get(&callee_sym.0) else {
            continue;
        };
        let caller_ok = body_heats.get(caller_idx).is_some_and(|b| b.can_receive_caller_bonus);
        let callee_hot = body_heats.get(callee_idx).is_some_and(|b| b.is_hot_leaf);
        if caller_ok && callee_hot {
            hot_edges.push((caller_idx, callee_idx));
        }
    }
    hot_edges.sort_unstable();

    let mut caller_bonus: AVec<'s, u64> = Vec::with_capacity_in(n, scratch);
    caller_bonus.resize(n, 0);
    let mut caller_max_callee: AVec<'s, u64> = Vec::with_capacity_in(n, scratch);
    caller_max_callee.resize(n, 0);

    let mut prev_edge: Option<(usize, usize)> = None;
    for &(caller_idx, callee_idx) in hot_edges.iter() {
        if prev_edge == Some((caller_idx, callee_idx)) {
            continue;
        }
        prev_edge = Some((caller_idx, callee_idx));
        let Some(callee_heat) = body_heats.get(callee_idx).map(|b| b.own_score) else {
            continue;
        };
        let delta = callee_heat / HOT_CALLER_HEAT_DIV;
        if delta == 0 {
            continue;
        }
        if let Some(slot) = caller_bonus.get_mut(caller_idx) {
            *slot = slot.saturating_add(delta);
        }
        if let Some(max_slot) = caller_max_callee.get_mut(caller_idx)
            && callee_heat > *max_slot
        {
            *max_slot = callee_heat;
        }
    }

    let mut ranked: AVec<'s, HotCandidate> = Vec::with_capacity_in(n, scratch);
    for (idx, &info) in body_heats.iter().enumerate() {
        if !info.eligible {
            continue;
        }
        let raw_bonus = caller_bonus.get(idx).copied().unwrap_or(0);
        let max_callee = caller_max_callee.get(idx).copied().unwrap_or(0);
        let bonus_cap = max_callee.saturating_sub(max_callee / HOT_CALLER_HEAT_DIV);
        let bonus = raw_bonus.min(bonus_cap);
        if !info.has_own_heat && bonus == 0 {
            continue;
        }
        let tier = if info.is_hot_leaf {
            HotTier::HotLeaf
        } else if bonus > 0 {
            HotTier::HotLeafCaller
        } else {
            HotTier::Other
        };
        let score = info.own_score.saturating_add(bonus);
        ranked.push(HotCandidate { symbol: info.symbol, tier, score, is_seed: info.is_seed });
    }

    ranked.sort_unstable_by(|a, b| {
        b.tier
            .cmp(&a.tier)
            .then_with(|| b.score.cmp(&a.score))
            .then_with(|| b.is_seed.cmp(&a.is_seed))
            .then_with(|| a.symbol.0.cmp(&b.symbol.0))
    });
    let mut hot_symbols: AVec<'a, Symbol> = Vec::with_capacity_in(ranked.len(), alloc);
    for item in ranked.iter() {
        hot_symbols.push(item.symbol);
    }
    hot_symbols
}

fn compute_streaming_profile_digest(
    pgo_weights: &mut [(Symbol, u64)],
    hot_symbols: &[Symbol],
) -> [u8; 32] {
    pgo_weights.sort_unstable_by(|a, b| a.0.0.cmp(&b.0.0));
    let mut h = blaze_ids::Hasher::new(EXPORT_PGO_PROFILE_DOMAIN);
    h.update(&u64::try_from(pgo_weights.len()).unwrap_or(u64::MAX).to_le_bytes());
    for &(sym, w) in pgo_weights.iter() {
        h.update(&sym.0);
        h.update(&w.to_le_bytes());
    }
    h.update(&u64::try_from(hot_symbols.len()).unwrap_or(u64::MAX).to_le_bytes());
    for sym in hot_symbols.iter() {
        h.update(&sym.0);
    }
    h.finish().0
}

/// Computes a deterministic Longest-Processing-Time-first (LPT) weight `(total_out_degree,
/// comp_len)` for one Tarjan SCC before LIR lowering so heavyweight SCCs enter the earliest full
/// wavefront batch instead of stranding in a small tail batch.
#[inline]
fn scc_lpt_weight<A: core::alloc::Allocator>(
    scc_idx: usize,
    sccs: &SccOrder<A>,
    adj_offsets: &[u32],
) -> (usize, usize) {
    let comp = sccs.component(scc_idx);
    let mut out_deg = 0usize;
    for &node_u32 in comp {
        let Ok(u) = usize::try_from(node_u32) else { continue };
        let start = usize::try_from(adj_offsets.get(u).copied().unwrap_or(0)).unwrap_or(0);
        let end = usize::try_from(adj_offsets.get(u.saturating_add(1)).copied().unwrap_or(0))
            .unwrap_or(start);
        out_deg = out_deg.saturating_add(end.saturating_sub(start));
    }
    (out_deg, comp.len())
}

/// Sorts cache-missed SCCs at one wavefront level in deterministic LPT order: descending by
/// `(total_out_degree, comp_len)`, breaking ties by `scc_idx` ascending (Rule 25).
#[cfg(test)]
fn lpt_sort_missed_sccs<A: core::alloc::Allocator>(
    missed_sccs: &mut [usize],
    sccs: &SccOrder<A>,
    adj_offsets: &[u32],
) {
    missed_sccs.sort_unstable_by(|&a, &b| {
        let wa = scc_lpt_weight(a, sccs, adj_offsets);
        let wb = scc_lpt_weight(b, sccs, adj_offsets);
        wb.cmp(&wa).then_with(|| a.cmp(&b))
    });
}

/// Deterministic critical-path-first LPT priority for one SCC in the Kahn ready queue:
/// - top 32 bits: `top_height` (longest ancestor chain above this SCC, so deep critical chains
///   advance in parallel with wide shallow subtrees instead of stranding in a 1-worker tail),
/// - middle 16 bits: clamped total outgoing call degree,
/// - low 16 bits: clamped SCC member count.
#[inline]
fn scc_kahn_priority(top_height: u32, out_deg: usize, comp_len: usize) -> u64 {
    let h = u64::from(top_height);
    let d = u64::try_from(out_deg.min(0xFFFF)).unwrap_or(0xFFFF);
    let c = u64::try_from(comp_len.min(0xFFFF)).unwrap_or(0xFFFF);
    (h << 32) | (d << 16) | c
}

/// Builds a deterministic LPT dispatch permutation of `0..lto_bodies.len()` for parallel opt
/// machine-code emission: hot opt bodies first, then descending by post-LTO `(insts, blocks)` so
/// the largest post-inline functions always start at `t = 0`, breaking ties by `(node_idx, b_idx)`
/// ascending (Rule 25).
fn lpt_emit_order<'a, T: HasLirView>(
    lto_bodies: &[T],
    origins: &[BatchOrigin],
    alloc: Alloc<'a>,
) -> AVec<'a, usize> {
    let bn = lto_bodies.len().min(origins.len());
    let mut order: AVec<'a, usize> = Vec::with_capacity_in(bn, alloc);
    for b_idx in 0..bn {
        order.push(b_idx);
    }
    order.sort_unstable_by(|&a, &b| {
        let va = lto_bodies
            .get(a)
            .map(|opt| {
                let v = opt.lir_view();
                (opt.is_hot_tier(), v.len(), v.blocks())
            })
            .unwrap_or((false, 0, 0));
        let vb = lto_bodies
            .get(b)
            .map(|opt| {
                let v = opt.lir_view();
                (opt.is_hot_tier(), v.len(), v.blocks())
            })
            .unwrap_or((false, 0, 0));
        let na = origins.get(a).map_or(usize::MAX, |o| o.node_idx);
        let nb = origins.get(b).map_or(usize::MAX, |o| o.node_idx);
        vb.cmp(&va).then_with(|| na.cmp(&nb)).then_with(|| a.cmp(&b))
    });
    order
}

/// Whole-program all-crate bottom-up content-addressed ThinLTO + host-ISA opt emission,
/// taking a caller-supplied direct-call edge extractor (`direct_calls_of`) and LIR-only predicate
/// (`is_lir_only`).
///
/// Supports both baseline `CodeRecord` rows (`extract_direct_calls`) and lightweight `BLZLRS01`
/// LIR-only walk stubs (pre-extracted `direct_calls`, zero throwaway `Reference` codegen).
/// Guarantees every `is_lir_only` row in `eligible_rows` produces an emitted opt `CodeRecord`
/// (`LtoRowResult::Cached` or `LtoRowResult::Inline`) or returns a typed [`ExportLtoError`]
/// (Rule 3).
#[expect(clippy::too_many_arguments, reason = "whole-program all-crate ThinLTO over walk, eligible rows, class predicates, LIR-only predicate, direct-call extractor, LIR builder, options, allocators, runner, and cache")]
pub fn optimize_export_all_par_with_calls<'a, 'b, B, R, C>(
    walk: &Walk<'_>,
    eligible_rows: &[usize],
    is_workspace: impl Fn(usize) -> bool,
    is_toolchain: impl Fn(usize) -> bool,
    is_lir_only: impl Fn(usize) -> bool,
    direct_calls_of: impl Fn(usize, &SymIndexMap, &mut AVec<'_, u32>) + Sync,
    lir_builder: &mut B,
    opts: ExportLtoOpts<'b>,
    shared: SharedAlloc<'static>,
    alloc: Alloc<'a>,
    runner: &R,
    cache: &C,
) -> Result<ExportAllLtoOut<'a>, ExportLtoError>
where
    B: ExportLirBuilder,
    R: LtoRunner,
    C: ExportLtoCache,
{
    let mut times = ExportLtoTimes::default();
    let num_nodes = eligible_rows.len();
    let progress = cache.progress_sink();
    if let Some(sink) = progress {
        sink.set_total(num_nodes);
    }
    if num_nodes == 0 {
        return Ok(ExportAllLtoOut {
            rows: Vec::new_in(shared),
            extra_walk_instances: Vec::new_in(shared),
            extra_walk_statics: Vec::new_in(shared),
            extra_walk_tls: Vec::new_in(shared),
            hot_symbols: Vec::new_in(alloc),
            profile_digest: [0u8; 32],
            total_eligible: 0,
            optimized_bodies: 0,
            total_inlined: 0,
            cached_sccs: 0,
            rebuilt_sccs: 0,
            times,
        });
    }

    with_brand(|brand| -> Result<ExportAllLtoOut<'a>, ExportLtoError> {
    let balloc = BrandedAlloc::new(alloc, brand);
    let t_graph = cache.now_ns();
    // 1. Index eligible rows into ONE single-slab `NodeTable` SoA, extract zero-copy direct-call
    //    graph in parallel, run Tarjan SCCs, and partition SCCs into reverse-topological wavefront
    //    levels.
    let mut nodes = LinearGuard::new(
        NodeTable::with_capacity_in(&balloc, num_nodes),
        move |t| t.free(&balloc),
    );
    let mut node_by_sym: SymIndexMap =
        Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: Some(num_nodes) });

    for (u, &row) in eligible_rows.iter().enumerate() {
        let sym = walk.symbol(row);
        node_by_sym.insert(sym.0, u);
        let mut flags = NodeFlags::EMPTY;
        if is_workspace(row) {
            flags.set(NodeFlags::WORKSPACE);
        }
        if is_toolchain(row) {
            flags.set(NodeFlags::TOOLCHAIN);
        }
        if is_lir_only(row) {
            flags.set(NodeFlags::LIR_ONLY);
        }
        nodes.push(&balloc, NodeRow {
            symbol: sym,
            lir_key: cache.lir_key(row, opts.machine),
            clobbers: CallClobbers::C_ABI_ARM64,
            scc: 0,
            remaining_callers: 0,
            flags,
        });
    }

    let node_by_sym_ref = &node_by_sym;
    let direct_calls_ref = &direct_calls_of;
    let per_node_edges: Vec<Vec<u32, SharedAlloc<'static>>, SharedAlloc<'static>> = runner
        .par_map(num_nodes, shared, |u, scratch| {
            let mut local: AVec<'_, u32> = Vec::new_in(scratch);
            if let Some(&row) = eligible_rows.get(u) {
                direct_calls_ref(row, node_by_sym_ref, &mut local);
                local.sort_unstable();
                local.dedup();
            }
            let mut out = Vec::with_capacity_in(local.len(), shared);
            out.extend_from_slice(local.as_slice());
            out
        })
        .map_err(ExportLtoError::Optimize)?;

    let total_edges: usize = per_node_edges.iter().map(Vec::len).sum();
    let mut adj_offsets: AVec<'a, u32> = Vec::with_capacity_in(num_nodes.saturating_add(1), alloc);
    let mut adj: AVec<'a, u32> = Vec::with_capacity_in(total_edges, alloc);
    adj_offsets.push(0);
    for edges in per_node_edges.iter() {
        adj.extend_from_slice(edges.as_slice());
        let off = u32::try_from(adj.len()).map_err(|_| ExportLtoError::BadRef {
            symbol: [0u8; 32],
            what: "all-crate call graph CSR offset",
            ref_id: 0,
        })?;
        adj_offsets.push(off);
    }
    drop(per_node_edges);

    let sccs = tarjan_sccs(num_nodes, adj_offsets.as_slice(), adj.as_slice(), alloc);
    let num_sccs = sccs.len();
    {
        let node_sccs = nodes.sccs_mut();
        for scc_idx in 0..num_sccs {
            let scc_u32 = u32::try_from(scc_idx).unwrap_or(u32::MAX);
            for &node_u32 in sccs.component(scc_idx) {
                if let Ok(u) = usize::try_from(node_u32)
                    && let Some(slot) = node_sccs.get_mut(u)
                {
                    *slot = scc_u32;
                }
            }
        }
    }

    // Track whether each node is a walk root or referenced by any row outside its own SCC
    // (statics, vtables, thread-locals, non-eligible rows, or functions in other SCCs) so
    // `plan_batch_zero_abi` can soundly prove SCC-closed `InternalFast` eligibility with zero
    // cross-SCC or C-ABI mismatch, and `compute_scc_lto_keys` folds both ABI boundary flags into
    // every SCC's canonical key (Rule 21).
    let mut row_to_node: AVec<'a, u32> = Vec::with_capacity_in(walk.len(), alloc);
    row_to_node.resize(walk.len(), u32::MAX);
    {
        let (_, _, _, node_sccs, _, node_flags) = nodes.columns_mut();
        for (u, &row) in eligible_rows.iter().enumerate() {
            if let Ok(u_u32) = u32::try_from(u)
                && let Some(slot) = row_to_node.get_mut(row)
            {
                *slot = u_u32;
            }
            if walk.declarer(row).is_none()
                && let Some(slot) = node_flags.get_mut(u)
            {
                slot.set(NodeFlags::ROOT | NodeFlags::EXTERNAL_REF);
            }
        }
        for r in 0..walk.len() {
            let src_scc = row_to_node
                .get(r)
                .copied()
                .filter(|&n| n != u32::MAX)
                .and_then(|n| usize::try_from(n).ok())
                .and_then(|u| node_sccs.get(u).copied());
            for &target_row_u32 in walk.declared(r) {
                if let Ok(target_row) = usize::try_from(target_row_u32)
                    && let Some(&target_node_u32) = row_to_node.get(target_row)
                    && target_node_u32 != u32::MAX
                    && let Ok(target_u) = usize::try_from(target_node_u32)
                    && src_scc != node_sccs.get(target_u).copied()
                    && let Some(slot) = node_flags.get_mut(target_u)
                {
                    slot.set(NodeFlags::EXTERNAL_REF);
                }
            }
        }
    }
    drop(row_to_node);

    // Build the SCC dependency DAG (`scc_remaining_callees`, reverse CSR `scc_callers`,
    // `scc_top_height`, and cross-SCC caller refcounts for frontier eviction) in `O(V + E)` so
    // streaming execution uses a dynamic Kahn ready-queue with critical-path-first LPT priority
    // instead of rigid per-level barriers.
    let mut scc_remaining_callees: AVec<'a, u32> = Vec::with_capacity_in(num_sccs, alloc);
    scc_remaining_callees.resize(num_sccs, 0);
    let mut scc_caller_deg: AVec<'a, u32> = Vec::with_capacity_in(num_sccs, alloc);
    scc_caller_deg.resize(num_sccs, 0);
    let mut scc_rev_edges: AVec<'a, (u32, u32)> = Vec::new_in(alloc);
    let mut seen_callee_scc: AVec<'a, u32> = Vec::with_capacity_in(num_sccs, alloc);
    seen_callee_scc.resize(num_sccs, u32::MAX);
    {
        let (_, _, _, node_sccs, remaining_callers, _) = nodes.columns_mut();
        for scc_idx in 0..num_sccs {
            let scc_u32 = u32::try_from(scc_idx).unwrap_or(u32::MAX);
            for &node_u32 in sccs.component(scc_idx) {
                let Ok(u) = usize::try_from(node_u32) else { continue };
                let start = usize::try_from(adj_offsets.get(u).copied().unwrap_or(0)).unwrap_or(0);
                let end = usize::try_from(adj_offsets.get(u.saturating_add(1)).copied().unwrap_or(0))
                    .unwrap_or(start);
                for &callee_u32 in adj.get(start..end).unwrap_or(&[]) {
                    let Ok(v) = usize::try_from(callee_u32) else { continue };
                    let cs = usize::try_from(node_sccs.get(v).copied().unwrap_or(0)).unwrap_or(0);
                    if cs != scc_idx {
                        if let Some(rc) = remaining_callers.get_mut(v) {
                            *rc = rc.saturating_add(1);
                        }
                        if let Some(mark) = seen_callee_scc.get_mut(cs)
                            && *mark != scc_u32
                        {
                            *mark = scc_u32;
                            if let Some(c) = scc_remaining_callees.get_mut(scc_idx) {
                                *c = c.saturating_add(1);
                            }
                            if let Some(d) = scc_caller_deg.get_mut(cs) {
                                *d = d.saturating_add(1);
                            }
                            let cs_u32 = u32::try_from(cs).unwrap_or(u32::MAX);
                            scc_rev_edges.push((cs_u32, scc_u32));
                        }
                    }
                }
            }
        }
    }
    drop(seen_callee_scc);

    let mut scc_callers_offsets: AVec<'a, usize> = Vec::with_capacity_in(num_sccs.saturating_add(1), alloc);
    let mut acc = 0usize;
    for &deg in scc_caller_deg.iter() {
        scc_callers_offsets.push(acc);
        acc = acc.saturating_add(usize::try_from(deg).unwrap_or(0));
    }
    scc_callers_offsets.push(acc);
    let mut caller_cursor: AVec<'a, usize> = Vec::with_capacity_in(num_sccs, alloc);
    if let Some(prefix) = scc_callers_offsets.get(..num_sccs) {
        caller_cursor.extend_from_slice(prefix);
    }
    let mut scc_callers: AVec<'a, u32> = Vec::with_capacity_in(acc, alloc);
    scc_callers.resize(acc, 0);
    for &(callee_scc, caller_scc) in scc_rev_edges.iter() {
        let cs = usize::try_from(callee_scc).unwrap_or(0);
        if let Some(cur) = caller_cursor.get_mut(cs) {
            if let Some(dst) = scc_callers.get_mut(*cur) {
                *dst = caller_scc;
            }
            *cur = cur.saturating_add(1);
        }
    }
    drop(scc_rev_edges);
    drop(scc_caller_deg);
    drop(caller_cursor);

    // Compute critical-path height (`scc_top_height[s]` = longest path from `s` up to any root)
    // in reverse Tarjan order (`num_sccs - 1 ..= 0`) and precompute deterministic Kahn priorities.
    let mut scc_top_height: AVec<'a, u32> = Vec::with_capacity_in(num_sccs, alloc);
    scc_top_height.resize(num_sccs, 0);
    for scc_idx in (0..num_sccs).rev() {
        let start = scc_callers_offsets.get(scc_idx).copied().unwrap_or(0);
        let end = scc_callers_offsets.get(scc_idx.saturating_add(1)).copied().unwrap_or(start);
        let mut h = 0u32;
        for &caller_u32 in scc_callers.get(start..end).unwrap_or(&[]) {
            let caller = usize::try_from(caller_u32).unwrap_or(0);
            let next = scc_top_height.get(caller).copied().unwrap_or(0).saturating_add(1);
            if next > h {
                h = next;
            }
        }
        if let Some(slot) = scc_top_height.get_mut(scc_idx) {
            *slot = h;
        }
    }
    let mut scc_priorities: AVec<'a, u64> = Vec::with_capacity_in(num_sccs, alloc);
    for scc_idx in 0..num_sccs {
        let h = scc_top_height.get(scc_idx).copied().unwrap_or(0);
        let (out_deg, comp_len) = scc_lpt_weight(scc_idx, &sccs, adj_offsets.as_slice());
        scc_priorities.push(scc_kahn_priority(h, out_deg, comp_len));
    }
    drop(scc_top_height);

    // 2. Decode persisted PGO once, prepare soft-float routines once, and compute deterministic
    //    bottom-up Merkle `BLZOLT01` keys for every SCC (zero LIR decoding!).
    let t_pgo_dec = cache.now_ns();
    let persisted_pgo = match opts.pgo_bytes {
        Some(bytes) => Some(PgoSiteTable::decode(bytes, shared).map_err(ExportLtoError::PgoRecord)?),
        None => None,
    };
    times.pgo_ns = times.pgo_ns.saturating_add(cache.now_ns().saturating_sub(t_pgo_dec));

    let producer_digest = cache.producer_digest();
    let node_lto_keys = {
        let bound_routines = lir_builder
            .prepare_routines()
            .map_err(|error| ExportLtoError::Record { symbol: [0u8; 32], error })?;
        compute_scc_lto_keys(
            &nodes,
            adj_offsets.as_slice(),
            adj.as_slice(),
            &sccs,
            producer_digest,
            &opts,
            bound_routines,
            persisted_pgo.as_ref(),
            alloc,
        )
    };
    times.bfs_ns = times.bfs_ns.saturating_add(cache.now_ns().saturating_sub(t_graph));

    // 3. Wavefront-by-wavefront streaming execution: zero-copy `BLZOLT01` cache hits first, then
    //    bounded parallel batches for cache misses.
    let mut frontier: Map<[u8; 32], InlineBody, FixedState, SharedAlloc<'static>> =
        Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: Some(1024) });
    let mut frontier_bytes = 0usize;

    let mut out_rows: Vec<LtoRowResult, SharedAlloc<'static>> = Vec::with_capacity_in(num_nodes, shared);
    let mut pgo_log = PgoLog::with_capacity_in(num_nodes, alloc);
    let mut total_inlined = 0usize;
    let mut optimized_bodies = 0usize;
    let mut cached_sccs = 0usize;
    let mut rebuilt_sccs = 0usize;

    // Missing walk-target recovery state (preserving Rule 3 zero-hole invariant across cache hits).
    let tls_getter = crate::symbols::tls_getter_symbol();
    let tls_desc = crate::symbols::tls_desc_symbol();
    let mut extra_walk = ExtraWalkSink::new_in(walk, tls_getter, tls_desc, shared, alloc);

    let empty_func = blaze_lir::Func::new_in(
        blaze_lir::func::Head { ptr_bits: 64, sig: 0, attrs: 0 },
        shared,
    );
    let is_arm64 = opts.machine.arch == Arch::Arm64;
    let machine = opts.machine;
    let mut ready_probe: AVec<'a, usize> = Vec::with_capacity_in(num_sccs, alloc);
    // Seed initial ready leaves in reverse so `ready_probe.pop()` visits ascending `scc_idx` order.
    for scc_idx in (0..num_sccs).rev() {
        if scc_remaining_callees.get(scc_idx).copied().unwrap_or(0) == 0 {
            ready_probe.push(scc_idx);
        }
    }
    let mut ready_missed: DagReadyHeap<Alloc<'a>> = DagReadyHeap::with_capacity_in(num_sccs, alloc);
    let mut batch_nodes: AVec<'a, usize> = Vec::new_in(alloc);
    let mut batch_sccs: AVec<'a, usize> = Vec::new_in(alloc);
    let mut batch_scc_spans: AVec<'a, (usize, usize, usize)> = Vec::new_in(alloc);
    let mut scc_hit_keys: AVec<'a, [u8; 32]> = Vec::new_in(alloc);
    let worker_count = runner.max_workers().max(1);

    struct CachedHitSink<'w, 'wa, 'a, 'm, 'id> {
        nodes: &'m mut NodeTable<'id>,
        optimized_bodies: &'m mut usize,
        total_inlined: &'m mut usize,
        pgo: &'m mut PgoLog<'a>,
        extra: &'m mut ExtraWalkSink<'w, 'wa, 'a>,
        out_rows: &'m mut Vec<LtoRowResult, SharedAlloc<'static>>,
    }

    impl CachedHitSink<'_, '_, '_, '_, '_> {
        fn absorb(
            &mut self,
            u: usize,
            row: usize,
            sym: Symbol,
            is_ws: bool,
            chosen_key: [u8; 32],
            hdr: &CachedLtoView<'_>,
        ) {
            if let Some(slot) = self.nodes.clobbers_mut().get_mut(u) {
                *slot = hdr.clobbers;
            }
            if let Some(slot) = self.nodes.flags_mut().get_mut(u) {
                slot.set_to(NodeFlags::HAS_INLINE_BODY, hdr.has_inline_body);
            }
            if hdr.status == CachedLtoStatus::Skipped {
                return;
            }
            if let Some(slot) = self.nodes.flags_mut().get_mut(u) {
                slot.set(NodeFlags::EMITTED);
            }
            *self.optimized_bodies = self.optimized_bodies.saturating_add(1);
            let inlined = usize::try_from(hdr.inlined_bodies).unwrap_or(0);
            *self.total_inlined = self.total_inlined.saturating_add(inlined);
            self.pgo.record_body(
                BodyHeat {
                    symbol: sym,
                    is_seed: is_ws,
                    eligible: hdr.eligible,
                    can_receive_caller_bonus: hdr.can_receive_caller_bonus,
                    is_hot_leaf: hdr.is_hot_leaf,
                    has_own_heat: hdr.has_own_heat,
                    own_score: hdr.own_score,
                },
                hdr.pgo_body_weight,
            );
            hdr.each_hot_callee(|callee_sym| {
                self.pgo.record_hot_edge(sym, callee_sym);
            });
            hdr.each_extra_declared(|tabled, name_slice| {
                self.extra.record_func(row, tabled, name_slice);
            });
            hdr.each_target_func_decl(|tabled, name_slice| {
                self.extra.record_func(row, tabled, name_slice);
            });
            hdr.each_target_static(|item| {
                self.extra.record_static(item);
            });
            hdr.each_target_tls(|item| {
                self.extra.record_tls(item);
            });
            self.out_rows.push(LtoRowResult::Cached {
                row,
                symbol: sym,
                cache_key: chosen_key,
                inlined_bodies: inlined,
            });
        }
    }

    while !ready_probe.is_empty() || !ready_missed.is_empty() {
        // Phase A: greedy zero-copy `BLZOLT01` SCC cache-hit cascade across ALL unlocked levels.
        // Every cache hit immediately decrements `scc_remaining_callees` for its caller SCCs and
        // unlocks them straight into `ready_probe` without waiting for a level barrier!
        {
            let mut hit_sink = CachedHitSink {
                nodes: &mut *nodes,
                optimized_bodies: &mut optimized_bodies,
                total_inlined: &mut total_inlined,
                pgo: &mut pgo_log,
                extra: &mut extra_walk,
                out_rows: &mut out_rows,
            };

            while let Some(scc_idx) = ready_probe.pop() {
                let comp = sccs.component(scc_idx);
                let scc_prio = scc_priorities.get(scc_idx).copied().unwrap_or(0);
                let scc_u32 = u32::try_from(scc_idx).unwrap_or(u32::MAX);
                let mut scc_hit = false;

                if let [node_u32] = *comp {
                    if let Ok(u) = usize::try_from(node_u32)
                        && let Some(Some(lto_key)) = node_lto_keys.get(u).copied()
                        && let Some(&row) = eligible_rows.get(u)
                        && let Some(&sym) = hit_sink.nodes.symbols().get(u)
                    {
                        let flags = hit_sink.nodes.flags().get(u).copied().unwrap_or(NodeFlags::EMPTY);
                        let is_ws = flags.has(NodeFlags::WORKSPACE);
                        let is_tc = flags.has(NodeFlags::TOOLCHAIN);
                        let lir_only = flags.has(NodeFlags::LIR_ONLY);

                        let mut hit_key: Option<[u8; 32]> = None;
                        let mut hit_err: Option<ExportLtoError> = None;
                        let primary_hit = cache_get_slice_or_copy(cache, lto_key, shared, |bytes| {
                            let Some(hdr) = decode_lto_scc_header(bytes) else {
                                hit_err = Some(ExportLtoError::CorruptCache { what: "BLZOLT01", key: lto_key });
                                return;
                            };
                            match hdr.status {
                                CachedLtoStatus::Optimized => {
                                    hit_sink.absorb(u, row, sym, is_ws, lto_key, &hdr);
                                    hit_key = Some(lto_key);
                                }
                                CachedLtoStatus::Skipped if !lir_only => {
                                    hit_sink.absorb(u, row, sym, is_ws, lto_key, &hdr);
                                    hit_key = Some(lto_key);
                                }
                                CachedLtoStatus::Skipped => {}
                            }
                        });
                        if let Some(err) = hit_err {
                            return Err(err);
                        }
                        let _ = primary_hit;
                        if hit_key.is_none() && lir_only {
                            let fk = force_emit_lto_key(lto_key);
                            let _ = cache_get_slice_or_copy(cache, fk, shared, |bytes| {
                                let Some(hdr) = decode_lto_scc_header(bytes) else {
                                    hit_err = Some(ExportLtoError::CorruptCache { what: "BLZOLT01", key: fk });
                                    return;
                                };
                                if hdr.status == CachedLtoStatus::Optimized {
                                    hit_sink.absorb(u, row, sym, is_ws, fk, &hdr);
                                    hit_key = Some(fk);
                                } else {
                                    hit_err = Some(ExportLtoError::CorruptCache { what: "BLZOLT01", key: fk });
                                }
                            });
                            if let Some(err) = hit_err {
                                return Err(err);
                            }
                        }
                        if let Some(chosen_key) = hit_key {
                            cache.touch_with_class(is_tc, chosen_key);
                            times.emit_hits = times.emit_hits.saturating_add(1);
                            cached_sccs = cached_sccs.saturating_add(1);
                            if let Some(sink) = progress {
                                sink.add_completed(1);
                            }
                            scc_hit = true;
                        }
                    }
                } else {
                    // Multi-node SCC: confirm every member hits `BLZOLT01` before absorbing any member.
                    let mut scc_all_hit = true;
                    scc_hit_keys.clear();
                    for &node_u32 in comp {
                        let Ok(u) = usize::try_from(node_u32) else {
                            scc_all_hit = false;
                            break;
                        };
                        let Some(Some(lto_key)) = node_lto_keys.get(u).copied() else {
                            scc_all_hit = false;
                            break;
                        };
                        let lir_only = hit_sink
                            .nodes
                            .flags()
                            .get(u)
                            .is_some_and(|f| f.has(NodeFlags::LIR_ONLY));
                        let mut status_opt: Option<Option<CachedLtoStatus>> = None;
                        let hit = cache_get_slice_or_copy(cache, lto_key, shared, |bytes| {
                            status_opt = Some(decode_lto_scc_header(bytes).map(|hdr| hdr.status));
                        });
                        let mut resolved_key: Option<[u8; 32]> = None;
                        if hit {
                            match status_opt {
                                Some(Some(CachedLtoStatus::Optimized)) => {
                                    resolved_key = Some(lto_key);
                                }
                                Some(Some(CachedLtoStatus::Skipped)) => {
                                    if !lir_only {
                                        resolved_key = Some(lto_key);
                                    }
                                }
                                _ => {
                                    return Err(ExportLtoError::CorruptCache { what: "BLZOLT01", key: lto_key });
                                }
                            }
                        }
                        if resolved_key.is_none() && lir_only {
                            let fk = force_emit_lto_key(lto_key);
                            let mut fstatus: Option<Option<CachedLtoStatus>> = None;
                            let fhit = cache_get_slice_or_copy(cache, fk, shared, |bytes| {
                                fstatus = Some(decode_lto_scc_header(bytes).map(|hdr| hdr.status));
                            });
                            if fhit {
                                match fstatus {
                                    Some(Some(CachedLtoStatus::Optimized)) => {
                                        resolved_key = Some(fk);
                                    }
                                    _ => {
                                        return Err(ExportLtoError::CorruptCache { what: "BLZOLT01", key: fk });
                                    }
                                }
                            }
                        }
                        let Some(chosen_key) = resolved_key else {
                            scc_all_hit = false;
                            break;
                        };
                        scc_hit_keys.push(chosen_key);
                    }
                    if scc_all_hit {
                        for (&node_u32, &chosen_key) in comp.iter().zip(scc_hit_keys.iter()) {
                            let Ok(u) = usize::try_from(node_u32) else { continue };
                            let Some(&row) = eligible_rows.get(u) else { continue };
                            let Some(&sym) = hit_sink.nodes.symbols().get(u) else { continue };
                            let flags = hit_sink.nodes.flags().get(u).copied().unwrap_or(NodeFlags::EMPTY);
                            let is_ws = flags.has(NodeFlags::WORKSPACE);
                            let is_tc = flags.has(NodeFlags::TOOLCHAIN);
                            cache.touch_with_class(is_tc, chosen_key);
                            times.emit_hits = times.emit_hits.saturating_add(1);

                            let mut hit_err: Option<ExportLtoError> = None;
                            let still_hit = cache_get_slice_or_copy(cache, chosen_key, shared, |bytes| {
                                let Some(hdr) = decode_lto_scc_header(bytes) else {
                                    hit_err = Some(ExportLtoError::CorruptCache { what: "BLZOLT01", key: chosen_key });
                                    return;
                                };
                                hit_sink.absorb(u, row, sym, is_ws, chosen_key, &hdr);
                            });
                            if let Some(err) = hit_err {
                                return Err(err);
                            }
                            if !still_hit {
                                return Err(ExportLtoError::CacheRecordGone { key: chosen_key });
                            }
                        }
                        cached_sccs = cached_sccs.saturating_add(1);
                        if let Some(sink) = progress {
                            sink.add_completed(comp.len());
                        }
                        scc_hit = true;
                    }
                }

                if scc_hit {
                    // Release callee frontier refcounts and unlock caller SCCs immediately!
                    let (node_symbols, _, _, node_sccs, remaining_callers, _) = hit_sink.nodes.columns_mut();
                    for &node_u32 in comp {
                        let Ok(u) = usize::try_from(node_u32) else { continue };
                        let start = usize::try_from(adj_offsets.get(u).copied().unwrap_or(0)).unwrap_or(0);
                        let end = usize::try_from(adj_offsets.get(u.saturating_add(1)).copied().unwrap_or(0))
                            .unwrap_or(start);
                        for &callee_u32 in adj.get(start..end).unwrap_or(&[]) {
                            let Ok(v) = usize::try_from(callee_u32) else { continue };
                            if node_sccs.get(v).and_then(|&s| usize::try_from(s).ok()) != Some(scc_idx)
                                && let Some(rc) = remaining_callers.get_mut(v)
                            {
                                *rc = rc.saturating_sub(1);
                                if *rc == 0
                                    && !frontier.is_empty()
                                    && let Some(sym) = node_symbols.get(v)
                                    && let Some(evicted) = frontier.remove(&sym.0)
                                {
                                    frontier_bytes = frontier_bytes.saturating_sub(evicted.approx_bytes);
                                }
                            }
                        }
                    }
                    let c_start = scc_callers_offsets.get(scc_idx).copied().unwrap_or(0);
                    let c_end = scc_callers_offsets.get(scc_idx.saturating_add(1)).copied().unwrap_or(c_start);
                    for &caller_u32 in scc_callers.get(c_start..c_end).unwrap_or(&[]) {
                        let caller = usize::try_from(caller_u32).unwrap_or(0);
                        if let Some(rem) = scc_remaining_callees.get_mut(caller)
                            && *rem > 0
                        {
                            *rem -= 1;
                            if *rem == 0 {
                                ready_probe.push(caller);
                            }
                        }
                    }
                } else {
                    ready_missed.push(scc_prio, scc_u32);
                    rebuilt_sccs = rebuilt_sccs.saturating_add(1);
                }
            }
        }

        if ready_missed.is_empty() {
            continue;
        }

        // Phase B: pop one adaptive critical-path-first batch of ready missed SCCs across ALL
        // unlocked DAG levels! When SCCs with remaining ancestor chains (`top_height > 0`) are
        // ready, bound the batch to `(worker_count * 64).clamp(256, WAVEFRONT_BATCH_BODIES)` so
        // deep critical chains advance in parallel with shallow bulk instead of stranding at 1
        // worker at the end of the build.
        let has_ancestors = ready_missed.peek_priority().is_some_and(|p| (p >> 32) > 0);
        let batch_cap = if has_ancestors {
            worker_count.saturating_mul(64).clamp(256, WAVEFRONT_BATCH_BODIES)
        } else {
            WAVEFRONT_BATCH_BODIES
        };
        batch_nodes.clear();
        batch_sccs.clear();
        batch_scc_spans.clear();
        while let Some((prio, scc_u32)) = ready_missed.pop() {
            let scc_idx = usize::try_from(scc_u32).unwrap_or(0);
            let comp = sccs.component(scc_idx);
            if !batch_nodes.is_empty()
                && batch_nodes.len().saturating_add(comp.len()) > batch_cap
            {
                ready_missed.push(prio, scc_u32);
                break;
            }
            let span_start = batch_nodes.len();
            batch_sccs.push(scc_idx);
            for &node_u32 in comp {
                if let Ok(u) = usize::try_from(node_u32) {
                    batch_nodes.push(u);
                }
            }
            let span_len = batch_nodes.len().saturating_sub(span_start);
            batch_scc_spans.push((scc_idx, span_start, span_len));
        }
        if batch_nodes.is_empty() {
            continue;
        }

        // B1. Fetch raw `BLZLIR02` hits and decode ALL of them in parallel across `runner`,
        //     then batch-build any misses via `lir_builder`.
        let t_lir = cache.now_ns();
        let b_total = batch_nodes.len();
        let mut fetched: Vec<
            Option<(BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>)>,
            SharedAlloc<'static>,
        > = Vec::with_capacity_in(b_total, shared);
        for _ in 0..b_total {
            fetched.push(None);
        }
        let mut raw_to_decode: Vec<(usize, [u8; 32], Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>> =
            Vec::with_capacity_in(b_total, shared);
        let mut missing_pos: AVec<'a, usize> = Vec::new_in(alloc);
        let mut missing_rows: AVec<'a, usize> = Vec::new_in(alloc);

        for (pos, &u) in batch_nodes.iter().enumerate() {
            let Some(&row) = eligible_rows.get(u) else {
                continue;
            };
            let is_tc = nodes.flags().get(u).is_some_and(|f| f.has(NodeFlags::TOOLCHAIN));
            let lir_key = nodes.lir_keys().get(u).copied().flatten();
            let mut copied_raw: Option<([u8; 32], Vec<u8, SharedAlloc<'static>>)> = None;
            if let Some(key) = lir_key {
                let hit = cache_get_slice_or_copy(cache, key, shared, |bytes| {
                    let mut buf = Vec::with_capacity_in(bytes.len(), shared);
                    buf.extend_from_slice(bytes);
                    copied_raw = Some((key, buf));
                });
                if hit {
                    cache.touch_with_class(is_tc, key);
                    times.lir_hits = times.lir_hits.saturating_add(1);
                }
            } else if let Some(bytes) = cache.unkeyed_lir(row) {
                let sym_key = nodes.symbols().get(u).map_or([0u8; 32], |s| s.0);
                let mut buf = Vec::with_capacity_in(bytes.len(), shared);
                buf.extend_from_slice(bytes);
                times.lir_hits = times.lir_hits.saturating_add(1);
                copied_raw = Some((sym_key, buf));
            }
            if let Some((key, buf)) = copied_raw {
                raw_to_decode.push((pos, key, buf));
            } else {
                missing_pos.push(pos);
                missing_rows.push(row);
            }
        }

        if !raw_to_decode.is_empty() {
            enum ParDecodeErr {
                BadIndex(u32),
                Corrupt { key: [u8; 32], error: super::BuiltLirDecodeError },
            }
            let raw_slice = raw_to_decode.as_slice();
            let decoded_vec = runner
                .par_map(raw_slice.len(), shared, |i, _scratch| -> Result<(usize, BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>), ParDecodeErr> {
                    let Some((pos, key, buf)) = raw_slice.get(i) else {
                        return Err(ParDecodeErr::BadIndex(u32::try_from(i).unwrap_or(u32::MAX)));
                    };
                    let (built, declared) = decode_built_lir(buf.as_slice(), shared)
                        .map_err(|error| ParDecodeErr::Corrupt { key: *key, error })?;
                    Ok((*pos, built, declared))
                })
                .map_err(ExportLtoError::Optimize)?;
            drop(raw_to_decode);
            for item in decoded_vec {
                let (pos, built, declared) = match item {
                    Ok(v) => v,
                    Err(ParDecodeErr::BadIndex(ref_id)) => {
                        return Err(ExportLtoError::BadRef {
                            symbol: [0u8; 32],
                            what: "LIR parallel decode index",
                            ref_id,
                        });
                    }
                    Err(ParDecodeErr::Corrupt { key, error }) => {
                        return Err(ExportLtoError::CorruptBuiltLir { key, error });
                    }
                };
                if let Some(slot) = fetched.get_mut(pos) {
                    *slot = Some((built, declared));
                }
            }
        }

        if !missing_rows.is_empty() {
            times.lir_misses = times.lir_misses.saturating_add(missing_rows.len());
            let built_batch =
                lir_builder.build_lir_batch(missing_rows.as_slice(), machine, shared, alloc)?;
            for (&pos, (built, declared)) in missing_pos.iter().zip(built_batch.into_iter()) {
                if let Some(&u) = batch_nodes.get(pos)
                    && let Some(key) = nodes.lir_keys().get(u).copied().flatten()
                    && let Some(encoded) = encode_built_lir(&built, declared.as_slice(), shared)
                {
                    let is_tc = nodes.flags().get(u).is_some_and(|f| f.has(NodeFlags::TOOLCHAIN));
                    cache.put_with_class(is_tc, key, encoded.as_slice());
                }
                if let Some(slot) = fetched.get_mut(pos) {
                    *slot = Some((built, declared));
                }
            }
        }
        times.bfs_ns = times.bfs_ns.saturating_add(cache.now_ns().saturating_sub(t_lir));

            // B2. Reorder independent SCCs within this batch in LPT order by exact pre-LTO LIR
            //     instruction count (preserving intra-SCC node order for multi-node recursive SCCs)
            //     so `build_batch_pgo_par` and `lto_optimize_module_par` dispatch heaviest functions
            //     first, filter out cold/noreturn/oversized bodies (writing 38-byte `Skipped`
            //     tombstones), and move surviving `Func`s directly into `mod_bodies` (ZERO `Func`
            //     clones!).
            let mut scc_lpt_spans: AVec<'a, (usize, usize, usize, usize, usize)> =
                Vec::with_capacity_in(batch_scc_spans.len(), alloc);
            for &(scc_idx, span_start, span_len) in batch_scc_spans.iter() {
                let mut total_insts = 0usize;
                let mut max_insts = 0usize;
                for pos in span_start..span_start.saturating_add(span_len) {
                    if let Some(Some((built, _))) = fetched.get(pos) {
                        let insts = built.func.view().len();
                        total_insts = total_insts.saturating_add(insts);
                        if insts > max_insts {
                            max_insts = insts;
                        }
                    }
                }
                scc_lpt_spans.push((total_insts, max_insts, scc_idx, span_start, span_len));
            }
            scc_lpt_spans.sort_unstable_by(|a, b| {
                b.0.cmp(&a.0)
                    .then_with(|| b.1.cmp(&a.1))
                    .then_with(|| a.2.cmp(&b.2))
            });

            let mut batch_origins: Vec<BatchOrigin, SharedAlloc<'static>> =
                Vec::with_capacity_in(b_total, shared);
            let mut mod_bodies: Vec<ModuleBody<SharedAlloc<'static>>, SharedAlloc<'static>> =
                Vec::with_capacity_in(b_total, shared);
            let mut batch_by_sym: SymIndexMap =
                Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: Some(b_total) });

            for &(_, _, _, span_start, span_len) in scc_lpt_spans.iter() {
                for pos in span_start..span_start.saturating_add(span_len) {
                    let pair_opt = fetched.get_mut(pos).and_then(Option::take);
                    let Some(&u) = batch_nodes.get(pos) else { continue };
                    let Some(&row) = eligible_rows.get(u) else { continue };
                    let Some(&sym) = nodes.symbols().get(u) else { continue };
                    let flags = nodes.flags().get(u).copied().unwrap_or(NodeFlags::EMPTY);
                    let lir_only = flags.has(NodeFlags::LIR_ONLY);
                    let Some((built, declared)) = pair_opt else {
                        if lir_only {
                            return Err(ExportLtoError::DecodeRecord {
                                symbol: sym.0,
                                what: "LIR-only row missing BuiltLir",
                            });
                        }
                        continue;
                    };
                    let is_ws = flags.has(NodeFlags::WORKSPACE);
                    let is_tc = flags.has(NodeFlags::TOOLCHAIN);
                    let lto_key = node_lto_keys.get(u).copied().flatten();

                    let view = built.func.view();
                    let normal_keep = if is_ws {
                        // Keep workspace functions unless strictly `#[noreturn]` or mega-sized past opt cap.
                        let is_noreturn = (view.head.attrs & FnAttrs::NORETURN) != 0;
                        !is_noreturn && view.len() <= opts.max_caller_insts.max(65_536)
                    } else {
                        should_keep_non_seed(view.head.attrs, view.len(), false, 24, &opts)
                    };
                    if !normal_keep && !lir_only {
                        if let Some(slot) = nodes.clobbers_mut().get_mut(u) {
                            *slot = CallClobbers::C_ABI_ARM64;
                        }
                        if let Some(slot) = nodes.flags_mut().get_mut(u) {
                            slot.set_to(NodeFlags::HAS_INLINE_BODY, false);
                        }
                        times.emit_misses = times.emit_misses.saturating_add(1);
                        if let Some(key) = lto_key {
                            let tomb = encode_lto_scc_skipped(shared);
                            cache.put_with_class(is_tc, key, tomb.as_slice());
                        }
                        if let Some(sink) = progress {
                            sink.add_completed(1);
                        }
                        continue;
                    }
                    let force_emitted = !normal_keep && lir_only;

                    let orig_unreachables = view
                        .ops
                        .iter()
                        .filter(|&&op| Op::from_byte(op) == Some(Op::Unreachable))
                        .count();
                    let mut orig_refs: Vec<RefRec, SharedAlloc<'static>> =
                        Vec::with_capacity_in(built.func.refs.len(), shared);
                    orig_refs.extend_from_slice(built.func.refs.as_slice());

                    let b_idx = batch_origins.len();
                    batch_by_sym.insert(sym.0, b_idx);
                    mod_bodies.push(ModuleBody { id: BodyId(sym.0), func: built.func });
                    batch_origins.push(BatchOrigin {
                        node_idx: u,
                        row,
                        symbol: sym,
                        is_workspace: is_ws,
                        is_toolchain: is_tc,
                        force_emitted,
                        lto_key,
                        orig_unreachables,
                        orig_refs,
                        funcs: built.funcs,
                        statics: built.statics,
                        c_statics: built.c_statics,
                        vtables: built.vtables,
                        vtable_data: built.vtable_data,
                        tls: built.tls,
                        traps: built.traps,
                        c_text: built.c_text,
                        declared,
                    });
                }
            }
            drop(fetched);

            if !batch_origins.is_empty() {
            // B3. Pre-batch hot classification (`AotTierPolicy`) + batch PGO table, then load
            //     lower-SCC `InlineBody`s into `frontier` ONLY when at least one SCC in this batch
            //     is hot (cold ~95% batches skip frontier reloads, devirt, ThinLTO, and Zero-ABI).
            let t_pgo = cache.now_ns();
            let (batch_hot, pre_loop_heats) = classify_batch_hot_opt(
                mod_bodies.as_slice(),
                batch_origins.as_slice(),
                &batch_by_sym,
                nodes.sccs(),
                opts.tier_policy,
                persisted_pgo.as_ref(),
                shared,
                alloc,
                runner,
            )?;
            let bn = batch_origins.len();
            let hot_count = batch_hot.iter().filter(|&&h| h).count();
            let batch_pgo = build_batch_pgo_par(mod_bodies.as_slice(), persisted_pgo.as_ref(), shared, runner)?;
            times.pgo_ns = times.pgo_ns.saturating_add(cache.now_ns().saturating_sub(t_pgo));

            if hot_count > 0 {
                let mut hot_sccs: Set<u32, FixedState, Alloc<'a>> =
                    Set::new(SetOpts { hasher: FixedState, alloc, capacity: Some(hot_count) });
                for (b_idx, &is_hot) in batch_hot.iter().enumerate() {
                    if is_hot
                        && let Some(orig) = batch_origins.get(b_idx)
                        && let Some(&scc_id) = nodes.sccs().get(orig.node_idx)
                    {
                        hot_sccs.insert(scc_id);
                    }
                }
                let mut lower_callee_seeds: AVec<'a, Symbol> = Vec::new_in(alloc);
                for orig in batch_origins.iter() {
                    if let Some(&my_scc) = nodes.sccs().get(orig.node_idx)
                        && hot_sccs.contains(&my_scc)
                    {
                        let start = usize::try_from(adj_offsets.get(orig.node_idx).copied().unwrap_or(0)).unwrap_or(0);
                        let end = usize::try_from(adj_offsets.get(orig.node_idx.saturating_add(1)).copied().unwrap_or(0))
                            .unwrap_or(start);
                        for &callee_u32 in adj.get(start..end).unwrap_or(&[]) {
                            if let Ok(callee_idx) = usize::try_from(callee_u32)
                                && nodes.sccs().get(callee_idx).copied() != Some(my_scc)
                                && let Some(&csym) = nodes.symbols().get(callee_idx)
                            {
                                lower_callee_seeds.push(csym);
                            }
                        }
                    }
                }
                if !lower_callee_seeds.is_empty() {
                    ensure_frontier_inline_bodies(
                        lower_callee_seeds.as_slice(),
                        u32::from(opts.policy.max_depth),
                        &node_by_sym,
                        nodes.symbols(),
                        nodes.sccs(),
                        adj_offsets.as_slice(),
                        adj.as_slice(),
                        nodes.flags(),
                        node_lto_keys.as_slice(),
                        &mut frontier,
                        &mut frontier_bytes,
                        cache,
                        runner,
                        shared,
                        alloc,
                    )?;
                }
            }
            if hot_count < bn {
                let mut cold_callee_seeds: AVec<'a, Symbol> = Vec::new_in(alloc);
                for (b_idx, &is_hot) in batch_hot.iter().enumerate() {
                    if !is_hot
                        && let Some(mb) = mod_bodies.get(b_idx)
                        && (mb.func.view().head.attrs & (FnAttrs::COLD | FnAttrs::NORETURN)) == 0
                        && let Some(orig) = batch_origins.get(b_idx)
                        && let Some(&my_scc) = nodes.sccs().get(orig.node_idx)
                    {
                        let start = usize::try_from(adj_offsets.get(orig.node_idx).copied().unwrap_or(0)).unwrap_or(0);
                        let end = usize::try_from(adj_offsets.get(orig.node_idx.saturating_add(1)).copied().unwrap_or(0))
                            .unwrap_or(start);
                        for &callee_u32 in adj.get(start..end).unwrap_or(&[]) {
                            if let Ok(callee_idx) = usize::try_from(callee_u32)
                                && nodes.sccs().get(callee_idx).copied() != Some(my_scc)
                                && let Some(&csym) = nodes.symbols().get(callee_idx)
                            {
                                cold_callee_seeds.push(csym);
                            }
                        }
                    }
                }
                if !cold_callee_seeds.is_empty() {
                    ensure_frontier_inline_bodies(
                        cold_callee_seeds.as_slice(),
                        u32::from(COLD_LEAF_INLINE_POLICY.max_depth),
                        &node_by_sym,
                        nodes.symbols(),
                        nodes.sccs(),
                        adj_offsets.as_slice(),
                        adj.as_slice(),
                        nodes.flags(),
                        node_lto_keys.as_slice(),
                        &mut frontier,
                        &mut frontier_bytes,
                        cache,
                        runner,
                        shared,
                        alloc,
                    )?;
                }
            }

            // B4. Run SCC-pure CHA/vtable/PGO devirtualization + parallel bottom-up SCC ThinLTO
            //     on hot bodies; straight-line `ColdFast` bodies run trivial leaf inlining
            //     (`<= 16`-inst / tiny `#[inline(always)]` leaves) + linear `simplify_linear`
            //     so out-of-line leaf calls disappear and `InlineBody`s shrink before callers
            //     inspect them.
            let t_inline = cache.now_ns();
            let lto_bodies: Vec<BatchLtoBody, SharedAlloc<'static>> = if hot_count == 0 {
                let mut cold_indices: AVec<'a, usize> = Vec::with_capacity_in(bn, alloc);
                for b_idx in 0..bn {
                    cold_indices.push(b_idx);
                }
                let optimized_cold = optimize_cold_fast_bodies_par(
                    cold_indices.as_slice(),
                    ColdFuncSource::All(mod_bodies.as_slice()),
                    batch_origins.as_slice(),
                    &batch_by_sym,
                    &node_by_sym,
                    nodes.sccs(),
                    adj_offsets.as_slice(),
                    adj.as_slice(),
                    &frontier,
                    &empty_func,
                    progress,
                    shared,
                    runner,
                )?;
                let mut out = Vec::with_capacity_in(bn, shared);
                for (mb, opt_cold) in mod_bodies.into_iter().zip(optimized_cold.into_iter()) {
                    if let Some(body) = opt_cold {
                        out.push(body);
                    } else {
                        out.push(BatchLtoBody::ColdFast {
                            func: mb.func,
                            imported_refs: Vec::new_in(shared),
                            inlined_bodies: 0,
                        });
                    }
                }
                out
            } else {
                devirt_batch_cha_and_vtable(
                    mod_bodies.as_mut_slice(),
                    batch_origins.as_mut_slice(),
                    &batch_by_sym,
                    nodes.symbols(),
                    nodes.sccs(),
                    adj_offsets.as_slice(),
                    adj.as_slice(),
                    batch_hot.as_slice(),
                    &frontier,
                    shared,
                    alloc,
                )?;
                if hot_count == bn {
                    let mut hot_rows: AVec<'a, usize> = Vec::with_capacity_in(bn, alloc);
                    for orig in batch_origins.iter() {
                        hot_rows.push(orig.row);
                    }
                    let lto_watch = ProgressLtoNodeWatch {
                        sink: progress,
                        node_rows: hot_rows.as_slice(),
                    };
                    let bodies_overlay = LtoFrontierBodies {
                        batch_origins: batch_origins.as_slice(),
                        batch_by_sym: &batch_by_sym,
                        node_by_sym: &node_by_sym,
                        node_sccs: nodes.sccs(),
                        adj_offsets: adj_offsets.as_slice(),
                        adj: adj.as_slice(),
                        max_adj_hops: opts.policy.max_depth.saturating_add(1),
                        cold_batch_funcs: &[],
                        allow_intra_batch: true,
                        frontier: &frontier,
                        empty_func: &empty_func,
                    };
                    let lto = lto_optimize_module_par_with_watch(
                        mod_bodies,
                        &bodies_overlay,
                        &batch_pgo,
                        opts.policy,
                        shared,
                        runner,
                        &lto_watch,
                    )
                    .map_err(ExportLtoError::Optimize)?;
                    let mut out = Vec::with_capacity_in(lto.bodies.len(), shared);
                    for opt in lto.bodies {
                        out.push(BatchLtoBody::Hot(opt));
                    }
                    out
                } else {
                    let mut hot_mod_bodies: Vec<ModuleBody<SharedAlloc<'static>>, SharedAlloc<'static>> =
                        Vec::with_capacity_in(hot_count, shared);
                    let mut hot_rows: AVec<'a, usize> = Vec::with_capacity_in(hot_count, alloc);
                    let mut cold_batch_funcs: Vec<
                        Option<blaze_lir::Func<SharedAlloc<'static>>>,
                        SharedAlloc<'static>,
                    > = Vec::with_capacity_in(bn, shared);
                    let mut cold_indices: AVec<'a, usize> =
                        Vec::with_capacity_in(bn.saturating_sub(hot_count), alloc);
                    for (b_idx, mb) in mod_bodies.into_iter().enumerate() {
                        if batch_hot.get(b_idx).copied().unwrap_or(false) {
                            hot_mod_bodies.push(mb);
                            if let Some(orig) = batch_origins.get(b_idx) {
                                hot_rows.push(orig.row);
                            }
                            cold_batch_funcs.push(None);
                        } else {
                            cold_indices.push(b_idx);
                            cold_batch_funcs.push(Some(mb.func));
                        }
                    }
                    let lto = {
                        let lto_watch = ProgressLtoNodeWatch {
                            sink: progress,
                            node_rows: hot_rows.as_slice(),
                        };
                        let bodies_overlay = LtoFrontierBodies {
                            batch_origins: batch_origins.as_slice(),
                            batch_by_sym: &batch_by_sym,
                            node_by_sym: &node_by_sym,
                            node_sccs: nodes.sccs(),
                            adj_offsets: adj_offsets.as_slice(),
                            adj: adj.as_slice(),
                            max_adj_hops: opts.policy.max_depth.saturating_add(1),
                            cold_batch_funcs: cold_batch_funcs.as_slice(),
                            allow_intra_batch: true,
                            frontier: &frontier,
                            empty_func: &empty_func,
                        };
                        lto_optimize_module_par_with_watch(
                            hot_mod_bodies,
                            &bodies_overlay,
                            &batch_pgo,
                            opts.policy,
                            shared,
                            runner,
                            &lto_watch,
                        )
                        .map_err(ExportLtoError::Optimize)?
                    };
                    let optimized_cold = optimize_cold_fast_bodies_par(
                        cold_indices.as_slice(),
                        ColdFuncSource::Filtered(cold_batch_funcs.as_slice()),
                        batch_origins.as_slice(),
                        &batch_by_sym,
                        &node_by_sym,
                        nodes.sccs(),
                        adj_offsets.as_slice(),
                        adj.as_slice(),
                        &frontier,
                        &empty_func,
                        progress,
                        shared,
                        runner,
                    )?;
                    let mut cold_opt_iter = optimized_cold.into_iter();
                    let mut hot_iter = lto.bodies.into_iter();
                    let mut out = Vec::with_capacity_in(bn, shared);
                    for (b_idx, cold_opt) in cold_batch_funcs.into_iter().enumerate() {
                        if let Some(cold_func) = cold_opt {
                            if let Some(Some(body)) = cold_opt_iter.next() {
                                out.push(body);
                            } else {
                                out.push(BatchLtoBody::ColdFast {
                                    func: cold_func,
                                    imported_refs: Vec::new_in(shared),
                                    inlined_bodies: 0,
                                });
                            }
                        } else if let Some(opt) = hot_iter.next() {
                            out.push(BatchLtoBody::Hot(opt));
                        } else {
                            return Err(ExportLtoError::BadRef {
                                symbol: batch_origins.get(b_idx).map_or([0u8; 32], |o| o.symbol.0),
                                what: "missing hot LTO body after mixed-batch merge",
                                ref_id: u32::try_from(b_idx).unwrap_or(u32::MAX),
                            });
                        }
                    }
                    out
                }
            };
            times.inline_ns = times.inline_ns.saturating_add(cache.now_ns().saturating_sub(t_inline));

            // B5. Plan Zero-ABI (`ScratchOrder`, `ColdPreserveAll`, SCC-closed `InternalFast`) via
            //     `plan_module_abi` for hot bodies (cold bodies stay standard AAPCS64), then
            //     parallel flatten imports + verify + host-ISA opt/Fast emit with bottom-up IPRA
            //     + self-contained `InlineBody` & `BLZOLT01` assembly!
            let t_emit = cache.now_ns();
            let bound_routines = lir_builder
                .prepare_routines()
                .map_err(|error| ExportLtoError::Record { symbol: [0u8; 32], error })?;
            let origins_slice = batch_origins.as_slice();
            let lto_slice = lto_bodies.as_slice();
            let batch_hot_slice = batch_hot.as_slice();
            let pre_loop_heats_slice = pre_loop_heats.as_slice();
            let batch_by_sym_ref = &batch_by_sym;
            let frontier_ref = &frontier;
            let batch_pgo_ref = &batch_pgo;
            let node_by_sym_ref = &node_by_sym;
            let known_clobbers_slice = nodes.clobbers();
            let node_scc_slice = nodes.sccs();
            let adj_offsets_slice = adj_offsets.as_slice();
            let adj_slice = adj.as_slice();
            let max_adj_hops = opts.policy.max_depth.saturating_add(1);
            let batch_abi_decisions = plan_batch_zero_abi(
                walk,
                lto_slice,
                origins_slice,
                batch_by_sym_ref,
                frontier_ref,
                node_scc_slice,
                nodes.flags(),
                batch_hot_slice,
                machine,
                alloc,
            );
            let batch_abi_slice = batch_abi_decisions.as_slice();

            struct BatchEmitItem {
                b_idx: usize,
                node_idx: usize,
                row: usize,
                symbol: Symbol,
                is_workspace: bool,
                is_toolchain: bool,
                force_emitted: bool,
                lto_key: Option<[u8; 32]>,
                inlined_bodies: usize,
                clobbers: CallClobbers,
                heat: BodyHeat,
                pgo_body_weight: u64,
                record: Vec<u8, SharedAlloc<'static>>,
                vtable_data: Vec<(Symbol, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>>,
                extra_declared: Vec<(ItemKey, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>>,
                target_func_decls: Vec<DeclaredRow, SharedAlloc<'static>>,
                target_statics: Vec<ItemKey, SharedAlloc<'static>>,
                target_tls: Vec<ItemKey, SharedAlloc<'static>>,
                hot_callees: Vec<Symbol, SharedAlloc<'static>>,
                inline_body: Option<InlineBody>,
                pre_encoded: Option<Vec<u8, SharedAlloc<'static>>>,
            }

            // Dispatch post-LTO opt emission in Longest-Processing-Time-first (LPT) order
            // (descending by post-inline `(insts, blocks)`, tie-breaking by `(node_idx, b_idx)`
            // ascending) so giant functions start at `t = 0` across workers rather than tailing on
            // 1-2 cores, then scatter results back into exact `0..bn` order (Rule 25).
            let emit_order = lpt_emit_order(lto_slice, origins_slice, alloc);
            let emit_order_slice = emit_order.as_slice();
            let emit_results = runner
                .par_map(bn, shared, |dispatch_pos, fn_alloc| -> Result<BatchEmitItem, ParLtoErr> {
                    let Some(&b_idx) = emit_order_slice.get(dispatch_pos) else {
                        return Err(ParLtoErr::BadRef {
                            symbol: [0u8; 32],
                            what: "LTO LPT dispatch index",
                            ref_id: u32::try_from(dispatch_pos).unwrap_or(u32::MAX),
                        });
                    };
                    let Some(orig) = origins_slice.get(b_idx) else {
                        return Err(ParLtoErr::BadRef { symbol: [0u8; 32], what: "LTO batch origin index", ref_id: u32::try_from(b_idx).unwrap_or(u32::MAX) });
                    };
                    let mut _progress_guard = LtoRowProgressGuard {
                        sink: progress,
                        slot: progress.and_then(|s| s.begin_row(orig.row)),
                        completed: false,
                    };
                    let Some(opt) = lto_slice.get(b_idx) else {
                        return Err(ParLtoErr::BadRef { symbol: orig.symbol.0, what: "LTO batch body index", ref_id: u32::try_from(b_idx).unwrap_or(u32::MAX) });
                    };
                    let my_scc = node_scc_slice.get(orig.node_idx).copied().unwrap_or(u32::MAX);

                    let mut funcs_owned: Vec<BuiltCallee, SharedAlloc<'static>> =
                        Vec::with_capacity_in(orig.funcs.len() + opt.imported_refs().len(), shared);
                    funcs_owned.extend_from_slice(orig.funcs.as_slice());
                    let mut c_text: Vec<u8, SharedAlloc<'static>> =
                        Vec::with_capacity_in(orig.c_text.len(), shared);
                    c_text.extend_from_slice(orig.c_text.as_slice());
                    let mut statics: Vec<ItemKey, SharedAlloc<'static>> =
                        Vec::with_capacity_in(orig.statics.len(), shared);
                    statics.extend_from_slice(orig.statics.as_slice());
                    let mut c_statics: Vec<BuiltForeignStatic, SharedAlloc<'static>> =
                        Vec::with_capacity_in(orig.c_statics.len(), shared);
                    c_statics.extend_from_slice(orig.c_statics.as_slice());
                    let mut vtables: Vec<Symbol, SharedAlloc<'static>> =
                        Vec::with_capacity_in(orig.vtables.len(), shared);
                    vtables.extend_from_slice(orig.vtables.as_slice());
                    let mut vtable_data: Vec<(Symbol, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>> =
                        Vec::with_capacity_in(orig.vtable_data.len(), shared);
                    for (vsym, bytes) in orig.vtable_data.iter() {
                        push_vtable_datum(&mut vtable_data, *vsym, bytes.as_slice(), shared);
                    }
                    let mut tls: Vec<ItemKey, SharedAlloc<'static>> =
                        Vec::with_capacity_in(orig.tls.len(), shared);
                    tls.extend_from_slice(orig.tls.as_slice());

                    // Collect declaration lookup from own origin + any imported origin/frontier.
                    let mut decl_map: Map<Symbol, (ItemKey, &[u8]), FixedState, Alloc<'_>> =
                        Map::new(MapOpts {
                            hasher: FixedState,
                            alloc: fn_alloc,
                            capacity: Some(orig.declared.len().saturating_mul(2).max(8)),
                        });
                    for (t, n) in orig.declared.iter() {
                        decl_map.entry(crate::symbols::fn_symbol_of_name(n.as_slice())).or_insert((*t, n.as_slice()));
                    }

                    let mut append_c_str = |s: &str, ref_id: u32| -> Result<(u32, u32), ParLtoErr> {
                        let start = u32::try_from(c_text.len()).map_err(|_| ParLtoErr::BadRef {
                            symbol: orig.symbol.0,
                            what: "imported C symbol offset",
                            ref_id,
                        })?;
                        let len = u32::try_from(s.len()).map_err(|_| ParLtoErr::BadRef {
                            symbol: orig.symbol.0,
                            what: "imported C symbol len",
                            ref_id,
                        })?;
                        c_text.extend_from_slice(s.as_bytes());
                        Ok((start, len))
                    };

                    for imp in opt.imported_refs().iter() {
                        let Some(kind) = RefKind::from_word(imp.rec.kind) else {
                            return Err(ParLtoErr::BadRef {
                                symbol: orig.symbol.0,
                                what: "imported ref kind",
                                ref_id: imp.caller_ref.0,
                            });
                        };
                        let place = usize::try_from(imp.rec.place).map_err(|_| ParLtoErr::BadRef {
                            symbol: orig.symbol.0,
                            what: "imported ref place",
                            ref_id: imp.caller_ref.0,
                        })?;
                        let resolved = resolve_batch_or_frontier_ref(
                            b_idx,
                            imp.caller_ref,
                            lto_slice,
                            origins_slice,
                            batch_by_sym_ref,
                            frontier_ref,
                        )?;
                        let (src_rec, src_decls): (RefRec, &[DeclaredRow]) = match resolved {
                            RefOriginSource::Batch(src, rec) => (rec, src.declared.as_slice()),
                            RefOriginSource::Frontier(src, rec) => (rec, src.declared.as_slice()),
                        };
                        if RefKind::from_word(src_rec.kind) != Some(kind) {
                            return Err(ParLtoErr::RefKindMismatch {
                                symbol: orig.symbol.0,
                                ref_id: imp.caller_ref.0,
                            });
                        }
                        for (t, n) in src_decls.iter() {
                            decl_map.entry(crate::symbols::fn_symbol_of_name(n.as_slice())).or_insert((*t, n.as_slice()));
                        }
                        let src_place = usize::try_from(src_rec.place).map_err(|_| ParLtoErr::BadRef {
                            symbol: orig.symbol.0,
                            what: "origin ref place",
                            ref_id: imp.caller_ref.0,
                        })?;
                        match kind {
                            RefKind::Func => {
                                let callee = match resolved {
                                    RefOriginSource::Batch(src, _) => src.callee_at(src_rec.place),
                                    RefOriginSource::Frontier(src, _) => src.callee_at(src_rec.place),
                                };
                                let Some(callee) = callee else {
                                    return Err(ParLtoErr::BadRef {
                                        symbol: orig.symbol.0,
                                        what: "origin func callee",
                                        ref_id: imp.caller_ref.0,
                                    });
                                };
                                let owned_callee = match callee {
                                    Callee::Symbol(s) => BuiltCallee::Symbol(s),
                                    Callee::C(cname) => {
                                        let (start, len) = append_c_str(cname, imp.caller_ref.0)?;
                                        BuiltCallee::C { start, len }
                                    }
                                };
                                put_at(&mut funcs_owned, place, owned_callee, orig.symbol.0, "imported func place", imp.caller_ref.0)?;
                            }
                            RefKind::Static => {
                                let (item, foreign) = match resolved {
                                    RefOriginSource::Batch(src, _) => {
                                        let Some(&it) = src.statics.get(src_place) else {
                                            return Err(ParLtoErr::BadRef {
                                                symbol: orig.symbol.0,
                                                what: "origin static item",
                                                ref_id: imp.caller_ref.0,
                                            });
                                        };
                                        (it, src.foreign_static(it))
                                    }
                                    RefOriginSource::Frontier(src, _) => {
                                        let Some(&it) = src.statics.get(src_place) else {
                                            return Err(ParLtoErr::BadRef {
                                                symbol: orig.symbol.0,
                                                what: "origin static item",
                                                ref_id: imp.caller_ref.0,
                                            });
                                        };
                                        (it, src.foreign_static(it))
                                    }
                                };
                                put_at(&mut statics, place, item, orig.symbol.0, "imported static place", imp.caller_ref.0)?;
                                if let Some((cname, weak)) = foreign
                                    && !c_statics.iter().any(|cs| cs.item == item)
                                {
                                    let (start, len) = append_c_str(cname, imp.caller_ref.0)?;
                                    c_statics.push(BuiltForeignStatic { item, start, len, weak });
                                }
                            }
                            RefKind::Vtable => {
                                let (vsym, src_vt_data) = match resolved {
                                    RefOriginSource::Batch(src, _) => {
                                        let Some(&vs) = src.vtables.get(src_place) else {
                                            return Err(ParLtoErr::BadRef {
                                                symbol: orig.symbol.0,
                                                what: "origin vtable symbol",
                                                ref_id: imp.caller_ref.0,
                                            });
                                        };
                                        (vs, src.vtable_data.as_slice())
                                    }
                                    RefOriginSource::Frontier(src, _) => {
                                        let Some(&vs) = src.vtables.get(src_place) else {
                                            return Err(ParLtoErr::BadRef {
                                                symbol: orig.symbol.0,
                                                what: "origin vtable symbol",
                                                ref_id: imp.caller_ref.0,
                                            });
                                        };
                                        (vs, src.vtable_data.as_slice())
                                    }
                                };
                                put_at(&mut vtables, place, vsym, orig.symbol.0, "imported vtable place", imp.caller_ref.0)?;
                                for (sym, bytes) in src_vt_data.iter() {
                                    push_vtable_datum(&mut vtable_data, *sym, bytes.as_slice(), shared);
                                }
                            }
                            RefKind::Tls => {
                                let item = match resolved {
                                    RefOriginSource::Batch(src, _) => src.tls.get(src_place).copied(),
                                    RefOriginSource::Frontier(src, _) => src.tls.get(src_place).copied(),
                                };
                                let Some(item) = item else {
                                    return Err(ParLtoErr::BadRef {
                                        symbol: orig.symbol.0,
                                        what: "origin tls item",
                                        ref_id: imp.caller_ref.0,
                                    });
                                };
                                put_at(&mut tls, place, item, orig.symbol.0, "imported tls place", imp.caller_ref.0)?;
                            }
                            RefKind::Data => {
                                return Err(ParLtoErr::BadRef {
                                    symbol: orig.symbol.0,
                                    what: "unexpected imported Data ref",
                                    ref_id: imp.caller_ref.0,
                                });
                            }
                        }
                    }

                    // Build borrowed `Callee` / `ForeignStatic` tables pointing into `c_text`.
                    let mut funcs_ref: AVec<'_, Callee<'_>> =
                        Vec::with_capacity_in(funcs_owned.len().saturating_add(8), fn_alloc);
                    for f in funcs_owned.iter() {
                        match *f {
                            BuiltCallee::Symbol(s) => funcs_ref.push(Callee::Symbol(s)),
                            BuiltCallee::C { start, len } => {
                                let s = usize::try_from(start).ok().and_then(|st| {
                                    let l = usize::try_from(len).ok()?;
                                    let b = c_text.get(st..st.checked_add(l)?)?;
                                    core::str::from_utf8(b).ok()
                                });
                                let Some(cname) = s else {
                                    return Err(ParLtoErr::BadRef {
                                        symbol: orig.symbol.0,
                                        what: "C callee text",
                                        ref_id: 0,
                                    });
                                };
                                funcs_ref.push(Callee::C(cname));
                            }
                        }
                    }
                    let mut c_statics_ref: AVec<'_, crate::code_records::ForeignStatic<'_>> =
                        Vec::with_capacity_in(c_statics.len(), fn_alloc);
                    for cs in c_statics.iter() {
                        let s = usize::try_from(cs.start).ok().and_then(|st| {
                            let l = usize::try_from(cs.len).ok()?;
                            let b = c_text.get(st..st.checked_add(l)?)?;
                            core::str::from_utf8(b).ok()
                        });
                        let Some(cname) = s else {
                            return Err(ParLtoErr::BadRef {
                                symbol: orig.symbol.0,
                                what: "foreign static text",
                                ref_id: 0,
                            });
                        };
                        c_statics_ref.push(crate::code_records::ForeignStatic {
                            item: cs.item,
                            name: cname,
                            weak: cs.weak,
                        });
                    }

                    let routines = if func_needs_soft_float(&opt.view()) {
                        match bound_routines {
                            Some(bound) => bound
                                .bind_in(&mut funcs_ref)
                                .map_err(|error| ParLtoErr::Record { symbol: orig.symbol.0, error })?,
                            None => Routines::NONE,
                        }
                    } else {
                        Routines::NONE
                    };

                    let verified = verify(opt.view())
                        .map_err(|error| ParLtoErr::Verify { symbol: orig.symbol.0, error })?;
                    let view = verified.view();
                    let post_unreachables = view
                        .ops
                        .iter()
                        .filter(|&&op| Op::from_byte(op) == Some(Op::Unreachable))
                        .count();
                    let traps: &[blaze_code::record::TrapSource] =
                        if opt.inlined_count() == 0 && orig.orig_unreachables == post_unreachables {
                            orig.traps.as_slice()
                        } else {
                            &[]
                        };

                    let is_cold = (view.head.attrs & FnAttrs::COLD) != 0;
                    let is_noreturn = (view.head.attrs & FnAttrs::NORETURN) != 0;
                    let is_hot_opt = batch_hot_slice.get(b_idx).copied().unwrap_or(false);
                    let loop_heat = if is_cold || is_noreturn {
                        LoopHeat { max_depth: 0, loop_blocks: 0 }
                    } else if !is_hot_opt
                        && let Some(Some(cached_lh)) = pre_loop_heats_slice.get(b_idx).copied()
                    {
                        cached_lh
                    } else {
                        compute_loop_heat(view, fn_alloc)
                    };
                    // Tiered AOT emit gate (`AotTierPolicy`): `PgoGated` emits cold ~95% bodies
                    // with `EmitProfile::Fast` (`is_hot: false`) and reserves full
                    // `EmitProfile::Opt` (`is_hot: true`) for PGO-hot / static-loop bodies;
                    // `OptAll` (`--opt-all`) emits every non-cold, non-noreturn body with opt.
                    let is_hot = is_hot_opt;
                    let pgo_w = batch_pgo_ref.body_weight(BodyId(orig.symbol.0));
                    let heat = if is_cold || is_noreturn {
                        BodyHeat {
                            symbol: orig.symbol,
                            is_seed: orig.is_workspace,
                            eligible: false,
                            can_receive_caller_bonus: false,
                            is_hot_leaf: false,
                            has_own_heat: false,
                            own_score: 0,
                        }
                    } else {
                        let loop_score = if loop_heat.max_depth > 0 {
                            10u64
                                .saturating_pow(loop_heat.max_depth.min(MAX_LOOP_DEPTH_EXP))
                                .saturating_mul(loop_heat.loop_blocks)
                        } else {
                            0
                        };
                        let own_score = loop_score.saturating_add(pgo_w);
                        let has_own_heat = loop_heat.max_depth > 0 || pgo_w > STATIC_STRAIGHT_LINE_WEIGHT;
                        let zero_call = is_zero_call_leaf(view);
                        let is_hot_leaf = zero_call && has_own_heat && own_score >= HOT_LEAF_THRESHOLD;
                        let can_receive_caller_bonus = !zero_call && has_normal_return(view);
                        BodyHeat {
                            symbol: orig.symbol,
                            is_seed: orig.is_workspace,
                            eligible: true,
                            can_receive_caller_bonus,
                            is_hot_leaf,
                            has_own_heat,
                            own_score,
                        }
                    };

                    // Collect direct post-LTO non-cold callee symbols for 1-hop hot-caller bonus.
                    let mut hot_callees: Vec<Symbol, SharedAlloc<'static>> = Vec::new_in(shared);
                    if heat.can_receive_caller_bonus {
                        for b in 0..view.blocks() {
                            let Ok(b_u32) = u32::try_from(b) else { break };
                            let block = Block(b_u32);
                            if view.block_kind(block) != BlockKind::Normal {
                                continue;
                            }
                            let range = view.block(block);
                            if let Some(term) = range.end.checked_sub(1)
                                && term >= range.start
                                && matches!(view.op(term), Op::Trap | Op::Unreachable | Op::Resume)
                            {
                                continue;
                            }
                            for at in range {
                                if !matches!(view.op(at), Op::Call | Op::Invoke | Op::TailCall)
                                    || view.flags(at).contains(blaze_lir::Flags::COLD)
                                {
                                    continue;
                                }
                                let Some(&data_at) = view.data.get(at) else { continue };
                                let Ok(extra_idx) = usize::try_from(data_at) else { continue };
                                let Some(&ref_word) = view.extra.get(extra_idx) else { continue };
                                let Some(rec) = view.refs.get(RefId(ref_word).index()) else { continue };
                                if RefKind::from_word(rec.kind) != Some(RefKind::Func) {
                                    continue;
                                }
                                let Ok(place) = usize::try_from(rec.place) else { continue };
                                if let Some(&Callee::Symbol(csym)) = funcs_ref.get(place)
                                    && csym != orig.symbol
                                    && let Some(c_node) = find_body_idx(node_by_sym_ref, csym.0)
                                    && (node_scc_slice.get(c_node).copied() == Some(my_scc)
                                        || is_adj_reachable(
                                            adj_offsets_slice,
                                            adj_slice,
                                            orig.node_idx,
                                            c_node,
                                            max_adj_hops,
                                        ))
                                {
                                    hot_callees.push(csym);
                                }
                            }
                        }
                        hot_callees.sort_unstable_by(|a, b| a.0.cmp(&b.0));
                        hot_callees.dedup();
                    }

                    // Bottom-up IPRA: gather finalized `CallClobbers` strictly from lower SCCs
                    // reachable in `adj` (hashed into `compute_scc_lto_keys`, Rule 21) for hot opt
                    // bodies; unkeyed/non-`adj` targets and cold Fast-tier bodies use the sound
                    // C-ABI upper bound.
                    let mut callee_clobbers_buf: AVec<'_, (u32, CallClobbers)> = Vec::new_in(fn_alloc);
                    if is_arm64 && is_hot {
                        for (place, callee) in funcs_ref.iter().enumerate() {
                            if let &Callee::Symbol(csym) = callee
                                && let Some(c_node) = find_body_idx(node_by_sym_ref, csym.0)
                                && node_scc_slice.get(c_node).copied() != Some(my_scc)
                                && is_adj_reachable(
                                    adj_offsets_slice,
                                    adj_slice,
                                    orig.node_idx,
                                    c_node,
                                    max_adj_hops,
                                )
                                && let Some(&clob) = known_clobbers_slice.get(c_node)
                                && let Ok(place_u32) = u32::try_from(place)
                            {
                                callee_clobbers_buf.push((place_u32, clob));
                            }
                        }
                    }

                    let fn_abi = batch_abi_slice.get(b_idx).copied().unwrap_or(BatchFnAbiDecision {
                        scratch_order: None,
                        preserve_all_cold: false,
                        internal_fast: false,
                    });
                    let mut internal_fast_callees_buf: AVec<'_, u32> = Vec::new_in(fn_alloc);
                    if is_arm64 && is_hot {
                        for (place, callee) in funcs_ref.iter().enumerate() {
                            if let &Callee::Symbol(csym) = callee
                                && let Some(c_bidx) = find_body_idx(batch_by_sym_ref, csym.0)
                                && origins_slice
                                    .get(c_bidx)
                                    .and_then(|o| node_scc_slice.get(o.node_idx).copied())
                                    == Some(my_scc)
                                && batch_abi_slice.get(c_bidx).is_some_and(|d| d.internal_fast)
                                && let Ok(place_u32) = u32::try_from(place)
                            {
                                internal_fast_callees_buf.push(place_u32);
                            }
                        }
                    }

                    let names = InstanceNames {
                        funcs: funcs_ref.as_slice(),
                        statics: statics.as_slice(),
                        c_statics: c_statics_ref.as_slice(),
                        vtables: vtables.as_slice(),
                        tls: tls.as_slice(),
                    };

                    let mut static_by_sym: Map<Symbol, ItemKey, FixedState, Alloc<'_>> = Map::new(MapOpts {
                        hasher: FixedState,
                        alloc: fn_alloc,
                        capacity: Some(statics.len()),
                    });
                    for &item in statics.iter() {
                        if !c_statics.iter().any(|cs| cs.item == item) {
                            static_by_sym.entry(static_symbol(item)).or_insert(item);
                        }
                    }
                    let mut tls_by_sym: Map<Symbol, ItemKey, FixedState, Alloc<'_>> = Map::new(MapOpts {
                        hasher: FixedState,
                        alloc: fn_alloc,
                        capacity: Some(tls.len()),
                    });
                    for &item in tls.iter() {
                        tls_by_sym.entry(tls_symbol(item)).or_insert(item);
                    }

                    let (record_tmp, called_declared, clobbers) = if machine.arch == Arch::X86_64 {
                        let tier = if is_hot {
                            Optimizer::for_export()
                        } else {
                            Optimizer { call_mode: CallMode::DirectBl, ..Optimizer::fast() }
                        };
                        let routed = Routed { names: &names, routines: *routines.places() };
                        let mut emitted = tier
                            .emit(verified, &routed, machine, fn_alloc)
                            .map_err(|err| ParLtoErr::Record {
                                symbol: orig.symbol.0,
                                error: tier_err_to_code_record(err),
                            })?;
                        let mut x64_called: AVec<'_, crate::code_records::Declared<'_>> =
                            Vec::new_in(fn_alloc);
                        for r in blaze_lir::legalize::SoftFloat::ALL {
                            if let Some(place) = routines.places().place(r)
                                && let Ok(p) = usize::try_from(place)
                                && let Some(&Callee::Symbol(rsym)) = funcs_ref.get(p)
                                && emitted
                                    .targets
                                    .iter()
                                    .any(|t| t.space == Space::Func && t.symbol == rsym)
                            {
                                x64_called.push(routines.declared(r).map_err(|error| {
                                    ParLtoErr::Record { symbol: orig.symbol.0, error }
                                })?);
                            }
                        }
                        let declares = ExportLtoDeclares {
                            decl_map: &decl_map,
                            static_by_sym: &static_by_sym,
                            tls_by_sym: &tls_by_sym,
                            tls_getter,
                            tls_desc,
                        };
                        declare_bzcode10(&mut emitted, &declares).map_err(|_| ParLtoErr::Record {
                            symbol: orig.symbol.0,
                            error: CodeRecordError::Emit(RecordEmitError::Emit(EmitError::Record {
                                why: "x86-64 bzcode10 record failed declare",
                            })),
                        })?;
                        let sealed = seal_x86_64(emitted).map_err(|_| ParLtoErr::Record {
                            symbol: orig.symbol.0,
                            error: CodeRecordError::Emit(RecordEmitError::Emit(EmitError::Record {
                                why: "x86-64 bzcode10 record failed seal",
                            })),
                        })?;
                        let mut encoded: AVec<'_, u8> = Vec::new_in(fn_alloc);
                        encode_bzcode10(&sealed, &mut encoded);
                        (encoded, x64_called, CallClobbers::C_ABI_X64)
                    } else {
                        let abi_opts = OptRecordAbiOpts {
                            machine,
                            is_hot,
                            scratch_order: fn_abi.scratch_order,
                            preserve_all_cold: fn_abi.preserve_all_cold,
                            callee_clobbers: callee_clobbers_buf.as_slice(),
                            internal_fast: fn_abi.internal_fast,
                            internal_fast_callees: internal_fast_callees_buf.as_slice(),
                        };
                        emit_code_record_for_machine_with_abi(
                            verified,
                            &names,
                            routines,
                            traps,
                            abi_opts,
                            fn_alloc,
                        )
                        .map_err(|error| ParLtoErr::Record { symbol: orig.symbol.0, error })?
                    };

                    let mut record: Vec<u8, SharedAlloc<'static>> =
                        Vec::with_capacity_in(record_tmp.len(), shared);
                    record.extend_from_slice(record_tmp.as_slice());

                    let mut extra_declared: Vec<(ItemKey, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>> =
                        Vec::with_capacity_in(called_declared.len(), shared);
                    let mut soft_float_set: Set<Symbol, FixedState, Alloc<'_>> =
                        Set::new(SetOpts { hasher: FixedState, alloc: fn_alloc, capacity: Some(4) });
                    for d in called_declared.iter() {
                        let mut name_buf: Vec<u8, SharedAlloc<'static>> =
                            Vec::with_capacity_in(d.name.len(), shared);
                        name_buf.extend_from_slice(d.name);
                        soft_float_set.insert(crate::symbols::fn_symbol_of_name(d.name));
                        extra_declared.push((d.tabled, name_buf));
                    }

                    // Extract minimal binary-independent target declarations for `record` + `vtable_data`.
                    let mut target_func_decls: Vec<DeclaredRow, SharedAlloc<'static>> = Vec::new_in(shared);
                    let mut seen_tf: Set<Symbol, FixedState, Alloc<'_>> =
                        Set::new(SetOpts { hasher: FixedState, alloc: fn_alloc, capacity: Some(16) });
                    let mut target_statics: Vec<ItemKey, SharedAlloc<'static>> = Vec::new_in(shared);
                    let mut seen_ts: Set<Symbol, FixedState, Alloc<'_>> =
                        Set::new(SetOpts { hasher: FixedState, alloc: fn_alloc, capacity: Some(8) });
                    let mut target_tls: Vec<ItemKey, SharedAlloc<'static>> = Vec::new_in(shared);
                    let mut seen_tt: Set<Symbol, FixedState, Alloc<'_>> =
                        Set::new(SetOpts { hasher: FixedState, alloc: fn_alloc, capacity: Some(4) });

                    let mut record_target = |t: CodeTarget| {
                        match t.space {
                            Space::Func => {
                                if t.symbol == tls_getter
                                    || soft_float_set.contains(&t.symbol)
                                    || !seen_tf.insert(t.symbol)
                                {
                                    return;
                                }
                                if let Some(&(tabled, name_slice)) = decl_map.get(&t.symbol) {
                                    let mut copied = Vec::with_capacity_in(name_slice.len(), shared);
                                    copied.extend_from_slice(name_slice);
                                    target_func_decls.push((tabled, copied));
                                }
                            }
                            Space::Static => {
                                if t.symbol != tls_desc
                                    && seen_ts.insert(t.symbol)
                                    && let Some(&item) = static_by_sym.get(&t.symbol)
                                {
                                    target_statics.push(item);
                                }
                            }
                            Space::Tls => {
                                if seen_tt.insert(t.symbol)
                                    && let Some(&item) = tls_by_sym.get(&t.symbol)
                                {
                                    target_tls.push(item);
                                }
                            }
                            Space::Vtable | Space::Outside | Space::WeakOutside => {}
                        }
                    };

                    if record.as_slice().starts_with(&BZCODE10_MAGIC) {
                        if let Ok(rv) = read_bzcode10(record.as_slice()) {
                            for ti in 0..rv.targets() {
                                record_target(rv.target(ti));
                            }
                        }
                    } else if let Ok(cv) = CodeView::read(record.as_slice()) {
                        for ti in 0..cv.targets() {
                            record_target(cv.target(ti));
                        }
                    }
                    for (_, vt_bytes) in vtable_data.iter() {
                        if let Ok(dv) = DatumView::read(vt_bytes.as_slice()) {
                            for ti in 0..dv.targets() {
                                record_target(dv.target(ti));
                            }
                        }
                    }
                    target_func_decls.sort_unstable_by(|a, b| (a.0, a.1.as_slice()).cmp(&(b.0, b.1.as_slice())));
                    target_statics.sort_unstable();
                    target_tls.sort_unstable();

                    // Build self-contained `InlineBody` iff this function is inlineable into callers
                    // and was NOT force-emitted (a force-emitted LIR-only row corresponds to a
                    // `Skipped` tombstone in Full mode, which has `has_inline_body = false`; emitting
                    // an `InlineBody` here would cause higher SCCs to inline differently across
                    // Full vs LirOnly runs and collide on `BLZOLT01` byte 17 `inlined_bodies`,
                    // Rule 21 / Issue #3076).
                    let inline_body = if !orig.force_emitted && is_inlineable_post_lto(view, &opts) {
                        let mut ib_vt: Vec<(Symbol, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>> =
                            Vec::with_capacity_in(vtable_data.len(), shared);
                        for (vsym, bytes) in vtable_data.iter() {
                            push_vtable_datum(&mut ib_vt, *vsym, bytes.as_slice(), shared);
                        }
                        let mut ib_decls: Vec<DeclaredRow, SharedAlloc<'static>> =
                            Vec::with_capacity_in(target_func_decls.len(), shared);
                        for (t, n) in target_func_decls.iter() {
                            let mut copy = Vec::with_capacity_in(n.len(), shared);
                            copy.extend_from_slice(n.as_slice());
                            ib_decls.push((*t, copy));
                        }
                        // Also retain declarations for any `funcs_owned` symbol (in case a caller
                        // inlines us and references a callee from `funcs_owned` directly).
                        for f in funcs_owned.iter() {
                            if let BuiltCallee::Symbol(fsym) = *f
                                && !seen_tf.contains(&fsym)
                                && seen_tf.insert(fsym)
                            {
                                if let Some(&(t, ns)) = decl_map.get(&fsym) {
                                    let mut copy = Vec::with_capacity_in(ns.len(), shared);
                                    copy.extend_from_slice(ns);
                                    ib_decls.push((t, copy));
                                }
                            }
                        }
                        ib_decls.sort_unstable_by(|a, b| (a.0, a.1.as_slice()).cmp(&(b.0, b.1.as_slice())));
                        let mut ib = InlineBody {
                            func: view.to_func_in(shared),
                            funcs: funcs_owned,
                            statics,
                            c_statics,
                            vtables,
                            vtable_data: ib_vt,
                            tls,
                            c_text,
                            declared: ib_decls,
                            approx_bytes: 0,
                        };
                        ib.approx_bytes = ib.estimate_bytes();
                        Some(ib)
                    } else {
                        None
                    };

                    let clobbers = if orig.force_emitted {
                        match machine.arch {
                            Arch::X86_64 => CallClobbers::C_ABI_X64,
                            _ => CallClobbers::C_ABI_ARM64,
                        }
                    } else {
                        clobbers
                    };
                    // Encode `BLZOLT01` (including `encode_inline_body` / `blaze_lir::persist`)
                    // directly in parallel on this worker thread rather than serially on the main
                    // thread; multi-node SCCs patch the 8-byte clobbers field in O(1) after join!
                    let inlined_bodies_count = opt.inlined_count();
                    let pre_encoded = if orig.lto_key.is_some() {
                        encode_lto_scc_optimized(
                            clobbers,
                            u32::try_from(inlined_bodies_count).unwrap_or(u32::MAX),
                            heat,
                            pgo_w,
                            record.as_slice(),
                            vtable_data.as_slice(),
                            extra_declared.as_slice(),
                            target_func_decls.as_slice(),
                            target_statics.as_slice(),
                            target_tls.as_slice(),
                            hot_callees.as_slice(),
                            inline_body.as_ref(),
                            shared,
                        )
                    } else {
                        None
                    };
                    _progress_guard.completed = true;
                    Ok(BatchEmitItem {
                        b_idx,
                        node_idx: orig.node_idx,
                        row: orig.row,
                        symbol: orig.symbol,
                        is_workspace: orig.is_workspace,
                        is_toolchain: orig.is_toolchain,
                        force_emitted: orig.force_emitted,
                        lto_key: orig.lto_key,
                        inlined_bodies: inlined_bodies_count,
                        clobbers,
                        heat,
                        pgo_body_weight: pgo_w,
                        record,
                        vtable_data,
                        extra_declared,
                        target_func_decls,
                        target_statics,
                        target_tls,
                        hot_callees,
                        inline_body,
                        pre_encoded,
                    })
                })
                .map_err(ExportLtoError::Optimize)?;

            // Scatter worker results (including errors) from LPT dispatch order back into exact
            // `0..bn` order before unwrapping, computing conservative SCC-union `CallClobbers`,
            // and persisting `BLZOLT01` so both outputs and error precedence are 100% bit-identical
            // regardless of scheduling order (Rule 25).
            let mut results_by_bidx: Vec<Option<Result<BatchEmitItem, ParLtoErr>>, SharedAlloc<'static>> =
                Vec::with_capacity_in(bn, shared);
            for _ in 0..bn {
                results_by_bidx.push(None);
            }
            for (dispatch_pos, res) in emit_results.into_iter().enumerate() {
                let Some(&b_idx) = emit_order_slice.get(dispatch_pos) else {
                    return Err(ExportLtoError::BadRef {
                        symbol: [0u8; 32],
                        what: "LTO LPT scatter dispatch index",
                        ref_id: u32::try_from(dispatch_pos).unwrap_or(u32::MAX),
                    });
                };
                let Some(slot) = results_by_bidx.get_mut(b_idx) else {
                    return Err(ExportLtoError::BadRef {
                        symbol: origins_slice.get(b_idx).map_or([0u8; 32], |o| o.symbol.0),
                        what: "LTO LPT scatter index",
                        ref_id: u32::try_from(b_idx).unwrap_or(u32::MAX),
                    });
                };
                *slot = Some(res);
            }
            let mut items: Vec<BatchEmitItem, SharedAlloc<'static>> = Vec::with_capacity_in(bn, shared);
            for (b_idx, slot) in results_by_bidx.into_iter().enumerate() {
                let Some(res) = slot else {
                    return Err(ExportLtoError::BadRef {
                        symbol: origins_slice.get(b_idx).map_or([0u8; 32], |o| o.symbol.0),
                        what: "missing LTO LPT emit item",
                        ref_id: u32::try_from(b_idx).unwrap_or(u32::MAX),
                    });
                };
                items.push(res.map_err(ExportLtoError::from)?);
            }
            for &scc_idx in batch_sccs.iter() {
                let comp = sccs.component(scc_idx);
                if comp.len() > 1 {
                    let node_sccs = nodes.sccs();
                    let mut scc_union = CallClobbers::EMPTY;
                    for item in items.iter() {
                        if node_sccs.get(item.node_idx).and_then(|&s| usize::try_from(s).ok()) == Some(scc_idx) {
                            scc_union.clobbered = scc_union.clobbered.union(item.clobbers.clobbered);
                        }
                    }
                    for item in items.iter_mut() {
                        if node_sccs.get(item.node_idx).and_then(|&s| usize::try_from(s).ok()) == Some(scc_idx) {
                            item.clobbers = scc_union;
                            if let Some(ref mut encoded) = item.pre_encoded {
                                patch_lto_scc_clobbers(encoded.as_mut_slice(), scc_union);
                            }
                        }
                    }
                }
            }

            // Persist `BLZOLT01` records to `Namespace::LOCAL`, update frontier, and check walk targets.
            for mut item in items {
                let _ = item.b_idx;
                let u = item.node_idx;
                times.emit_misses = times.emit_misses.saturating_add(1);
                optimized_bodies = optimized_bodies.saturating_add(1);
                total_inlined = total_inlined.saturating_add(item.inlined_bodies);
                if let Some(slot) = nodes.clobbers_mut().get_mut(u) {
                    *slot = item.clobbers;
                }
                let has_ib = item.inline_body.is_some();
                if let Some(slot) = nodes.flags_mut().get_mut(u) {
                    slot.set_to(NodeFlags::HAS_INLINE_BODY, has_ib);
                }
                pgo_log.record_body(item.heat, item.pgo_body_weight);
                for &csym in item.hot_callees.iter() {
                    pgo_log.record_hot_edge(item.symbol, csym);
                }

                // Verify every emitted target has a declaration in `walk` or `target_*` (Rule 3),
                // and backfill any already-walked target missing from `target_func_decls` so
                // `BLZOLT01` stays 100% binary-independent across different workspaces/binaries.
                let mut decl_idx: Map<Symbol, (ItemKey, usize), FixedState, Alloc<'a>> = Map::new(MapOpts {
                    hasher: FixedState,
                    alloc,
                    capacity: Some(item.target_func_decls.len()),
                });
                for (di, (t, n)) in item.target_func_decls.iter().enumerate() {
                    decl_idx.entry(crate::symbols::fn_symbol_of_name(n.as_slice())).or_insert((*t, di));
                }
                let mut sf_set: Set<Symbol, FixedState, Alloc<'a>> =
                    Set::new(SetOpts { hasher: FixedState, alloc, capacity: Some(item.extra_declared.len()) });
                for (t, n) in item.extra_declared.iter() {
                    let fsym = crate::symbols::fn_symbol_of_name(n.as_slice());
                    sf_set.insert(fsym);
                    extra_walk.record_func_checked(item.row, fsym, *t, n.as_slice());
                }
                let mut st_idx: Map<Symbol, ItemKey, FixedState, Alloc<'a>> = Map::new(MapOpts {
                    hasher: FixedState,
                    alloc,
                    capacity: Some(item.target_statics.len()),
                });
                for &it in item.target_statics.iter() {
                    st_idx.insert(static_symbol(it), it);
                }
                let mut tl_idx: Map<Symbol, ItemKey, FixedState, Alloc<'a>> = Map::new(MapOpts {
                    hasher: FixedState,
                    alloc,
                    capacity: Some(item.target_tls.len()),
                });
                for &it in item.target_tls.iter() {
                    tl_idx.insert(tls_symbol(it), it);
                }

                let mut backfilled_decls = false;
                let mut verify_target = |t: CodeTarget| -> Result<(), ExportLtoError> {
                    match t.space {
                        Space::Func => {
                            if t.symbol == tls_getter || sf_set.contains(&t.symbol) {
                                return Ok(());
                            }
                            if let Some(wrow) = walk.row_of(&t.symbol) {
                                if !decl_idx.contains_key(&t.symbol) {
                                    let ns = walk.name(wrow);
                                    let mut copy = Vec::with_capacity_in(ns.len(), shared);
                                    copy.extend_from_slice(ns);
                                    let di = item.target_func_decls.len();
                                    let tabled = walk.tabled(wrow);
                                    item.target_func_decls.push((tabled, copy));
                                    decl_idx.insert(t.symbol, (tabled, di));
                                    backfilled_decls = true;
                                }
                                return Ok(());
                            }
                            if extra_walk.has_instance(&t.symbol) {
                                return Ok(());
                            }
                            let Some(&(tabled, di)) = decl_idx.get(&t.symbol) else {
                                return Err(ExportLtoError::MissingDeclared { from: item.symbol.0, target: t });
                            };
                            if let Some((_, name_vec)) = item.target_func_decls.get(di) {
                                extra_walk.record_func_with_sym(
                                    item.row,
                                    t.symbol,
                                    tabled,
                                    name_vec.as_slice(),
                                );
                            }
                            Ok(())
                        }
                        Space::Static => {
                            if walk.row_of(&t.symbol).is_some()
                                || t.symbol == tls_desc
                                || extra_walk.has_static(&t.symbol)
                            {
                                return Ok(());
                            }
                            let Some(&s_item) = st_idx.get(&t.symbol) else {
                                return Err(ExportLtoError::MissingDeclared { from: item.symbol.0, target: t });
                            };
                            extra_walk.record_static_with_sym(t.symbol, s_item);
                            Ok(())
                        }
                        Space::Tls => {
                            if walk.row_of(&t.symbol).is_some() || extra_walk.has_tls(&t.symbol) {
                                return Ok(());
                            }
                            let Some(&t_item) = tl_idx.get(&t.symbol) else {
                                return Err(ExportLtoError::MissingDeclared { from: item.symbol.0, target: t });
                            };
                            extra_walk.record_tls_with_sym(t.symbol, t_item);
                            Ok(())
                        }
                        Space::Vtable | Space::Outside | Space::WeakOutside => Ok(()),
                    }
                };
                if item.record.as_slice().starts_with(&BZCODE10_MAGIC) {
                    let rv = read_bzcode10(item.record.as_slice())
                        .map_err(|_| ExportLtoError::DecodeRecord { symbol: item.symbol.0, what: "bzcode10 code record" })?;
                    for ti in 0..rv.targets() {
                        verify_target(rv.target(ti))?;
                    }
                } else {
                    let cv = CodeView::read(item.record.as_slice())
                        .map_err(|_| ExportLtoError::DecodeRecord { symbol: item.symbol.0, what: "code record" })?;
                    for ti in 0..cv.targets() {
                        verify_target(cv.target(ti))?;
                    }
                }
                for (_, vt_bytes) in item.vtable_data.iter() {
                    let dv = DatumView::read(vt_bytes.as_slice())
                        .map_err(|_| ExportLtoError::DecodeRecord { symbol: item.symbol.0, what: "vtable datum" })?;
                    for ti in 0..dv.targets() {
                        verify_target(dv.target(ti))?;
                    }
                }
                if backfilled_decls {
                    item.target_func_decls
                        .sort_unstable_by(|a, b| (a.0, a.1.as_slice()).cmp(&(b.0, b.1.as_slice())));
                }

                let mut cached_ok = false;
                let persist_key = item.lto_key.map(|k| if item.force_emitted { force_emit_lto_key(k) } else { k });
                if let Some(key) = persist_key {
                    let encoded_opt = if !backfilled_decls && item.pre_encoded.is_some() {
                        item.pre_encoded
                    } else {
                        encode_lto_scc_optimized(
                            item.clobbers,
                            u32::try_from(item.inlined_bodies).unwrap_or(u32::MAX),
                            item.heat,
                            item.pgo_body_weight,
                            item.record.as_slice(),
                            item.vtable_data.as_slice(),
                            item.extra_declared.as_slice(),
                            item.target_func_decls.as_slice(),
                            item.target_statics.as_slice(),
                            item.target_tls.as_slice(),
                            item.hot_callees.as_slice(),
                            item.inline_body.as_ref(),
                            shared,
                        )
                    };
                    if let Some(encoded) = encoded_opt {
                        cache.put_with_class(item.is_toolchain, key, encoded.as_slice());
                        out_rows.push(LtoRowResult::Cached {
                            row: item.row,
                            symbol: item.symbol,
                            cache_key: key,
                            inlined_bodies: item.inlined_bodies,
                        });
                        cached_ok = true;
                    }
                }
                if !cached_ok {
                    out_rows.push(LtoRowResult::Inline(LtoBodyOut {
                        row: item.row,
                        symbol: item.symbol,
                        record: item.record,
                        vtable_data: item.vtable_data,
                        extra_declared: item.extra_declared,
                        inlined_bodies: item.inlined_bodies,
                    }));
                }
                if let Some(slot) = nodes.flags_mut().get_mut(u) {
                    slot.set(NodeFlags::EMITTED);
                }

                if let Some(ib) = item.inline_body
                    && nodes.remaining_callers().get(u).copied().unwrap_or(0) > 0
                {
                    let bytes = ib.approx_bytes;
                    if frontier_bytes.saturating_add(bytes) <= MAX_FRONTIER_INLINE_BYTES {
                        frontier_bytes = frontier_bytes.saturating_add(bytes);
                        frontier.insert(item.symbol.0, ib);
                    }
                }
            }
            times.emit_ns = times.emit_ns.saturating_add(cache.now_ns().saturating_sub(t_emit));
            }

        // Phase C: decrement callee frontier refcounts and IMMEDIATELY unlock caller SCCs in the
        // Kahn ready queue so newly ready callers join the next batch across all DAG levels!
        {
            let (node_symbols, _, _, node_sccs, remaining_callers, _) = nodes.columns_mut();
            for &scc_idx in batch_sccs.iter() {
                for &node_u32 in sccs.component(scc_idx) {
                    let Ok(u) = usize::try_from(node_u32) else { continue };
                    let start = usize::try_from(adj_offsets.get(u).copied().unwrap_or(0)).unwrap_or(0);
                    let end = usize::try_from(adj_offsets.get(u.saturating_add(1)).copied().unwrap_or(0))
                        .unwrap_or(start);
                    for &callee_u32 in adj.get(start..end).unwrap_or(&[]) {
                        let Ok(v) = usize::try_from(callee_u32) else { continue };
                        if node_sccs.get(v).and_then(|&s| usize::try_from(s).ok()) != Some(scc_idx)
                            && let Some(rc) = remaining_callers.get_mut(v)
                        {
                            *rc = rc.saturating_sub(1);
                            if *rc == 0
                                && !frontier.is_empty()
                                && let Some(sym) = node_symbols.get(v)
                                && let Some(evicted) = frontier.remove(&sym.0)
                            {
                                frontier_bytes = frontier_bytes.saturating_sub(evicted.approx_bytes);
                            }
                        }
                    }
                }
                let c_start = scc_callers_offsets.get(scc_idx).copied().unwrap_or(0);
                let c_end = scc_callers_offsets.get(scc_idx.saturating_add(1)).copied().unwrap_or(c_start);
                for &caller_u32 in scc_callers.get(c_start..c_end).unwrap_or(&[]) {
                    let caller = usize::try_from(caller_u32).unwrap_or(0);
                    if let Some(rem) = scc_remaining_callees.get_mut(caller)
                        && *rem > 0
                    {
                        *rem -= 1;
                        if *rem == 0 {
                            ready_probe.push(caller);
                        }
                    }
                }
            }
            // If lazy reloads pushed frontier past cap, drop cached entries (all are persisted in
            // `BLZOLT01` when keyed and reload on demand).
            if frontier_bytes > MAX_FRONTIER_INLINE_BYTES {
                frontier.clear();
                frontier_bytes = 0;
            }
        }
    }

    // Verify hard invariant: every LIR-only row in `eligible_rows` MUST have produced emitted
    // opt machine code (`LtoRowResult::Cached` or `LtoRowResult::Inline`); never leave a hole.
    for (&flags, &sym) in nodes.flags().iter().zip(nodes.symbols().iter()) {
        if flags.has(NodeFlags::LIR_ONLY) && !flags.has(NodeFlags::EMITTED) {
            return Err(ExportLtoError::DecodeRecord {
                symbol: sym.0,
                what: "LIR-only row produced no emitted machine code",
            });
        }
    }

    let t_rank = cache.now_ns();
    let hot_symbols = rank_hot_symbols_from_heats(
        pgo_log.body_heats.as_slice(),
        pgo_log.hot_call_edges.as_slice(),
        alloc,
        alloc,
    );
    let profile_digest = compute_streaming_profile_digest(
        pgo_log.pgo_weight_rows.as_mut_slice(),
        hot_symbols.as_slice(),
    );
    times.prep_ns = times.prep_ns.saturating_add(cache.now_ns().saturating_sub(t_rank));

    let (extra_walk_instances, extra_walk_statics, extra_walk_tls) = extra_walk.into_parts();
    Ok(ExportAllLtoOut {
        rows: out_rows,
        extra_walk_instances,
        extra_walk_statics,
        extra_walk_tls,
        hot_symbols,
        profile_digest,
        total_eligible: num_nodes,
        optimized_bodies,
        total_inlined,
        cached_sccs,
        rebuilt_sccs,
        times,
    })
    })
}

/// Whole-program all-crate bottom-up content-addressed ThinLTO + host-ISA opt emission over
/// baseline `CodeRecord` slices. Delegates to [`optimize_export_all_par_with_calls`].
#[expect(clippy::too_many_arguments, reason = "whole-program all-crate ThinLTO over walk, eligible rows, class predicates, zero-copy records, LIR builder, options, allocators, runner, and cache")]
pub fn optimize_export_all_par_cached<'a, 'r, 'b, B, R, C>(
    walk: &Walk<'_>,
    eligible_rows: &[usize],
    is_workspace: impl Fn(usize) -> bool,
    is_toolchain: impl Fn(usize) -> bool,
    code_record_of: impl Fn(usize) -> Option<&'r [u8]> + Sync,
    lir_builder: &mut B,
    opts: ExportLtoOpts<'b>,
    shared: SharedAlloc<'static>,
    alloc: Alloc<'a>,
    runner: &R,
    cache: &C,
) -> Result<ExportAllLtoOut<'a>, ExportLtoError>
where
    B: ExportLirBuilder,
    R: LtoRunner,
    C: ExportLtoCache,
{
    let arch = opts.machine.arch;
    optimize_export_all_par_with_calls(
        walk,
        eligible_rows,
        is_workspace,
        is_toolchain,
        |_| false,
        |row, node_by_sym, out| {
            if let Some(rec_bytes) = code_record_of(row) {
                extract_direct_calls(rec_bytes, arch, node_by_sym, out);
            }
        },
        lir_builder,
        opts,
        shared,
        alloc,
        runner,
        cache,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_code::record::{CodeRecord, Site};
    use blaze_lir::{
        Builder, Full,
        builder::{Param, Variadic},
        func::Conv,
        inline::InlinePolicy,
    };
    use blaze_tier::Os as TierOs;

    fn arm64_machine() -> Machine {
        Machine {
            arch: Arch::Arm64,
            os: TierOs::MacOs,
            features: Machine::LSE | Machine::DOTPROD | Machine::CRC32 | Machine::SME | Machine::SME2,
        }
    }

    #[test]
    fn blzolt01_codec_round_trips_skipped_and_optimized_with_inline_body_and_rejects_corruption() {
        let shared = blaze_own::testing::heap().shared();
        let alloc = blaze_own::testing::heap().alloc();

        // 1. Skipped tombstone round-trip.
        let skipped = encode_lto_scc_skipped(shared);
        let sh = decode_lto_scc_header(skipped.as_slice()).expect("decode skipped");
        assert_eq!(sh.status, CachedLtoStatus::Skipped);
        assert_eq!(sh.clobbers, CallClobbers::C_ABI_ARM64);
        assert!(!sh.has_inline_body);
        assert!(decode_lto_scc_header(&skipped[..skipped.len() - 1]).is_none());

        // 2. Optimized body with self-contained InlineBody, vtable, extra_declared, and target decls.
        let func = {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(blaze_lir::Ty::I64)], &[Param::of(blaze_lir::Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(blaze_lir::Ty::I64);
            let one = b.iconst(blaze_lir::Ty::I64, 1);
            let y = b.binary(Op::Add, blaze_lir::Flags::NONE, x, one);
            b.ret(&[y]);
            b.finish_checked().expect("valid leaf func")
        };
        let mut funcs_v: Vec<BuiltCallee, SharedAlloc<'static>> = Vec::new_in(shared);
        funcs_v.push(BuiltCallee::Symbol(Symbol::of_name("callee_x")));
        let mut decl_name: Vec<u8, SharedAlloc<'static>> = Vec::new_in(shared);
        decl_name.extend_from_slice(b"callee_x_name");
        let mut decls: Vec<DeclaredRow, SharedAlloc<'static>> = Vec::new_in(shared);
        decls.push((ItemKey(0x1234), decl_name));
        let ib = InlineBody {
            func: func.view().to_func_in(shared),
            funcs: funcs_v,
            statics: Vec::new_in(shared),
            c_statics: Vec::new_in(shared),
            vtables: Vec::new_in(shared),
            vtable_data: Vec::new_in(shared),
            tls: Vec::new_in(shared),
            c_text: Vec::new_in(shared),
            declared: Vec::new_in(shared),
            approx_bytes: 128,
        };
        let heat = BodyHeat {
            symbol: Symbol::of_name("fn_a"),
            is_seed: false,
            eligible: true,
            can_receive_caller_bonus: true,
            is_hot_leaf: false,
            has_own_heat: true,
            own_score: 420,
        };
        let mut vt_payload: Vec<u8, SharedAlloc<'static>> = Vec::new_in(shared);
        vt_payload.extend_from_slice(&[9, 8, 7]);
        let mut vts: Vec<(Symbol, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>> = Vec::new_in(shared);
        vts.push((Symbol::of_name("vt_a"), vt_payload));
        let clob = CallClobbers { clobbered: RegSet(0x00FF) };
        let hot_callees = [Symbol::of_name("hot_leaf")];
        let statics = [ItemKey(0xCAFE)];
        let tls = [ItemKey(0xBEEF)];

        let enc = encode_lto_scc_optimized(
            clob,
            3,
            heat,
            100,
            b"sealed-code-rec",
            vts.as_slice(),
            &[],
            decls.as_slice(),
            &statics,
            &tls,
            &hot_callees,
            Some(&ib),
            shared,
        )
        .expect("encode BLZOLT01");

        let view = decode_lto_scc_header(enc.as_slice()).expect("decode BLZOLT01");
        assert_eq!(view.status, CachedLtoStatus::Optimized);
        assert_eq!(view.clobbers, clob);
        assert_eq!(view.inlined_bodies, 3);
        assert_eq!(view.own_score, 420);
        assert_eq!(view.pgo_body_weight, 100);
        assert!(view.eligible && view.can_receive_caller_bonus && !view.is_hot_leaf && view.has_own_heat && view.has_inline_body);
        assert_eq!(view.record, b"sealed-code-rec");

        let mut got_vt = 0usize;
        view.each_vtable(|s, b| -> Result<(), ()> {
            assert_eq!(s, Symbol::of_name("vt_a"));
            assert_eq!(b, &[9, 8, 7]);
            got_vt += 1;
            Ok(())
        })
        .unwrap();
        assert_eq!(got_vt, 1);

        let mut got_decls = 0usize;
        view.each_target_func_decl(|k, n| {
            assert_eq!(k, ItemKey(0x1234));
            assert_eq!(n, b"callee_x_name");
            got_decls += 1;
        });
        assert_eq!(got_decls, 1);

        let dec_ib = decode_inline_body(view.inline_body_bytes.expect("inline body present"), shared)
            .expect("decode inline body");
        assert_eq!(
            blaze_lir::persist::to_bytes_in(&func.view(), alloc).as_slice(),
            blaze_lir::persist::to_bytes_in(&dec_ib.func.view(), alloc).as_slice(),
        );
        assert_eq!(dec_ib.funcs.as_slice(), &[BuiltCallee::Symbol(Symbol::of_name("callee_x"))]);

        // Corruption/truncation rejection (Rule 3).
        assert!(decode_lto_scc_header(&enc[..enc.len() - 1]).is_none());
        let mut bad = enc.as_slice().to_vec();
        bad[0] ^= 0x55;
        assert!(decode_lto_scc_header(&bad).is_none());
    }

    #[test]
    fn extract_direct_calls_captures_calls_and_arm64_tail_calls_but_ignores_func_addr() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut walk = Walk::new_in(alloc);
        let r_call = walk.root::<()>( (ItemKey(1), b"callee_direct"), 16 ).unwrap();
        let r_tail = walk.root::<()>( (ItemKey(2), b"callee_tail"), 16 ).unwrap();
        let r_addr = walk.root::<()>( (ItemKey(3), b"callee_fnptr"), 16 ).unwrap();

        let mut rec = CodeRecord::new_in(alloc);
        let t_call = rec.target(CodeTarget { space: Space::Func, symbol: walk.symbol(r_call) });
        let t_tail = rec.target(CodeTarget { space: Space::Func, symbol: walk.symbol(r_tail) });
        let t_addr = rec.target(CodeTarget { space: Space::Func, symbol: walk.symbol(r_addr) });
        // 0: direct call (adrp x16; ldr x16, [x16]; blr x16)
        rec.code.extend_from_slice(&0x9000_0010u32.to_le_bytes());
        rec.code.extend_from_slice(&0xF940_0210u32.to_le_bytes());
        rec.code.extend_from_slice(&0xD63F_0200u32.to_le_bytes());
        // 12: tail call (adrp x16; ldr x16, [x16]; br x16)
        rec.code.extend_from_slice(&0x9000_0010u32.to_le_bytes());
        rec.code.extend_from_slice(&0xF940_0210u32.to_le_bytes());
        rec.code.extend_from_slice(&0xD61F_0200u32.to_le_bytes());
        // 24: FuncAddr load into x0 followed by ret (NOT a direct call!)
        rec.code.extend_from_slice(&0x9000_0000u32.to_le_bytes());
        rec.code.extend_from_slice(&0xF940_0000u32.to_le_bytes());
        rec.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes());
        rec.sites.push(Site { at: 0, kind: SiteKind::Call, target: t_call, addend: 0 });
        rec.sites.push(Site { at: 12, kind: SiteKind::Load, target: t_tail, addend: 0 });
        rec.sites.push(Site { at: 24, kind: SiteKind::Load, target: t_addr, addend: 0 });
        let sealed = rec.seal().expect("seal");
        let mut bytes: AVec<'_, u8> = Vec::new_in(alloc);
        sealed.encode(&mut bytes);

        let shared = blaze_own::testing::heap().shared();
        let mut node_by_sym: Map<[u8; 32], usize, FixedState, SharedAlloc<'static>> =
            Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: Some(4) });
        node_by_sym.insert(walk.symbol(r_call).0, 0);
        node_by_sym.insert(walk.symbol(r_tail).0, 1);
        node_by_sym.insert(walk.symbol(r_addr).0, 2);
        let mut out: AVec<'_, u32> = Vec::new_in(alloc);
        extract_direct_calls(bytes.as_slice(), Arch::Arm64, &node_by_sym, &mut out);
        assert_eq!(out.as_slice(), &[0, 1], "must capture Call and br x16 TailCall, excluding FuncAddr");
    }

    #[test]
    fn merkle_scc_keys_invalidate_on_callee_edit_policy_machine_and_pgo_planted_controls() {
        let alloc = blaze_own::testing::heap().alloc();
        let shared = blaze_own::testing::heap().shared();
        // Call graph: caller(0) -> callee(1); unrelated(2) has no edges.
        let syms = [Symbol([0x01; 32]), Symbol([0x02; 32]), Symbol([0x03; 32])];
        let is_ws = [true, false, false];
        let is_root = [true, false, true];
        let has_ext_ref = [true, true, true];
        let base_lir = [Some([0xA1; 32]), Some([0xB2; 32]), Some([0xC3; 32])];
        let adj_offsets = [0u32, 1, 1, 1];
        let adj = [1u32];
        let sccs = tarjan_sccs(3, &adj_offsets, &adj, alloc);
        let mut node_scc = [0u32; 3];
        for scc_idx in 0..sccs.len() {
            for &n in sccs.component(scc_idx) {
                node_scc[n as usize] = scc_idx as u32;
            }
        }
        with_brand(|brand| {
        let balloc = BrandedAlloc::new(alloc, brand);
        let make_nodes = |lirs: [Option<[u8; 32]>; 3], ext: [bool; 3]| {
            let mut tbl = LinearGuard::new(
                NodeTable::with_capacity_in(&balloc, 3),
                move |t| t.free(&balloc),
            );
            for i in 0..3 {
                let mut flags = NodeFlags::EMPTY;
                if is_ws[i] {
                    flags.set(NodeFlags::WORKSPACE);
                }
                if is_root[i] {
                    flags.set(NodeFlags::ROOT);
                }
                if ext[i] {
                    flags.set(NodeFlags::EXTERNAL_REF);
                }
                tbl.push(&balloc, NodeRow {
                    symbol: syms[i],
                    lir_key: lirs[i],
                    clobbers: CallClobbers::C_ABI_ARM64,
                    scc: node_scc[i],
                    remaining_callers: 0,
                    flags,
                });
            }
            tbl
        };
        let mut base_opts = ExportLtoOpts::for_export(blaze_emit::Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs });
        base_opts.machine = arm64_machine();
        let prod = Some([0x77; 32]);

        let base_nodes = make_nodes(base_lir, has_ext_ref);
        let k0 = compute_scc_lto_keys(&base_nodes, &adj_offsets, &adj, &sccs, prod, &base_opts, None, None, alloc);
        assert!(k0.iter().all(Option::is_some));

        // 1. Editing callee(1)'s LIR invalidates callee(1) AND caller(0), NOT unrelated(2)!
        let mut edited_callee = base_lir;
        edited_callee[1] = Some([0xFF; 32]);
        let nodes_cal = make_nodes(edited_callee, has_ext_ref);
        let k_cal = compute_scc_lto_keys(&nodes_cal, &adj_offsets, &adj, &sccs, prod, &base_opts, None, None, alloc);
        assert_ne!(k0[1], k_cal[1], "edited callee key must move");
        assert_ne!(k0[0], k_cal[0], "caller of edited callee must invalidate transitively");
        assert_eq!(k0[2], k_cal[2], "unrelated library function must stay cached!");

        // 2. Editing caller(0) alone leaves callee(1) and unrelated(2) cached!
        let mut edited_caller = base_lir;
        edited_caller[0] = Some([0xEE; 32]);
        let nodes_clr = make_nodes(edited_caller, has_ext_ref);
        let k_clr = compute_scc_lto_keys(&nodes_clr, &adj_offsets, &adj, &sccs, prod, &base_opts, None, None, alloc);
        assert_ne!(k0[0], k_clr[0]);
        assert_eq!(k0[1], k_clr[1], "callee of edited caller must stay cached!");
        assert_eq!(k0[2], k_clr[2]);

        // 3. Changing inline policy or host machine features invalidates all keys.
        let mut opts_pol = base_opts;
        opts_pol.policy = InlinePolicy { cost_threshold: base_opts.policy.cost_threshold + 1, ..base_opts.policy };
        let k_pol = compute_scc_lto_keys(&base_nodes, &adj_offsets, &adj, &sccs, prod, &opts_pol, None, None, alloc);
        assert_ne!(k0[0], k_pol[0]);
        assert_ne!(k0[1], k_pol[1]);

        let mut opts_mach = base_opts;
        opts_mach.machine.features ^= Machine::SME2;
        let k_mach = compute_scc_lto_keys(&base_nodes, &adj_offsets, &adj, &sccs, prod, &opts_mach, None, None, alloc);
        assert_ne!(k0[0], k_mach[0]);

        // 4. Persisted PGO on callee(1) invalidates callee(1) + caller(0), NOT unrelated(2)!
        let pgo = PgoSiteTable::new_in(&[], &[BodyWeight { body: BodyId(syms[1].0), weight: 5000 }], 1, shared);
        let k_pgo = compute_scc_lto_keys(&base_nodes, &adj_offsets, &adj, &sccs, prod, &base_opts, None, Some(&pgo), alloc);
        assert_ne!(k0[1], k_pgo[1]);
        assert_ne!(k0[0], k_pgo[0]);
        assert_eq!(k0[2], k_pgo[2], "unrelated fn must not be invalidated by another fn's PGO");

        // 5. Flipping Zero-ABI external-ref boundary on callee(1) invalidates callee(1) + caller(0), NOT unrelated(2)!
        let flipped_ext = [true, false, true];
        let nodes_abi = make_nodes(base_lir, flipped_ext);
        let k_abi = compute_scc_lto_keys(&nodes_abi, &adj_offsets, &adj, &sccs, prod, &base_opts, None, None, alloc);
        assert_ne!(k0[1], k_abi[1], "ABI external-ref flip must invalidate callee SCC");
        assert_ne!(k0[0], k_abi[0], "caller SCC must invalidate when callee ABI changes");
        assert_eq!(k0[2], k_abi[2], "unrelated SCC must stay cached on callee ABI flip");
        });
    }

    #[test]
    fn optimize_export_all_inlines_non_workspace_crates_and_hits_blzolt01_on_warm_and_partial_edits() {
        use core::cell::{Cell, RefCell};
        use blaze_lir::lto::SequentialLtoRunner;

        let shared = blaze_own::testing::heap().shared();
        let alloc = blaze_own::testing::heap().alloc();

        // Build a 4-row walk:
        //   0: ws_main   (Workspace)  -> calls lib_outer
        //   1: lib_outer (Locked)     -> calls lib_leaf
        //   2: lib_leaf  (Toolchain)  -> returns x + addend
        //   3: lib_other (Toolchain)  -> unrelated leaf x * 3
        let mut walk = Walk::new_in(alloc);
        let r_main = walk.root::<()>((ItemKey(10), b"ws_main"), 16).unwrap();
        let r_outer = walk.root::<()>((ItemKey(20), b"lib_outer"), 16).unwrap();
        let r_leaf = walk.root::<()>((ItemKey(30), b"lib_leaf"), 16).unwrap();
        let r_other = walk.root::<()>((ItemKey(40), b"lib_other"), 16).unwrap();
        let rows = [r_main, r_outer, r_leaf, r_other];

        let sym_main = walk.symbol(r_main);
        let sym_outer = walk.symbol(r_outer);
        let sym_leaf = walk.symbol(r_leaf);

        let make_code_rec = |callee: Option<Symbol>| -> Vec<u8, SharedAlloc<'static>> {
            let mut rec = CodeRecord::new_in(alloc);
            if let Some(c) = callee {
                let t = rec.target(CodeTarget { space: Space::Func, symbol: c });
                rec.code.extend_from_slice(&0x9000_0010u32.to_le_bytes());
                rec.code.extend_from_slice(&0xF940_0210u32.to_le_bytes());
                rec.code.extend_from_slice(&0xD63F_0200u32.to_le_bytes());
                rec.sites.push(Site { at: 0, kind: SiteKind::Call, target: t, addend: 0 });
            }
            rec.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes());
            let sealed = rec.seal().expect("seal");
            let mut tmp = Vec::new_in(alloc);
            sealed.encode(&mut tmp);
            let mut bytes = Vec::with_capacity_in(tmp.len(), shared);
            bytes.extend_from_slice(tmp.as_slice());
            bytes
        };
        let code_recs = [
            make_code_rec(Some(sym_outer)),
            make_code_rec(Some(sym_leaf)),
            make_code_rec(None),
            make_code_rec(None),
        ];

        let build_caller_lir = |callee_sym: Symbol, callee_item: ItemKey, callee_name: &[u8], bump: u128| -> (BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>) {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(blaze_lir::Ty::I64)], &[Param::of(blaze_lir::Ty::I64)]);
            b.set_signature(sig);
            let fref = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(blaze_lir::Ty::I64);
            let c = b.iconst(blaze_lir::Ty::I64, bump);
            let x1 = b.binary(Op::Add, blaze_lir::Flags::NONE, x, c);
            let call_res = b.call(blaze_lir::Flags::NONE, fref, sig, &[x1]);
            b.ret(&[call_res]);
            let func = b.finish_checked().expect("valid caller");
            let mut funcs = Vec::new_in(shared);
            funcs.push(BuiltCallee::Symbol(callee_sym));
            let mut cname = Vec::new_in(shared);
            cname.extend_from_slice(callee_name);
            let mut decl = Vec::new_in(shared);
            decl.push((callee_item, cname));
            (
                BuiltLir {
                    func,
                    funcs,
                    statics: Vec::new_in(shared),
                    c_statics: Vec::new_in(shared),
                    vtables: Vec::new_in(shared),
                    vtable_data: Vec::new_in(shared),
                    tls: Vec::new_in(shared),
                    traps: Vec::new_in(shared),
                    c_text: Vec::new_in(shared),
                },
                decl,
            )
        };
        let build_leaf_lir = |addend: u128| -> (BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>) {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(blaze_lir::Ty::I64)], &[Param::of(blaze_lir::Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(blaze_lir::Ty::I64);
            let k = b.iconst(blaze_lir::Ty::I64, addend);
            let y = b.binary(Op::Add, blaze_lir::Flags::NONE, x, k);
            b.ret(&[y]);
            let func = b.finish_checked().expect("valid leaf");
            (
                BuiltLir {
                    func,
                    funcs: Vec::new_in(shared),
                    statics: Vec::new_in(shared),
                    c_statics: Vec::new_in(shared),
                    vtables: Vec::new_in(shared),
                    vtable_data: Vec::new_in(shared),
                    tls: Vec::new_in(shared),
                    traps: Vec::new_in(shared),
                    c_text: Vec::new_in(shared),
                },
                Vec::new_in(shared),
            )
        };

        struct MockBuilder<'a> {
            sym_outer: Symbol,
            sym_leaf: Symbol,
            main_bump: u128,
            leaf_addend: u128,
            built_rows: AVec<'a, usize>,
            build_caller: &'a dyn Fn(Symbol, ItemKey, &[u8], u128) -> (BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>),
            build_leaf: &'a dyn Fn(u128) -> (BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>),
        }
        impl ExportLirBuilder for MockBuilder<'_> {
            fn build_lir_batch(
                &mut self,
                rows: &[usize],
                _machine: Machine,
                shared: SharedAlloc<'static>,
                _alloc: Alloc<'_>,
            ) -> Result<Vec<(BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>), SharedAlloc<'static>>, ExportLtoError> {
                let mut out = Vec::with_capacity_in(rows.len(), shared);
                for &r in rows {
                    self.built_rows.push(r);
                    let pair = match r {
                        0 => (self.build_caller)(self.sym_outer, ItemKey(20), b"lib_outer", self.main_bump),
                        1 => (self.build_caller)(self.sym_leaf, ItemKey(30), b"lib_leaf", 2),
                        2 => (self.build_leaf)(self.leaf_addend),
                        _ => (self.build_leaf)(99),
                    };
                    out.push(pair);
                }
                Ok(out)
            }
            fn prepare_routines(&self) -> Result<Option<BoundRef<'_>>, CodeRecordError> {
                Ok(None)
            }
        }

        struct MemCache {
            lir_keys: RefCell<[Option<[u8; 32]>; 4]>,
            store: RefCell<Map<[u8; 32], Vec<u8, SharedAlloc<'static>>, FixedState, SharedAlloc<'static>>>,
            gets: Cell<usize>,
            shared: SharedAlloc<'static>,
        }
        impl ExportLtoCache for MemCache {
            fn producer_digest(&self) -> Option<[u8; 32]> { Some([0x55; 32]) }
            fn lir_key(&self, row: usize, _machine: Machine) -> Option<[u8; 32]> { self.lir_keys.borrow()[row] }
            fn get(&self, key: [u8; 32], alloc: SharedAlloc<'static>) -> Option<Vec<u8, SharedAlloc<'static>>> {
                self.gets.set(self.gets.get() + 1);
                let map = self.store.borrow();
                let bytes = map.get(&key)?;
                let mut out = Vec::with_capacity_in(bytes.len(), alloc);
                out.extend_from_slice(bytes);
                Some(out)
            }
            fn put(&self, key: [u8; 32], bytes: &[u8]) {
                let mut v = Vec::with_capacity_in(bytes.len(), self.shared);
                v.extend_from_slice(bytes);
                self.store.borrow_mut().insert(key, v);
            }
            fn now_ns(&self) -> u64 { 0 }
        }

        let row_inlined = |rows: &[LtoRowResult], target_row: usize| -> Option<usize> {
            rows.iter().find_map(|r| match r {
                LtoRowResult::Cached { row, inlined_bodies, .. } if *row == target_row => Some(*inlined_bodies),
                LtoRowResult::Inline(b) if b.row == target_row => Some(b.inlined_bodies),
                _ => None,
            })
        };

        let cache = MemCache {
            lir_keys: RefCell::new([Some([1; 32]), Some([2; 32]), Some([3; 32]), Some([4; 32])]),
            store: RefCell::new(Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: None })),
            gets: Cell::new(0),
            shared,
        };
        let mut opts = ExportLtoOpts::for_export(blaze_emit::Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs });
        opts.machine = arm64_machine();
        // Exercise full cross-crate ThinLTO inlining on straight-line bodies without persisted PGO.
        opts.tier_policy = AotTierPolicy::OptAll;

        // 1. Cold run: all 4 rows optimize; non-workspace `lib_outer` inlines `lib_leaf`!
        let mut mb1 = MockBuilder {
            sym_outer,
            sym_leaf,
            main_bump: 1,
            leaf_addend: 7,
            built_rows: Vec::new_in(alloc),
            build_caller: &build_caller_lir,
            build_leaf: &build_leaf_lir,
        };
        let out1 = optimize_export_all_par_cached(
            &walk,
            &rows,
            |r| r == r_main,
            |r| r == r_leaf || r == r_other,
            |r| Some(code_recs[r].as_slice()),
            &mut mb1,
            opts,
            shared,
            alloc,
            &SequentialLtoRunner,
            &cache,
        )
        .expect("cold run");
        assert_eq!(out1.optimized_bodies, 4);
        assert_eq!((out1.cached_sccs, out1.rebuilt_sccs), (0, 4));
        assert_eq!(out1.times.emit_hits, 0);
        assert_eq!(out1.times.emit_misses, 4);
        let outer_inlined = row_inlined(out1.rows.as_slice(), r_outer).expect("lib_outer optimized");
        assert!(outer_inlined >= 1, "non-workspace lib_outer must inline lib_leaf (got {outer_inlined})");
        let main_inlined = row_inlined(out1.rows.as_slice(), r_main).expect("ws_main optimized");
        assert!(main_inlined >= 1, "ws_main must inline lib_outer (got {main_inlined})");

        // 2. Warm run: 100% BLZOLT01 cache hits, ZERO LIR loads/builds, strictly 1 store lookup per SCC!
        cache.gets.set(0);
        let mut mb2 = MockBuilder {
            sym_outer,
            sym_leaf,
            main_bump: 1,
            leaf_addend: 7,
            built_rows: Vec::new_in(alloc),
            build_caller: &build_caller_lir,
            build_leaf: &build_leaf_lir,
        };
        let out2 = optimize_export_all_par_cached(
            &walk,
            &rows,
            |r| r == r_main,
            |r| r == r_leaf || r == r_other,
            |r| Some(code_recs[r].as_slice()),
            &mut mb2,
            opts,
            shared,
            alloc,
            &SequentialLtoRunner,
            &cache,
        )
        .expect("warm run");
        assert_eq!((out2.cached_sccs, out2.rebuilt_sccs), (4, 0), "warm run must short-circuit all 4 SCCs");
        assert_eq!(cache.gets.get(), 4, "single-node SCCs must probe and absorb in ONE store lookup each (zero double-read)");
        assert_eq!(out2.times.emit_hits, 4, "warm run must hit BLZOLT01 for all 4 bodies");
        assert_eq!(out2.times.emit_misses, 0);
        assert_eq!(out2.times.lir_hits, 0, "warm run must not decode BLZLIR02");
        assert_eq!(out2.times.lir_misses, 0);
        assert!(mb2.built_rows.is_empty(), "warm run must never invoke ExportLirBuilder");
        assert!(out2.rows.iter().all(|r| matches!(r, LtoRowResult::Cached { .. })), "warm hits must be zero-copy LtoRowResult::Cached");

        // 3. Edit ONLY ws_main: 3 library rows hit BLZOLT01, ONLY ws_main re-optimizes (reloading lib_outer's InlineBody from BLZOLT01)!
        cache.lir_keys.borrow_mut()[r_main] = Some([0xAA; 32]);
        let mut mb3 = MockBuilder {
            sym_outer,
            sym_leaf,
            main_bump: 42,
            leaf_addend: 7,
            built_rows: Vec::new_in(alloc),
            build_caller: &build_caller_lir,
            build_leaf: &build_leaf_lir,
        };
        let out3 = optimize_export_all_par_cached(
            &walk,
            &rows,
            |r| r == r_main,
            |r| r == r_leaf || r == r_other,
            |r| Some(code_recs[r].as_slice()),
            &mut mb3,
            opts,
            shared,
            alloc,
            &SequentialLtoRunner,
            &cache,
        )
        .expect("partial edit caller");
        assert_eq!((out3.cached_sccs, out3.rebuilt_sccs), (3, 1));
        assert_eq!(out3.times.emit_hits, 3, "only edited ws_main should miss BLZOLT01");
        assert_eq!(out3.times.emit_misses, 1);
        assert_eq!(mb3.built_rows.as_slice(), &[r_main], "only ws_main should build LIR");
        let main_inlined_3 = row_inlined(out3.rows.as_slice(), r_main).expect("edited ws_main re-optimized");
        assert!(main_inlined_3 >= 1, "edited ws_main must still inline cached lib_outer via BLZOLT01 InlineBody reload!");

        // 4. Edit lib_leaf: lib_leaf + lib_outer + ws_main invalidate, lib_other stays cached!
        cache.lir_keys.borrow_mut()[r_leaf] = Some([0xBB; 32]);
        let mut mb4 = MockBuilder {
            sym_outer,
            sym_leaf,
            main_bump: 42,
            leaf_addend: 13,
            built_rows: Vec::new_in(alloc),
            build_caller: &build_caller_lir,
            build_leaf: &build_leaf_lir,
        };
        let out4 = optimize_export_all_par_cached(
            &walk,
            &rows,
            |r| r == r_main,
            |r| r == r_leaf || r == r_other,
            |r| Some(code_recs[r].as_slice()),
            &mut mb4,
            opts,
            shared,
            alloc,
            &SequentialLtoRunner,
            &cache,
        )
        .expect("partial edit leaf");
        assert_eq!((out4.cached_sccs, out4.rebuilt_sccs), (1, 3));
        assert_eq!(out4.times.emit_hits, 1, "unrelated lib_other must stay cached on lib_leaf edit");
        assert_eq!(out4.times.emit_misses, 3);
    }

    #[test]
    fn optimize_export_all_par_with_calls_force_emits_cold_lir_only_rows_without_skip_collision() {
        use core::cell::RefCell;
        use blaze_lir::lto::SequentialLtoRunner;

        let shared = blaze_own::testing::heap().shared();
        let alloc = blaze_own::testing::heap().alloc();

        let mut walk = Walk::new_in(alloc);
        let r_ws = walk.root::<()>((ItemKey(100), b"ws_entry"), 16).unwrap();
        let r_cold = walk.root::<()>((ItemKey(200), b"lib_cold_helper"), 16).unwrap();
        let rows = [r_ws, r_cold];
        let sym_cold = walk.symbol(r_cold);

        let build_ws_lir = || -> (BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>) {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(blaze_lir::Ty::I64)], &[Param::of(blaze_lir::Ty::I64)]);
            b.set_signature(sig);
            let fref = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(blaze_lir::Ty::I64);
            let y = b.call(blaze_lir::Flags::NONE, fref, sig, &[x]);
            b.ret(&[y]);
            let func = b.finish_checked().expect("valid ws");
            let mut funcs = Vec::new_in(shared);
            funcs.push(BuiltCallee::Symbol(sym_cold));
            let mut cname = Vec::new_in(shared);
            cname.extend_from_slice(b"lib_cold_helper");
            let mut decl = Vec::new_in(shared);
            decl.push((ItemKey(200), cname));
            (
                BuiltLir {
                    func,
                    funcs,
                    statics: Vec::new_in(shared),
                    c_statics: Vec::new_in(shared),
                    vtables: Vec::new_in(shared),
                    vtable_data: Vec::new_in(shared),
                    tls: Vec::new_in(shared),
                    traps: Vec::new_in(shared),
                    c_text: Vec::new_in(shared),
                },
                decl,
            )
        };
        let build_cold_lir = || -> (BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>) {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(blaze_lir::Ty::I64)], &[Param::of(blaze_lir::Ty::I64)]);
            b.set_signature(sig);
            b.set_attrs(FnAttrs(FnAttrs::COLD));
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(blaze_lir::Ty::I64);
            let k = b.iconst(blaze_lir::Ty::I64, 9);
            let y = b.binary(Op::Add, blaze_lir::Flags::NONE, x, k);
            b.ret(&[y]);
            let func = b.finish_checked().expect("valid cold");
            (
                BuiltLir {
                    func,
                    funcs: Vec::new_in(shared),
                    statics: Vec::new_in(shared),
                    c_statics: Vec::new_in(shared),
                    vtables: Vec::new_in(shared),
                    vtable_data: Vec::new_in(shared),
                    tls: Vec::new_in(shared),
                    traps: Vec::new_in(shared),
                    c_text: Vec::new_in(shared),
                },
                Vec::new_in(shared),
            )
        };

        struct TwoBuilder<'a> {
            build_ws: &'a dyn Fn() -> (BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>),
            build_cold: &'a dyn Fn() -> (BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>),
        }
        impl ExportLirBuilder for TwoBuilder<'_> {
            fn build_lir_batch(
                &mut self,
                rows: &[usize],
                _machine: Machine,
                shared: SharedAlloc<'static>,
                _alloc: Alloc<'_>,
            ) -> Result<Vec<(BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>), SharedAlloc<'static>>, ExportLtoError> {
                let mut out = Vec::with_capacity_in(rows.len(), shared);
                for &r in rows {
                    out.push(if r == 0 { (self.build_ws)() } else { (self.build_cold)() });
                }
                Ok(out)
            }
            fn prepare_routines(&self) -> Result<Option<BoundRef<'_>>, CodeRecordError> {
                Ok(None)
            }
        }

        struct StrictCache {
            lir_keys: [Option<[u8; 32]>; 2],
            store: RefCell<Map<[u8; 32], Vec<u8, SharedAlloc<'static>>, FixedState, SharedAlloc<'static>>>,
            shared: SharedAlloc<'static>,
        }
        impl ExportLtoCache for StrictCache {
            fn producer_digest(&self) -> Option<[u8; 32]> { Some([0x77; 32]) }
            fn lir_key(&self, row: usize, _machine: Machine) -> Option<[u8; 32]> { self.lir_keys[row] }
            fn get(&self, key: [u8; 32], alloc: SharedAlloc<'static>) -> Option<Vec<u8, SharedAlloc<'static>>> {
                let map = self.store.borrow();
                let bytes = map.get(&key)?;
                let mut out = Vec::with_capacity_in(bytes.len(), alloc);
                out.extend_from_slice(bytes);
                Some(out)
            }
            fn put(&self, key: [u8; 32], bytes: &[u8]) {
                let mut map = self.store.borrow_mut();
                if let Some(prev) = map.get(&key) {
                    assert_eq!(prev.as_slice(), bytes, "Rule 21: TwoValues collision under key {key:?}");
                    return;
                }
                let mut v = Vec::with_capacity_in(bytes.len(), self.shared);
                v.extend_from_slice(bytes);
                map.insert(key, v);
            }
            fn now_ns(&self) -> u64 { 0 }
        }

        let cache = StrictCache {
            lir_keys: [Some([0x11; 32]), Some([0x22; 32])],
            store: RefCell::new(Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: None })),
            shared,
        };
        let mut opts = ExportLtoOpts::for_export(blaze_emit::Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs });
        opts.machine = arm64_machine();
        let mut builder = TwoBuilder { build_ws: &build_ws_lir, build_cold: &build_cold_lir };

        let direct_calls = |row: usize, node_by_sym: &SymIndexMap, out: &mut AVec<'_, u32>| {
            if row == r_ws
                && let Some(&idx) = node_by_sym.get(&sym_cold.0)
                && let Ok(u) = u32::try_from(idx)
            {
                out.push(u);
            }
        };

        // 1. Full mode: cold non-workspace row is skipped (writes `Skipped` tombstone under `lto_key`).
        let full_out = optimize_export_all_par_with_calls(
            &walk,
            &rows,
            |r| r == r_ws,
            |r| r == r_cold,
            |_| false,
            direct_calls,
            &mut builder,
            opts,
            shared,
            alloc,
            &SequentialLtoRunner,
            &cache,
        )
        .expect("full mode");
        assert_eq!(full_out.rows.len(), 1, "full mode skips cold non-workspace row");

        // 2. LirOnly mode over the SAME cache: MUST NOT accept the `Skipped` tombstone, MUST emit
        //    opt machine code for the cold LirOnly row under `force_emit_lto_key` (no TwoValues!),
        //    and MUST still hit `ws_entry` from `BLZOLT01`!
        let lir_out = optimize_export_all_par_with_calls(
            &walk,
            &rows,
            |r| r == r_ws,
            |r| r == r_cold,
            |_| true,
            direct_calls,
            &mut builder,
            opts,
            shared,
            alloc,
            &SequentialLtoRunner,
            &cache,
        )
        .expect("lir_only mode");
        assert_eq!(lir_out.rows.len(), 2, "every LirOnly row (including cold library fn) must emit machine code");
        assert_eq!(lir_out.times.emit_hits, 1, "ws_entry stays cached across Full -> LirOnly");

        // 3. Warm LirOnly re-run: BOTH rows (including forced-emit cold row) hit `BLZOLT01`!
        let warm_out = optimize_export_all_par_with_calls(
            &walk,
            &rows,
            |r| r == r_ws,
            |r| r == r_cold,
            |_| true,
            direct_calls,
            &mut builder,
            opts,
            shared,
            alloc,
            &SequentialLtoRunner,
            &cache,
        )
        .expect("warm lir_only mode");
        assert_eq!(warm_out.rows.len(), 2);
        assert_eq!(warm_out.times.emit_hits, 2, "warm LirOnly must hit BLZOLT01 for both normal and forced-emit rows");
        assert_eq!(warm_out.times.emit_misses, 0);
    }

    #[test]
    fn lpt_scc_and_emit_ordering_puts_heaviest_first_with_stable_tie_breaking_and_bit_identical_output() {
        use blaze_lir::lto::{SequentialLtoRunner, lto_optimize_module_par};
        use blaze_lir::simplify::SimplifyError;

        let shared = blaze_own::testing::heap().shared();
        let alloc = blaze_own::testing::heap().alloc();

        // 1. Verify `lpt_sort_missed_sccs` orders descending by `(out_degree, comp_len)`,
        //    breaking ties deterministically by `scc_idx` ascending.
        // Nodes:
        //   0 -> calls 4, 5 (out_deg = 2, single-node SCC)
        //   1 -> calls 4    (out_deg = 1, single-node SCC)
        //   2 <-> 3         (2-node recursive SCC, total out_deg = 2: 2->3, 3->2)
        //   4, 5 -> leaves  (out_deg = 0 each)
        let adj_offsets = [0u32, 2, 3, 4, 5, 5, 5];
        let adj = [4u32, 5, 4, 3, 2];
        let sccs = tarjan_sccs(6, &adj_offsets, &adj, alloc);
        let mut scc_ids: AVec<'_, usize> = Vec::with_capacity_in(sccs.len(), alloc);
        for s in 0..sccs.len() {
            scc_ids.push(s);
        }
        lpt_sort_missed_sccs(scc_ids.as_mut_slice(), &sccs, &adj_offsets);
        // Verify monotonically non-increasing `(out_degree, comp_len)` and ascending `scc_idx` on ties.
        for pair in scc_ids.as_slice().windows(2) {
            let (a, b) = (pair[0], pair[1]);
            let wa = scc_lpt_weight(a, &sccs, &adj_offsets);
            let wb = scc_lpt_weight(b, &sccs, &adj_offsets);
            assert!(
                wa > wb || (wa == wb && a < b),
                "LPT SCC order violated: scc {a} ({wa:?}) before scc {b} ({wb:?})"
            );
        }
        // Heaviest SCC must be the 2-node SCC (out_deg=2, comp_len=2) ahead of node 0 (out_deg=2, comp_len=1).
        let first_w = scc_lpt_weight(scc_ids[0], &sccs, &adj_offsets);
        assert_eq!(first_w, (2, 2), "heaviest SCC (out_deg=2, size=2) must come first");
        let second_w = scc_lpt_weight(scc_ids[1], &sccs, &adj_offsets);
        assert_eq!(second_w, (2, 1), "second-heaviest SCC (out_deg=2, size=1) must come second");

        // 2. Verify `lpt_emit_order` puts heaviest post-LTO bodies first and breaks ties by
        //    `(node_idx, b_idx)` ascending.
        let build_chain_func = |adds: usize| -> blaze_lir::Func<SharedAlloc<'static>> {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(blaze_lir::Ty::I64)], &[Param::of(blaze_lir::Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let mut v = b.param(blaze_lir::Ty::I64);
            let one = b.iconst(blaze_lir::Ty::I64, 1);
            for k in 0..adds {
                let shifted = b.binary(Op::Lshr, blaze_lir::Flags::NONE, v, one);
                let c = b.iconst(blaze_lir::Ty::I64, u128::try_from(k + 3).unwrap());
                let mixed = b.binary(Op::Add, blaze_lir::Flags::NONE, shifted, c);
                v = b.binary(Op::Xor, blaze_lir::Flags::NONE, v, mixed);
            }
            b.ret(&[v]);
            b.finish_checked().expect("valid chain func")
        };

        // Four independent leaves with deliberately unsorted sizes: small(2), tie_hi_node(8), giant(40), tie_lo_node(8).
        let syms = [
            Symbol::of_name("lpt_small"),
            Symbol::of_name("lpt_tie_b"),
            Symbol::of_name("lpt_giant"),
            Symbol::of_name("lpt_tie_a"),
        ];
        let node_indices = [10usize, 30, 5, 20];
        let add_counts = [1usize, 6, 32, 6];
        let mut mod_bodies: Vec<ModuleBody<SharedAlloc<'static>>, SharedAlloc<'static>> = Vec::with_capacity_in(4, shared);
        let mut origins: Vec<BatchOrigin, SharedAlloc<'static>> = Vec::with_capacity_in(4, shared);
        for i in 0..4 {
            let func = build_chain_func(add_counts[i]);
            mod_bodies.push(ModuleBody { id: BodyId(syms[i].0), func });
            origins.push(BatchOrigin {
                node_idx: node_indices[i],
                row: i,
                symbol: syms[i],
                is_workspace: true,
                is_toolchain: false,
                force_emitted: false,
                lto_key: None,
                orig_unreachables: 0,
                orig_refs: Vec::new_in(shared),
                funcs: Vec::new_in(shared),
                statics: Vec::new_in(shared),
                c_statics: Vec::new_in(shared),
                vtables: Vec::new_in(shared),
                vtable_data: Vec::new_in(shared),
                tls: Vec::new_in(shared),
                traps: Vec::new_in(shared),
                c_text: Vec::new_in(shared),
                declared: Vec::new_in(shared),
            });
        }
        let empty_pgo = PgoSiteTable::new_in(&[], &[], 1, shared);
        struct EmptyBodies;
        impl Bodies for EmptyBodies {
            fn body(&self, _id: BodyId) -> Option<blaze_lir::View<'_>> { None }
            fn target(&self, _body: BodyId, _r: RefId) -> Option<Target> { None }
            fn datum(&self, _id: DatumId) -> Option<blaze_lir::body::Datum<'_>> { None }
            fn callee(&self, _body: BodyId, _r: RefId) -> Option<(BodyId, blaze_lir::View<'_>)> { None }
        }
        let lto_mod = lto_optimize_module_par(
            mod_bodies,
            &EmptyBodies,
            &empty_pgo,
            InlinePolicy::default(),
            shared,
            &SequentialLtoRunner,
        )
        .expect("lto_optimize_module_par");

        let order = lpt_emit_order(lto_mod.bodies.as_slice(), origins.as_slice(), alloc);
        // Expected LPT order:
        //   0: b_idx=2 (giant, 32 xors)
        //   1: b_idx=3 (6 xors, node_idx=20 < 30 -> wins tie!)
        //   2: b_idx=1 (6 xors, node_idx=30)
        //   3: b_idx=0 (small, 1 xor)
        assert_eq!(order.as_slice(), &[2, 3, 1, 0], "LPT emit order must place giant first and break ties by ascending node_idx");

        // 3. End-to-end bit-identical determinism under reverse-execution `LtoRunner` vs `SequentialLtoRunner`.
        struct ReverseLtoRunner;
        impl LtoRunner for ReverseLtoRunner {
            fn par_map<T: Send, F>(
                &self,
                count: usize,
                out_alloc: SharedAlloc<'static>,
                f: F,
            ) -> Result<Vec<T, SharedAlloc<'static>>, SimplifyError>
            where
                F: Fn(usize, Alloc<'_>) -> T + Sync,
            {
                let mut slots: Vec<Option<T>, SharedAlloc<'static>> = Vec::with_capacity_in(count, out_alloc);
                for _ in 0..count {
                    slots.push(None);
                }
                let scratch = blaze_own::testing::heap().alloc();
                for idx in (0..count).rev() {
                    slots[idx] = Some(f(idx, scratch));
                }
                let mut out = Vec::with_capacity_in(count, out_alloc);
                for s in slots {
                    out.push(s.expect("slot filled"));
                }
                Ok(out)
            }
        }

        let mut walk = Walk::new_in(alloc);
        let r0 = walk.root::<()>((ItemKey(500), b"fn_small"), 16).unwrap();
        let r1 = walk.root::<()>((ItemKey(501), b"fn_mid_b"), 16).unwrap();
        let r2 = walk.root::<()>((ItemKey(502), b"fn_giant"), 16).unwrap();
        let r3 = walk.root::<()>((ItemKey(503), b"fn_mid_a"), 16).unwrap();
        let rows = [r0, r1, r2, r3];

        struct ChainBuilder<'a> {
            add_counts: [usize; 4],
            build_chain: &'a dyn Fn(usize) -> blaze_lir::Func<SharedAlloc<'static>>,
        }
        impl ExportLirBuilder for ChainBuilder<'_> {
            fn build_lir_batch(
                &mut self,
                rows: &[usize],
                _machine: Machine,
                shared: SharedAlloc<'static>,
                _alloc: Alloc<'_>,
            ) -> Result<Vec<(BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>), SharedAlloc<'static>>, ExportLtoError> {
                let mut out = Vec::with_capacity_in(rows.len(), shared);
                for &r in rows {
                    let func = (self.build_chain)(self.add_counts[r]);
                    out.push((
                        BuiltLir {
                            func,
                            funcs: Vec::new_in(shared),
                            statics: Vec::new_in(shared),
                            c_statics: Vec::new_in(shared),
                            vtables: Vec::new_in(shared),
                            vtable_data: Vec::new_in(shared),
                            tls: Vec::new_in(shared),
                            traps: Vec::new_in(shared),
                            c_text: Vec::new_in(shared),
                        },
                        Vec::new_in(shared),
                    ));
                }
                Ok(out)
            }
            fn prepare_routines(&self) -> Result<Option<BoundRef<'_>>, CodeRecordError> {
                Ok(None)
            }
        }

        let mut opts = ExportLtoOpts::for_export(blaze_emit::Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs });
        opts.machine = arm64_machine();
        let mut b_seq = ChainBuilder { add_counts, build_chain: &build_chain_func };
        let mut b_rev = ChainBuilder { add_counts, build_chain: &build_chain_func };
        struct NoExportLtoCache;
        impl ExportLtoCache for NoExportLtoCache {}
        let no_cache = NoExportLtoCache;

        let out_seq = optimize_export_all_par_with_calls(
            &walk,
            &rows,
            |_| true,
            |_| false,
            |_| true,
            |_, _, out| out.clear(),
            &mut b_seq,
            opts,
            shared,
            alloc,
            &SequentialLtoRunner,
            &no_cache,
        )
        .expect("seq LTO");
        let out_rev = optimize_export_all_par_with_calls(
            &walk,
            &rows,
            |_| true,
            |_| false,
            |_| true,
            |_, _, out| out.clear(),
            &mut b_rev,
            opts,
            shared,
            alloc,
            &ReverseLtoRunner,
            &no_cache,
        )
        .expect("rev LTO");

        assert_eq!(out_seq.optimized_bodies, 4);
        assert_eq!(out_seq.optimized_bodies, out_rev.optimized_bodies);
        assert_eq!(out_seq.total_inlined, out_rev.total_inlined);
        assert_eq!(out_seq.profile_digest, out_rev.profile_digest);
        assert_eq!(out_seq.hot_symbols.as_slice(), out_rev.hot_symbols.as_slice());
        assert_eq!(out_seq.rows.len(), out_rev.rows.len());
        for (a, b) in out_seq.rows.iter().zip(out_rev.rows.iter()) {
            match (a, b) {
                (LtoRowResult::Inline(ba), LtoRowResult::Inline(bb)) => {
                    assert_eq!(ba.row, bb.row);
                    assert_eq!(ba.symbol, bb.symbol);
                    assert_eq!(ba.record.as_slice(), bb.record.as_slice(), "emitted CodeRecord must be bit-identical");
                }
                _ => panic!("expected Inline results with NoExportLtoCache"),
            }
        }
    }

    #[test]
    fn tier_policy_isolates_scc_cache_keys_rule_21() {
        let alloc = blaze_own::testing::heap().alloc();
        let syms = [Symbol([0x11; 32]), Symbol([0x22; 32])];
        let adj_offsets = [0u32, 1, 1];
        let adj = [1u32];
        let sccs = tarjan_sccs(2, &adj_offsets, &adj, alloc);
        let mut node_scc = [0u32; 2];
        for scc_idx in 0..sccs.len() {
            for &n in sccs.component(scc_idx) {
                node_scc[n as usize] = scc_idx as u32;
            }
        }
        with_brand(|brand| {
        let balloc = BrandedAlloc::new(alloc, brand);
        let mut nodes = LinearGuard::new(
            NodeTable::with_capacity_in(&balloc, 2),
            move |t| t.free(&balloc),
        );
        for i in 0..2 {
            let mut flags = NodeFlags::EMPTY;
            flags.set(NodeFlags::WORKSPACE);
            flags.set(NodeFlags::EXTERNAL_REF);
            nodes.push(&balloc, NodeRow {
                symbol: syms[i],
                lir_key: Some([0xA0 + i as u8; 32]),
                clobbers: CallClobbers::C_ABI_ARM64,
                scc: node_scc[i],
                remaining_callers: 0,
                flags,
            });
        }
        let prod = Some([0x33; 32]);
        let mut opts_pgo_gated =
            ExportLtoOpts::for_export(blaze_emit::Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs });
        opts_pgo_gated.machine = arm64_machine();
        assert_eq!(opts_pgo_gated.tier_policy, AotTierPolicy::pgo_gated_default());

        let mut opts_opt_all = opts_pgo_gated;
        opts_opt_all.tier_policy = AotTierPolicy::OptAll;

        let mut opts_static_loops = opts_pgo_gated;
        opts_static_loops.tier_policy = AotTierPolicy::PgoGated {
            min_pgo_weight: 100,
            promote_unprofiled_loops: true,
            without_pgo: NoPgoBehavior::StaticLoopsOnly,
        };

        let mut opts_fast_only = opts_pgo_gated;
        opts_fast_only.tier_policy = AotTierPolicy::PgoGated {
            min_pgo_weight: 100,
            promote_unprofiled_loops: false,
            without_pgo: NoPgoBehavior::FastOnly,
        };

        let dummy_pgo = [1u8];
        let mut opts_with_pgo_flag = opts_pgo_gated;
        opts_with_pgo_flag.pgo_bytes = Some(&dummy_pgo);

        let mut opts_pgo_higher_thresh = opts_with_pgo_flag;
        opts_pgo_higher_thresh.tier_policy = AotTierPolicy::PgoGated {
            min_pgo_weight: 250,
            promote_unprofiled_loops: true,
            without_pgo: NoPgoBehavior::OptAll,
        };

        let mut opts_pgo_no_unprof_loops = opts_with_pgo_flag;
        opts_pgo_no_unprof_loops.tier_policy = AotTierPolicy::PgoGated {
            min_pgo_weight: 100,
            promote_unprofiled_loops: false,
            without_pgo: NoPgoBehavior::OptAll,
        };

        let mut opts_opt_all_with_pgo = opts_opt_all;
        opts_opt_all_with_pgo.pgo_bytes = Some(&dummy_pgo);

        let k_gated = compute_scc_lto_keys(&nodes, &adj_offsets, &adj, &sccs, prod, &opts_pgo_gated, None, None, alloc);
        let k_opt_all = compute_scc_lto_keys(&nodes, &adj_offsets, &adj, &sccs, prod, &opts_opt_all, None, None, alloc);
        let k_static_loops = compute_scc_lto_keys(&nodes, &adj_offsets, &adj, &sccs, prod, &opts_static_loops, None, None, alloc);
        let k_fast_only = compute_scc_lto_keys(&nodes, &adj_offsets, &adj, &sccs, prod, &opts_fast_only, None, None, alloc);
        let k_pgo_flag = compute_scc_lto_keys(&nodes, &adj_offsets, &adj, &sccs, prod, &opts_with_pgo_flag, None, None, alloc);
        let k_pgo_thresh = compute_scc_lto_keys(&nodes, &adj_offsets, &adj, &sccs, prod, &opts_pgo_higher_thresh, None, None, alloc);
        let k_pgo_no_loops = compute_scc_lto_keys(&nodes, &adj_offsets, &adj, &sccs, prod, &opts_pgo_no_unprof_loops, None, None, alloc);
        let k_opt_all_pgo = compute_scc_lto_keys(&nodes, &adj_offsets, &adj, &sccs, prod, &opts_opt_all_with_pgo, None, None, alloc);

        for idx in 0..2 {
            assert_eq!(
                k_gated[idx], k_opt_all[idx],
                "unprofiled pgo_gated_default (NoPgoBehavior::OptAll) canonicalizes to OptAll and shares SCC keys"
            );
            assert_ne!(k_gated[idx], k_static_loops[idx], "NoPgoBehavior::StaticLoopsOnly must isolate SCC key (Rule 21)");
            assert_ne!(k_gated[idx], k_fast_only[idx], "NoPgoBehavior::FastOnly must isolate SCC key (Rule 21)");
            assert_ne!(k_static_loops[idx], k_fast_only[idx], "distinct NoPgoBehavior variants must isolate SCC key");
            assert_ne!(k_gated[idx], k_pgo_flag[idx], "pgo_bytes presence bit must isolate SCC key");
            assert_ne!(k_pgo_flag[idx], k_opt_all_pgo[idx], "PgoGated vs OptAll with PGO must isolate SCC key (Rule 21)");
            assert_ne!(k_pgo_flag[idx], k_pgo_thresh[idx], "min_pgo_weight change must invalidate SCC key");
            assert_ne!(k_pgo_flag[idx], k_pgo_no_loops[idx], "promote_unprofiled_loops change must invalidate SCC key");
        }
        });
    }

    #[test]
    fn pgo_gated_classifies_cold_vs_hot_and_skips_cold_inlining_while_inlining_into_hot() {
        use blaze_lir::lto::SequentialLtoRunner;

        let shared = blaze_own::testing::heap().shared();
        let alloc = blaze_own::testing::heap().alloc();

        let build_straight_fn = |attrs: FnAttrs| -> blaze_lir::Func<SharedAlloc<'static>> {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            b.set_attrs(attrs);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let k = b.iconst(Ty::I64, 7);
            let y = b.binary(Op::Add, Flags::NONE, x, k);
            b.ret(&[y]);
            b.finish_checked().expect("valid straight-line fn")
        };

        let build_loop_caller_fn = |callee_sym: Symbol, callee_item: ItemKey, callee_name: &[u8]| -> (BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>) {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let fref = b.reference(RefKind::Func, 0);

            let entry = b.create_block(BlockKind::Normal);
            let header = b.create_block(BlockKind::Normal);
            let body = b.create_block(BlockKind::Normal);
            let exit = b.create_block(BlockKind::Normal);

            b.begin(entry);
            let n = b.param(Ty::I64);
            let zero = b.iconst(Ty::I64, 0);
            b.jump((header, &[zero, zero]));

            b.begin(header);
            let i = b.param(Ty::I64);
            let acc = b.param(Ty::I64);
            let cond = b.icmp(blaze_lir::IntCond::Ult, i, n);
            b.br(Flags::NONE, cond, (body, &[]), (exit, &[acc]));

            b.begin(body);
            let step = b.call(Flags::NONE, fref, sig, &[acc]);
            let one = b.iconst(Ty::I64, 1);
            let next_i = b.binary(Op::Add, Flags::NONE, i, one);
            b.jump((header, &[next_i, step]));

            b.begin(exit);
            let res = b.param(Ty::I64);
            b.ret(&[res]);

            let func = b.finish_checked().expect("valid loop caller");
            let mut funcs = Vec::new_in(shared);
            funcs.push(BuiltCallee::Symbol(callee_sym));
            let mut cname = Vec::new_in(shared);
            cname.extend_from_slice(callee_name);
            let mut decl = Vec::new_in(shared);
            decl.push((callee_item, cname));
            (
                BuiltLir {
                    func,
                    funcs,
                    statics: Vec::new_in(shared),
                    c_statics: Vec::new_in(shared),
                    vtables: Vec::new_in(shared),
                    vtable_data: Vec::new_in(shared),
                    tls: Vec::new_in(shared),
                    traps: Vec::new_in(shared),
                    c_text: Vec::new_in(shared),
                },
                decl,
            )
        };

        let build_straight_caller_fn = |callee_sym: Symbol, callee_item: ItemKey, callee_name: &[u8]| -> (BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>) {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let fref = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let y = b.call(Flags::NONE, fref, sig, &[x]);
            b.ret(&[y]);
            let func = b.finish_checked().expect("valid straight caller");
            let mut funcs = Vec::new_in(shared);
            funcs.push(BuiltCallee::Symbol(callee_sym));
            let mut cname = Vec::new_in(shared);
            cname.extend_from_slice(callee_name);
            let mut decl = Vec::new_in(shared);
            decl.push((callee_item, cname));
            (
                BuiltLir {
                    func,
                    funcs,
                    statics: Vec::new_in(shared),
                    c_statics: Vec::new_in(shared),
                    vtables: Vec::new_in(shared),
                    vtable_data: Vec::new_in(shared),
                    tls: Vec::new_in(shared),
                    traps: Vec::new_in(shared),
                    c_text: Vec::new_in(shared),
                },
                decl,
            )
        };

        // 1. Direct unit checks on `classify_body_hot_opt`.
        let normal_fn = build_straight_fn(FnAttrs(0));
        let always_fn = build_straight_fn(FnAttrs(0).with_inline(Inline::Always));
        let cold_fn = build_straight_fn(FnAttrs(FnAttrs::COLD));
        let noreturn_fn = build_straight_fn(FnAttrs(FnAttrs::NORETURN));
        let no_loop = LoopHeat { max_depth: 0, loop_blocks: 0 };
        let with_loop = LoopHeat { max_depth: 1, loop_blocks: 2 };
        let default_gated = AotTierPolicy::pgo_gated_default();
        let static_loops_gated = AotTierPolicy::PgoGated {
            min_pgo_weight: 100,
            promote_unprofiled_loops: true,
            without_pgo: NoPgoBehavior::StaticLoopsOnly,
        };
        let fast_only_gated = AotTierPolicy::PgoGated {
            min_pgo_weight: 100,
            promote_unprofiled_loops: false,
            without_pgo: NoPgoBehavior::FastOnly,
        };

        // Without PGO (`None`):
        // - Default (`NoPgoBehavior::OptAll`) promotes EVERY non-`#[cold]`, non-`#[noreturn]` body
        //   (straight-line, recursive, loop, `#[inline(always)]`) so unprofiled `--aot-experimental`
        //   never silently emits unoptimized `EmitProfile::Fast` code (Rule 3, Rule 16, Rule 23).
        // - Explicit `StaticLoopsOnly` keeps straight-line cold and promotes loops / `#[inline(always)]`.
        // - Explicit `FastOnly` keeps even loops cold without PGO.
        assert!(classify_body_hot_opt(normal_fn.view(), default_gated, None, no_loop));
        assert!(classify_body_hot_opt(normal_fn.view(), default_gated, None, with_loop));
        assert!(classify_body_hot_opt(always_fn.view(), default_gated, None, no_loop));
        assert!(!classify_body_hot_opt(cold_fn.view(), default_gated, None, with_loop));
        assert!(!classify_body_hot_opt(noreturn_fn.view(), default_gated, None, with_loop));
        assert!(!classify_body_hot_opt(normal_fn.view(), static_loops_gated, None, no_loop));
        assert!(classify_body_hot_opt(normal_fn.view(), static_loops_gated, None, with_loop));
        assert!(classify_body_hot_opt(always_fn.view(), static_loops_gated, None, no_loop));
        assert!(!classify_body_hot_opt(normal_fn.view(), fast_only_gated, None, with_loop));

        // With PGO (`Some(...)`): `pgo_w >= min_pgo_weight` promotes; `0 < pgo_w < min_pgo_weight`
        // stays cold (even with a loop); unprofiled/zero (`Some(0)`) promotes static loops and
        // `#[inline(always)]` when `promote_unprofiled_loops` is enabled, keeping unprofiled
        // straight-line cold.
        assert!(classify_body_hot_opt(normal_fn.view(), default_gated, Some(100), no_loop));
        assert!(!classify_body_hot_opt(normal_fn.view(), default_gated, Some(99), no_loop));
        assert!(!classify_body_hot_opt(normal_fn.view(), default_gated, Some(99), with_loop));
        assert!(classify_body_hot_opt(normal_fn.view(), default_gated, Some(0), with_loop));
        assert!(classify_body_hot_opt(always_fn.view(), default_gated, Some(0), no_loop));
        assert!(!classify_body_hot_opt(normal_fn.view(), default_gated, Some(0), no_loop));
        assert!(!classify_body_hot_opt(normal_fn.view(), fast_only_gated, Some(0), with_loop));

        // `#[cold]` and `#[noreturn]` always stay `false` even with PGO or `OptAll`.
        assert!(!classify_body_hot_opt(cold_fn.view(), default_gated, Some(1000), with_loop));
        assert!(!classify_body_hot_opt(noreturn_fn.view(), default_gated, Some(1000), with_loop));
        assert!(!classify_body_hot_opt(cold_fn.view(), AotTierPolicy::OptAll, Some(1000), with_loop));
        assert!(classify_body_hot_opt(normal_fn.view(), AotTierPolicy::OptAll, None, no_loop));

        // Medium leaf (> COLD_LEAF_INLINE_POLICY.max_callee_insts = 16 insts) to verify that
        // `ColdFast` inlines tiny `<= 16`-inst leaves (Bug 1B) without pulling in medium callees,
        // while hot/loop callers inline medium callees via opt ThinLTO (Bug 1A).
        let build_medium_leaf_fn = || -> blaze_lir::Func<SharedAlloc<'static>> {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let mut v = b.param(Ty::I64);
            for step in 1u128..=12 {
                let k = b.iconst(Ty::I64, step);
                v = b.binary(Op::Add, Flags::NONE, v, k);
            }
            b.ret(&[v]);
            b.finish_checked().expect("valid medium leaf fn")
        };

        // 2. End-to-end check through `optimize_export_all_par_with_calls`:
        //    - Partial PGO (`hot_caller` weight = 100; others unprofiled):
        //      * `hot_caller` (PGO-hot) inlines `medium_leaf` via ThinLTO.
        //      * `loop_caller` (unprofiled loop) promotes statically under partial PGO (Bug 1A)
        //        and inlines `medium_leaf`.
        //      * `cold_tiny_caller` (straight-line cold) runs `ColdFast` trivial leaf inlining
        //        and inlines `small_leaf` (<= 16 insts, Bug 1B).
        //      * `cold_med_caller` (straight-line cold) skips `medium_leaf` (> 16 insts, `inlined_bodies == 0`).
        //    - Zero-PGO (`pgo_bytes: None`) with `pgo_gated_default()` (`NoPgoBehavior::OptAll`):
        //      * ALL non-`#[cold]`, non-`#[noreturn]` callers (`hot_caller`, `cold_med_caller`,
        //        `loop_caller`, `cold_tiny_caller`) promote to full ThinLTO + `EmitProfile::Opt`
        //        and inline `medium_leaf` / `small_leaf` (Rule 23).
        //    - Explicit `NoPgoBehavior::StaticLoopsOnly`:
        //      * `loop_caller` promotes and inlines `medium_leaf`; `cold_tiny_caller` inlines
        //        tiny `small_leaf`; `cold_med_caller` skips `medium_leaf`.
        let mut walk = Walk::new_in(alloc);
        let r_hot = walk.root::<()>((ItemKey(600), b"hot_caller"), 16).unwrap();
        let r_cold_tiny = walk.root::<()>((ItemKey(601), b"cold_tiny_caller"), 16).unwrap();
        let r_cold_med = walk.root::<()>((ItemKey(602), b"cold_med_caller"), 16).unwrap();
        let r_loop = walk.root::<()>((ItemKey(603), b"loop_caller"), 16).unwrap();
        let r_small = walk.root::<()>((ItemKey(604), b"small_leaf"), 16).unwrap();
        let r_med = walk.root::<()>((ItemKey(605), b"medium_leaf"), 16).unwrap();
        let rows = [r_hot, r_cold_tiny, r_cold_med, r_loop, r_small, r_med];
        let sym_hot = walk.symbol(r_hot);
        let sym_small = walk.symbol(r_small);
        let sym_med = walk.symbol(r_med);

        struct TierBuilder<'a> {
            sym_small: Symbol,
            sym_med: Symbol,
            build_straight_caller: &'a dyn Fn(Symbol, ItemKey, &[u8]) -> (BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>),
            build_loop_caller: &'a dyn Fn(Symbol, ItemKey, &[u8]) -> (BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>),
            build_small_leaf: &'a dyn Fn(FnAttrs) -> blaze_lir::Func<SharedAlloc<'static>>,
            build_med_leaf: &'a dyn Fn() -> blaze_lir::Func<SharedAlloc<'static>>,
        }
        impl ExportLirBuilder for TierBuilder<'_> {
            fn build_lir_batch(
                &mut self,
                rows: &[usize],
                _machine: Machine,
                shared: SharedAlloc<'static>,
                _alloc: Alloc<'_>,
            ) -> Result<Vec<(BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>), SharedAlloc<'static>>, ExportLtoError> {
                let mut out = Vec::with_capacity_in(rows.len(), shared);
                for &r in rows {
                    let pair = match r {
                        0 | 2 => (self.build_straight_caller)(self.sym_med, ItemKey(605), b"medium_leaf"),
                        1 => (self.build_straight_caller)(self.sym_small, ItemKey(604), b"small_leaf"),
                        3 => (self.build_loop_caller)(self.sym_med, ItemKey(605), b"medium_leaf"),
                        4 => (
                            BuiltLir {
                                func: (self.build_small_leaf)(FnAttrs(0)),
                                funcs: Vec::new_in(shared),
                                statics: Vec::new_in(shared),
                                c_statics: Vec::new_in(shared),
                                vtables: Vec::new_in(shared),
                                vtable_data: Vec::new_in(shared),
                                tls: Vec::new_in(shared),
                                traps: Vec::new_in(shared),
                                c_text: Vec::new_in(shared),
                            },
                            Vec::new_in(shared),
                        ),
                        _ => (
                            BuiltLir {
                                func: (self.build_med_leaf)(),
                                funcs: Vec::new_in(shared),
                                statics: Vec::new_in(shared),
                                c_statics: Vec::new_in(shared),
                                vtables: Vec::new_in(shared),
                                vtable_data: Vec::new_in(shared),
                                tls: Vec::new_in(shared),
                                traps: Vec::new_in(shared),
                                c_text: Vec::new_in(shared),
                            },
                            Vec::new_in(shared),
                        ),
                    };
                    out.push(pair);
                }
                Ok(out)
            }
            fn prepare_routines(&self) -> Result<Option<BoundRef<'_>>, CodeRecordError> {
                Ok(None)
            }
        }

        let direct_calls = |row: usize, node_by_sym: &SymIndexMap, out: &mut AVec<'_, u32>| {
            let target = if row == r_cold_tiny {
                Some(sym_small)
            } else if row == r_hot || row == r_cold_med || row == r_loop {
                Some(sym_med)
            } else {
                None
            };
            if let Some(sym) = target
                && let Some(&idx) = node_by_sym.get(&sym.0)
                && let Ok(u) = u32::try_from(idx)
            {
                out.push(u);
            }
        };
        let row_inlined = |results: &[LtoRowResult], target_row: usize| -> Option<usize> {
            results.iter().find_map(|r| match r {
                LtoRowResult::Cached { row, inlined_bodies, .. } if *row == target_row => Some(*inlined_bodies),
                LtoRowResult::Inline(b) if b.row == target_row => Some(b.inlined_bodies),
                _ => None,
            })
        };

        // Case A: Partial PGO (`hot_caller` weight = 100; all others unprofiled).
        let pgo_table = PgoSiteTable::new_in(&[], &[BodyWeight { body: BodyId(sym_hot.0), weight: 100 }], 1, shared);
        let pgo_bytes = pgo_table.encode(shared);
        let mut opts_pgo = ExportLtoOpts::for_export(blaze_emit::Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs });
        opts_pgo.machine = arm64_machine();
        opts_pgo.pgo_bytes = Some(pgo_bytes.as_slice());

        let mut builder_a = TierBuilder {
            sym_small,
            sym_med,
            build_straight_caller: &build_straight_caller_fn,
            build_loop_caller: &build_loop_caller_fn,
            build_small_leaf: &build_straight_fn,
            build_med_leaf: &build_medium_leaf_fn,
        };
        struct NoExportLtoCache;
        impl ExportLtoCache for NoExportLtoCache {}
        let no_cache = NoExportLtoCache;
        let out_pgo = optimize_export_all_par_with_calls(
            &walk,
            &rows,
            |_| true,
            |_| false,
            |_| true,
            direct_calls,
            &mut builder_a,
            opts_pgo,
            shared,
            alloc,
            &SequentialLtoRunner,
            &no_cache,
        )
        .expect("PgoGated with partial PGO must succeed");
        assert_eq!(out_pgo.optimized_bodies, 6);
        assert!(
            row_inlined(out_pgo.rows.as_slice(), r_hot).unwrap_or(0) >= 1,
            "PGO-hot caller must inline medium_leaf via frontier"
        );
        assert!(
            row_inlined(out_pgo.rows.as_slice(), r_loop).unwrap_or(0) >= 1,
            "unprofiled loop caller must statically promote under partial PGO (Bug 1A) and inline medium_leaf"
        );
        assert!(
            row_inlined(out_pgo.rows.as_slice(), r_cold_tiny).unwrap_or(0) >= 1,
            "cold straight-line caller must inline tiny <=16-inst small_leaf via ColdFast leaf pass (Bug 1B)"
        );
        assert_eq!(
            row_inlined(out_pgo.rows.as_slice(), r_cold_med),
            Some(0),
            "cold straight-line caller must not inline >16-inst medium_leaf"
        );

        // Case B: Zero-PGO (`pgo_bytes: None`) with default `AotTierPolicy::pgo_gated_default()`.
        // MUST optimize EVERY non-`#[cold]`, non-`#[noreturn]` caller (including straight-line
        // `hot_caller` and `cold_med_caller`) via full ThinLTO + `EmitProfile::Opt`, inlining
        // `medium_leaf` (> 16 insts) instead of silently falling back to `ColdFast` (Rule 23).
        let mut opts_no_pgo = ExportLtoOpts::for_export(blaze_emit::Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs });
        opts_no_pgo.machine = arm64_machine();
        let mut builder_b = TierBuilder {
            sym_small,
            sym_med,
            build_straight_caller: &build_straight_caller_fn,
            build_loop_caller: &build_loop_caller_fn,
            build_small_leaf: &build_straight_fn,
            build_med_leaf: &build_medium_leaf_fn,
        };
        let out_no_pgo = optimize_export_all_par_with_calls(
            &walk,
            &rows,
            |_| true,
            |_| false,
            |_| true,
            direct_calls,
            &mut builder_b,
            opts_no_pgo,
            shared,
            alloc,
            &SequentialLtoRunner,
            &no_cache,
        )
        .expect("default --aot-experimental without PGO must succeed");
        assert_eq!(out_no_pgo.optimized_bodies, 6);
        assert!(
            row_inlined(out_no_pgo.rows.as_slice(), r_loop).unwrap_or(0) >= 1,
            "zero-PGO loop caller must inline medium_leaf via full ThinLTO"
        );
        assert!(
            row_inlined(out_no_pgo.rows.as_slice(), r_cold_tiny).unwrap_or(0) >= 1,
            "zero-PGO straight-line caller must inline small_leaf via full ThinLTO"
        );
        assert!(
            row_inlined(out_no_pgo.rows.as_slice(), r_cold_med).unwrap_or(0) >= 1,
            "zero-PGO straight-line caller MUST NOT fall back to ColdFast — must inline >16-inst medium_leaf (Rule 23)"
        );
        assert!(
            row_inlined(out_no_pgo.rows.as_slice(), r_hot).unwrap_or(0) >= 1,
            "zero-PGO straight-line caller MUST promote to full ThinLTO + EmitProfile::Opt (Rule 23)"
        );

        // Case C: Explicit `NoPgoBehavior::StaticLoopsOnly` opt-in preserves loop-only static gating.
        let mut opts_static_only = opts_no_pgo;
        opts_static_only.tier_policy = AotTierPolicy::PgoGated {
            min_pgo_weight: 100,
            promote_unprofiled_loops: true,
            without_pgo: NoPgoBehavior::StaticLoopsOnly,
        };
        let mut builder_c = TierBuilder {
            sym_small,
            sym_med,
            build_straight_caller: &build_straight_caller_fn,
            build_loop_caller: &build_loop_caller_fn,
            build_small_leaf: &build_straight_fn,
            build_med_leaf: &build_medium_leaf_fn,
        };
        let out_static_only = optimize_export_all_par_with_calls(
            &walk,
            &rows,
            |_| true,
            |_| false,
            |_| true,
            direct_calls,
            &mut builder_c,
            opts_static_only,
            shared,
            alloc,
            &SequentialLtoRunner,
            &no_cache,
        )
        .expect("explicit StaticLoopsOnly without PGO must succeed");
        assert_eq!(out_static_only.optimized_bodies, 6);
        assert!(
            row_inlined(out_static_only.rows.as_slice(), r_loop).unwrap_or(0) >= 1,
            "StaticLoopsOnly loop caller must promote and inline medium_leaf"
        );
        assert!(
            row_inlined(out_static_only.rows.as_slice(), r_cold_tiny).unwrap_or(0) >= 1,
            "StaticLoopsOnly straight-line caller must inline tiny <=16-inst small_leaf"
        );
        assert_eq!(
            row_inlined(out_static_only.rows.as_slice(), r_cold_med),
            Some(0),
            "StaticLoopsOnly straight-line caller must skip >16-inst medium_leaf"
        );
    }

    #[test]
    fn unkeyed_lir_hits_cache_and_missing_built_lir_fails_without_fallback() {
        use blaze_lir::lto::SequentialLtoRunner;

        let shared = blaze_own::testing::heap().shared();
        let alloc = blaze_own::testing::heap().alloc();

        let mut walk = Walk::new_in(alloc);
        let r0 = walk.root::<()>((ItemKey(700), b"unkeyed_fn"), 16).unwrap();
        let r1 = walk.root::<()>((ItemKey(701), b"missing_fn"), 16).unwrap();
        let sym0 = walk.symbol(r0);
        let sym1 = walk.symbol(r1);

        // Build a valid encoded `BLZLIR02` payload for `r0`.
        let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        b.ret(&[x]);
        let func = b.finish_checked().expect("valid func");
        let built = BuiltLir {
            func,
            funcs: Vec::new_in(shared),
            statics: Vec::new_in(shared),
            c_statics: Vec::new_in(shared),
            vtables: Vec::new_in(shared),
            vtable_data: Vec::new_in(shared),
            tls: Vec::new_in(shared),
            traps: Vec::new_in(shared),
            c_text: Vec::new_in(shared),
        };
        let encoded_r0 = encode_built_lir(&built, &[], shared).expect("encode BLZLIR02");

        struct NoFallbackTestBuilder<'w> {
            walk: &'w Walk<'w>,
            calls: usize,
        }
        impl ExportLirBuilder for NoFallbackTestBuilder<'_> {
            fn build_lir_batch(
                &mut self,
                rows: &[usize],
                _machine: Machine,
                _shared: SharedAlloc<'static>,
                _alloc: Alloc<'_>,
            ) -> Result<
                Vec<(BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>), SharedAlloc<'static>>,
                ExportLtoError,
            > {
                self.calls += 1;
                let symbol = rows.first().map_or([0u8; 32], |&r| self.walk.symbol(r).0);
                Err(ExportLtoError::MissingBuiltLir { symbol })
            }
            fn prepare_routines(&self) -> Result<Option<BoundRef<'_>>, CodeRecordError> {
                Ok(None)
            }
        }

        struct UnkeyedOnlyCache<'a> {
            row0_lir: &'a [u8],
        }
        impl ExportLtoCache for UnkeyedOnlyCache<'_> {
            fn unkeyed_lir(&self, row: usize) -> Option<&[u8]> {
                if row == 0 { Some(self.row0_lir) } else { None }
            }
        }

        let mut opts = ExportLtoOpts::for_export(blaze_emit::Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs });
        opts.machine = arm64_machine();
        let cache = UnkeyedOnlyCache { row0_lir: encoded_r0.as_slice() };

        // 1. Unkeyed row served via `ExportLtoCache::unkeyed_lir` succeeds with 0 builder calls.
        let mut builder_ok = NoFallbackTestBuilder { walk: &walk, calls: 0 };
        let ok_out = optimize_export_all_par_with_calls(
            &walk,
            &[r0],
            |_| true,
            |_| false,
            |_| true,
            |_, _, out| out.clear(),
            &mut builder_ok,
            opts,
            shared,
            alloc,
            &SequentialLtoRunner,
            &cache,
        )
        .expect("unkeyed_lir hit must succeed without calling ExportLirBuilder");
        assert_eq!(builder_ok.calls, 0);
        assert_eq!(ok_out.optimized_bodies, 1);
        assert_eq!(ok_out.times.lir_hits, 1);
        assert_eq!(ok_out.times.lir_misses, 0);
        assert!(matches!(ok_out.rows.first(), Some(LtoRowResult::Inline(b)) if b.symbol == sym0));

        // 2. Missing `BLZLIR02` triggers `NoFallbackTestBuilder` -> `ExportLtoError::MissingBuiltLir` (Rule 3).
        let mut builder_miss = NoFallbackTestBuilder { walk: &walk, calls: 0 };
        let miss_res = optimize_export_all_par_with_calls(
            &walk,
            &[r1],
            |_| true,
            |_| false,
            |_| true,
            |_, _, out| out.clear(),
            &mut builder_miss,
            opts,
            shared,
            alloc,
            &SequentialLtoRunner,
            &cache,
        );
        assert_eq!(builder_miss.calls, 1);
        match miss_res {
            Err(ExportLtoError::MissingBuiltLir { symbol }) => assert_eq!(symbol, sym1.0),
            Ok(_) => panic!("expected MissingBuiltLir error, got Ok"),
            Err(other) => panic!("expected MissingBuiltLir, got {other}"),
        }
    }

    #[test]
    fn kahn_priority_ranks_critical_chain_first_and_clobber_patch_round_trips() {
        let shared = blaze_own::testing::heap().shared();

        // Critical-path height strictly dominates degree/size so deep chains advance alongside
        // wide shallow leaf bulk instead of tailing on 1 worker.
        let deep_leaf = scc_kahn_priority(40, 2, 1);
        let wide_shallow = scc_kahn_priority(1, 500, 100);
        let same_height_heavier = scc_kahn_priority(40, 12, 1);
        assert!(deep_leaf > wide_shallow);
        assert!(same_height_heavier > deep_leaf);

        // Verify `patch_lto_scc_clobbers` patches bytes 9..17 identically to fresh encoding.
        let heat = BodyHeat {
            symbol: Symbol([9u8; 32]),
            is_seed: true,
            eligible: true,
            can_receive_caller_bonus: false,
            is_hot_leaf: true,
            has_own_heat: true,
            own_score: 42,
        };
        let orig_clob = CallClobbers { clobbered: RegSet(0x0000_0000_0000_00ff) };
        let union_clob = CallClobbers { clobbered: RegSet(0x00ff_0000_000f_00ff) };
        let mut encoded = encode_lto_scc_optimized(
            orig_clob,
            2,
            heat,
            100,
            b"rec-bytes",
            &[],
            &[],
            &[],
            &[],
            &[],
            &[],
            None,
            shared,
        )
        .expect("encode BLZOLT01");
        patch_lto_scc_clobbers(encoded.as_mut_slice(), union_clob);
        let decoded = decode_lto_scc_header(encoded.as_slice()).expect("decode patched BLZOLT01");
        assert_eq!(decoded.clobbers, union_clob);
        assert_eq!(decoded.inlined_bodies, 2);
        assert_eq!(decoded.record, b"rec-bytes");
    }

    #[test]
    fn extract_direct_calls_reads_bzcode10_arm64_and_x86_64_ignoring_func_addr() {
        use blaze_tier::record::{Emitted, Reloc, seal};

        let shared = blaze_own::testing::heap().shared();
        let alloc = blaze_own::testing::heap().alloc();

        struct AllInstanceDeclares;
        impl TierDeclares for AllInstanceDeclares {
            fn declared(&self, t: CodeTarget) -> Option<TierDeclare<'_>> {
                match t.space {
                    Space::Func => Some(TierDeclare { kind: TierDeclaredKind::Instance, item: 1, name: b"fn" }),
                    Space::Static => Some(TierDeclare { kind: TierDeclaredKind::Static, item: 1, name: &[] }),
                    Space::Vtable => Some(TierDeclare { kind: TierDeclaredKind::Vtable, item: 1, name: b"vt" }),
                    Space::Tls => Some(TierDeclare { kind: TierDeclaredKind::ThreadLocal, item: 1, name: &[] }),
                    Space::Outside | Space::WeakOutside => None,
                }
            }
        }

        let s_direct = Symbol::of_name("direct_callee");
        let s_tail = Symbol::of_name("tail_callee");
        let s_got_call = Symbol::of_name("got_call_callee");
        let s_func_addr = Symbol::of_name("addr_only_callee");

        let mut node_by_sym: Map<[u8; 32], usize, FixedState, SharedAlloc<'static>> =
            Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: Some(8) });
        node_by_sym.insert(s_direct.0, 1);
        node_by_sym.insert(s_tail.0, 2);
        node_by_sym.insert(s_got_call.0, 3);
        node_by_sym.insert(s_func_addr.0, 4);

        // 1. x86-64 `bzcode10`: `call rel32` (Pc32), `jmp rel32` (Pc32), `call [rip+disp32]` (GotPc32),
        //    and `mov rax, [rip+disp32]` (GotPc32 FuncAddr, must be ignored).
        let mut x64_e = Emitted::new_in(alloc);
        x64_e.targets.push(CodeTarget { space: Space::Func, symbol: s_direct });
        x64_e.targets.push(CodeTarget { space: Space::Func, symbol: s_tail });
        x64_e.targets.push(CodeTarget { space: Space::Func, symbol: s_got_call });
        x64_e.targets.push(CodeTarget { space: Space::Func, symbol: s_func_addr });

        x64_e.code.push(0xe8);
        let at_call = u32::try_from(x64_e.code.len()).unwrap();
        x64_e.code.extend_from_slice(&0i32.to_le_bytes());
        x64_e.relocs.push(Reloc { at: at_call, in_relro: false, kind: RelocKind::Pc32, target: 0, addend: -4 });

        x64_e.code.extend_from_slice(&[0xff, 0x15]);
        let at_got = u32::try_from(x64_e.code.len()).unwrap();
        x64_e.code.extend_from_slice(&0i32.to_le_bytes());
        x64_e.relocs.push(Reloc { at: at_got, in_relro: false, kind: RelocKind::GotPc32, target: 2, addend: -4 });

        x64_e.code.extend_from_slice(&[0x48, 0x8b, 0x05]);
        let at_addr = u32::try_from(x64_e.code.len()).unwrap();
        x64_e.code.extend_from_slice(&0i32.to_le_bytes());
        x64_e.relocs.push(Reloc { at: at_addr, in_relro: false, kind: RelocKind::GotPc32, target: 3, addend: -4 });

        x64_e.code.push(0xe9);
        let at_jmp = u32::try_from(x64_e.code.len()).unwrap();
        x64_e.code.extend_from_slice(&0i32.to_le_bytes());
        x64_e.relocs.push(Reloc { at: at_jmp, in_relro: false, kind: RelocKind::Pc32, target: 1, addend: -4 });

        declare_bzcode10(&mut x64_e, &AllInstanceDeclares).expect("declare x64");
        let mut x64_bytes = Vec::new_in(alloc);
        encode_bzcode10(&seal_x86_64(x64_e).expect("seal x64"), &mut x64_bytes);

        let mut out = Vec::new_in(alloc);
        extract_direct_calls(x64_bytes.as_slice(), Arch::X86_64, &node_by_sym, &mut out);
        assert_eq!(out.as_slice(), &[1, 2, 3], "x86-64 direct calls & tail jmps found; FuncAddr excluded");

        // 2. ARM64 `bzcode10`: `Branch26` (`bl`) + `GotPage21`/`GotPageOff12` + `br x16` (tail) +
        //    `GotPage21`/`GotPageOff12` + `nop` (`FuncAddr`, must be ignored).
        let mut a64_e = Emitted::new_in(alloc);
        a64_e.targets.push(CodeTarget { space: Space::Func, symbol: s_direct });
        a64_e.targets.push(CodeTarget { space: Space::Func, symbol: s_tail });
        a64_e.targets.push(CodeTarget { space: Space::Func, symbol: s_func_addr });

        // `bl #0` (Branch26)
        a64_e.code.extend_from_slice(&0x9400_0000u32.to_le_bytes());
        a64_e.relocs.push(Reloc { at: 0, in_relro: false, kind: RelocKind::Branch26, target: 0, addend: 0 });
        // `adrp x16; ldr x16; nop` (FuncAddr - ignored)
        let addr_at = u32::try_from(a64_e.code.len()).unwrap();
        a64_e.code.extend_from_slice(&0x9000_0010u32.to_le_bytes());
        a64_e.code.extend_from_slice(&0xF940_0210u32.to_le_bytes());
        a64_e.code.extend_from_slice(&0xD503_201Fu32.to_le_bytes());
        a64_e.relocs.push(Reloc { at: addr_at, in_relro: false, kind: RelocKind::GotPage21, target: 2, addend: 0 });
        a64_e.relocs.push(Reloc { at: addr_at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: 2, addend: 0 });
        // `adrp x16; ldr x16; br x16` (tail call)
        let tail_at = u32::try_from(a64_e.code.len()).unwrap();
        a64_e.code.extend_from_slice(&0x9000_0010u32.to_le_bytes());
        a64_e.code.extend_from_slice(&0xF940_0210u32.to_le_bytes());
        a64_e.code.extend_from_slice(&blaze_code::a64::BR_X16.to_le_bytes());
        a64_e.relocs.push(Reloc { at: tail_at, in_relro: false, kind: RelocKind::GotPage21, target: 1, addend: 0 });
        a64_e.relocs.push(Reloc { at: tail_at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: 1, addend: 0 });

        declare_bzcode10(&mut a64_e, &AllInstanceDeclares).expect("declare a64");
        let mut a64_bytes = Vec::new_in(alloc);
        encode_bzcode10(&seal(a64_e).expect("seal a64"), &mut a64_bytes);

        extract_direct_calls(a64_bytes.as_slice(), Arch::Arm64, &node_by_sym, &mut out);
        assert_eq!(out.as_slice(), &[1, 2], "ARM64 Branch26 & br x16 tail found; FuncAddr excluded");
    }

    #[test]
    fn optimize_export_all_emits_x86_64_bzcode10_direct_bl_records() {
        use blaze_lir::lto::SequentialLtoRunner;

        let shared = blaze_own::testing::heap().shared();
        let alloc = blaze_own::testing::heap().alloc();

        let mut walk = Walk::new_in(alloc);
        let r0 = walk.root::<()>((ItemKey(800), b"x64_main"), 16).unwrap();
        let sym0 = walk.symbol(r0);

        // `extern "C" fn x64_main(x: i32) -> i32 { exit(x); x }` calling external C `exit` via `Pc32`.
        let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
        let exit_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[]);
        b.set_signature(sig);
        let ref_exit = b.reference(RefKind::Func, 0);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I32);
        let _ = b.call(Flags::NONE, ref_exit, exit_sig, &[x]);
        b.ret(&[x]);
        let func = b.finish_checked().expect("valid x64 func");

        let mut c_text: Vec<u8, SharedAlloc<'static>> = Vec::new_in(shared);
        c_text.extend_from_slice(b"exit");
        let mut funcs: Vec<BuiltCallee, SharedAlloc<'static>> = Vec::new_in(shared);
        funcs.push(BuiltCallee::C { start: 0, len: 4 });
        let built = BuiltLir {
            func,
            funcs,
            statics: Vec::new_in(shared),
            c_statics: Vec::new_in(shared),
            vtables: Vec::new_in(shared),
            vtable_data: Vec::new_in(shared),
            tls: Vec::new_in(shared),
            traps: Vec::new_in(shared),
            c_text,
        };
        let encoded_r0 = encode_built_lir(&built, &[], shared).expect("encode BLZLIR02");

        struct UnusedBuilder;
        impl ExportLirBuilder for UnusedBuilder {
            fn build_lir_batch(
                &mut self,
                _rows: &[usize],
                _machine: Machine,
                _shared: SharedAlloc<'static>,
                _alloc: Alloc<'_>,
            ) -> Result<
                Vec<(BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>), SharedAlloc<'static>>,
                ExportLtoError,
            > {
                panic!("unkeyed_lir must supply BLZLIR02 without invoking ExportLirBuilder");
            }
            fn prepare_routines(&self) -> Result<Option<BoundRef<'_>>, CodeRecordError> {
                Ok(None)
            }
        }

        struct SingleCache<'a>(&'a [u8]);
        impl ExportLtoCache for SingleCache<'_> {
            fn unkeyed_lir(&self, row: usize) -> Option<&[u8]> {
                if row == 0 { Some(self.0) } else { None }
            }
        }

        let mut opts = ExportLtoOpts::for_export(blaze_emit::Isa { arch: Arch::X86_64, lse: false, os: blaze_emit::Os::Linux });
        opts.machine = Machine { arch: Arch::X86_64, os: TierOs::Linux, features: 0 };
        let cache = SingleCache(encoded_r0.as_slice());
        let mut builder = UnusedBuilder;

        let out = optimize_export_all_par_with_calls(
            &walk,
            &[r0],
            |_| true,
            |_| false,
            |_| true,
            |_, _, calls| calls.clear(),
            &mut builder,
            opts,
            shared,
            alloc,
            &SequentialLtoRunner,
            &cache,
        )
        .expect("x86-64 export_lto_all must succeed");

        assert_eq!(out.optimized_bodies, 1);
        let Some(LtoRowResult::Inline(body)) = out.rows.first() else {
            panic!("expected inline x86-64 LTO body");
        };
        assert_eq!(body.symbol, sym0);
        assert!(body.record.as_slice().starts_with(&BZCODE10_MAGIC), "x86-64 LTO must emit native bzcode10");
        let view = read_bzcode10(body.record.as_slice()).expect("decode x86-64 bzcode10");
        assert!(view.is_x86_64(), "x86-64 bzcode10 must set FLAG_X86_64");
        assert!(
            (0..view.relocs()).any(|i| view.reloc(i).kind == RelocKind::Pc32),
            "x86-64 export_lto_all must emit CallMode::DirectBl Pc32 calls"
        );
    }

    /// Regression for indexable-inc/blaze#3076 (`HomeLtoCache` Rule-21 `TwoValues` at byte 17
    /// `inlined_bodies` across two worktrees sharing one `~/.blaze`):
    ///
    /// 1. End-to-end two-worktree proof: `caller` calls `leaf` via `Op::FuncAddr` +
    ///    `Op::CallIndirect` (NOT a direct call in `adj`, so `leaf` is not hashed into
    ///    `caller`'s `BLZOLT01` key). Worktree 1 has `leaf_v1` in the same wave; Worktree 2
    ///    edits `leaf` to `leaf_v2` and adds an unrelated `extra_caller -> leaf_v2` so `leaf_v2`
    ///    is already in `frontier` when `caller` runs (and forces `caller` to re-emit via a
    ///    write-through check). Both worktrees must produce bit-identical `BLZOLT01` bytes for
    ///    `caller` (including byte 17 `inlined_bodies`) with ZERO `TwoValues` collision!
    /// 2. Direct isolation & planted-control proof: `LtoFrontierBodies::callee` refuses both
    ///    cross-SCC batch neighbors and non-`adj` frontier entries, while permitting `adj`-keyed
    ///    frontier entries and same-SCC batch peers.
    /// 3. Key completeness proof: `compute_scc_lto_keys` moves when `persisted_pgo` indirect
    ///    call-site profiles change.
    #[test]
    fn blzolt01_no_two_values_across_worktrees_on_non_adj_devirt_and_cross_scc_batch() {
        use blaze_lir::lto::SequentialLtoRunner;
        use blaze_lir::pgo::IndirectSiteEntry;
        use core::cell::RefCell;

        let shared = blaze_own::testing::heap().shared();
        let alloc = blaze_own::testing::heap().alloc();

        let build_leaf = |add_const: u128| -> BuiltLir<SharedAlloc<'static>> {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let k = b.iconst(Ty::I64, add_const);
            let sum = b.binary(Op::Add, Flags::NONE, x, k);
            b.ret(&[sum]);
            let func = b.finish_checked().expect("valid leaf func");
            BuiltLir {
                func,
                funcs: Vec::new_in(shared),
                statics: Vec::new_in(shared),
                c_statics: Vec::new_in(shared),
                vtables: Vec::new_in(shared),
                vtable_data: Vec::new_in(shared),
                tls: Vec::new_in(shared),
                traps: Vec::new_in(shared),
                c_text: Vec::new_in(shared),
            }
        };

        let build_indirect_caller = |leaf_sym: Symbol| -> BuiltLir<SharedAlloc<'static>> {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let ref_leaf = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let fp = b.func_addr(ref_leaf);
            let res = b.call_indirect(Flags::NONE, fp, sig, &[x]);
            b.ret(&[res]);
            let func = b.finish_checked().expect("valid indirect caller func");
            let mut funcs: Vec<BuiltCallee, SharedAlloc<'static>> = Vec::new_in(shared);
            funcs.push(BuiltCallee::Symbol(leaf_sym));
            BuiltLir {
                func,
                funcs,
                statics: Vec::new_in(shared),
                c_statics: Vec::new_in(shared),
                vtables: Vec::new_in(shared),
                vtable_data: Vec::new_in(shared),
                tls: Vec::new_in(shared),
                traps: Vec::new_in(shared),
                c_text: Vec::new_in(shared),
            }
        };

        let build_direct_caller = |leaf_sym: Symbol| -> BuiltLir<SharedAlloc<'static>> {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let ref_leaf = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let res = b.call(Flags::NONE, ref_leaf, sig, &[x]);
            b.ret(&[res]);
            let func = b.finish_checked().expect("valid direct caller func");
            let mut funcs: Vec<BuiltCallee, SharedAlloc<'static>> = Vec::new_in(shared);
            funcs.push(BuiltCallee::Symbol(leaf_sym));
            BuiltLir {
                func,
                funcs,
                statics: Vec::new_in(shared),
                c_statics: Vec::new_in(shared),
                vtables: Vec::new_in(shared),
                vtable_data: Vec::new_in(shared),
                tls: Vec::new_in(shared),
                traps: Vec::new_in(shared),
                c_text: Vec::new_in(shared),
            }
        };

        // Strict shared cache emulating `HomeLtoCache` Rule-21 `TwoValues` rejection.
        struct StrictTwoTreeCache {
            producer: [u8; 32],
            row_lir_keys: Vec<[u8; 32], SharedAlloc<'static>>,
            row_lir_bytes: Vec<Vec<u8, SharedAlloc<'static>>, SharedAlloc<'static>>,
            /// When `true`, `get` returns `None` for `hide_key` so the second worktree must
            /// re-emit `caller` and write it back to `records`, proving byte-for-byte identity
            /// (simulating an interleaved/cold-put race or cross-tree re-emission).
            hide_key: RefCell<Option<[u8; 32]>>,
            records: RefCell<Map<[u8; 32], Vec<u8, SharedAlloc<'static>>, FixedState, SharedAlloc<'static>>>,
            two_values: RefCell<Option<([u8; 32], usize, usize, usize)>>,
            shared: SharedAlloc<'static>,
        }

        impl ExportLtoCache for StrictTwoTreeCache {
            fn lir_key(&self, row: usize, _machine: Machine) -> Option<[u8; 32]> {
                self.row_lir_keys.get(row).copied()
            }
            fn unkeyed_lir(&self, row: usize) -> Option<&[u8]> {
                self.row_lir_bytes.get(row).map(Vec::as_slice)
            }
            fn producer_digest(&self) -> Option<[u8; 32]> {
                Some(self.producer)
            }
            fn get(&self, key: [u8; 32], alloc: SharedAlloc<'static>) -> Option<Vec<u8, SharedAlloc<'static>>> {
                if *self.hide_key.borrow() == Some(key) {
                    return None;
                }
                if let Some(found) = self.records.borrow().get(&key) {
                    let mut copy = Vec::with_capacity_in(found.len(), alloc);
                    copy.extend_from_slice(found.as_slice());
                    return Some(copy);
                }
                for (lk, bytes) in self.row_lir_keys.iter().zip(self.row_lir_bytes.iter()) {
                    if *lk == key {
                        let mut copy = Vec::with_capacity_in(bytes.len(), alloc);
                        copy.extend_from_slice(bytes.as_slice());
                        return Some(copy);
                    }
                }
                None
            }
            fn put(&self, key: [u8; 32], bytes: &[u8]) {
                let mut map = self.records.borrow_mut();
                if let Some(existing) = map.get(&key) {
                    if existing.as_slice() != bytes {
                        let diff_at = existing
                            .iter()
                            .zip(bytes.iter())
                            .position(|(a, b)| a != b)
                            .unwrap_or_else(|| existing.len().min(bytes.len()));
                        *self.two_values.borrow_mut() = Some((key, existing.len(), bytes.len(), diff_at));
                    }
                    return;
                }
                let mut copy = Vec::with_capacity_in(bytes.len(), self.shared);
                copy.extend_from_slice(bytes);
                map.insert(key, copy);
            }
        }

        struct UnusedBuilder;
        impl ExportLirBuilder for UnusedBuilder {
            fn build_lir_batch(
                &mut self,
                _rows: &[usize],
                _machine: Machine,
                _shared: SharedAlloc<'static>,
                _alloc: Alloc<'_>,
            ) -> Result<
                Vec<(BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>), SharedAlloc<'static>>,
                ExportLtoError,
            > {
                panic!("pre-encoded BLZLIR02 must satisfy all misses");
            }
            fn prepare_routines(&self) -> Result<Option<BoundRef<'_>>, CodeRecordError> {
                Ok(None)
            }
        }

        // Worktree 1: `[caller, leaf_v1]` with empty `adj` (FuncAddr is NOT in `adj`).
        let mut walk1 = Walk::new_in(alloc);
        let r_caller1 = walk1.root::<()>((ItemKey(9001), b"caller_3076"), 16).unwrap();
        let r_leaf1 = walk1.root::<()>((ItemKey(9002), b"leaf_3076"), 16).unwrap();
        let sym_leaf = walk1.symbol(r_leaf1);

        let caller_lir = encode_built_lir(&build_indirect_caller(sym_leaf), &[], shared).expect("encode caller");
        let leaf_v1_lir = encode_built_lir(&build_leaf(1), &[], shared).expect("encode leaf v1");
        let leaf_v2_lir = encode_built_lir(&build_leaf(99), &[], shared).expect("encode leaf v2");
        let extra_lir = encode_built_lir(&build_direct_caller(sym_leaf), &[], shared).expect("encode extra");

        let mut row_lir_keys1 = Vec::new_in(shared);
        row_lir_keys1.push([0x10; 32]); // caller (identical across both worktrees!)
        row_lir_keys1.push([0x21; 32]); // leaf v1
        let mut row_lir_bytes1 = Vec::new_in(shared);
        let mut caller_lir_copy = Vec::with_capacity_in(caller_lir.len(), shared);
        caller_lir_copy.extend_from_slice(caller_lir.as_slice());
        row_lir_bytes1.push(caller_lir_copy);
        row_lir_bytes1.push(leaf_v1_lir);

        let cache = StrictTwoTreeCache {
            producer: [0x77; 32],
            row_lir_keys: row_lir_keys1,
            row_lir_bytes: row_lir_bytes1,
            hide_key: RefCell::new(None),
            records: RefCell::new(Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: Some(16) })),
            two_values: RefCell::new(None),
            shared,
        };

        let mut opts = ExportLtoOpts::for_export(blaze_emit::Isa { arch: Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs });
        opts.machine = arm64_machine();
        opts.tier_policy = AotTierPolicy::OptAll;

        let mut builder = UnusedBuilder;
        let out1 = optimize_export_all_par_with_calls(
            &walk1,
            &[r_caller1, r_leaf1],
            |_| true,
            |_| false,
            |_| true,
            |_, _, calls| calls.clear(),
            &mut builder,
            opts,
            shared,
            alloc,
            &SequentialLtoRunner,
            &cache,
        )
        .expect("worktree 1 LTO");
        assert!(cache.two_values.borrow().is_none());

        let caller_key = out1
            .rows
            .iter()
            .find_map(|r| match r {
                LtoRowResult::Cached { row, cache_key, inlined_bodies, .. } if *row == r_caller1 => {
                    assert_eq!(
                        *inlined_bodies, 0,
                        "non-adj FuncAddr devirt target must NOT be inlined under unkeyed BLZOLT01 (Issue #3076)"
                    );
                    Some(*cache_key)
                }
                _ => None,
            })
            .expect("caller cached key");

        // Worktree 2: leaf changed to `leaf_v2` AND `extra_caller` directly calls `leaf_v2`
        // (so `leaf_v2` is processed in wave 0 and placed into `frontier` BEFORE `caller` runs!).
        // Hide `caller_key` on read so worktree 2 re-emits `caller` and verifies exact byte equality
        // against worktree 1's committed `BLZOLT01` record.
        let mut walk2 = Walk::new_in(alloc);
        let r_caller2 = walk2.root::<()>((ItemKey(9001), b"caller_3076"), 16).unwrap();
        let r_leaf2 = walk2.root::<()>((ItemKey(9002), b"leaf_3076"), 16).unwrap();
        let r_extra2 = walk2.root::<()>((ItemKey(9003), b"extra_3076"), 16).unwrap();
        assert_eq!(walk2.symbol(r_leaf2), sym_leaf);

        let mut row_lir_keys2 = Vec::new_in(shared);
        row_lir_keys2.push([0x10; 32]); // SAME caller LIR key
        row_lir_keys2.push([0x22; 32]); // CHANGED leaf_v2 LIR key
        row_lir_keys2.push([0x33; 32]); // extra_caller
        let mut row_lir_bytes2 = Vec::new_in(shared);
        row_lir_bytes2.push(caller_lir);
        row_lir_bytes2.push(leaf_v2_lir);
        row_lir_bytes2.push(extra_lir);

        let cache2 = StrictTwoTreeCache {
            producer: [0x77; 32],
            row_lir_keys: row_lir_keys2,
            row_lir_bytes: row_lir_bytes2,
            hide_key: RefCell::new(Some(caller_key)),
            records: cache.records,
            two_values: RefCell::new(None),
            shared,
        };

        let out2 = optimize_export_all_par_with_calls(
            &walk2,
            &[r_caller2, r_leaf2, r_extra2],
            |_| true,
            |_| false,
            |_| true,
            |row, node_by_sym, calls| {
                calls.clear();
                // Only `extra_caller -> leaf_v2` is a direct `adj` call; `caller` uses FuncAddr.
                if row == r_extra2
                    && let Some(&leaf_node) = node_by_sym.get(&sym_leaf.0)
                    && let Ok(u) = u32::try_from(leaf_node)
                {
                    calls.push(u);
                }
            },
            &mut builder,
            opts,
            shared,
            alloc,
            &SequentialLtoRunner,
            &cache2,
        )
        .expect("worktree 2 LTO");
        assert!(
            cache2.two_values.borrow().is_none(),
            "Worktree 2 produced TwoValues collision under same BLZOLT01 key: {:?}",
            *cache2.two_values.borrow()
        );
        // Confirm `extra_caller` (which HAS the `adj` edge `extra_caller -> leaf_v2`) DID inline `leaf_v2`
        // (planted-control proof: keyed `adj` inlining still fires!).
        let extra_inlined = out2
            .rows
            .iter()
            .find_map(|r| match r {
                LtoRowResult::Cached { row, inlined_bodies, .. } if *row == r_extra2 => Some(*inlined_bodies),
                LtoRowResult::Inline(b) if b.row == r_extra2 => Some(b.inlined_bodies),
                _ => None,
            })
            .expect("extra_caller row");
        assert_eq!(extra_inlined, 1, "keyed adj direct caller must still inline leaf_v2");

        // 2. Key completeness: `compute_scc_lto_keys` must move when `persisted_pgo` indirect
        //    call-site entries change.
        with_brand(|brand| {
            let balloc = BrandedAlloc::new(alloc, brand);
            let mut nodes = LinearGuard::new(
                NodeTable::with_capacity_in(&balloc, 1),
                move |t| t.free(&balloc),
            );
            let sym_c = walk1.symbol(r_caller1);
            let mut f = NodeFlags::EMPTY;
            f.set(NodeFlags::WORKSPACE | NodeFlags::ROOT | NodeFlags::EXTERNAL_REF);
            nodes.push(
                &balloc,
                NodeRow {
                    symbol: sym_c,
                    lir_key: Some([0x10; 32]),
                    clobbers: CallClobbers::C_ABI_ARM64,
                    scc: 0,
                    remaining_callers: 0,
                    flags: f,
                },
            );
            let sccs = tarjan_sccs(1, &[0, 0], &[], alloc);
            let pgo_empty = PgoSiteTable::new_in(&[], &[], 1, shared);
            let ind = IndirectSiteEntry::monomorphic(BodyId(sym_c.0), 1, BodyId(sym_leaf.0), 100, 100);
            let pgo_ind = PgoSiteTable::new_with_indirect_in(&[], &[], &[ind], 1, shared);
            let k_no_ind = compute_scc_lto_keys(&nodes, &[0, 0], &[], &sccs, Some([0x77; 32]), &opts, None, Some(&pgo_empty), alloc);
            let k_with_ind = compute_scc_lto_keys(&nodes, &[0, 0], &[], &sccs, Some([0x77; 32]), &opts, None, Some(&pgo_ind), alloc);
            assert_ne!(k_no_ind[0], k_with_ind[0], "persisted PGO indirect-site entries must move BLZOLT01 key (Rule 21)");
        });
    }
}
