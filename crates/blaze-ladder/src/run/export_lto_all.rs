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
//! 3. **Continuous streaming Kahn forward-wake DAG + LPT critical-path scheduling + direct
//!    in-memory `BuiltLir` fast-path**: zero batch barriers! Upfront `O(V + E)` critical-path
//!    priorities (`weight(scc) = body_bytes_est + max(weight(parent))`) launch giant straggler
//!    SCCs and deep chains first via [`LtoRunner::par_dag`]; as soon as any SCC finishes,
//!    dependents' `remaining_deps` decrements atomically and newly-ready callers start immediately,
//!    borrowing lower-SCC `InlineBody`s and `CallClobbers` lock-free from `DagOutputs` and
//!    consuming in-memory `BuiltLir`s with zero `BLZLIR02` encode/decode round-trip.

use blaze_air::opt::{
    CallSiteWeight, CalleeInfo, CalleeProvider, OptLevel, PgoProfileView, StageBOptConfig,
    StageBOptError, TargetSimdWidth, optimize_stage_b_pipeline,
};
use blaze_code::datum::{DatumView, OWN_DATUM};
use blaze_code::record::{Space, Symbol, Target as CodeTarget};
use blaze_emit::{
    AbiFnInput, CallConvKind, CallMode, EmitProfile, InternalFastRole, Named, Names,
    OptRecordAbiOpts, Optimizer, Outside, RoutinePlaces, ScratchOrder,
    ZeroAbiOpts, can_use_internal_fast_a64, plan_module_abi,
};
use blaze_hash::cap::{Map as CapMap, Set as CapSet};
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_lir::{
    Block, BlockKind, Flags, Op, Ty,
    body::{Bodies, BodyId, DatumId, Target},
    defunc::{ClosedDefault, DEFAULT_MAX_AUTO_TARGETS, DefuncSite, defunctionalize, defunctionalize_auto},
    func::{FnAttrs, Inline, ParamKind, RefId, RefKind, RefRec, SigId},
    inline::{
        ImportedRef, InlineError, InlinePolicy, NoWeights, inline_guided_with_cache,
    },
    lto::{
        DagOutputs, LtoNodeWatch, LtoRunner, ModuleBody, OptimizedBody, SccOrder,
        SequentialLtoRunner, lto_optimize_module_par_with_budget_and_watch,
        promote_body_heap_to_stack_with_escape, summarize_escape_with_callees, tarjan_sccs,
    },
    pgo::{BodyWeight, PgoSiteTable, SiteEntry},
    simplify::{
        AllocRole, RegBudget, SimplifyError,
        devirt::{
            DirectTarget, IndirectTarget, direct_devirt, find_direct_func_addr_site,
            find_vtable_load_site, sig_fingerprint, speculative_devirt,
        },
        simplify_linear,
    },
    summary::FnSummary,
    verify,
};
use blaze_own::blaze_int::{Int, idx as u32_idx};
use blaze_own::cap::Vec as CapVec;
use blaze_own::{AVec, Alloc, BrandedAlloc, DropWith, LinearGuard, SharedAlloc, Vec, with_brand};
use blaze_tier::record::{
    Declare as TierDeclare, DeclaredKind as TierDeclaredKind, Declares as TierDeclares,
    MAGIC as BZCODE10_MAGIC, RelocKind, declare as declare_bzcode10, encode as encode_bzcode10,
    read as read_bzcode10, seal_x86_64,
};
use blaze_tier::{Arch, CallClobbers, Machine, Reg, RegSet, Tier as TierTrait};
use blaze_typeck::ItemKey;

use super::{
    AotTierPolicy, BodyHeat, BuiltCallee, BuiltForeignStatic, BuiltLir, ByteReader, DeclaredRow,
    ExportLtoCache, ExportLtoError, ExportLtoMode, ExportLtoOpts, ExportLtoSyncReader,
    ExportLtoTimes, HotCandidate, HotTier, InMemoryBuiltLir, InMemoryLirSlab, LoopHeat,
    LtoBodyOut, LtoProducerId, LtoProgressSink, Maker, NoPgoBehavior, ParLtoErr, PreEmitLirHash,
    RecordsProgram, SymIndexMap, Typing, built_lir_size_hint, compute_loop_heat, decode_built_lir,
    encode_built_lir, find_body_idx, has_normal_return, hash_blzlir02_bytes_for_dedup,
    hash_built_lir_for_dedup, is_zero_call_leaf, lower_ieee_libm_calls, pgo_cumulative_hot_cutoff,
    push_len, push_u32, push_u64, push_u128, push_vtable_datum, put_at, should_expand_non_seed,
    should_keep_non_seed, EXPORT_PGO_PROFILE_DOMAIN, HOT_CALLER_HEAT_DIV, HOT_LEAF_THRESHOLD,
    MAX_IMPORT_HOPS, MAX_LOOP_DEPTH_EXP, PGO_DECAY_DEN, PGO_DECAY_NUM, STATIC_STRAIGHT_LINE_WEIGHT,
};
use crate::body_ids::{Grant, Walk};
use crate::code_records::{
    Callee, CodeRecordError, DirectIselAttempt, InstanceNames, Routed,
    emit_code_record_for_machine_with_profile_and_abi_tracked, tier_err_to_code_record,
};
use crate::front2::builtins_shim::{BoundRef, Routines};
use crate::guarded::{Covariant, Guarded, dedup_sorted, guard};
use crate::run::make_one::func_needs_soft_float;
use crate::symbols::{static_symbol, tls_symbol};

/// Magic + format version for bottom-up Merkle-keyed per-SCC post-LTO records (`Namespace::LOCAL`).
pub const LTO_SCC_CACHE_MAGIC: &[u8; 8] = b"BLZOLT01";
/// Magic + format version for per-item ThinLTO inline summary records (`Namespace::LOCAL`).
pub const LTO_THIN_SUMMARY_MAGIC: &[u8; 8] = b"BLZTNS01";
/// Hash domain for deterministic bottom-up Tarjan SCC LTO keys (Rule 21, Rule 25, Rule 54).
/// Includes the per-body GUARD decisions that govern the Stage B pass.
const EXPORT_LTO_SCC_KEY_DOMAIN: &str = "blaze v2 export lto scc 14";
/// Hash domain for per-item ThinLTO inline summary cache keys (`BLZTNS01`).
const EXPORT_LTO_THIN_SUMMARY_DOMAIN: &str = "blaze v2 export lto thin summary 1";
/// Hash domain for item-incremental ThinLTO post-LTO `BLZOLT01` keys (`LtoMode::Thin`).
const EXPORT_LTO_THIN_KEY_DOMAIN: &str = "blaze v2 export lto thin 1";
/// Hash domain for deriving one SCC member's `BLZOLT01` store key from its SCC key.
const EXPORT_LTO_MEMBER_KEY_DOMAIN: &str = "blaze v2 export lto member 1";
/// Hash domain for deriving a distinct `BLZOLT01` store key when an LIR-only row is force-emitted
/// despite normally being skipped (cold/oversized), avoiding `TwoValues` collisions (Rule 21)
/// with a `CachedLtoStatus::Skipped` tombstone written under the regular member key.
const EXPORT_LTO_FORCE_EMIT_KEY_DOMAIN: &str = "blaze v2 export lto force emit 1";
/// Hash domain for deriving a distinct `BLZOLT01` store key holding an `InlineOnly` record
/// (post-LTO `InlineBody` with ZERO emitted `CodeRecord`) for a deferred non-root, non-addr-taken
/// helper that may be completely inlined away and dead-stripped without colliding with its full
/// `Optimized` key if another binary retains a surviving call (Rule 21).
const EXPORT_LTO_INLINE_ONLY_KEY_DOMAIN: &str = "blaze v2 export lto inline only 1";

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

fn inline_only_lto_key(lto_key: [u8; 32]) -> [u8; 32] {
    let mut h = blaze_ids::Hasher::new(EXPORT_LTO_INLINE_ONLY_KEY_DOMAIN);
    h.update(&lto_key);
    h.finish().0
}

/// Maximum in-memory bytes of cached `InlineBody`s held in the Phase-A preloaded frontier.
const MAX_FRONTIER_INLINE_BYTES: usize = 512 << 20;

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
            if (with alloc = alloc { lower_ieee_libm_calls(&mut built, machine) }) {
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

/// Extracts sorted, deduplicated direct-call target node indices from a sealed `bzcode10`
/// slice without decoding `BuiltLir` or introducing false vtable/`FuncAddr` cycles.
pub fn extract_direct_calls(
    code_record_bytes: &[u8],
    arch: Arch,
    node_by_sym: &Map<[u8; 32], usize, FixedState, SharedAlloc<'static>>,
    out: &mut AVec<'_, u32>,
) {
    out.clear();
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
}

/// Target declarer for sealing native `bzcode10` records emitted by `Optimizer::for_export()`
/// inside all-crate LTO (e.g. `Arch::X86_64` direct `Pc32` AOT export).
struct ExportLtoDeclares<'m, 'd> {
    decl_map: &'m CapMap<Symbol, (ItemKey, &'d [u8])>,
    static_by_sym: &'m CapMap<Symbol, ItemKey>,
    tls_by_sym: &'m CapMap<Symbol, ItemKey>,
    names: &'m InstanceNames<'m>,
    tls_getter: Symbol,
    tls_desc: Symbol,
}

impl TierDeclares for ExportLtoDeclares<'_, '_> {
    fn declared(&self, t: CodeTarget) -> Option<TierDeclare<'_>> {
        match t.space {
            Space::Func => {
                if t.symbol == self.tls_getter {
                    Some(TierDeclare { kind: TierDeclaredKind::TlsGetter, item: 0, name: &[] })
                } else if let Some(&(item, name)) = self.decl_map.get(&t.symbol)
                    && !name.is_empty()
                {
                    Some(TierDeclare { kind: TierDeclaredKind::Instance, item: item.0, name })
                } else if self.names.funcs.iter().any(|c| matches!(*c, Callee::Symbol(s) if s == t.symbol)) {
                    Some(TierDeclare { kind: TierDeclaredKind::Instance, item: 0, name: b"fn" })
                } else {
                    None
                }
            }
            Space::Static => {
                if t.symbol == self.tls_desc {
                    Some(TierDeclare { kind: TierDeclaredKind::TlsDescriptor, item: 0, name: &[] })
                } else {
                    let item = self.static_by_sym.get(&t.symbol)?;
                    Some(TierDeclare { kind: TierDeclaredKind::Static, item: item.0, name: &[] })
                }
            }
            Space::Vtable => self.names.vtables.contains(&t.symbol)
                .then_some(TierDeclare { kind: TierDeclaredKind::Vtable, item: 0, name: b"vt" }),
            Space::Tls => {
                let item = self.tls_by_sym.get(&t.symbol)?;
                Some(TierDeclare { kind: TierDeclaredKind::ThreadLocal, item: item.0, name: &[] })
            }
            Space::Outside | Space::WeakOutside => None,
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
    /// Non-root, non-address-taken helper completely inlined into all callers and dead-stripped
    /// before machine-code emission (zero `CodeRecord` emitted).
    DeadStripped {
        row: usize,
        symbol: Symbol,
    },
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
    /// Total non-root, non-address-taken helpers dead-stripped before machine-code emission after
    /// all their call sites were inlined away.
    pub skipped_dead_emit: usize,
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
    /// Deferred non-root, non-address-taken inlineable helper persisted with ONLY its post-LTO
    /// `InlineBody` (no emitted `CodeRecord`) under [`inline_only_lto_key`].
    InlineOnly,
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
    /// Bottom-up interprocedural parameter escape bitmask (`0` = all params non-escaping,
    /// `u64::MAX` = conservative/unknown).
    pub escape_mask: u64,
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
    deferred_emit_profile: Option<EmitProfile>,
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
        2 => CachedLtoStatus::InlineOnly,
        _ => return None,
    };
    let clobbers = CallClobbers { clobbered: RegSet(r.u64()?) };
    let inlined_bodies = r.u32()?;
    let heat_flags = r.u8()?;
    let own_score = r.u64()?;
    let pgo_body_weight = r.u64()?;
    let escape_mask = r.u64()?;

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
            escape_mask,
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
            deferred_emit_profile: None,
        });
    }

    if status == CachedLtoStatus::InlineOnly {
        if !has_inline_body {
            return None;
        }
        let deferred_emit_profile = match r.u8()? {
            0 => EmitProfile::Fast,
            1 => EmitProfile::MidOpt,
            2 => EmitProfile::Opt,
            _ => return None,
        };
        let inline_len = r.len()?;
        if inline_len == 0 {
            return None;
        }
        let inline_body_bytes = Some(r.take(inline_len)?);
        if !r.at_end() {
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
            has_inline_body: true,
            own_score,
            pgo_body_weight,
            escape_mask,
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
            inline_body_bytes,
            deferred_emit_profile: Some(deferred_emit_profile),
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
        escape_mask,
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
        deferred_emit_profile: None,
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
    let mut out: Vec<u8, SharedAlloc<'static>> = Vec::with_capacity_in(46, alloc);
    out.extend_from_slice(LTO_SCC_CACHE_MAGIC);
    out.push(0); // Skipped
    push_u64(&mut out, CallClobbers::C_ABI_ARM64.clobbered.0);
    push_u32(&mut out, 0); // inlined_bodies
    out.push(0); // heat_flags
    push_u64(&mut out, 0); // own_score
    push_u64(&mut out, 0); // pgo_body_weight
    push_u64(&mut out, u64::MAX); // escape_mask (conservative)
    out
}

fn encode_lto_scc_inline_only(
    clobbers: CallClobbers,
    inlined_bodies: u32,
    heat: BodyHeat,
    pgo_body_weight: u64,
    escape_mask: u64,
    emit_profile: EmitProfile,
    inline_body: &InlineBody,
    alloc: SharedAlloc<'static>,
) -> Option<Vec<u8, SharedAlloc<'static>>> {
    let inline_bytes = encode_inline_body(inline_body, alloc)?;
    let mut heat_flags = HEAT_FLAG_HAS_INLINE_BODY;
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
    let mut out: Vec<u8, SharedAlloc<'static>> =
        Vec::with_capacity_in(53usize.saturating_add(inline_bytes.len()), alloc);
    out.extend_from_slice(LTO_SCC_CACHE_MAGIC);
    out.push(2); // InlineOnly
    push_u64(&mut out, clobbers.clobbered.0);
    push_u32(&mut out, inlined_bodies);
    out.push(heat_flags);
    push_u64(&mut out, heat.own_score);
    push_u64(&mut out, pgo_body_weight);
    push_u64(&mut out, escape_mask);
    out.push(match emit_profile {
        EmitProfile::Fast => 0,
        EmitProfile::MidOpt => 1,
        EmitProfile::Opt => 2,
    });
    push_len(&mut out, inline_bytes.len())?;
    out.extend_from_slice(inline_bytes.as_slice());
    Some(out)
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
    escape_mask: u64,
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

    let est = 72usize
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
    push_u64(&mut out, escape_mask);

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
    producer: LtoProducerId,
    opts: &ExportLtoOpts<'_>,
    bound_routines: Option<BoundRef<'_>>,
) {
    h.update(LTO_SCC_CACHE_MAGIC);
    h.update(&BZCODE10_MAGIC);
    h.update(&blaze_lir::persist::SCHEMA.0.0);
    h.update(producer.as_bytes());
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
    let lto_mode_byte: u8 = match opts.lto_mode {
        ExportLtoMode::Thin => 0,
        ExportLtoMode::Full => 1,
    };
    h.update(&[arch_byte, os_byte, lto_mode_byte]);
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

/// Packed per-node boolean flags for whole-program export LTO (12 boolean columns packed into one
/// `u16` column).
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
struct NodeFlags(u16);

impl NodeFlags {
    const EMPTY: Self = Self(0);
    const WORKSPACE: u16 = 1 << 0;
    const TOOLCHAIN: u16 = 1 << 1;
    const LIR_ONLY: u16 = 1 << 2;
    const EMITTED: u16 = 1 << 3;
    const ROOT: u16 = 1 << 4;
    const EXTERNAL_REF: u16 = 1 << 5;
    const HAS_INLINE_BODY: u16 = 1 << 6;
    /// True iff this node is a root, declared by a non-eligible row (static/TLS/stub), or declared
    /// by any function without a direct call edge in `adj` (function pointer / vtable).
    const ADDR_TAKEN: u16 = 1 << 7;
    /// True iff this single-node SCC was deferred before machine-code emission (`InlineOnly`) so
    /// it can be dead-stripped if every caller inlines it away.
    const DEFERRED: u16 = 1 << 8;
    /// True iff this deferred node hit an `InlineOnly` cache record in Phase A (no `BLZLIR02`
    /// decode or LTO ran yet).
    const DEFERRED_CACHED: u16 = 1 << 9;
    /// True iff at least one emitted/cached/skipped caller still references this node post-inline.
    const LIVE_AFTER_INLINE: u16 = 1 << 10;
    /// True iff this node was provably dead post-inline and skipped machine-code emission.
    const DEAD_STRIPPED: u16 = 1 << 11;

    #[inline]
    const fn has(self, bit: u16) -> bool {
        (self.0 & bit) != 0
    }

    #[inline]
    fn set(&mut self, bit: u16) {
        self.0 |= bit;
    }

    #[inline]
    fn set_to(&mut self, bit: u16, on: bool) {
        if on {
            self.0 |= bit;
        } else {
            self.0 &= !bit;
        }
    }
}

blaze_own::soa! {
    unmanaged
    /// Single-slab per-node table for whole-program export LTO (collapses per-node metadata,
    /// bottom-up clobbers & escape masks, and 7 `NodeFlags` bits into one 7-column `UnmanagedSoa`).
    #[derive(Clone, Copy)]
    struct NodeRow, NodeTable, NodeRowRef {
        symbol: Symbol => symbols / symbols_mut,
        lir_key: Option<[u8; 32]> => lir_keys / lir_keys_mut,
        clobbers: CallClobbers => clobbers / clobbers_mut,
        escape_mask: u64 => escape_masks / escape_masks_mut,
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
    seen_inst: Covariant<'a, CapSet<Symbol>>,
    seen_static: Covariant<'a, CapSet<Symbol>>,
    seen_tls: Covariant<'a, CapSet<Symbol>>,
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
            seen_inst: with alloc = alloc { Covariant::new(CapSet::with_capacity(64), alloc) },
            seen_static: with alloc = alloc { Covariant::new(CapSet::with_capacity(32), alloc) },
            seen_tls: with alloc = alloc { Covariant::new(CapSet::with_capacity(16), alloc) },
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
            && (with alloc = self.seen_inst.get().1 { self.seen_inst.insert(fsym) })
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
        if (with alloc = self.seen_inst.get().1 { self.seen_inst.insert(sym) }) {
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
            && (with alloc = self.seen_static.get().1 { self.seen_static.insert(ssym) })
        {
            self.statics.push(item);
        }
    }

    fn record_static_with_sym(&mut self, sym: Symbol, item: ItemKey) {
        if (with alloc = self.seen_static.get().1 { self.seen_static.insert(sym) }) {
            self.statics.push(item);
        }
    }

    fn has_static(&self, sym: &Symbol) -> bool {
        self.seen_static.contains(sym)
    }

    fn record_tls(&mut self, item: ItemKey) {
        let tsym = tls_symbol(item);
        if self.walk.row_of(&tsym).is_none() && (with alloc = self.seen_tls.get().1 { self.seen_tls.insert(tsym) }) {
            self.tls.push(item);
        }
    }

    fn record_tls_with_sym(&mut self, sym: Symbol, item: ItemKey) {
        if (with alloc = self.seen_tls.get().1 { self.seen_tls.insert(sym) }) {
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
    body_heats: Covariant<'a, CapVec<BodyHeat>>,
    pgo_weight_rows: Covariant<'a, CapVec<(Symbol, u64)>>,
    hot_call_edges: Covariant<'a, CapVec<(Symbol, Symbol)>>,
}

impl<'a> PgoLog<'a> {
    fn with_capacity_in(cap: usize, alloc: Alloc<'a>) -> Self {
        with alloc = alloc {
            Self {
                body_heats: Covariant::new(CapVec::with_capacity(cap), alloc),
                pgo_weight_rows: Covariant::new(CapVec::with_capacity(cap), alloc),
                hot_call_edges: Covariant::new(CapVec::new(), alloc),
            }
        }
    }

    fn record_body(&mut self, heat: BodyHeat, pgo_body_weight: u64) {
        let sym = heat.symbol;
        with alloc = self.body_heats.get().1 {
            self.body_heats.push(heat);
            self.pgo_weight_rows.push((sym, pgo_body_weight));
        }
    }

    fn record_hot_edge(&mut self, caller: Symbol, callee: Symbol) {
        with alloc = self.hot_call_edges.get().1 {
            self.hot_call_edges.push((caller, callee));
        }
    }
}

/// Computes deterministic bottom-up Merkle `lto_key`s for every SCC in `sccs` (Rule 21, Rule 25).
#[expect(clippy::too_many_arguments, reason = "bottom-up Merkle key computation over SCC graph, node table, options, routines, and persisted PGO")]
fn compute_scc_lto_keys<'a>(
    nodes: &NodeTable<'_>,
    adj_offsets: &[u32],
    adj: &[u32],
    sccs: &blaze_lir::lto::SccOrder<Alloc<'a>>,
    producer: Option<LtoProducerId>,
    opts: &ExportLtoOpts<'_>,
    bound_routines: Option<BoundRef<'_>>,
    persisted_pgo: Option<&PgoSiteTable<SharedAlloc<'static>>>,
    effective_hot_threshold: u64,
    alloc: Alloc<'a>,
) -> Guarded<'a, CapVec<Option<[u8; 32]>>> {
    let num_nodes = nodes.len();
    let node_symbols = nodes.symbols();
    let node_lir_keys = nodes.lir_keys();
    let node_sccs = nodes.sccs();
    let node_flags = nodes.flags();
    let mut lto_keys = with alloc = alloc {
        guard(CapVec::from_elem(None, num_nodes), alloc)
    };
    let Some(producer) = producer else {
        return lto_keys;
    };

    let mut base_hasher = blaze_ids::Hasher::new(EXPORT_LTO_SCC_KEY_DOMAIN);
    hash_policy_and_opts(&mut base_hasher, producer, opts, bound_routines);
    base_hasher.update(&effective_hot_threshold.to_le_bytes());
    let base_digest = base_hasher.finish().0;

    let mut members = guard(CapVec::<(Symbol, [u8; 32], u8, usize)>::new(), alloc);
    let mut ext_callees = guard(CapVec::<(Symbol, [u8; 32])>::new(), alloc);

    for scc_idx in 0..sccs.len() {
        let comp = sccs.component(scc_idx);
        members.0.clear();
        ext_callees.0.clear();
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
            let is_addr_taken = flags.is_some_and(|f| f.has(NodeFlags::ADDR_TAKEN));
            let member_flags = u8::from(is_ws)
                | (u8::from(is_root) << 1)
                | (u8::from(has_ext) << 2)
                | (u8::from(is_addr_taken) << 3);
            with alloc = alloc {
                members.0.push((sym, lk, member_flags, u));
            }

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
                let Some(Some(ck)) = lto_keys.0.get(v).copied() else {
                    all_keyed = false;
                    break;
                };
                let csym = node_symbols.get(v).copied().unwrap_or(Symbol([0u8; 32]));
                with alloc = alloc {
                    ext_callees.0.push((csym, ck));
                }
            }
            if !all_keyed {
                break;
            }
        }
        if !all_keyed {
            continue;
        }

        members.0.sort_unstable_by(|a, b| a.0.0.cmp(&b.0.0));
        ext_callees.0.sort_unstable_by(|a, b| a.0.0.cmp(&b.0.0));
        let mut kept = 0;
        for read in 0..ext_callees.0.len() {
            let callee = ext_callees.0[read];
            if kept == 0 || ext_callees.0[kept - 1].0 != callee.0 {
                ext_callees.0[kept] = callee;
                kept += 1;
            }
        }
        ext_callees.0.truncate(kept);

        let mut h = blaze_ids::Hasher::new(EXPORT_LTO_SCC_KEY_DOMAIN);
        h.update(&base_digest);
        h.update(&u64::try_from(members.0.len()).unwrap_or(u64::MAX).to_le_bytes());
        for &(sym, lk, member_flags, _) in members.0.iter() {
            h.update(&sym.0);
            h.update(&lk);
            h.update(&[member_flags]);
            h.update(&[u8::from(opts.stage_b_admitted.binary_search(&BodyId(sym.0)).is_ok())]);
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
        h.update(&u64::try_from(ext_callees.0.len()).unwrap_or(u64::MAX).to_le_bytes());
        for &(csym, ck) in ext_callees.0.iter() {
            h.update(&csym.0);
            h.update(&ck);
        }
        let scc_digest = h.finish().0;

        for &(sym, _, _, u) in members.0.iter() {
            let mut mh = blaze_ids::Hasher::new(EXPORT_LTO_MEMBER_KEY_DOMAIN);
            mh.update(&scc_digest);
            mh.update(&sym.0);
            if let Some(slot) = lto_keys.0.get_mut(u) {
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

fn is_static_hot_core(view: blaze_lir::View<'_>, loop_heat: LoopHeat) -> bool {
    loop_heat.max_depth >= 2
        || loop_heat.loop_blocks >= 4
        || (loop_heat.max_depth >= 1 && matches!(FnAttrs(view.head.attrs).inline(), Inline::Always | Inline::Hint))
}

/// Selects the emit tier using body attributes, the resolved PGO cutoff, and loop structure.
fn classify_body_emit_profile(
    view: blaze_lir::View<'_>,
    policy: AotTierPolicy,
    persisted_pgo_weight: Option<u64>,
    loop_heat: LoopHeat,
    effective_hot_threshold: u64,
) -> EmitProfile {
    // Inline assembly may name callee-saved registers (e.g. AArch64 x20..x28) that the
    // baseline tier does not save; route `asm!` bodies through the optimizing tier.
    if !view.asms.is_empty() {
        return EmitProfile::Opt;
    }
    let is_cold = (view.head.attrs & FnAttrs::COLD) != 0;
    let is_noreturn = (view.head.attrs & FnAttrs::NORETURN) != 0;
    if is_cold || is_noreturn {
        return EmitProfile::Fast;
    }
    match policy.resolve(persisted_pgo_weight.is_some()) {
        AotTierPolicy::OptAll => EmitProfile::Opt,
        AotTierPolicy::PgoGated {
            promote_unprofiled_loops,
            without_pgo,
            ..
        } => match persisted_pgo_weight {
            Some(w) if w >= effective_hot_threshold => EmitProfile::Opt,
            Some(w) if w > 0 || promote_unprofiled_loops => {
                if is_static_hot_core(view, loop_heat) {
                    EmitProfile::Opt
                } else if loop_heat.max_depth > 0 {
                    EmitProfile::MidOpt
                } else {
                    EmitProfile::Fast
                }
            }
            Some(_) => EmitProfile::Fast,
            None => match without_pgo {
                NoPgoBehavior::OptAll => EmitProfile::Opt,
                NoPgoBehavior::StaticLoopsOnly if is_static_hot_core(view, loop_heat) => EmitProfile::Opt,
                NoPgoBehavior::StaticLoopsOnly if loop_heat.max_depth > 0 => EmitProfile::MidOpt,
                NoPgoBehavior::StaticLoopsOnly | NoPgoBehavior::FastOnly => EmitProfile::Fast,
            },
        },
    }
}

/// Classifies every body in the current SCC into its 3-tier [`EmitProfile`], returning
/// `(batch_profiles, pre_loop_heats)` in exact `0..bn` order (Rule 21, Rule 25).
#[expect(clippy::too_many_arguments, reason = "pre-batch 3-tier EmitProfile classification over mod_bodies, origins, policy, persisted PGO, runner, and allocators")]
fn classify_batch_emit_profiles<'a, R: LtoRunner>(
    mod_bodies: &[ModuleBody<SharedAlloc<'static>>],
    batch_origins: &[BatchOrigin],
    policy: AotTierPolicy,
    persisted_pgo: Option<&PgoSiteTable<SharedAlloc<'static>>>,
    effective_hot_threshold: u64,
    shared: SharedAlloc<'static>,
    alloc: Alloc<'a>,
    runner: &R,
) -> Result<(Guarded<'a, CapVec<EmitProfile>>, Guarded<'a, CapVec<Option<LoopHeat>>>), ExportLtoError> {
    let bn = mod_bodies.len().min(batch_origins.len());
    let mut batch_profiles = with alloc = alloc {
        guard(CapVec::<EmitProfile>::with_capacity(bn), alloc)
    };
    let mut pre_loop_heats = with alloc = alloc {
        guard(CapVec::<Option<LoopHeat>>::with_capacity(bn), alloc)
    };
    if bn == 0 {
        return Ok((batch_profiles, pre_loop_heats));
    }

    let effective_policy = policy.resolve(persisted_pgo.is_some());
    let need_static_loops = match effective_policy {
        AotTierPolicy::OptAll => false,
        AotTierPolicy::PgoGated { without_pgo, .. } => {
            persisted_pgo.is_some() || without_pgo == NoPgoBehavior::StaticLoopsOnly
        }
    };

    let zero_heat = LoopHeat { max_depth: 0, loop_blocks: 0 };
    if need_static_loops {
        let per_body = runner
            .par_map(bn, shared, |b_idx, scratch| {
                let (Some(mb), Some(orig)) = (mod_bodies.get(b_idx), batch_origins.get(b_idx)) else {
                    return (EmitProfile::Fast, None);
                };
                let view = mb.func.view();
                if !view.asms.is_empty() {
                    return (EmitProfile::Opt, None);
                }
                let is_cold = (view.head.attrs & FnAttrs::COLD) != 0;
                let is_noreturn = (view.head.attrs & FnAttrs::NORETURN) != 0;
                if is_cold || is_noreturn {
                    return (EmitProfile::Fast, Some(zero_heat));
                }
                let pgo_w = persisted_pgo.map(|pgo| pgo.body_weight(BodyId(orig.symbol.0)));
                if pgo_w.is_some_and(|w| w >= effective_hot_threshold) {
                    return (EmitProfile::Opt, None);
                }
                if pgo_w == Some(0)
                    && matches!(effective_policy, AotTierPolicy::PgoGated { promote_unprofiled_loops: false, .. })
                {
                    return (EmitProfile::Fast, None);
                }
                let lh = with alloc = scratch { compute_loop_heat(view) };
                let profile = classify_body_emit_profile(view, effective_policy, pgo_w, lh, effective_hot_threshold);
                (profile, Some(lh))
            })
            .map_err(ExportLtoError::Optimize)?;
        for (profile, lh) in per_body {
            with alloc = alloc {
                batch_profiles.0.push(profile);
            }
            with alloc = alloc {
                pre_loop_heats.0.push(lh);
            }
        }
    } else {
        for b_idx in 0..bn {
            let profile = match (mod_bodies.get(b_idx), batch_origins.get(b_idx)) {
                (Some(mb), Some(orig)) => {
                    let pgo_w = persisted_pgo.map(|pgo| pgo.body_weight(BodyId(orig.symbol.0)));
                    classify_body_emit_profile(mb.func.view(), effective_policy, pgo_w, zero_heat, effective_hot_threshold)
                }
                _ => EmitProfile::Fast,
            };
            with alloc = alloc {
                batch_profiles.0.push(profile);
            }
            with alloc = alloc {
                pre_loop_heats.0.push(None);
            }
        }
    }

    Ok((batch_profiles, pre_loop_heats))
}

/// Trivial leaf inlining policy for straight-line `ColdFast` helpers and `InlineBody`s:
/// splices tiny (`<= 16`-inst) loop-free leaves and annotated leaves up to 32 instructions
/// (e.g. `u64::wrapping_mul`, `NonNull::as_ptr`, `ptr::add`) before linear simplification,
/// eliminating out-of-line leaf calls and shrinking `InlineBody`s before callers inspect them.
const COLD_LEAF_INLINE_POLICY: InlinePolicy = InlinePolicy {
    cost_threshold: 16,
    max_callee_insts: 32,
    hot_multiplier: 1,
    hot_weight_threshold: u64::MAX,
    max_depth: 3,
    max_growth: 256,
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

/// Read-only view of finalized lower-SCC `InlineBody`s shared across continuous Kahn DAG workers
/// with zero locks (implemented for both the Phase-A cached map and `DagFrontierView`).
trait FrontierView: Sync {
    fn get_inline_body(&self, sym: &[u8; 32]) -> Option<&InlineBody>;
    fn may_have_inline_bodies(&self) -> bool;
}

impl FrontierView for CapMap<[u8; 32], InlineBody> {
    #[inline]
    fn get_inline_body(&self, sym: &[u8; 32]) -> Option<&InlineBody> {
        self.get(sym)
    }

    #[inline]
    fn may_have_inline_bodies(&self) -> bool {
        !self.is_empty()
    }
}

/// Read-only lookup of finalized lower-SCC `CallClobbers` and bottom-up `escape_mask`
/// for AArch64 IPRA and escape-guided heap-to-stack promotion.
trait ClobbersLookup: Sync {
    fn clobbers_of(&self, node_idx: usize) -> Option<CallClobbers>;
    fn escape_mask_of(&self, node_idx: usize) -> Option<u64>;
}

/// `Bodies + Sync` overlay combining the current SCC's pre-LTO ref tables with the
/// already-optimized self-contained lower-SCC `InlineBody` frontier.
///
/// Strictly enforces Rule-21 Merkle isolation (`#3076`):
/// - intra-batch callees are visible ONLY within the caller's own Tarjan SCC (`node_sccs`), never
///   across unrelated SCCs;
/// - lower-SCC `frontier` callees are visible ONLY when reachable via `adj` (the exact call-graph
///   edges hashed into `compute_scc_lto_keys`).
struct LtoFrontierBodies<'b, F: FrontierView + ?Sized> {
    batch_origins: &'b [BatchOrigin],
    batch_by_sym: &'b SymIndexMap,
    node_by_sym: &'b SymIndexMap,
    node_sccs: &'b [u32],
    adj_offsets: &'b [u32],
    adj: &'b [u32],
    max_adj_hops: u8,
    /// `Some(&func)` for cold SCC bodies bypassed around `lto_optimize_module_par`, so any
    /// same-SCC hot caller can still read (and inline) them without seeing `empty_func`.
    cold_batch_funcs: &'b [Option<blaze_lir::Func<SharedAlloc<'static>>>],
    /// When `false` (used by `ColdFast` trivial leaf inlining), intra-SCC symbols return `None`
    /// so cold helpers inline strictly from finalized lower-SCC `frontier` `InlineBody`s.
    allow_intra_batch: bool,
    frontier: &'b F,
    empty_func: &'b blaze_lir::Func<SharedAlloc<'static>>,
}

impl<F: FrontierView + ?Sized> Bodies for LtoFrontierBodies<'_, F> {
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
            let ib = self.frontier.get_inline_body(&callee_sym.0)?;
            return Some((BodyId(callee_sym.0), ib.func.view()));
        }
        if self.max_adj_hops <= 1 {
            return None;
        }
        let caller = self.frontier.get_inline_body(&from.0)?;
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
        let ib = self.frontier.get_inline_body(&callee_sym.0)?;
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
        let caller = self.frontier.get_inline_body(&from.0)?;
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
        self.frontier.get_inline_body(&id.0).map(|ib| ib.func.view())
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

/// Runs leaf inlining (16-instruction base cost, up to 32 instructions for annotated leaves)
/// and linear simplification (`simplify_linear`: SROA + `prop` + `dead`
/// + `coalesce_cfg`) in parallel over non-`#[cold]`, non-`#[noreturn]` `ColdFast` bodies.
///
/// Returns one entry per `cold_indices` slot: `Some(BatchLtoBody::ColdFast { .. })` when
/// optimized, or `None` when untouched (`#[cold]`/`#[noreturn]`, keeping the caller's original
/// `Func` with zero extra copy).
#[expect(clippy::too_many_arguments, reason = "parallel ColdFast trivial-leaf inline + linear simplify over cold slice, origins, adj graph, frontier, progress sink, alloc, and runner")]
fn optimize_cold_fast_bodies_par<R: LtoRunner, F: FrontierView + ?Sized>(
    cold_indices: &[usize],
    source: ColdFuncSource<'_>,
    batch_origins: &[BatchOrigin],
    batch_by_sym: &SymIndexMap,
    node_by_sym: &SymIndexMap,
    node_sccs: &[u32],
    adj_offsets: &[u32],
    adj: &[u32],
    frontier: &F,
    cold_policy: InlinePolicy,
    max_adj_hops: u8,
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
        max_adj_hops,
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
            let has_frontier_callee = frontier.may_have_inline_bodies()
                && orig
                    .funcs
                    .iter()
                    .any(|c| matches!(c, BuiltCallee::Symbol(s) if frontier.get_inline_body(&s.0).is_some()));
            let has_direct_call = has_frontier_callee
                && (0..view.len()).any(|i| matches!(view.op(i), Op::Call | Op::Invoke));
            if has_direct_call {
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
                    cold_policy,
                    &mut local_sums,
                    scratch,
                )
                .map_err(inline_err_to_simplify)?;
                let inlined_bodies = inlined.read.len();
                if inlined_bodies == 0 {
                    // Nothing inlined and slot-free: skip `simplify_linear` and `Func` clone,
                    // routing straight from LIR -> `EmitProfile::Fast` (`mra_fast`).
                    if view.slots.is_empty() {
                        return Ok(None);
                    }
                    let simplified = simplify_linear(view, scratch)?;
                    return Ok(Some(BatchLtoBody::ColdFast {
                        func: simplified.view().to_func_in(shared),
                        imported_refs: Vec::new_in(shared),
                        inlined_bodies: 0,
                    }));
                }
                let mut imp_shared: Vec<ImportedRef, SharedAlloc<'static>> =
                    Vec::with_capacity_in(inlined.imported_refs.len(), shared);
                imp_shared.extend_from_slice(inlined.imported_refs.as_slice());
                let simplified = simplify_linear(inlined.func.view(), scratch)?;
                Ok(Some(BatchLtoBody::ColdFast {
                    func: simplified.view().to_func_in(shared),
                    imported_refs: imp_shared,
                    inlined_bodies,
                }))
            } else {
                // Zero frontier calls and slot-free: skip `simplify_linear` and `Func` clone,
                // routing straight from LIR -> `EmitProfile::Fast` (`mra_fast`).
                if view.slots.is_empty() {
                    return Ok(None);
                }
                let simplified = simplify_linear(view, scratch)?;
                Ok(Some(BatchLtoBody::ColdFast {
                    func: simplified.view().to_func_in(shared),
                    imported_refs: Vec::new_in(shared),
                    inlined_bodies: 0,
                }))
            }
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
fn resolve_batch_or_frontier_ref<'b, F: FrontierView + ?Sized>(
    start_idx: usize,
    start_ref: RefId,
    lto_bodies: &[BatchLtoBody],
    batch_origins: &'b [BatchOrigin],
    batch_by_sym: &SymIndexMap,
    frontier: &'b F,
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
            if let Some(ib) = frontier.get_inline_body(&imp.source_body.0) {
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

fn put_owned_batch<C: ExportLtoCache>(
    cache: &C,
    entries: &[(bool, [u8; 32], Vec<u8, SharedAlloc<'static>>)],
) using alloc: Alloc<'_> {
    if entries.is_empty() {
        return;
    }
    let mut refs = guard(CapVec::with_capacity(entries.len()), alloc);
    for (is_tc, key, bytes) in entries {
        refs.0.push((*is_tc, *key, bytes.as_slice()));
    }
    cache.put_batch(refs.0.as_slice());
}

enum ParIbOutcome {
    Hit(Symbol, bool, [u8; 32], InlineBody),
    Miss(Symbol, bool, [u8; 32]),
    Corrupt([u8; 32]),
}

/// Loads the transitive closure (bounded by `max_depth`) of lower-SCC `InlineBody`s reachable from
/// `seed_syms`, probing and decoding `BLZOLT01` `InlineBody`s directly in parallel through
/// `cache.sync_reader()` (zero intermediate copies!) when available, falling back to the
/// coordinator cache only for keys absent from the read-only snapshot (e.g. written earlier in
/// the same LTO run and evicted from `frontier`; Rule 16).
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
    frontier: &mut CapMap<[u8; 32], InlineBody>,
    frontier_bytes: &mut usize,
    cache: &C,
    runner: &R,
    shared: SharedAlloc<'static>,
    alloc: Alloc<'_>,
) -> Result<(), ExportLtoError> {
    let mut wave = with alloc = alloc {
        guard(CapVec::with_capacity(seed_syms.len()), alloc)
    };
    let mut next_wave = guard(CapVec::new(), alloc);
    let mut seen = with alloc = alloc {
        guard(CapSet::with_capacity(seed_syms.len().saturating_mul(2)), alloc)
    };
    for &sym in seed_syms {
        if (with alloc = alloc { seen.0.insert(sym.0) }) {
            with alloc = alloc {
                wave.0.push(sym);
            }
        }
    }
    let sync_reader = cache.sync_reader();

    for depth in 0..=max_depth {
        if wave.0.is_empty() {
            break;
        }
        let mut present_syms = with alloc = alloc {
            guard(CapVec::with_capacity(wave.0.len()), alloc)
        };
        let mut missing_specs = guard(CapVec::new(), alloc);

        for &sym in wave.0.iter() {
            let Some(node_idx) = find_body_idx(node_by_sym, sym.0) else {
                continue;
            };
            let flags = node_flags.get(node_idx).copied().unwrap_or(NodeFlags::EMPTY);
            if !flags.has(NodeFlags::HAS_INLINE_BODY) {
                continue;
            }
            if frontier.contains_key(&sym.0) {
                with alloc = alloc {
                    present_syms.0.push(sym);
                }
                continue;
            }
            let Some(Some(base_lto_key)) = node_lto_keys.get(node_idx).copied() else {
                continue;
            };
            let lookup_key = if flags.has(NodeFlags::DEFERRED | NodeFlags::DEFERRED_CACHED) {
                inline_only_lto_key(base_lto_key)
            } else {
                base_lto_key
            };
            let is_tc = flags.has(NodeFlags::TOOLCHAIN);
            with alloc = alloc {
                missing_specs.0.push((sym, is_tc, lookup_key));
            }
        }

        if !missing_specs.0.is_empty() {
            let mut coord_fallback = guard(CapVec::new(), alloc);
            if let Some(reader) = sync_reader {
                let specs_slice = missing_specs.0.as_slice();
                let par_out = runner
                    .par_map(specs_slice.len(), shared, |i, _scratch| -> ParIbOutcome {
                        let Some(&(sym, is_tc, key)) = specs_slice.get(i) else {
                            return ParIbOutcome::Corrupt([0u8; 32]);
                        };
                        let mut decoded: Option<Option<InlineBody>> = None;
                        let hit = reader.get_slice_with(key, &mut |bytes| {
                            decoded = Some(
                                decode_lto_scc_header(bytes)
                                    .and_then(|hdr| hdr.inline_body_bytes)
                                    .and_then(|ib| decode_inline_body(ib, shared)),
                            );
                        });
                        if !hit {
                            return ParIbOutcome::Miss(sym, is_tc, key);
                        }
                        match decoded {
                            Some(Some(ib)) => ParIbOutcome::Hit(sym, is_tc, key, ib),
                            _ => ParIbOutcome::Corrupt(key),
                        }
                    })
                    .map_err(ExportLtoError::Optimize)?;
                for outcome in par_out {
                    match outcome {
                        ParIbOutcome::Hit(sym, is_tc, key, ib) => {
                            cache.touch_with_class(is_tc, key);
                            *frontier_bytes = frontier_bytes.saturating_add(ib.approx_bytes);
                            with alloc = Alloc::from(shared) {
                                frontier.insert(sym.0, ib);
                            }
                            with alloc = alloc {
                                present_syms.0.push(sym);
                            }
                        }
                        ParIbOutcome::Miss(sym, is_tc, key) => {
                            with alloc = alloc {
                                coord_fallback.0.push((sym, is_tc, key));
                            }
                        }
                        ParIbOutcome::Corrupt(key) => {
                            return Err(ExportLtoError::CorruptCache {
                                what: "BLZOLT01 InlineBody",
                                key,
                            });
                        }
                    }
                }
            } else {
                with alloc = alloc {
                    coord_fallback.0.extend_from_slice(missing_specs.0.as_slice());
                }
            }

            if !coord_fallback.0.is_empty() {
                let mut to_decode: Vec<(Symbol, [u8; 32], Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>> =
                    Vec::with_capacity_in(coord_fallback.0.len(), shared);
                for &(sym, is_tc, lto_key) in coord_fallback.0.iter() {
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
                        with alloc = Alloc::from(shared) {
                            frontier.insert(sym.0, ib);
                        }
                        with alloc = alloc {
                            present_syms.0.push(sym);
                        }
                    }
                }
            }
        }

        if depth < max_depth {
            next_wave.0.clear();
            for &sym in present_syms.0.iter() {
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
                        && (with alloc = alloc { seen.0.insert(next_sym.0) })
                    {
                        with alloc = alloc {
                            next_wave.0.push(next_sym);
                        }
                    }
                }
            }
            core::mem::swap(&mut wave, &mut next_wave);
        }
    }
    Ok(())
}

/// Scans a verified post-LTO LIR `view` and its `vtable_data` for every `Space::Func` reference
/// targeting a node in `node_by_sym` (excluding `self_node`), returning sorted unique node indices.
fn collect_post_lto_func_deps(
    self_node: usize,
    view: blaze_lir::View<'_>,
    funcs: &[BuiltCallee],
    vtable_data: &[(Symbol, Vec<u8, SharedAlloc<'static>>)],
    node_by_sym: &SymIndexMap,
    shared: SharedAlloc<'static>,
) -> Vec<usize, SharedAlloc<'static>> {
    let mut deps: Vec<usize, SharedAlloc<'static>> = Vec::new_in(shared);
    let mut push_sym = |sym: Symbol| {
        if let Some(target_u) = find_body_idx(node_by_sym, sym.0)
            && target_u != self_node
        {
            deps.push(target_u);
        }
    };
    let mut push_ref = |ref_id: RefId| {
        if let Some(rec) = view.refs.get(ref_id.index())
            && RefKind::from_word(rec.kind) == Some(RefKind::Func)
            && let Ok(place) = usize::try_from(rec.place)
            && let Some(&BuiltCallee::Symbol(sym)) = funcs.get(place)
        {
            push_sym(sym);
        }
    };
    for inst in 0..view.len() {
        match view.op(inst) {
            Op::Call | Op::Invoke | Op::TailCall => {
                if let Some(&data_at) = view.data.get(inst)
                    && let Ok(extra_idx) = usize::try_from(data_at)
                    && let Some(&ref_word) = view.extra.get(extra_idx)
                {
                    push_ref(RefId(ref_word));
                }
            }
            Op::FuncAddr => {
                if let Some(&ref_word) = view.data.get(inst) {
                    push_ref(RefId(ref_word));
                }
            }
            _ => {}
        }
    }
    for reloc in view.data_relocs {
        push_ref(RefId(reloc.target));
    }
    for (_, vt_bytes) in vtable_data.iter() {
        if let Ok(dv) = DatumView::read(vt_bytes.as_slice()) {
            for ti in 0..dv.targets() {
                let t = dv.target(ti);
                if t.space == Space::Func {
                    push_sym(t.symbol);
                }
            }
        }
    }
    deps.sort_unstable();
    deps.dedup();
    deps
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
    stage_b_rewritten: &[BodyId],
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
        if stage_b_rewritten.binary_search(&mb.id).is_ok() {
            continue;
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

struct StageBCallees<'a> {
    body: BodyId,
    directory: &'a dyn Bodies,
}

impl CalleeProvider for StageBCallees<'_> {
    fn lookup_callee(&self, ref_id: RefId) -> Option<CalleeInfo<'_>> {
        let (_, view) = self.directory.callee(self.body, ref_id)?;
        Some(CalleeInfo {
            // The frontier uses symbol identities, with cold/noreturn attributes in LIR.
            name: "",
            is_cold: view.head.attrs & FnAttrs::COLD != 0,
            is_panic: view.head.attrs & FnAttrs::NORETURN != 0,
            view,
        })
    }
}

fn optimize_export_stage_b(
    body: &mut ModuleBody<SharedAlloc<'static>>,
    level: OptLevel,
    machine: Machine,
    directory: &dyn Bodies,
    profile: Option<&PgoSiteTable<SharedAlloc<'static>>>,
    scratch: Alloc<'_>,
    shared: SharedAlloc<'static>,
) -> Result<bool, StageBOptError> {
    let view = body.func.view();
    let mut call_sites = Vec::new_in(scratch);
    let entry_count = profile.map_or(0, |profile| profile.body_weight(body.id));
    if let Some(profile) = profile {
        let sites = profile.site_entries();
        let start = sites.partition_point(|row| row.caller < body.id);
        call_sites.extend(
            sites[start..].iter().take_while(|row| row.caller == body.id)
                .filter(|row| view.ops.get(row.site_inst as usize) == Some(&(Op::Call as u8)))
                .map(|row| CallSiteWeight { inst: row.site_inst, count: row.weight }),
        );
    }
    let defaults = StageBOptConfig::for_arch(machine.arch, level);
    let simd_width = if machine.arch == Arch::X86_64 && machine.features & Machine::AVX2 == 0 {
        TargetSimdWidth::Neon128
    } else {
        defaults.simd_width
    };
    let mut pgo_config = defaults.pgo_config;
    // Per-body LTO rewrites one `ModuleBody` in place without registering synthesized helper bodies.
    pgo_config.enable_fastpath_split = false;
    pgo_config.enable_sese_outline = false;
    let config = StageBOptConfig {
        opt_level: defaults.opt_level,
        simd_width,
        egraph_fuel: defaults.egraph_fuel,
        autovec_fuel: defaults.autovec_fuel,
        rust_mem_config: defaults.rust_mem_config,
        pgo_config,
        dependence_oracle: defaults.dependence_oracle,
        // The F4 record projects body and call-site weights, independently of block/edge counters.
        pgo_profile: PgoProfileView { entry_count, call_sites: call_sites.as_slice(), ..PgoProfileView::default() },
        callees: StageBCallees { body: body.id, directory },
    };
    let out = optimize_stage_b_pipeline(view, &config, scratch)?;
    let optimized_func = out.drop_helpers_with(scratch);
    if optimized_func.view() == view {
        return Ok(false);
    }
    body.func = optimized_func.view().to_func_in(shared);
    Ok(true)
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
fn find_callee_decl<'a, F: FrontierView + ?Sized>(
    sym: Symbol,
    batch_origins: &'a [BatchOrigin],
    scc_members: &[usize],
    adj_callee_syms: &[Symbol],
    frontier: &'a F,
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
        && let Some(ib) = frontier.get_inline_body(&sym.0)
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
fn devirt_batch_cha_and_vtable<F: FrontierView + ?Sized>(
    mod_bodies: &mut [ModuleBody<SharedAlloc<'static>>],
    batch_origins: &mut [BatchOrigin],
    batch_by_sym: &SymIndexMap,
    node_symbols: &[Symbol],
    node_scc: &[u32],
    adj_offsets: &[u32],
    adj: &[u32],
    batch_profiles: &[EmitProfile],
    frontier: &F,
    shared: SharedAlloc<'static>,
) -> Result<(), ExportLtoError> using alloc: Alloc<'_> {
    let bn = mod_bodies.len().min(batch_origins.len());
    if bn == 0 {
        return Ok(());
    }

    // Fast path: skip all work when no non-Fast body in this batch has a non-cold `Op::CallIndirect`.
    let mut any_indirect = false;
    for b_idx in 0..bn {
        if batch_profiles.get(b_idx).copied().unwrap_or(EmitProfile::Fast) == EmitProfile::Fast {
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
    let mut batch_sig_fps = guard(CapVec::with_capacity(bn), alloc);
    let mut batch_sccs = guard(CapVec::with_capacity(bn), alloc);
    for b_idx in 0..bn {
        let fp = mod_bodies
            .get(b_idx)
            .and_then(|mb| sig_fingerprint(mb.func.view(), SigId(mb.func.view().head.sig)));
        batch_sig_fps.0.push(fp);
        let scc_id = batch_origins
            .get(b_idx)
            .and_then(|o| node_scc.get(o.node_idx).copied());
        batch_sccs.0.push(scc_id);
    }

    // Pre-index batch members by SCC in `O(bn)` so each indirect-call site looks up its SCC
    // peers in `O(|SCC|)` instead of scanning all `bn` batch origins (`O(bn^2)`).
    let mut scc_member_map = guard(CapMap::with_capacity(bn), alloc);
    for (m, o) in batch_origins.iter().take(bn).enumerate() {
        if let Some(&scc_id) = node_scc.get(o.node_idx) {
            scc_member_map.0
                .entry(scc_id)
                .or_insert_with(|| Covariant::new(CapVec::new(), alloc))
                .push(m);
        }
    }

    let mut exact_vt_slots = guard(CapVec::new(), alloc);
    let mut dyn_vt_slots = guard(CapVec::new(), alloc);
    let mut addr_taken_by_sig = guard(CapVec::new(), alloc);
    let mut adj_callee_syms = guard(CapVec::new(), alloc);

    for b_idx in 0..bn {
        if batch_profiles.get(b_idx).copied().unwrap_or(EmitProfile::Fast) == EmitProfile::Fast {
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

        let scc_members: &[usize] = scc_member_map.0
            .get(&my_scc)
            .map_or(&[], |members| members.as_slice());

        // Collect sorted, deduplicated cross-SCC `adj` callees of this SCC (the exact external
        // symbols hashed by `compute_scc_lto_keys`, Rule 21).
        adj_callee_syms.0.clear();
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
                    adj_callee_syms.0.push(csym);
                }
            }
        }
        adj_callee_syms.0.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        dedup_sorted(&mut adj_callee_syms.0);

        exact_vt_slots.0.clear();
        dyn_vt_slots.0.clear();
        addr_taken_by_sig.0.clear();

        let absorb_vtable = |vsym: Symbol,
                             vt_bytes: &[u8],
                             exact_out: &mut CapVec<(Symbol, i32, Symbol)>,
                             dyn_out: &mut CapVec<(i32, Symbol)>| {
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
                && batch_sccs.0.get(bi).copied().flatten() == Some(my_scc)
            {
                return batch_sig_fps.0.get(bi).copied().flatten();
            }
            if adj_callee_syms.0.binary_search_by(|s| s.0.cmp(&sym.0)).is_ok() {
                return frontier
                    .get_inline_body(&sym.0)
                    .and_then(|ib| sig_fingerprint(ib.func.view(), SigId(ib.func.view().head.sig)));
            }
            None
        };

        for &csym in adj_callee_syms.0.iter() {
            if let Some(ib) = frontier.get_inline_body(&csym.0) {
                for (vsym, bytes) in ib.vtable_data.iter() {
                    absorb_vtable(*vsym, bytes.as_slice(), &mut exact_vt_slots.0, &mut dyn_vt_slots.0);
                }
            }
        }
        for &m in scc_members.iter() {
            let Some(m_orig) = batch_origins.get(m) else {
                continue;
            };
            for (vsym, bytes) in m_orig.vtable_data.iter() {
                absorb_vtable(*vsym, bytes.as_slice(), &mut exact_vt_slots.0, &mut dyn_vt_slots.0);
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
                        addr_taken_by_sig.0.push((fp, fsym));
                    }
                }
                for reloc in mv.data_relocs {
                    if let Some(rec) = m_orig.orig_refs.get(RefId(reloc.target).index())
                        && RefKind::from_word(rec.kind) == Some(RefKind::Func)
                        && let Some(Callee::Symbol(fsym)) = m_orig.callee_at(rec.place)
                        && let Some(fp) = lookup_sig_fp(fsym)
                    {
                        addr_taken_by_sig.0.push((fp, fsym));
                    }
                }
            }
        }

        exact_vt_slots.0.sort_unstable_by(|a, b| a.0.0.cmp(&b.0.0).then_with(|| a.1.cmp(&b.1)).then_with(|| a.2.0.cmp(&b.2.0)));
        dedup_sorted(&mut exact_vt_slots.0);
        dyn_vt_slots.0.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.0.cmp(&b.1.0)));
        dedup_sorted(&mut dyn_vt_slots.0);
        addr_taken_by_sig.0.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.0.cmp(&b.1.0)));
        dedup_sorted(&mut addr_taken_by_sig.0);

        // Phase 1: Plan direct unguarded targets (`FuncAddr` and concrete known-vtable slot loads).
        let mut direct_ready = guard(CapVec::new(), alloc);
        let mut direct_syms = guard(CapVec::new(), alloc);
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
                    direct_ready.0.push(DirectTarget::new(inst_u32, callee_ref, sig_id));
                    continue;
                }
                if let Some((Some(vt_ref), off, sig_id)) = find_vtable_load_site(view, inst)
                    && let Some(vrec) = orig.orig_refs.get(vt_ref.index())
                    && RefKind::from_word(vrec.kind) == Some(RefKind::Vtable)
                    && let Ok(vplace) = usize::try_from(vrec.place)
                    && let Some(&vsym) = orig.vtables.get(vplace)
                {
                    let start = exact_vt_slots.0.partition_point(|e| (e.0.0, e.1) < (vsym.0, off));
                    if let Some(&(ev_sym, ev_off, callee_sym)) = exact_vt_slots.0.get(start)
                        && ev_sym == vsym
                        && ev_off == off
                    {
                        direct_syms.0.push((inst_u32, sig_id, callee_sym));
                    }
                }
            }
        }
        // Resolve declarations for `direct_syms` before mutating `batch_origins[b_idx]`.
        let mut resolved_direct = guard(CapVec::new(), alloc);
        for &(inst_u32, sig_id, callee_sym) in direct_syms.0.iter() {
            if let Some((tabled, name_bytes)) =
                find_callee_decl(callee_sym, batch_origins, scc_members, adj_callee_syms.0.as_slice(), frontier)
            {
                let mut name_copy = Vec::with_capacity_in(name_bytes.len(), shared);
                name_copy.extend_from_slice(name_bytes);
                resolved_direct.0.push((inst_u32, sig_id, callee_sym, tabled, name_copy));
            }
        }
        if let (Some(mb), Some(orig)) = (mod_bodies.get_mut(b_idx), batch_origins.get_mut(b_idx)) {
            for (inst_u32, sig_id, callee_sym, tabled, name_copy) in resolved_direct.0.iter() {
                if let Some(callee_ref) = ensure_batch_callee_ref(
                    mb,
                    orig,
                    *callee_sym,
                    &(*tabled, name_copy.as_slice()),
                    shared,
                ) {
                    direct_ready.0.push(DirectTarget::new(*inst_u32, callee_ref, *sig_id));
                }
            }
            if !direct_ready.0.is_empty() {
                let dev = direct_devirt(mb.func.view(), direct_ready.0.as_slice(), alloc)
                    .map_err(ExportLtoError::Optimize)?;
                if dev.stats.sites_devirtualized > 0 {
                    mb.func = dev.func.view().to_func_in(shared);
                }
            }
        }

        // Phase 1.5: Intraprocedural closed-set defunctionalization (`defunctionalize_auto`) with
        // `ClosedDefault::ColdIndirectFallback` so local multi-target `FuncAddr` closures collapse
        // into dense `Op::Switch` + direct `Op::Call`s while preserving open-world safety.
        if let Some(mb) = mod_bodies.get_mut(b_idx) {
            let has_non_cold_indirect = (0..mb.func.view().len()).any(|i| {
                let v = mb.func.view();
                v.op(i) == Op::CallIndirect
                    && !Flags(v.flags.get(i).copied().unwrap_or(0)).contains(Flags::COLD)
            });
            if has_non_cold_indirect {
                let (def_func, def_stats) = defunctionalize_auto(
                    mb.func.view(),
                    DEFAULT_MAX_AUTO_TARGETS,
                    ClosedDefault::ColdIndirectFallback,
                    alloc,
                )
                .map_err(ExportLtoError::Optimize)?;
                if def_stats.sites_defunctionalized > 0 || def_stats.sites_devirt_direct > 0 {
                    mb.func = def_func.view().to_func_in(shared);
                }
            }
        }

        // Phase 2: Guarded mono/bimorphic `speculative_devirt` for remaining non-cold indirect
        // calls (dynamic vtable slot loads + signature-matched CHA candidates).
        let mut guarded_syms = guard(CapVec::new(), alloc);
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
                    let start = dyn_vt_slots.0.partition_point(|e| e.0 < off);
                    let mut end = start;
                    while dyn_vt_slots.0.get(end).is_some_and(|e| e.0 == off) {
                        end += 1;
                    }
                    let mut matched: [Option<Symbol>; 3] = [None; 3];
                    let mut mlen = 0usize;
                    for &(_, csym) in dyn_vt_slots.0.get(start..end).unwrap_or(&[]) {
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
                        guarded_syms.0.push((inst_u32, sig_id, c1, None));
                        continue;
                    }
                    if mlen == 2
                        && let (Some(c1), Some(c2)) = (matched[0], matched[1])
                    {
                        guarded_syms.0.push((inst_u32, sig_id, c1, Some(c2)));
                        continue;
                    }
                }

                // Fallback: signature-matched SCC address-taken candidates (1 or 2 targets).
                let start = addr_taken_by_sig.0.partition_point(|e| e.0 < call_sig_fp);
                let mut end = start;
                while addr_taken_by_sig.0.get(end).is_some_and(|e| e.0 == call_sig_fp) {
                    end += 1;
                }
                let count = end.saturating_sub(start);
                if count == 1
                    && let Some(&(_, c1)) = addr_taken_by_sig.0.get(start)
                {
                    guarded_syms.0.push((inst_u32, sig_id, c1, None));
                } else if count == 2
                    && let (Some(&(_, c1)), Some(&(_, c2))) =
                        (addr_taken_by_sig.0.get(start), addr_taken_by_sig.0.get(start + 1))
                {
                    guarded_syms.0.push((inst_u32, sig_id, c1, Some(c2)));
                }
            }
        }
        if !guarded_syms.0.is_empty() {
            let mut resolved_guarded = guard(CapVec::new(), alloc);
            for &(inst_u32, sig_id, c1, c2_opt) in guarded_syms.0.iter() {
                let Some((t1, n1)) =
                    find_callee_decl(c1, batch_origins, scc_members, adj_callee_syms.0.as_slice(), frontier)
                else {
                    continue;
                };
                let mut copy1 = Vec::with_capacity_in(n1.len(), shared);
                copy1.extend_from_slice(n1);
                let second = c2_opt.and_then(|c2| {
                    let (t2, n2) =
                        find_callee_decl(c2, batch_origins, scc_members, adj_callee_syms.0.as_slice(), frontier)?;
                    let mut copy2 = Vec::with_capacity_in(n2.len(), shared);
                    copy2.extend_from_slice(n2);
                    Some((c2, t2, copy2))
                });
                resolved_guarded.0.push((inst_u32, sig_id, c1, t1, copy1, second));
            }
            if let (Some(mb), Some(orig)) = (mod_bodies.get_mut(b_idx), batch_origins.get_mut(b_idx)) {
                let mut targets = guard(CapVec::with_capacity(resolved_guarded.0.len()), alloc);
                for (inst_u32, sig_id, c1, t1, n1, second) in resolved_guarded.0.iter() {
                    let Some(r1) = ensure_batch_callee_ref(mb, orig, *c1, &(*t1, n1.as_slice()), shared) else {
                        continue;
                    };
                    if let Some((c2, t2, n2)) = second
                        && let Some(r2) = ensure_batch_callee_ref(mb, orig, *c2, &(*t2, n2.as_slice()), shared)
                    {
                        targets.0.push(IndirectTarget::bimorphic(*inst_u32, r1, 50, r2, 50, *sig_id));
                    } else {
                        targets.0.push(IndirectTarget::monomorphic(*inst_u32, r1, *sig_id, 100));
                    }
                }
                if !targets.0.is_empty() {
                    let dev = speculative_devirt(mb.func.view(), targets.0.as_slice(), 80, alloc)
                        .map_err(ExportLtoError::Optimize)?;
                    if dev.stats.sites_devirtualized > 0 {
                        mb.func = dev.func.view().to_func_in(shared);
                    }
                }
            }
        }

        // Phase 3: Whole-program closed-set defunctionalization (`defunc::defunctionalize`) for
        // remaining non-cold `Op::CallIndirect` sites with `2..=16` SCC-pure dynamic vtable or
        // address-taken signature candidates. Always uses `ClosedDefault::ColdIndirectFallback` so
        // any external/FFI-supplied callee remains 100% sound.
        const MAX_BATCH_DEFUNC_TARGETS: usize = 16;
        let mut defunc_sites_meta = guard(CapVec::new(), alloc);
        let mut defunc_cand_syms = guard(CapVec::new(), alloc);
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
                let Some(es) = view.data.get(inst).and_then(|&d| usize::try_from(d).ok()) else {
                    continue;
                };
                let Some(&sig_word) = view.extra.get(es.saturating_add(1)) else { continue };
                let sig_id = SigId(sig_word);
                let Some(call_sig_fp) = sig_fingerprint(view, sig_id) else { continue };

                let cand_start = defunc_cand_syms.0.len();
                let mut overflowed = false;
                let mut handled_vtable = false;
                if let Some((None, off, _)) = find_vtable_load_site(view, inst) {
                    handled_vtable = true;
                    let start = dyn_vt_slots.0.partition_point(|e| e.0 < off);
                    let mut end = start;
                    while dyn_vt_slots.0.get(end).is_some_and(|e| e.0 == off) {
                        end += 1;
                    }
                    for &(_, csym) in dyn_vt_slots.0.get(start..end).unwrap_or(&[]) {
                        if let Some(cfp) = lookup_sig_fp(csym)
                            && cfp != call_sig_fp
                        {
                            continue;
                        }
                        if !defunc_cand_syms.0[cand_start..].contains(&csym) {
                            if defunc_cand_syms.0.len().saturating_sub(cand_start) >= MAX_BATCH_DEFUNC_TARGETS {
                                overflowed = true;
                                break;
                            }
                            defunc_cand_syms.0.push(csym);
                        }
                    }
                }
                if !handled_vtable {
                    let start = addr_taken_by_sig.0.partition_point(|e| e.0 < call_sig_fp);
                    let mut end = start;
                    while addr_taken_by_sig.0.get(end).is_some_and(|e| e.0 == call_sig_fp) {
                        end += 1;
                    }
                    let count = end.saturating_sub(start);
                    if (2..=MAX_BATCH_DEFUNC_TARGETS).contains(&count) {
                        for &(_, csym) in addr_taken_by_sig.0.get(start..end).unwrap_or(&[]) {
                            defunc_cand_syms.0.push(csym);
                        }
                    }
                }
                let cand_len = defunc_cand_syms.0.len().saturating_sub(cand_start);
                if !overflowed && (2..=MAX_BATCH_DEFUNC_TARGETS).contains(&cand_len) {
                    defunc_sites_meta.0.push((inst_u32, sig_id, cand_start, cand_len));
                } else {
                    defunc_cand_syms.0.truncate(cand_start);
                }
            }
        }
        if !defunc_sites_meta.0.is_empty() {
            let mut resolved_cands = guard(CapVec::with_capacity(defunc_cand_syms.0.len()), alloc);
            let mut resolved_meta = guard(CapVec::with_capacity(defunc_sites_meta.0.len()), alloc);
            for &(inst_u32, sig_id, start, len) in defunc_sites_meta.0.iter() {
                let r_start = resolved_cands.0.len();
                let mut all_ok = true;
                for &csym in defunc_cand_syms.0.get(start..start + len).unwrap_or(&[]) {
                    if let Some((tabled, name_bytes)) = find_callee_decl(
                        csym,
                        batch_origins,
                        scc_members,
                        adj_callee_syms.0.as_slice(),
                        frontier,
                    ) {
                        let mut copy = Vec::with_capacity_in(name_bytes.len(), shared);
                        copy.extend_from_slice(name_bytes);
                        resolved_cands.0.push((csym, tabled, copy));
                    } else {
                        all_ok = false;
                        break;
                    }
                }
                let r_len = resolved_cands.0.len().saturating_sub(r_start);
                if all_ok && r_len >= 2 {
                    resolved_meta.0.push((inst_u32, sig_id, r_start, r_len));
                } else {
                    resolved_cands.0.truncate(r_start);
                }
            }
            if !resolved_meta.0.is_empty()
                && let (Some(mb), Some(orig)) = (mod_bodies.get_mut(b_idx), batch_origins.get_mut(b_idx))
            {
                let mut ref_pool = guard(CapVec::with_capacity(resolved_cands.0.len()), alloc);
                let mut ref_ranges = guard(CapVec::with_capacity(resolved_meta.0.len()), alloc);
                for &(inst_u32, sig_id, start, len) in resolved_meta.0.iter() {
                    let p_start = ref_pool.0.len();
                    let mut all_ok = true;
                    for (csym, tabled, name_copy) in resolved_cands.0.get(start..start + len).unwrap_or(&[]) {
                        if let Some(r) = ensure_batch_callee_ref(
                            mb,
                            orig,
                            *csym,
                            &(*tabled, name_copy.as_slice()),
                            shared,
                        ) {
                            if !ref_pool.0[p_start..].contains(&r) {
                                ref_pool.0.push(r);
                            }
                        } else {
                            all_ok = false;
                            break;
                        }
                    }
                    let p_len = ref_pool.0.len().saturating_sub(p_start);
                    if all_ok && p_len >= 2 {
                        ref_ranges.0.push((inst_u32, sig_id, p_start, p_len));
                    } else {
                        ref_pool.0.truncate(p_start);
                    }
                }
                if !ref_ranges.0.is_empty() {
                    let mut sites = guard(CapVec::with_capacity(ref_ranges.0.len()), alloc);
                    for &(inst_u32, sig_id, p_start, p_len) in ref_ranges.0.iter() {
                        sites.0.push(
                            DefuncSite::from_callee_set(
                                inst_u32,
                                sig_id,
                                &ref_pool.0[p_start..p_start + p_len],
                            )
                            .with_default_policy(ClosedDefault::ColdIndirectFallback),
                        );
                    }
                    let (def_func, def_stats) = defunctionalize(mb.func.view(), sites.0.as_slice(), alloc)
                        .map_err(ExportLtoError::Optimize)?;
                    if def_stats.sites_defunctionalized > 0 || def_stats.sites_devirt_direct > 0 {
                        mb.func = def_func.view().to_func_in(shared);
                    }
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
struct BatchAbiNames<'b, F: FrontierView + ?Sized> {
    b_idx: usize,
    lto_slice: &'b [BatchLtoBody],
    origins: &'b [BatchOrigin],
    batch_by_sym: &'b SymIndexMap,
    frontier: &'b F,
}

impl<'b, F: FrontierView + ?Sized> Names for BatchAbiNames<'b, F> {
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

const EMPTY_CALLEES: &[usize] = &[];

/// Runs [`plan_module_abi`] once over the post-LTO batch for AArch64, producing:
/// - interprocedural caller-avoidance [`ScratchOrder`]s,
/// - `ColdPreserveAll` flags for eligible internal cold helpers (100% AAPCS64 arg-compatible),
/// - strictly SCC-closed, `misel`-verified `InternalFast` flags for wide-argument (`> 8` GPR or
///   `> 8` FP) helpers whose every caller in the entire program lives in the same SCC and passes
///   `can_use_internal_fast_a64(..., Caller)`.
#[expect(clippy::too_many_arguments, reason = "Zero-ABI module planning over post-LTO SCC, external-ref proof, hot mask, frontier, and machine")]
fn plan_batch_zero_abi<'a, F: FrontierView + ?Sized>(
    lto_slice: &[BatchLtoBody],
    origins_slice: &[BatchOrigin],
    batch_by_sym: &SymIndexMap,
    frontier: &F,
    node_sccs: &[u32],
    node_flags: &[NodeFlags],
    batch_profiles: &[EmitProfile],
    machine: Machine,
    alloc: Alloc<'a>,
) -> Guarded<'a, CapVec<BatchFnAbiDecision>> {
    let bn = lto_slice.len().min(origins_slice.len());
    let mut decisions = with alloc = alloc {
        guard(CapVec::<BatchFnAbiDecision>::with_capacity(bn), alloc)
    };
    let any_hot = batch_profiles.iter().take(bn).any(|&p| p != EmitProfile::Fast);
    if bn == 0 || !any_hot || machine.arch != Arch::Arm64 {
        for _ in 0..bn {
            with alloc = alloc {
                decisions.0.push(BatchFnAbiDecision {
                    scratch_order: None,
                    preserve_all_cold: false,
                    internal_fast: false,
                });
            }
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
    let mut direct_callees = with alloc = alloc {
        guard(CapVec::<Covariant<'a, CapVec<usize>>>::with_capacity(bn), alloc)
    };
    let mut intra_callers = with alloc = alloc {
        guard(CapVec::<Covariant<'a, CapVec<usize>>>::with_capacity(bn), alloc)
    };
    let mut address_taken = with alloc = alloc {
        guard(CapVec::<bool>::with_capacity(bn), alloc)
    };
    for _ in 0..bn {
        with alloc = alloc {
            direct_callees.0.push(Covariant::new(CapVec::new(), alloc));
        }
        with alloc = alloc {
            intra_callers.0.push(Covariant::new(CapVec::new(), alloc));
        }
        with alloc = alloc {
            address_taken.0.push(false);
        }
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
                        && let Some(slot) = address_taken.0.get_mut(target_b)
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
                        if let Some(row) = direct_callees.0.get_mut(b_idx) {
                            with alloc = alloc {
                                row.push(c_bidx);
                            }
                        }
                        if let Some(callers) = intra_callers.0.get_mut(c_bidx) {
                            with alloc = alloc {
                                callers.push(b_idx);
                            }
                        }
                    }
                }
                Op::FuncAddr => {
                    if let Some(&rw) = view.data.get(inst)
                        && let Some(t_bidx) = resolve_batch_callee(b_idx, RefId(rw))
                        && let Some(slot) = address_taken.0.get_mut(t_bidx)
                    {
                        *slot = true;
                    }
                }
                _ => {}
            }
        }
        for reloc in view.data_relocs {
            if let Some(t_bidx) = resolve_batch_callee(b_idx, RefId(reloc.target))
                && let Some(slot) = address_taken.0.get_mut(t_bidx)
            {
                *slot = true;
            }
        }
    }
    for row in direct_callees.0.iter_mut() {
        row.sort_unstable();
        dedup_sorted(row);
    }
    for row in intra_callers.0.iter_mut() {
        row.sort_unstable();
        dedup_sorted(row);
    }

    // 2. Assemble `AbiFnInput`s and run `blaze_emit::plan_module_abi`.
    let mut abi_inputs = with alloc = alloc {
        guard(CapVec::<AbiFnInput<'_>>::with_capacity(bn), alloc)
    };
    for b_idx in 0..bn {
        let Some(opt) = lto_slice.get(b_idx) else { break };
        let Some(orig) = origins_slice.get(b_idx) else { break };
        let view = opt.view();
        let is_hot_opt = batch_profiles.get(b_idx).copied().unwrap_or(EmitProfile::Fast) != EmitProfile::Fast;
        let is_root = node_flags.get(orig.node_idx).is_some_and(|f| f.has(NodeFlags::ROOT));
        // Cold bodies stay on standard C/Rust AAPCS64 ABI (`is_exported = true`), zero custom ABI mismatch.
        let is_exported = is_root || orig.force_emitted || !is_hot_opt;
        let is_addr_taken = address_taken.0.get(b_idx).copied().unwrap_or(false);
        let is_cold = (view.head.attrs & FnAttrs::COLD) != 0;
        let callees = direct_callees.0.get(b_idx).map_or(EMPTY_CALLEES, |rows| rows.as_slice());
        let (gpr_pressure, fp_pressure) = if is_hot_opt {
            estimate_caller_live_pressure(view)
        } else {
            (RegSet::EMPTY, RegSet::EMPTY)
        };
        with alloc = alloc {
            abi_inputs.0.push(AbiFnInput {
                view,
                is_exported,
                address_taken: is_addr_taken,
                is_cold,
                direct_callees: callees,
                caller_live_pressure_gprs: gpr_pressure,
                caller_live_pressure_fps: fp_pressure,
            });
        }
    }
    let abi_plan = plan_module_abi(abi_inputs.0.as_slice(), ZeroAbiOpts::arm64_export(), alloc);

    // 3. Confirm `InternalFast` ONLY for strictly SCC-closed wide-arg hot helpers whose callee and
    //    every intra-SCC hot caller pass `can_use_internal_fast_a64` (zero ABI mismatch!).
    for b_idx in 0..bn {
        let is_hot_opt = batch_profiles.get(b_idx).copied().unwrap_or(EmitProfile::Fast) != EmitProfile::Fast;
        if !is_hot_opt {
            with alloc = alloc {
                decisions.0.push(BatchFnAbiDecision {
                    scratch_order: None,
                    preserve_all_cold: false,
                    internal_fast: false,
                });
            }
            continue;
        }
        let Some(plan) = abi_plan.plans.get(b_idx) else {
            with alloc = alloc {
                decisions.0.push(BatchFnAbiDecision {
                    scratch_order: None,
                    preserve_all_cold: false,
                    internal_fast: false,
                });
            }
            continue;
        };
        let Some(orig) = origins_slice.get(b_idx) else {
            with alloc = alloc {
                decisions.0.push(BatchFnAbiDecision {
                    scratch_order: None,
                    preserve_all_cold: false,
                    internal_fast: false,
                });
            }
            continue;
        };
        let Some(opt) = lto_slice.get(b_idx) else {
            with alloc = alloc {
                decisions.0.push(BatchFnAbiDecision {
                    scratch_order: None,
                    preserve_all_cold: false,
                    internal_fast: false,
                });
            }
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
        let is_addr_taken = address_taken.0.get(b_idx).copied().unwrap_or(true);
        let callers = intra_callers.0.get(b_idx).map_or(EMPTY_CALLEES, |rows| rows.as_slice());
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
                    if batch_profiles.get(caller_b).copied().unwrap_or(EmitProfile::Fast) == EmitProfile::Fast {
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

        with alloc = alloc {
            decisions.0.push(BatchFnAbiDecision {
                scratch_order,
                preserve_all_cold,
                internal_fast,
            });
        }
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
    let ranked = with alloc = scratch {
        let n = body_heats.len();
        let mut sym_index = guard(CapMap::with_capacity(n), alloc);
        for (idx, info) in body_heats.iter().enumerate() {
            sym_index.0.insert(info.symbol.0, idx);
        }

        let mut hot_edges = guard(CapVec::new(), alloc);
        for &(caller_sym, callee_sym) in call_edges.iter() {
            if caller_sym == callee_sym {
                continue;
            }
            let Some(&caller_idx) = sym_index.0.get(&caller_sym.0) else {
                continue;
            };
            let Some(&callee_idx) = sym_index.0.get(&callee_sym.0) else {
                continue;
            };
            let caller_ok = body_heats.get(caller_idx).is_some_and(|b| b.can_receive_caller_bonus);
            let callee_hot = body_heats.get(callee_idx).is_some_and(|b| b.is_hot_leaf);
            if caller_ok && callee_hot {
                hot_edges.0.push((caller_idx, callee_idx));
            }
        }
        hot_edges.0.sort_unstable();

        let mut caller_bonus = guard(CapVec::with_capacity(n), alloc);
        caller_bonus.0.resize(n, 0);
        let mut caller_max_callee = guard(CapVec::with_capacity(n), alloc);
        caller_max_callee.0.resize(n, 0);

        let mut prev_edge: Option<(usize, usize)> = None;
        for &(caller_idx, callee_idx) in hot_edges.0.iter() {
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
            if let Some(slot) = caller_bonus.0.get_mut(caller_idx) {
                *slot = u64::saturating_add(*slot, delta);
            }
            if let Some(max_slot) = caller_max_callee.0.get_mut(caller_idx)
                && callee_heat > *max_slot
            {
                *max_slot = callee_heat;
            }
        }

        let mut ranked = guard(CapVec::with_capacity(n), alloc);
        for (idx, &info) in body_heats.iter().enumerate() {
            if !info.eligible {
                continue;
            }
            let raw_bonus = caller_bonus.0.get(idx).copied().unwrap_or(0);
            let max_callee = caller_max_callee.0.get(idx).copied().unwrap_or(0);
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
            ranked.0.push(HotCandidate { symbol: info.symbol, tier, score, is_seed: info.is_seed });
        }

        ranked.0.sort_unstable_by(|a, b| {
            b.tier
                .cmp(&a.tier)
                .then_with(|| b.score.cmp(&a.score))
                .then_with(|| b.is_seed.cmp(&a.is_seed))
                .then_with(|| a.symbol.0.cmp(&b.symbol.0))
        });
        ranked
    };
    let mut hot_symbols: AVec<'a, Symbol> = Vec::with_capacity_in(ranked.0.len(), alloc);
    for item in ranked.0.iter() {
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

/// Computes deterministic upfront LPT (Longest-Processing-Time-first) critical-path priorities
/// across every Tarjan SCC in one `O(V + E)` reverse-Tarjan pass:
///
/// `weight(scc) = self_weight(scc) + max(weight(parent))`
///
/// where `self_weight(scc) = sum_{u in scc} body_bytes_est[u] + out_deg * 32 + comp_len * 64`.
/// Heavy straggler SCCs and deep critical chains always launch first while tiny leaves fill the
/// gaps beside them (Rule 100: zero batch barriers, minimal tail latency).
fn compute_scc_lpt_critical_path_priorities<'a, A: core::alloc::Allocator>(
    sccs: &SccOrder<A>,
    adj_offsets: &[u32],
    scc_callers_offsets: &[usize],
    scc_callers: &[u32],
    node_body_bytes_est: &[u64],
    alloc: Alloc<'a>,
) -> Guarded<'a, CapVec<u64>> {
    let num_sccs = sccs.len();
    let mut weights = with alloc = alloc {
        guard(CapVec::<u64>::from_elem(0, num_sccs), alloc)
    };
    for scc_idx in (0..num_sccs).rev() {
        let comp = sccs.component(scc_idx);
        let (out_deg, comp_len) = scc_lpt_weight(scc_idx, sccs, adj_offsets);
        let mut body_est = 0u64;
        for &node_u32 in comp {
            let u = u32_idx(node_u32);
            body_est = body_est.saturating_add(node_body_bytes_est.get(u).copied().unwrap_or(0));
        }
        let deg_bonus = u64::try_from(out_deg).unwrap_or(u64::MAX).saturating_mul(32);
        let len_bonus = u64::try_from(comp_len).unwrap_or(u64::MAX).saturating_mul(64);
        let self_weight = body_est.saturating_add(deg_bonus).saturating_add(len_bonus).max(1);

        let start = scc_callers_offsets.get(scc_idx).copied().unwrap_or(0);
        let end = scc_callers_offsets.get(scc_idx.saturating_add(1)).copied().unwrap_or(start);
        let mut max_parent = 0u64;
        for &caller_u32 in scc_callers.get(start..end).unwrap_or(&[]) {
            let caller = u32_idx(caller_u32);
            let pw = weights.0.get(caller).copied().unwrap_or(0);
            if pw > max_parent {
                max_parent = pw;
            }
        }
        if let Some(slot) = weights.0.get_mut(scc_idx) {
            *slot = self_weight.saturating_add(max_parent);
        }
    }
    weights
}

/// Builds a deterministic LPT dispatch permutation of `0..lto_bodies.len()` for parallel opt
/// machine-code emission: hot opt bodies first, then descending by post-LTO `(insts, blocks)` so
/// the largest post-inline functions always start at `t = 0`, breaking ties by `(node_idx, b_idx)`
/// ascending (Rule 25).
fn lpt_emit_order<'a, T: HasLirView>(
    lto_bodies: &[T],
    origins: &[BatchOrigin],
    alloc: Alloc<'a>,
) -> Guarded<'a, CapVec<usize>> {
    let bn = lto_bodies.len().min(origins.len());
    let mut order = with alloc = alloc {
        guard(CapVec::<usize>::with_capacity(bn), alloc)
    };
    for b_idx in 0..bn {
        with alloc = alloc {
            order.0.push(b_idx);
        }
    }
    order.0.sort_unstable_by(|&a, &b| {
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

struct ParProbedMember {
    u: usize,
    row: usize,
    sym: Symbol,
    is_tc: bool,
    chosen_key: [u8; 32],
    status: CachedLtoStatus,
    clobbers: CallClobbers,
    inlined_bodies: u32,
    heat: BodyHeat,
    pgo_body_weight: u64,
    escape_mask: u64,
    has_inline_body: bool,
    hot_callees: Vec<Symbol, SharedAlloc<'static>>,
    extra_declared: Vec<DeclaredRow, SharedAlloc<'static>>,
    target_func_decls: Vec<DeclaredRow, SharedAlloc<'static>>,
    target_statics: Vec<ItemKey, SharedAlloc<'static>>,
    target_tls: Vec<ItemKey, SharedAlloc<'static>>,
    live_targets: Vec<usize, SharedAlloc<'static>>,
}

enum ParProbeScc {
    Hit(Vec<ParProbedMember, SharedAlloc<'static>>),
    Miss,
    Corrupt([u8; 32]),
}

#[expect(clippy::too_many_arguments, reason = "parallel lock-free BLZOLT01 SCC cache probe across sync snapshot")]
fn par_probe_ready_wave<R: LtoRunner>(
    runner: &R,
    reader: &dyn ExportLtoSyncReader,
    wave_slice: &[usize],
    scc_nodes_slice: &[u32],
    scc_offsets_slice: &[u32],
    lto_keys_slice: &[Option<[u8; 32]>],
    eligible_rows: &[usize],
    node_syms_slice: &[Symbol],
    node_flags_slice: &[NodeFlags],
    node_by_sym_ref: &SymIndexMap,
    allow_inline_only_probe: bool,
    shared: SharedAlloc<'static>,
) -> Result<Vec<ParProbeScc, SharedAlloc<'static>>, ExportLtoError> {
    let build_member = |u: usize,
                        row: usize,
                        sym: Symbol,
                        is_ws: bool,
                        is_tc: bool,
                        chosen_key: [u8; 32],
                        hdr: &CachedLtoView<'_>|
     -> ParProbedMember {
        let mut hot_callees = Vec::new_in(shared);
        let mut extra_declared = Vec::new_in(shared);
        let mut target_func_decls = Vec::new_in(shared);
        let mut target_statics = Vec::new_in(shared);
        let mut target_tls = Vec::new_in(shared);
        let mut live_targets = Vec::new_in(shared);
        if hdr.status == CachedLtoStatus::Optimized {
            hdr.each_hot_callee(|csym| hot_callees.push(csym));
            hdr.each_extra_declared(|t, n| {
                let fsym = crate::symbols::fn_symbol_of_name(n);
                if let Some(tu) = find_body_idx(node_by_sym_ref, fsym.0) {
                    live_targets.push(tu);
                }
                let mut c = Vec::with_capacity_in(n.len(), shared);
                c.extend_from_slice(n);
                extra_declared.push((t, c));
            });
            hdr.each_target_func_decl(|t, n| {
                let fsym = crate::symbols::fn_symbol_of_name(n);
                if let Some(tu) = find_body_idx(node_by_sym_ref, fsym.0) {
                    live_targets.push(tu);
                }
                let mut c = Vec::with_capacity_in(n.len(), shared);
                c.extend_from_slice(n);
                target_func_decls.push((t, c));
            });
            hdr.each_target_static(|it| target_statics.push(it));
            hdr.each_target_tls(|it| target_tls.push(it));
        }
        ParProbedMember {
            u,
            row,
            sym,
            is_tc,
            chosen_key,
            status: hdr.status,
            clobbers: hdr.clobbers,
            inlined_bodies: hdr.inlined_bodies,
            heat: BodyHeat {
                symbol: sym,
                is_seed: is_ws,
                eligible: hdr.eligible,
                can_receive_caller_bonus: hdr.can_receive_caller_bonus,
                is_hot_leaf: hdr.is_hot_leaf,
                has_own_heat: hdr.has_own_heat,
                own_score: hdr.own_score,
            },
            pgo_body_weight: hdr.pgo_body_weight,
            escape_mask: hdr.escape_mask,
            has_inline_body: hdr.has_inline_body,
            hot_callees,
            extra_declared,
            target_func_decls,
            target_statics,
            target_tls,
            live_targets,
        }
    };

    runner
        .par_map(wave_slice.len(), shared, |idx, _scratch| -> ParProbeScc {
            let Some(&scc_idx) = wave_slice.get(idx) else {
                return ParProbeScc::Miss;
            };
            let start = u32_idx(scc_offsets_slice.get(scc_idx).copied().unwrap_or(0));
            let end = u32_idx(scc_offsets_slice.get(scc_idx.saturating_add(1)).copied().unwrap_or(0));
            let comp = scc_nodes_slice.get(start..end).unwrap_or(&[]);
            if let [node_u32] = *comp {
                let u = u32_idx(node_u32);
                let Some(Some(lto_key)) = lto_keys_slice.get(u).copied() else {
                    return ParProbeScc::Miss;
                };
                let Some(&row) = eligible_rows.get(u) else {
                    return ParProbeScc::Miss;
                };
                let Some(&sym) = node_syms_slice.get(u) else {
                    return ParProbeScc::Miss;
                };
                let flags = node_flags_slice.get(u).copied().unwrap_or(NodeFlags::EMPTY);
                let is_ws = flags.has(NodeFlags::WORKSPACE);
                let is_tc = flags.has(NodeFlags::TOOLCHAIN);
                let lir_only = flags.has(NodeFlags::LIR_ONLY);
                let can_defer = allow_inline_only_probe && !flags.has(NodeFlags::ROOT | NodeFlags::ADDR_TAKEN);

                let mut member: Option<ParProbedMember> = None;
                let mut corrupt: Option<[u8; 32]> = None;
                let _ = reader.get_slice_with(lto_key, &mut |bytes| {
                    let Some(hdr) = decode_lto_scc_header(bytes) else {
                        corrupt = Some(lto_key);
                        return;
                    };
                    match hdr.status {
                        CachedLtoStatus::Optimized => {
                            member = Some(build_member(u, row, sym, is_ws, is_tc, lto_key, &hdr));
                        }
                        CachedLtoStatus::Skipped if !lir_only => {
                            member = Some(build_member(u, row, sym, is_ws, is_tc, lto_key, &hdr));
                        }
                        CachedLtoStatus::Skipped => {}
                        CachedLtoStatus::InlineOnly => {
                            corrupt = Some(lto_key);
                        }
                    }
                });
                if let Some(k) = corrupt {
                    return ParProbeScc::Corrupt(k);
                }
                if member.is_none() && lir_only {
                    let fk = force_emit_lto_key(lto_key);
                    let _ = reader.get_slice_with(fk, &mut |bytes| {
                        let Some(hdr) = decode_lto_scc_header(bytes) else {
                            corrupt = Some(fk);
                            return;
                        };
                        if hdr.status == CachedLtoStatus::Optimized {
                            member = Some(build_member(u, row, sym, is_ws, is_tc, fk, &hdr));
                        } else {
                            corrupt = Some(fk);
                        }
                    });
                    if let Some(k) = corrupt {
                        return ParProbeScc::Corrupt(k);
                    }
                }
                if member.is_none() && can_defer {
                    let ik = inline_only_lto_key(lto_key);
                    let _ = reader.get_slice_with(ik, &mut |bytes| {
                        let Some(hdr) = decode_lto_scc_header(bytes) else {
                            corrupt = Some(ik);
                            return;
                        };
                        if hdr.status == CachedLtoStatus::InlineOnly {
                            member = Some(build_member(u, row, sym, is_ws, is_tc, ik, &hdr));
                        } else {
                            corrupt = Some(ik);
                        }
                    });
                    if let Some(k) = corrupt {
                        return ParProbeScc::Corrupt(k);
                    }
                }
                match member {
                    Some(m) => {
                        let mut v = Vec::with_capacity_in(1, shared);
                        v.push(m);
                        ParProbeScc::Hit(v)
                    }
                    None => ParProbeScc::Miss,
                }
            } else {
                let mut members = Vec::with_capacity_in(comp.len(), shared);
                for &node_u32 in comp {
                    let Ok(u) = usize::try_from(node_u32) else {
                        return ParProbeScc::Miss;
                    };
                    let Some(Some(lto_key)) = lto_keys_slice.get(u).copied() else {
                        return ParProbeScc::Miss;
                    };
                    let Some(&row) = eligible_rows.get(u) else {
                        return ParProbeScc::Miss;
                    };
                    let Some(&sym) = node_syms_slice.get(u) else {
                        return ParProbeScc::Miss;
                    };
                    let flags = node_flags_slice.get(u).copied().unwrap_or(NodeFlags::EMPTY);
                    let is_ws = flags.has(NodeFlags::WORKSPACE);
                    let is_tc = flags.has(NodeFlags::TOOLCHAIN);
                    let lir_only = flags.has(NodeFlags::LIR_ONLY);

                    let mut member: Option<ParProbedMember> = None;
                    let mut corrupt: Option<[u8; 32]> = None;
                    let _ = reader.get_slice_with(lto_key, &mut |bytes| {
                        let Some(hdr) = decode_lto_scc_header(bytes) else {
                            corrupt = Some(lto_key);
                            return;
                        };
                        match hdr.status {
                            CachedLtoStatus::Optimized => {
                                member = Some(build_member(u, row, sym, is_ws, is_tc, lto_key, &hdr));
                            }
                            CachedLtoStatus::Skipped if !lir_only => {
                                member = Some(build_member(u, row, sym, is_ws, is_tc, lto_key, &hdr));
                            }
                            CachedLtoStatus::Skipped => {}
                            CachedLtoStatus::InlineOnly => {
                                corrupt = Some(lto_key);
                            }
                        }
                    });
                    if let Some(k) = corrupt {
                        return ParProbeScc::Corrupt(k);
                    }
                    if member.is_none() && lir_only {
                        let fk = force_emit_lto_key(lto_key);
                        let _ = reader.get_slice_with(fk, &mut |bytes| {
                            let Some(hdr) = decode_lto_scc_header(bytes) else {
                                corrupt = Some(fk);
                                return;
                            };
                            if hdr.status == CachedLtoStatus::Optimized {
                                member = Some(build_member(u, row, sym, is_ws, is_tc, fk, &hdr));
                            } else {
                                corrupt = Some(fk);
                            }
                        });
                        if let Some(k) = corrupt {
                            return ParProbeScc::Corrupt(k);
                        }
                    }
                    let Some(m) = member else {
                        return ParProbeScc::Miss;
                    };
                    members.push(m);
                }
                ParProbeScc::Hit(members)
            }
        })
        .map_err(ExportLtoError::Optimize)
}

struct SurvivingDeferredInput {
    node_idx: usize,
    row: usize,
    symbol: Symbol,
    is_workspace: bool,
    is_toolchain: bool,
    emit_profile: EmitProfile,
    lto_key: Option<[u8; 32]>,
    inlined_bodies: usize,
    pgo_body_weight: u64,
    escape_mask: u64,
    ib: InlineBody,
}

struct SurvivingEmitOut {
    node_idx: usize,
    row: usize,
    symbol: Symbol,
    is_toolchain: bool,
    emit_profile: EmitProfile,
    direct_isel: Option<DirectIselAttempt>,
    lto_key: Option<[u8; 32]>,
    inlined_bodies: usize,
    heat: BodyHeat,
    pgo_body_weight: u64,
    record: Vec<u8, SharedAlloc<'static>>,
    vtable_data: Vec<(Symbol, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>>,
    extra_declared: Vec<(ItemKey, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>>,
    extra_walk_funcs: Vec<(Symbol, ItemKey, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>>,
    extra_walk_statics: Vec<(Symbol, ItemKey), SharedAlloc<'static>>,
    extra_walk_tls: Vec<(Symbol, ItemKey), SharedAlloc<'static>>,
    unresolved_targets: Vec<CodeTarget, SharedAlloc<'static>>,
    pre_encoded: Option<Vec<u8, SharedAlloc<'static>>>,
    decode_err: Option<&'static str>,
}

#[expect(clippy::too_many_arguments, reason = "parallel host-ISA emit + target verify + BLZOLT01 encode for surviving deferred helpers")]
fn emit_surviving_deferred_par<R: LtoRunner>(
    runner: &R,
    surviving_slice: &[SurvivingDeferredInput],
    bound_routines: Option<BoundRef<'_>>,
    machine: Machine,
    tls_getter: Symbol,
    tls_desc: Symbol,
    walk_sym_index_ref: &CapMap<[u8; 32], usize>,
    walk_func_decls_slice: &[(ItemKey, &[u8])],
    shared: SharedAlloc<'static>,
) -> Result<Vec<Result<SurvivingEmitOut, ParLtoErr>, SharedAlloc<'static>>, ExportLtoError> {
    runner
        .par_map(surviving_slice.len(), shared, |idx, fn_alloc| -> Result<SurvivingEmitOut, ParLtoErr> {
            let Some(inp) = surviving_slice.get(idx) else {
                return Err(ParLtoErr::BadRef {
                    symbol: [0u8; 32],
                    what: "surviving deferred emit index",
                    ref_id: u32::try_from(idx).unwrap_or(u32::MAX),
                });
            };
            let ib = &inp.ib;
            let mut funcs_ref: AVec<'_, Callee<'_>> =
                Vec::with_capacity_in(ib.funcs.len().saturating_add(8), fn_alloc);
            for f in ib.funcs.iter() {
                match *f {
                    BuiltCallee::Symbol(s) => funcs_ref.push(Callee::Symbol(s)),
                    BuiltCallee::C { start, len } => {
                        let s = usize::try_from(start).ok().and_then(|st| {
                            let l = usize::try_from(len).ok()?;
                            let b = ib.c_text.get(st..st.checked_add(l)?)?;
                            core::str::from_utf8(b).ok()
                        });
                        let Some(cname) = s else {
                            return Err(ParLtoErr::BadRef {
                                symbol: inp.symbol.0,
                                what: "C callee text",
                                ref_id: 0,
                            });
                        };
                        funcs_ref.push(Callee::C(cname));
                    }
                }
            }
            let mut c_statics_ref = with alloc = fn_alloc {
                guard(CapVec::<crate::code_records::ForeignStatic<'_>>::with_capacity(ib.c_statics.len()), alloc)
            };
            for cs in ib.c_statics.iter() {
                let s = usize::try_from(cs.start).ok().and_then(|st| {
                    let l = usize::try_from(cs.len).ok()?;
                    let b = ib.c_text.get(st..st.checked_add(l)?)?;
                    core::str::from_utf8(b).ok()
                });
                let Some(cname) = s else {
                    return Err(ParLtoErr::BadRef {
                        symbol: inp.symbol.0,
                        what: "foreign static text",
                        ref_id: 0,
                    });
                };
                with alloc = fn_alloc {
                    c_statics_ref.0.push(crate::code_records::ForeignStatic {
                        item: cs.item,
                        name: cname,
                        weak: cs.weak,
                    });
                }
            }
            let routines = if func_needs_soft_float(&ib.func.view()) {
                match bound_routines {
                    Some(bound) => bound
                        .bind_in(&mut funcs_ref)
                        .map_err(|error| ParLtoErr::Record { symbol: inp.symbol.0, error })?,
                    None => Routines::NONE,
                }
            } else {
                Routines::NONE
            };
            let verified = verify(ib.func.view())
                .map_err(|error| ParLtoErr::Verify { symbol: inp.symbol.0, error })?;
            let view = verified.view();
            let names = InstanceNames {
                funcs: funcs_ref.as_slice(),
                statics: ib.statics.as_slice(),
                c_statics: c_statics_ref.0.as_slice(),
                vtables: ib.vtables.as_slice(),
                tls: ib.tls.as_slice(),
            };
            let mut decl_map = with alloc = fn_alloc {
                guard(CapMap::<Symbol, (ItemKey, &[u8])>::with_capacity(ib.declared.len().max(8)), alloc)
            };
            for (t, n) in ib.declared.iter() {
                with alloc = fn_alloc {
                    decl_map.0.entry(crate::symbols::fn_symbol_of_name(n.as_slice())).or_insert((*t, n.as_slice()));
                }
            }
            let mut static_by_sym = with alloc = fn_alloc {
                guard(CapMap::<Symbol, ItemKey>::with_capacity(ib.statics.len()), alloc)
            };
            for &item in ib.statics.iter() {
                if !ib.c_statics.iter().any(|cs| cs.item == item) {
                    with alloc = fn_alloc {
                        static_by_sym.0.entry(static_symbol(item)).or_insert(item);
                    }
                }
            }
            let mut tls_by_sym = with alloc = fn_alloc {
                guard(CapMap::<Symbol, ItemKey>::with_capacity(ib.tls.len()), alloc)
            };
            for &item in ib.tls.iter() {
                with alloc = fn_alloc {
                    tls_by_sym.0.entry(tls_symbol(item)).or_insert(item);
                }
            }
            let (record_tmp, called_declared, clobbers, direct_isel) = if machine.arch == Arch::X86_64 {
                let tier = match inp.emit_profile {
                    EmitProfile::Opt => Optimizer::for_export(),
                    EmitProfile::MidOpt => Optimizer { call_mode: CallMode::DirectBl, ..Optimizer::mid_opt() },
                    EmitProfile::Fast => Optimizer { call_mode: CallMode::DirectBl, ..Optimizer::fast() },
                };
                let routed = Routed { names: &names, routines: *routines.places() };
                let mut emitted = tier
                    .emit(verified, &routed, machine, fn_alloc)
                    .map_err(|err| ParLtoErr::Record {
                        symbol: inp.symbol.0,
                        error: tier_err_to_code_record(err),
                    })?;
                let mut x64_called: AVec<'_, crate::code_records::Declared<'_>> = Vec::new_in(fn_alloc);
                for r in blaze_lir::legalize::SoftFloat::ALL {
                    if let Some(place) = routines.places().place(r)
                        && let Ok(p) = usize::try_from(place)
                        && let Some(&Callee::Symbol(rsym)) = funcs_ref.get(p)
                        && emitted.targets.iter().any(|t| t.space == Space::Func && t.symbol == rsym)
                    {
                        let declared = routines.declared(r).map_err(|error| {
                            ParLtoErr::Record { symbol: inp.symbol.0, error }
                        })?;
                        with alloc = fn_alloc {
                            decl_map.0.entry(rsym).or_insert((declared.tabled, declared.name));
                        }
                        x64_called.push(declared);
                    }
                }
                let declares = ExportLtoDeclares {
                    decl_map: &decl_map.0,
                    static_by_sym: &static_by_sym.0,
                    tls_by_sym: &tls_by_sym.0,
                    names: &names,
                    tls_getter,
                    tls_desc,
                };
                declare_bzcode10(&mut emitted, &declares).map_err(|error| ParLtoErr::Record {
                    symbol: inp.symbol.0,
                    error: CodeRecordError::Seal(error),
                })?;
                let sealed = seal_x86_64(emitted).map_err(|error| ParLtoErr::Record {
                    symbol: inp.symbol.0,
                    error: CodeRecordError::Seal(error),
                })?;
                let mut encoded: AVec<'_, u8> = Vec::new_in(fn_alloc);
                encode_bzcode10(&sealed, &mut encoded);
                (encoded, x64_called, CallClobbers::C_ABI_X64, None)
            } else {
                let abi_opts = OptRecordAbiOpts {
                    machine,
                    is_hot: inp.emit_profile != EmitProfile::Fast,
                    scratch_order: None,
                    preserve_all_cold: false,
                    callee_clobbers: &[],
                    internal_fast: false,
                    internal_fast_callees: &[],
                };
                emit_code_record_for_machine_with_profile_and_abi_tracked(
                    verified,
                    &names,
                    routines,
                    &[],
                    inp.emit_profile,
                    abi_opts,
                    fn_alloc,
                )
                .map_err(|error| ParLtoErr::Record { symbol: inp.symbol.0, error })?
            };
            let mut record: Vec<u8, SharedAlloc<'static>> =
                Vec::with_capacity_in(record_tmp.len(), shared);
            record.extend_from_slice(record_tmp.as_slice());
            let mut vtable_data: Vec<(Symbol, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>> =
                Vec::with_capacity_in(ib.vtable_data.len(), shared);
            for (vsym, bytes) in ib.vtable_data.iter() {
                push_vtable_datum(&mut vtable_data, *vsym, bytes.as_slice(), shared);
            }
            let mut extra_declared: Vec<(ItemKey, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>> =
                Vec::with_capacity_in(called_declared.len(), shared);
            let mut soft_float_set = with alloc = fn_alloc {
                guard(CapSet::with_capacity(4), alloc)
            };
            for d in called_declared.iter() {
                let mut name_buf: Vec<u8, SharedAlloc<'static>> =
                    Vec::with_capacity_in(d.name.len(), shared);
                name_buf.extend_from_slice(d.name);
                with alloc = fn_alloc { soft_float_set.0.insert(crate::symbols::fn_symbol_of_name(d.name)) };
                extra_declared.push((d.tabled, name_buf));
            }
            let mut target_func_decls: Vec<DeclaredRow, SharedAlloc<'static>> = Vec::new_in(shared);
            let mut seen_tf = with alloc = fn_alloc {
                guard(CapSet::with_capacity(16), alloc)
            };
            let mut target_statics: Vec<ItemKey, SharedAlloc<'static>> = Vec::new_in(shared);
            let mut seen_ts = with alloc = fn_alloc {
                guard(CapSet::with_capacity(8), alloc)
            };
            let mut target_tls: Vec<ItemKey, SharedAlloc<'static>> = Vec::new_in(shared);
            let mut seen_tt = with alloc = fn_alloc {
                guard(CapSet::with_capacity(4), alloc)
            };
            let mut extra_walk_funcs: Vec<(Symbol, ItemKey, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>> =
                Vec::new_in(shared);
            let mut extra_walk_statics: Vec<(Symbol, ItemKey), SharedAlloc<'static>> = Vec::new_in(shared);
            let mut extra_walk_tls: Vec<(Symbol, ItemKey), SharedAlloc<'static>> = Vec::new_in(shared);
            let mut unresolved_targets: Vec<CodeTarget, SharedAlloc<'static>> = Vec::new_in(shared);

            let mut check_target = |t: CodeTarget| match t.space {
                Space::Func => {
                    if t.symbol == tls_getter || soft_float_set.0.contains(&t.symbol) || !(with alloc = fn_alloc { seen_tf.0.insert(t.symbol) }) {
                        return;
                    }
                    if let Some(&wrow) = walk_sym_index_ref.get(&t.symbol.0) {
                        if let Some(&(tabled, ns)) = decl_map.0.get(&t.symbol) {
                            let mut c = Vec::with_capacity_in(ns.len(), shared);
                            c.extend_from_slice(ns);
                            target_func_decls.push((tabled, c));
                        } else if let Some(&(tabled, ns)) = walk_func_decls_slice.get(wrow) {
                            let mut c = Vec::with_capacity_in(ns.len(), shared);
                            c.extend_from_slice(ns);
                            target_func_decls.push((tabled, c));
                        }
                    } else if let Some(&(tabled, ns)) = decl_map.0.get(&t.symbol) {
                        let mut c = Vec::with_capacity_in(ns.len(), shared);
                        c.extend_from_slice(ns);
                        let mut ec = Vec::with_capacity_in(ns.len(), shared);
                        ec.extend_from_slice(ns);
                        target_func_decls.push((tabled, c));
                        extra_walk_funcs.push((t.symbol, tabled, ec));
                    } else {
                        unresolved_targets.push(t);
                    }
                }
                Space::Static => {
                    if t.symbol == tls_desc || !(with alloc = fn_alloc { seen_ts.0.insert(t.symbol) }) {
                        return;
                    }
                    if let Some(&item) = static_by_sym.0.get(&t.symbol) {
                        target_statics.push(item);
                        if !walk_sym_index_ref.contains_key(&t.symbol.0) {
                            extra_walk_statics.push((t.symbol, item));
                        }
                    } else if !walk_sym_index_ref.contains_key(&t.symbol.0) {
                        unresolved_targets.push(t);
                    }
                }
                Space::Tls => {
                    if !(with alloc = fn_alloc { seen_tt.0.insert(t.symbol) }) {
                        return;
                    }
                    if let Some(&item) = tls_by_sym.0.get(&t.symbol) {
                        target_tls.push(item);
                        if !walk_sym_index_ref.contains_key(&t.symbol.0) {
                            extra_walk_tls.push((t.symbol, item));
                        }
                    } else if !walk_sym_index_ref.contains_key(&t.symbol.0) {
                        unresolved_targets.push(t);
                    }
                }
                Space::Vtable | Space::Outside | Space::WeakOutside => {}
            };
            let mut decode_err: Option<&'static str> = None;
            match read_bzcode10(record.as_slice()) {
                Ok(rv) => {
                    for ti in 0..rv.targets() {
                        check_target(rv.target(ti));
                    }
                }
                Err(_) => decode_err = Some("bzcode10 code record"),
            }
            if decode_err.is_none() {
                for (_, vt_bytes) in vtable_data.iter() {
                    match DatumView::read(vt_bytes.as_slice()) {
                        Ok(dv) => {
                            for ti in 0..dv.targets() {
                                check_target(dv.target(ti));
                            }
                        }
                        Err(_) => {
                            decode_err = Some("vtable datum");
                            break;
                        }
                    }
                }
            }
            target_func_decls.sort_unstable_by(|a, b| (a.0, a.1.as_slice()).cmp(&(b.0, b.1.as_slice())));
            target_statics.sort_unstable();
            target_tls.sort_unstable();
            let loop_heat = with alloc = fn_alloc { compute_loop_heat(view) };
            let loop_score = if loop_heat.max_depth > 0 {
                10u64
                    .saturating_pow(loop_heat.max_depth.min(MAX_LOOP_DEPTH_EXP))
                    .saturating_mul(loop_heat.loop_blocks)
            } else {
                0
            };
            let own_score = loop_score.saturating_add(inp.pgo_body_weight);
            let has_own_heat = loop_heat.max_depth > 0 || inp.pgo_body_weight > STATIC_STRAIGHT_LINE_WEIGHT;
            let zero_call = is_zero_call_leaf(view);
            let heat = BodyHeat {
                symbol: inp.symbol,
                is_seed: inp.is_workspace,
                eligible: true,
                can_receive_caller_bonus: !zero_call && has_normal_return(view),
                is_hot_leaf: zero_call && has_own_heat && own_score >= HOT_LEAF_THRESHOLD,
                has_own_heat,
                own_score,
            };
            let pre_encoded = if inp.lto_key.is_some() && decode_err.is_none() {
                encode_lto_scc_optimized(
                    clobbers,
                    u32::try_from(inp.inlined_bodies).unwrap_or(u32::MAX),
                    heat,
                    inp.pgo_body_weight,
                    inp.escape_mask,
                    record.as_slice(),
                    vtable_data.as_slice(),
                    extra_declared.as_slice(),
                    target_func_decls.as_slice(),
                    target_statics.as_slice(),
                    target_tls.as_slice(),
                    &[],
                    Some(ib),
                    shared,
                )
            } else {
                None
            };
            Ok(SurvivingEmitOut {
                node_idx: inp.node_idx,
                row: inp.row,
                symbol: inp.symbol,
                is_toolchain: inp.is_toolchain,
                emit_profile: inp.emit_profile,
                direct_isel,
                lto_key: inp.lto_key,
                inlined_bodies: inp.inlined_bodies,
                heat,
                pgo_body_weight: inp.pgo_body_weight,
                record,
                vtable_data,
                extra_declared,
                extra_walk_funcs,
                extra_walk_statics,
                extra_walk_tls,
                unresolved_targets,
                pre_encoded,
                decode_err,
            })
        })
        .map_err(ExportLtoError::Optimize)
}

struct DeferredEmitItem {
    node_idx: usize,
    row: usize,
    symbol: Symbol,
    is_workspace: bool,
    is_toolchain: bool,
    emit_profile: EmitProfile,
    lto_key: Option<[u8; 32]>,
    inlined_bodies: usize,
    clobbers: CallClobbers,
    pgo_body_weight: u64,
    escape_mask: u64,
    post_lto_deps: Vec<usize, SharedAlloc<'static>>,
    inline_body: InlineBody,
    pre_encoded: Option<Vec<u8, SharedAlloc<'static>>>,
}

struct EmittedBatchItem {
    node_idx: usize,
    row: usize,
    symbol: Symbol,
    is_toolchain: bool,
    force_emitted: bool,
    emit_profile: EmitProfile,
    direct_isel: Option<DirectIselAttempt>,
    lto_key: Option<[u8; 32]>,
    inlined_bodies: usize,
    clobbers: CallClobbers,
    heat: BodyHeat,
    pgo_body_weight: u64,
    escape_mask: u64,
    record: Vec<u8, SharedAlloc<'static>>,
    vtable_data: Vec<(Symbol, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>>,
    extra_declared: Vec<(ItemKey, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>>,
    extra_walk_funcs: Vec<(Symbol, ItemKey, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>>,
    extra_walk_statics: Vec<(Symbol, ItemKey), SharedAlloc<'static>>,
    extra_walk_tls: Vec<(Symbol, ItemKey), SharedAlloc<'static>>,
    unresolved_targets: Vec<CodeTarget, SharedAlloc<'static>>,
    live_target_nodes: Vec<usize, SharedAlloc<'static>>,
    hot_callees: Vec<Symbol, SharedAlloc<'static>>,
    inline_body: Option<InlineBody>,
    pre_encoded: Option<Vec<u8, SharedAlloc<'static>>>,
    decode_err: Option<&'static str>,
}

enum BatchEmitOutcome {
    Deferred(DeferredEmitItem),
    Emitted(EmittedBatchItem),
}

#[expect(clippy::too_many_arguments, reason = "per-body host-ISA emit + target verify + BLZOLT01 encode inside continuous Kahn DAG worker")]
fn emit_single_body_item<F: FrontierView + ?Sized, K: ClobbersLookup + ?Sized>(
    b_idx: usize,
    origins_slice: &[BatchOrigin],
    lto_slice: &[BatchLtoBody],
    batch_profiles_slice: &[EmitProfile],
    pre_loop_heats_slice: &[Option<LoopHeat>],
    batch_by_sym_ref: &SymIndexMap,
    frontier_ref: &F,
    batch_pgo_ref: Option<&PgoSiteTable<SharedAlloc<'static>>>,
    persisted_pgo_ref: Option<&PgoSiteTable<SharedAlloc<'static>>>,
    node_by_sym_ref: &SymIndexMap,
    clobbers_lookup: &K,
    node_scc_slice: &[u32],
    node_flags_slice: &[NodeFlags],
    remaining_callers_slice: &[u32],
    scc_offsets_slice: &[u32],
    adj_offsets_slice: &[u32],
    adj_slice: &[u32],
    max_adj_hops: u8,
    batch_abi_slice: &[BatchFnAbiDecision],
    walk_sym_index_ref: &CapMap<[u8; 32], usize>,
    walk_func_decls_slice: &[(ItemKey, &[u8])],
    bound_routines: Option<BoundRef<'_>>,
    opts: &ExportLtoOpts<'_>,
    machine: Machine,
    is_arm64: bool,
    tls_getter: Symbol,
    tls_desc: Symbol,
    progress: Option<&dyn LtoProgressSink>,
    fn_alloc: Alloc<'_>,
    shared: SharedAlloc<'static>,
) -> Result<BatchEmitOutcome, ParLtoErr> {
    let Some(orig) = origins_slice.get(b_idx) else {
        return Err(ParLtoErr::BadRef {
            symbol: [0u8; 32],
            what: "LTO batch origin index",
            ref_id: u32::try_from(b_idx).unwrap_or(u32::MAX),
        });
    };
    let mut _progress_guard = LtoRowProgressGuard {
        sink: progress,
        slot: progress.and_then(|s| s.begin_row(orig.row)),
        completed: false,
    };
    let Some(opt) = lto_slice.get(b_idx) else {
        return Err(ParLtoErr::BadRef {
            symbol: orig.symbol.0,
            what: "LTO batch body index",
            ref_id: u32::try_from(b_idx).unwrap_or(u32::MAX),
        });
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

            let mut decl_map = with alloc = fn_alloc {
                guard(CapMap::<Symbol, (ItemKey, &[u8])>::with_capacity(orig.declared.len().saturating_mul(2).max(8)), alloc)
            };
            for (t, n) in orig.declared.iter() {
                with alloc = fn_alloc {
                    decl_map.0.entry(crate::symbols::fn_symbol_of_name(n.as_slice())).or_insert((*t, n.as_slice()));
                }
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
                    with alloc = fn_alloc {
                        decl_map.0.entry(crate::symbols::fn_symbol_of_name(n.as_slice())).or_insert((*t, n.as_slice()));
                    }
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
            let mut c_statics_ref = with alloc = fn_alloc {
                guard(CapVec::<crate::code_records::ForeignStatic<'_>>::with_capacity(c_statics.len()), alloc)
            };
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
                with alloc = fn_alloc {
                    c_statics_ref.0.push(crate::code_records::ForeignStatic {
                        item: cs.item,
                        name: cname,
                        weak: cs.weak,
                    });
                }
            }

            let emit_profile = batch_profiles_slice.get(b_idx).copied().unwrap_or(EmitProfile::Fast);
            let is_hot_opt = emit_profile != EmitProfile::Fast;
            let lookup_callee_escape =
                |funcs: &[Callee<'_>], view_refs: &[RefRec], ref_id: RefId| -> Option<u64> {
                    let rec = view_refs.get(ref_id.index())?;
                    if RefKind::from_word(rec.kind) != Some(RefKind::Func) {
                        return None;
                    }
                    let place = usize::try_from(rec.place).ok()?;
                    let &Callee::Symbol(csym) = funcs.get(place)? else {
                        return None;
                    };
                    let c_node = find_body_idx(node_by_sym_ref, csym.0)?;
                    if node_scc_slice.get(c_node).copied() == Some(my_scc) {
                        return None;
                    }
                    if !is_adj_reachable(
                        adj_offsets_slice,
                        adj_slice,
                        orig.node_idx,
                        c_node,
                        max_adj_hops,
                    ) {
                        return None;
                    }
                    clobbers_lookup.escape_mask_of(c_node)
                };
            let classify_alloc_ref =
                |funcs: &[Callee<'_>], view_refs: &[RefRec], ref_id: RefId| -> Option<AllocRole> {
                    let rec = view_refs.get(ref_id.index())?;
                    if RefKind::from_word(rec.kind) != Some(RefKind::Func) {
                        return None;
                    }
                    let place = usize::try_from(rec.place).ok()?;
                    match funcs.get(place)? {
                        Callee::C("__rust_alloc") => {
                            Some(AllocRole::Alloc { size_arg: 0, align_arg: Some(1) })
                        }
                        Callee::C("malloc") => Some(AllocRole::Alloc { size_arg: 0, align_arg: None }),
                        Callee::C("__rust_dealloc") | Callee::C("free") => {
                            Some(AllocRole::Dealloc { ptr_arg: 0 })
                        }
                        _ => None,
                    }
                };
            let promoted_func: Option<blaze_lir::Func<Alloc<'_>>> = if is_hot_opt
                && !orig.force_emitted
                && funcs_ref.iter().any(|c| matches!(c, Callee::C("__rust_alloc" | "malloc")))
            {
                let opt_view = opt.view();
                let funcs_slice = funcs_ref.as_slice();
                promote_body_heap_to_stack_with_escape(
                    opt_view,
                    |ref_id| classify_alloc_ref(funcs_slice, opt_view.refs, ref_id),
                    |ref_id| lookup_callee_escape(funcs_slice, opt_view.refs, ref_id),
                    fn_alloc,
                )
                .map_err(|err| match err {
                    SimplifyError::Verify(error) => {
                        ParLtoErr::Verify { symbol: orig.symbol.0, error }
                    }
                    _ => ParLtoErr::BadRef {
                        symbol: orig.symbol.0,
                        what: "escape heap-to-stack promotion",
                        ref_id: 0,
                    },
                })?
                .map(|(f, _)| f)
            } else {
                None
            };
            let promoted_any = promoted_func.is_some();
            let final_view = promoted_func.as_ref().map_or_else(|| opt.view(), |f| f.view());

            let routines = if func_needs_soft_float(&final_view) {
                match bound_routines {
                    Some(bound) => bound
                        .bind_in(&mut funcs_ref)
                        .map_err(|error| ParLtoErr::Record { symbol: orig.symbol.0, error })?,
                    None => Routines::NONE,
                }
            } else {
                Routines::NONE
            };

            let verified = verify(final_view)
                .map_err(|error| ParLtoErr::Verify { symbol: orig.symbol.0, error })?;
            let view = verified.view();
            let escape_mask = if orig.force_emitted {
                u64::MAX
            } else {
                let funcs_slice = funcs_ref.as_slice();
                summarize_escape_with_callees(
                    view,
                    |ref_id| lookup_callee_escape(funcs_slice, view.refs, ref_id),
                    fn_alloc,
                )
                .param_escapes
            };
            let post_unreachables = view
                .ops
                .iter()
                .filter(|&&op| Op::from_byte(op) == Some(Op::Unreachable))
                .count();
            let traps: &[blaze_code::record::TrapSource] =
                if !promoted_any && opt.inlined_count() == 0 && orig.orig_unreachables == post_unreachables {
                    orig.traps.as_slice()
                } else {
                    &[]
                };

            let is_cold = (view.head.attrs & FnAttrs::COLD) != 0;
            let is_noreturn = (view.head.attrs & FnAttrs::NORETURN) != 0;
            let loop_heat = if is_cold || is_noreturn {
                LoopHeat { max_depth: 0, loop_blocks: 0 }
            } else if !is_hot_opt
                && let Some(Some(cached_lh)) = pre_loop_heats_slice.get(b_idx).copied()
            {
                cached_lh
            } else {
                with alloc = fn_alloc { compute_loop_heat(view) }
            };
            let is_hot = is_hot_opt;
            let pgo_w = if let Some(pgo) = batch_pgo_ref {
                pgo.body_weight(BodyId(orig.symbol.0))
            } else if is_cold || is_noreturn {
                1
            } else {
                persisted_pgo_ref
                    .map(|p| p.body_weight(BodyId(orig.symbol.0)))
                    .filter(|&w| w > 0)
                    .unwrap_or(STATIC_STRAIGHT_LINE_WEIGHT)
            };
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

            let scc_is_single = usize::try_from(my_scc).ok().is_some_and(|s| {
                let start = scc_offsets_slice.get(s).copied().unwrap_or(0);
                let end = scc_offsets_slice.get(s.saturating_add(1)).copied().unwrap_or(start);
                end.saturating_sub(start) == 1
            });
            let my_flags = node_flags_slice.get(orig.node_idx).copied().unwrap_or(NodeFlags::EMPTY);
            let can_defer_emit = opts.lto_mode == ExportLtoMode::Full
                && scc_is_single
                && !my_flags.has(NodeFlags::ROOT | NodeFlags::ADDR_TAKEN)
                && !orig.force_emitted
                && traps.is_empty()
                && is_inlineable_post_lto(view, opts);
            if can_defer_emit {
                let post_lto_deps = collect_post_lto_func_deps(
                    orig.node_idx,
                    view,
                    funcs_owned.as_slice(),
                    vtable_data.as_slice(),
                    node_by_sym_ref,
                    shared,
                );
                let mut seen_ib = with alloc = fn_alloc {
                    guard(CapSet::with_capacity(16), alloc)
                };
                let mut ib_decls: Vec<DeclaredRow, SharedAlloc<'static>> = Vec::new_in(shared);
                let mut push_ib_decl = |fsym: Symbol| {
                    if fsym == tls_getter || !(with alloc = fn_alloc { seen_ib.0.insert(fsym) }) {
                        return;
                    }
                    if let Some(&(t, ns)) = decl_map.0.get(&fsym) {
                        let mut copy = Vec::with_capacity_in(ns.len(), shared);
                        copy.extend_from_slice(ns);
                        ib_decls.push((t, copy));
                    } else if let Some(&wrow) = walk_sym_index_ref.get(&fsym.0)
                        && let Some(&(t, ns)) = walk_func_decls_slice.get(wrow)
                    {
                        let mut copy = Vec::with_capacity_in(ns.len(), shared);
                        copy.extend_from_slice(ns);
                        ib_decls.push((t, copy));
                    }
                };
                for f in funcs_owned.iter() {
                    if let BuiltCallee::Symbol(fsym) = *f {
                        push_ib_decl(fsym);
                    }
                }
                for (_, vt_bytes) in vtable_data.iter() {
                    if let Ok(dv) = DatumView::read(vt_bytes.as_slice()) {
                        for ti in 0..dv.targets() {
                            let t = dv.target(ti);
                            if t.space == Space::Func {
                                push_ib_decl(t.symbol);
                            }
                        }
                    }
                }
                ib_decls.sort_unstable_by(|a, b| (a.0, a.1.as_slice()).cmp(&(b.0, b.1.as_slice())));
                let (foreign_statics, foreign_alloc) = LinearGuard::dismiss(c_statics_ref);
                foreign_statics.drop_with(foreign_alloc);
                let mut ib = InlineBody {
                    func: view.to_func_in(shared),
                    funcs: funcs_owned,
                    statics,
                    c_statics,
                    vtables,
                    vtable_data,
                    tls,
                    c_text,
                    declared: ib_decls,
                    approx_bytes: 0,
                };
                ib.approx_bytes = ib.estimate_bytes();
                let c_abi_clobbers = match machine.arch {
                    Arch::X86_64 => CallClobbers::C_ABI_X64,
                    _ => CallClobbers::C_ABI_ARM64,
                };
                let inlined_bodies_count = opt.inlined_count();
                let pre_encoded = if orig.lto_key.is_some() {
                    encode_lto_scc_inline_only(
                        c_abi_clobbers,
                        u32::try_from(inlined_bodies_count).unwrap_or(u32::MAX),
                        heat,
                        pgo_w,
                        escape_mask,
                        emit_profile,
                        &ib,
                        shared,
                    )
                } else {
                    None
                };
                _progress_guard.completed = true;
                return Ok(BatchEmitOutcome::Deferred(DeferredEmitItem {
                    node_idx: orig.node_idx,
                    row: orig.row,
                    symbol: orig.symbol,
                    is_workspace: orig.is_workspace,
                    is_toolchain: orig.is_toolchain,
                    emit_profile,
                    lto_key: orig.lto_key,
                    inlined_bodies: inlined_bodies_count,
                    clobbers: c_abi_clobbers,
                    pgo_body_weight: pgo_w,
                    escape_mask,
                    post_lto_deps,
                    inline_body: ib,
                    pre_encoded,
                }));
            }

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

            let mut callee_clobbers_buf = guard(CapVec::<(u32, CallClobbers)>::new(), fn_alloc);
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
                        && let Some(clob) = clobbers_lookup.clobbers_of(c_node)
                        && let Ok(place_u32) = u32::try_from(place)
                    {
                        with alloc = fn_alloc {
                            callee_clobbers_buf.0.push((place_u32, clob));
                        }
                    }
                }
            }

            let fn_abi = batch_abi_slice.get(b_idx).copied().unwrap_or(BatchFnAbiDecision {
                scratch_order: None,
                preserve_all_cold: false,
                internal_fast: false,
            });
            let mut internal_fast_callees_buf = guard(CapVec::<u32>::new(), fn_alloc);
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
                        with alloc = fn_alloc {
                            internal_fast_callees_buf.0.push(place_u32);
                        }
                    }
                }
            }

            let names = InstanceNames {
                funcs: funcs_ref.as_slice(),
                statics: statics.as_slice(),
                c_statics: c_statics_ref.0.as_slice(),
                vtables: vtables.as_slice(),
                tls: tls.as_slice(),
            };

            let mut static_by_sym = with alloc = fn_alloc {
                guard(CapMap::<Symbol, ItemKey>::with_capacity(statics.len()), alloc)
            };
            for &item in statics.iter() {
                if !c_statics.iter().any(|cs| cs.item == item) {
                    with alloc = fn_alloc {
                        static_by_sym.0.entry(static_symbol(item)).or_insert(item);
                    }
                }
            }
            let mut tls_by_sym = with alloc = fn_alloc {
                guard(CapMap::<Symbol, ItemKey>::with_capacity(tls.len()), alloc)
            };
            for &item in tls.iter() {
                with alloc = fn_alloc {
                    tls_by_sym.0.entry(tls_symbol(item)).or_insert(item);
                }
            }

            let (record_tmp, called_declared, clobbers, direct_isel) = if machine.arch == Arch::X86_64 {
                let tier = match emit_profile {
                    EmitProfile::Opt => Optimizer::for_export(),
                    EmitProfile::MidOpt => Optimizer { call_mode: CallMode::DirectBl, ..Optimizer::mid_opt() },
                    EmitProfile::Fast => Optimizer { call_mode: CallMode::DirectBl, ..Optimizer::fast() },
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
                        let declared = routines.declared(r).map_err(|error| {
                            ParLtoErr::Record { symbol: orig.symbol.0, error }
                        })?;
                        with alloc = fn_alloc {
                            decl_map.0.entry(rsym).or_insert((declared.tabled, declared.name));
                        }
                        x64_called.push(declared);
                    }
                }
                let declares = ExportLtoDeclares {
                    decl_map: &decl_map.0,
                    static_by_sym: &static_by_sym.0,
                    tls_by_sym: &tls_by_sym.0,
                    names: &names,
                    tls_getter,
                    tls_desc,
                };
                declare_bzcode10(&mut emitted, &declares).map_err(|error| ParLtoErr::Record {
                    symbol: orig.symbol.0,
                    error: CodeRecordError::Seal(error),
                })?;
                let sealed = seal_x86_64(emitted).map_err(|error| ParLtoErr::Record {
                    symbol: orig.symbol.0,
                    error: CodeRecordError::Seal(error),
                })?;
                let mut encoded: AVec<'_, u8> = Vec::new_in(fn_alloc);
                encode_bzcode10(&sealed, &mut encoded);
                (encoded, x64_called, CallClobbers::C_ABI_X64, None)
            } else {
                let abi_opts = OptRecordAbiOpts {
                    machine,
                    is_hot,
                    scratch_order: fn_abi.scratch_order,
                    preserve_all_cold: fn_abi.preserve_all_cold,
                    callee_clobbers: callee_clobbers_buf.0.as_slice(),
                    internal_fast: fn_abi.internal_fast,
                    internal_fast_callees: internal_fast_callees_buf.0.as_slice(),
                };
                emit_code_record_for_machine_with_profile_and_abi_tracked(
                    verified,
                    &names,
                    routines,
                    traps,
                    emit_profile,
                    abi_opts,
                    fn_alloc,
                )
                .map_err(|error| ParLtoErr::Record { symbol: orig.symbol.0, error })?
            };
            let (foreign_statics, foreign_alloc) = LinearGuard::dismiss(c_statics_ref);
            foreign_statics.drop_with(foreign_alloc);

            let mut record: Vec<u8, SharedAlloc<'static>> =
                Vec::with_capacity_in(record_tmp.len(), shared);
            record.extend_from_slice(record_tmp.as_slice());

            let mut extra_declared: Vec<(ItemKey, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>> =
                Vec::with_capacity_in(called_declared.len(), shared);
            let mut soft_float_set = with alloc = fn_alloc {
                guard(CapSet::with_capacity(4), alloc)
            };
            for d in called_declared.iter() {
                let mut name_buf: Vec<u8, SharedAlloc<'static>> =
                    Vec::with_capacity_in(d.name.len(), shared);
                name_buf.extend_from_slice(d.name);
                with alloc = fn_alloc { soft_float_set.0.insert(crate::symbols::fn_symbol_of_name(d.name)) };
                extra_declared.push((d.tabled, name_buf));
            }

            let mut target_func_decls: Vec<DeclaredRow, SharedAlloc<'static>> = Vec::new_in(shared);
            let mut seen_tf = with alloc = fn_alloc {
                guard(CapSet::with_capacity(16), alloc)
            };
            let mut target_statics: Vec<ItemKey, SharedAlloc<'static>> = Vec::new_in(shared);
            let mut seen_ts = with alloc = fn_alloc {
                guard(CapSet::with_capacity(8), alloc)
            };
            let mut target_tls: Vec<ItemKey, SharedAlloc<'static>> = Vec::new_in(shared);
            let mut seen_tt = with alloc = fn_alloc {
                guard(CapSet::with_capacity(4), alloc)
            };
            let mut extra_walk_funcs: Vec<(Symbol, ItemKey, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>> =
                Vec::new_in(shared);
            let mut extra_walk_statics: Vec<(Symbol, ItemKey), SharedAlloc<'static>> =
                Vec::new_in(shared);
            let mut extra_walk_tls: Vec<(Symbol, ItemKey), SharedAlloc<'static>> =
                Vec::new_in(shared);
            let mut unresolved_targets: Vec<CodeTarget, SharedAlloc<'static>> = Vec::new_in(shared);
            let mut live_target_nodes: Vec<usize, SharedAlloc<'static>> = Vec::new_in(shared);
            for d in called_declared.iter() {
                let fsym = crate::symbols::fn_symbol_of_name(d.name);
                if let Some(tu) = find_body_idx(node_by_sym_ref, fsym.0) {
                    live_target_nodes.push(tu);
                }
            }

            let mut record_and_verify_target = |t: CodeTarget| {
                match t.space {
                    Space::Func => {
                        if let Some(tu) = find_body_idx(node_by_sym_ref, t.symbol.0) {
                            live_target_nodes.push(tu);
                        }
                        if t.symbol == tls_getter || soft_float_set.0.contains(&t.symbol) {
                            return;
                        }
                        if !(with alloc = fn_alloc { seen_tf.0.insert(t.symbol) }) {
                            return;
                        }
                        if let Some(&wrow) = walk_sym_index_ref.get(&t.symbol.0) {
                            if let Some(&(tabled, name_slice)) = decl_map.0.get(&t.symbol) {
                                let mut copied = Vec::with_capacity_in(name_slice.len(), shared);
                                copied.extend_from_slice(name_slice);
                                target_func_decls.push((tabled, copied));
                            } else if let Some(&(tabled, name_slice)) = walk_func_decls_slice.get(wrow) {
                                let mut copied = Vec::with_capacity_in(name_slice.len(), shared);
                                copied.extend_from_slice(name_slice);
                                target_func_decls.push((tabled, copied));
                            }
                            return;
                        }
                        if let Some(&(tabled, name_slice)) = decl_map.0.get(&t.symbol) {
                            let mut copied = Vec::with_capacity_in(name_slice.len(), shared);
                            copied.extend_from_slice(name_slice);
                            let mut extra_copy = Vec::with_capacity_in(name_slice.len(), shared);
                            extra_copy.extend_from_slice(name_slice);
                            target_func_decls.push((tabled, copied));
                            extra_walk_funcs.push((t.symbol, tabled, extra_copy));
                        } else {
                            unresolved_targets.push(t);
                        }
                    }
                    Space::Static => {
                        if t.symbol == tls_desc || !(with alloc = fn_alloc { seen_ts.0.insert(t.symbol) }) {
                            return;
                        }
                        if let Some(&item) = static_by_sym.0.get(&t.symbol) {
                            target_statics.push(item);
                            if !walk_sym_index_ref.contains_key(&t.symbol.0) {
                                extra_walk_statics.push((t.symbol, item));
                            }
                        } else if !walk_sym_index_ref.contains_key(&t.symbol.0) {
                            unresolved_targets.push(t);
                        }
                    }
                    Space::Tls => {
                        if !(with alloc = fn_alloc { seen_tt.0.insert(t.symbol) }) {
                            return;
                        }
                        if let Some(&item) = tls_by_sym.0.get(&t.symbol) {
                            target_tls.push(item);
                            if !walk_sym_index_ref.contains_key(&t.symbol.0) {
                                extra_walk_tls.push((t.symbol, item));
                            }
                        } else if !walk_sym_index_ref.contains_key(&t.symbol.0) {
                            unresolved_targets.push(t);
                        }
                    }
                    Space::Vtable | Space::Outside | Space::WeakOutside => {}
                }
            };

            let mut decode_err: Option<&'static str> = None;
            match read_bzcode10(record.as_slice()) {
                Ok(rv) => {
                    for ti in 0..rv.targets() {
                        record_and_verify_target(rv.target(ti));
                    }
                }
                Err(_) => {
                    decode_err = Some("bzcode10 code record");
                }
            }
            if decode_err.is_none() {
                for (_, vt_bytes) in vtable_data.iter() {
                    match DatumView::read(vt_bytes.as_slice()) {
                        Ok(dv) => {
                            for ti in 0..dv.targets() {
                                record_and_verify_target(dv.target(ti));
                            }
                        }
                        Err(_) => {
                            decode_err = Some("vtable datum");
                            break;
                        }
                    }
                }
            }
            live_target_nodes.sort_unstable();
            live_target_nodes.dedup();
            target_func_decls.sort_unstable_by(|a, b| (a.0, a.1.as_slice()).cmp(&(b.0, b.1.as_slice())));
            target_statics.sort_unstable();
            target_tls.sort_unstable();

            let inline_body = if opts.lto_mode == ExportLtoMode::Full
                && !orig.force_emitted
                && is_inlineable_post_lto(view, opts)
            {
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
                for f in funcs_owned.iter() {
                    if let BuiltCallee::Symbol(fsym) = *f
                        && !seen_tf.0.contains(&fsym)
                        && (with alloc = fn_alloc { seen_tf.0.insert(fsym) })
                    {
                        if let Some(&(t, ns)) = decl_map.0.get(&fsym) {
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
            let inlined_bodies_count = opt.inlined_count();
            let pre_encoded = if orig.lto_key.is_some() && decode_err.is_none() {
                encode_lto_scc_optimized(
                    clobbers,
                    u32::try_from(inlined_bodies_count).unwrap_or(u32::MAX),
                    heat,
                    pgo_w,
                    escape_mask,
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
            let keep_inline_body = remaining_callers_slice.get(orig.node_idx).copied().unwrap_or(0) > 0;
            let stored_inline_body = if keep_inline_body { inline_body } else { None };
            let (stored_record, stored_vtable_data) = if pre_encoded.is_some() {
                (Vec::new_in(shared), Vec::new_in(shared))
            } else {
                (record, vtable_data)
            };
            _progress_guard.completed = true;
            Ok(BatchEmitOutcome::Emitted(EmittedBatchItem {
                node_idx: orig.node_idx,
                row: orig.row,
                symbol: orig.symbol,
                is_toolchain: orig.is_toolchain,
                force_emitted: orig.force_emitted,
                emit_profile,
                direct_isel,
                lto_key: orig.lto_key,
                inlined_bodies: inlined_bodies_count,
                clobbers,
                heat,
                pgo_body_weight: pgo_w,
                escape_mask,
                record: stored_record,
                vtable_data: stored_vtable_data,
                extra_declared,
                extra_walk_funcs,
                extra_walk_statics,
                extra_walk_tls,
                unresolved_targets,
                live_target_nodes,
                hot_callees,
                inline_body: stored_inline_body,
                pre_encoded,
                decode_err,
            }))
}

/// Lightweight coordinator record for a single-node deferred inlineable helper whose machine
/// code emission was skipped pending caller inlining. Keyed helpers store their `InlineBody`
/// in `cache` under `inline_only_lto_key(lto_key)` so RAM stays O(48 bytes/node); unkeyed
/// helpers keep `unkeyed_ib` inline.
struct DeferredMeta {
    emit_profile: EmitProfile,
    inlined_bodies: usize,
    pgo_body_weight: u64,
    post_lto_deps: Vec<usize, SharedAlloc<'static>>,
    unkeyed_ib: Option<InlineBody>,
}

/// Recorded emission metadata for a pre-emit LIR dedup representative so every folded duplicate
/// reuses its emitted `LtoRowResult`, heat, and cache status in O(1) after Phase D.
struct RepEmitRecord {
    out_row_idx: usize,
    heat: BodyHeat,
    pgo_body_weight: u64,
    inlined_bodies: usize,
    hot_callees: Vec<Symbol, SharedAlloc<'static>>,
    force_emitted: bool,
}

struct CachedHitSink<'w, 'wa, 'a, 'm, 'id> {
    nodes: &'m mut NodeTable<'id>,
    node_by_sym: &'m SymIndexMap,
    adj_offsets: &'m [u32],
    adj: &'m [u32],
    optimized_bodies: &'m mut usize,
    total_inlined: &'m mut usize,
    pgo: &'m mut PgoLog<'a>,
    extra: &'m mut ExtraWalkSink<'w, 'wa, 'a>,
    out_rows: &'m mut Vec<LtoRowResult, SharedAlloc<'static>>,
    deferred_cached_nodes: &'m mut Vec<usize, SharedAlloc<'static>>,
}

impl CachedHitSink<'_, '_, '_, '_, '_> {
    fn mark_adj_live(&mut self, u: usize) {
        let start = u32_idx(self.adj_offsets.get(u).copied().unwrap_or(0));
        let end = u32_idx(self.adj_offsets.get(u.saturating_add(1)).copied().unwrap_or(0));
        let flags = self.nodes.flags_mut();
        for &callee_u32 in self.adj.get(start..end).unwrap_or(&[]) {
            let v = u32_idx(callee_u32);
            if let Some(slot) = flags.get_mut(v) {
                slot.set(NodeFlags::LIVE_AFTER_INLINE);
            }
        }
    }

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
        if let Some(slot) = self.nodes.escape_masks_mut().get_mut(u) {
            *slot = hdr.escape_mask;
        }
        if let Some(slot) = self.nodes.flags_mut().get_mut(u) {
            slot.set_to(NodeFlags::HAS_INLINE_BODY, hdr.has_inline_body);
        }
        match hdr.status {
            CachedLtoStatus::Skipped => {
                // Baseline `HomeCodeStore` record still directly calls its `adj` callees.
                self.mark_adj_live(u);
                return;
            }
            CachedLtoStatus::InlineOnly => {
                if let Some(slot) = self.nodes.flags_mut().get_mut(u) {
                    slot.set(NodeFlags::DEFERRED_CACHED);
                }
                self.deferred_cached_nodes.push(u);
                return;
            }
            CachedLtoStatus::Optimized => {}
        }
        if let Some(slot) = self.nodes.flags_mut().get_mut(u) {
            slot.set(NodeFlags::EMITTED);
        }
        *self.optimized_bodies = self.optimized_bodies.saturating_add(1);
        let inlined = u32_idx(hdr.inlined_bodies);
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
        let alloc = self.pgo.body_heats.get().1;
        let mut live_syms = guard(CapVec::new(), alloc);
        with alloc = alloc {
            hdr.each_extra_declared(|tabled, name_slice| {
                self.extra.record_func(row, tabled, name_slice);
                live_syms.0.push(crate::symbols::fn_symbol_of_name(name_slice));
            });
            hdr.each_target_func_decl(|tabled, name_slice| {
                self.extra.record_func(row, tabled, name_slice);
                live_syms.0.push(crate::symbols::fn_symbol_of_name(name_slice));
            });
        }
        for &fsym in live_syms.0.iter() {
            if let Some(target_u) = find_body_idx(self.node_by_sym, fsym.0)
                && let Some(slot) = self.nodes.flags_mut().get_mut(target_u)
            {
                slot.set(NodeFlags::LIVE_AFTER_INLINE);
            }
        }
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

/// Where a continuous Kahn DAG worker obtains a missed node's pre-LTO [`BuiltLir`].
#[derive(Clone, Copy, PartialEq, Eq)]
enum MissedLirSource {
    /// Not a missed node (Phase-A cached SCC).
    None,
    /// Direct zero-decode handoff from `opts.in_memory_lir` slab on worker.
    OptsInMemorySlab,
    /// Direct zero-decode handoff from `sync_reader.take_in_memory_lir(row)` on worker.
    SyncInMemory,
    /// Lazy zero-copy mmap `BLZLIR02` decode from `sync_reader` on worker right when its SCC runs.
    SyncMmap,
    /// Pre-loaded into local `fallback_slab` (from `cache.take_in_memory_lir`, coordinator
    /// `BLZLIR02` / `unkeyed_lir`, or `lir_builder.build_lir_batch`).
    FallbackSlab,
}

/// Prepared LIR sources + upfront O(1) per-node body byte estimates for LPT critical-path
/// priority calculation across all missed SCCs (zero `BLZLIR02` decode for in-memory or
/// `sync_reader` hits!).
struct PreparedMissedLir<'a> {
    sources: Covariant<'a, CapVec<MissedLirSource>>,
    body_bytes_est: Covariant<'a, CapVec<u64>>,
    fallback_slab: InMemoryLirSlab,
}

enum ParDecodeErr {
    BadIndex(u32),
    Corrupt { key: [u8; 32], error: super::BuiltLirDecodeError },
}

#[expect(clippy::too_many_arguments, reason = "upfront zero-decode LIR source routing + LPT size hints + coordinator fallback batch build")]
fn prepare_missed_lir_sources<'a, B, R, C>(
    missed_nodes: &[usize],
    num_nodes: usize,
    walk_len: usize,
    eligible_rows: &[usize],
    nodes: &NodeTable<'_>,
    in_memory_lir: Option<&InMemoryLirSlab>,
    sync_reader: Option<&dyn ExportLtoSyncReader>,
    cache: &C,
    lir_builder: &mut B,
    machine: Machine,
    runner: &R,
    times: &mut ExportLtoTimes,
    shared: SharedAlloc<'static>,
    alloc: Alloc<'a>,
) -> Result<PreparedMissedLir<'a>, ExportLtoError>
where
    B: ExportLirBuilder,
    R: LtoRunner,
    C: ExportLtoCache,
{
    let t_lir = cache.now_ns();
    let (mut sources, mut body_bytes_est) = with alloc = alloc {
        (
            Covariant::new(CapVec::from_elem(MissedLirSource::None, num_nodes), alloc),
            Covariant::new(CapVec::from_elem(0, num_nodes), alloc),
        )
    };
    let mut fallback_slab = InMemoryLirSlab::with_rows_in(0, shared);

    if missed_nodes.is_empty() {
        return Ok(PreparedMissedLir { sources, body_bytes_est, fallback_slab });
    }

    let mut fallback_nodes = guard(CapVec::new(), alloc);

    if let Some(reader) = sync_reader {
        let lir_keys_slice = nodes.lir_keys();
        let probed = runner
            .par_map(missed_nodes.len(), shared, |pos, _scratch| -> (MissedLirSource, u64) {
                let Some(&u) = missed_nodes.get(pos) else {
                    return (MissedLirSource::None, 0);
                };
                let Some(&row) = eligible_rows.get(u) else {
                    return (MissedLirSource::None, 0);
                };
                if let Some(slab) = in_memory_lir
                    && let Some(sz) = slab.size_hint(row)
                {
                    return (MissedLirSource::OptsInMemorySlab, u64::try_from(sz).unwrap_or(u64::MAX));
                }
                if let Some(sz) = reader.lir_size_hint(row) {
                    return (MissedLirSource::SyncInMemory, u64::try_from(sz).unwrap_or(u64::MAX));
                }
                if let Some(Some(key)) = lir_keys_slice.get(u).copied() {
                    let mut len_opt: Option<usize> = None;
                    let hit = reader.get_slice_with(key, &mut |bytes| {
                        len_opt = Some(bytes.len());
                    });
                    if hit && let Some(sz) = len_opt {
                        return (MissedLirSource::SyncMmap, u64::try_from(sz.max(1)).unwrap_or(u64::MAX));
                    }
                }
                (MissedLirSource::FallbackSlab, 0)
            })
            .map_err(ExportLtoError::Optimize)?;
        for (&u, (src, est)) in missed_nodes.iter().zip(probed.into_iter()) {
            match src {
                MissedLirSource::OptsInMemorySlab
                | MissedLirSource::SyncInMemory
                | MissedLirSource::SyncMmap => {
                    if let Some(slot) = sources.as_mut_slice().get_mut(u) {
                        *slot = src;
                    }
                    if let Some(slot) = body_bytes_est.as_mut_slice().get_mut(u) {
                        *slot = est;
                    }
                }
                MissedLirSource::FallbackSlab => {
                    with alloc = alloc {
                        fallback_nodes.0.push(u);
                    }
                }
                MissedLirSource::None => {}
            }
        }
    } else {
        for &u in missed_nodes.iter() {
            let Some(&row) = eligible_rows.get(u) else {
                continue;
            };
            if let Some(slab) = in_memory_lir
                && let Some(sz) = slab.size_hint(row)
            {
                if let Some(slot) = sources.as_mut_slice().get_mut(u) {
                    *slot = MissedLirSource::OptsInMemorySlab;
                }
                if let Some(slot) = body_bytes_est.as_mut_slice().get_mut(u) {
                    *slot = u64::try_from(sz).unwrap_or(u64::MAX);
                }
            } else {
                with alloc = alloc {
                    fallback_nodes.0.push(u);
                }
            }
        }
    }

    if !fallback_nodes.0.is_empty() {
        fallback_slab = InMemoryLirSlab::with_rows_in(walk_len, shared);
        let mut raw_to_decode: Vec<(usize, usize, [u8; 32], Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>> =
            Vec::new_in(shared);
        let mut missing_nodes = guard(CapVec::new(), alloc);
        let mut missing_rows = guard(CapVec::new(), alloc);

        for &u in fallback_nodes.0.iter() {
            let Some(&row) = eligible_rows.get(u) else {
                continue;
            };
            let is_tc = nodes.flags().get(u).is_some_and(|f| f.has(NodeFlags::TOOLCHAIN));
            let lir_key = nodes.lir_keys().get(u).copied().flatten();
            // Direct in-memory handoff from `ExportLtoCache` bypasses `BLZLIR02` decode completely.
            if let Some(im) = cache.take_in_memory_lir(row) {
                if let Some(key) = lir_key {
                    cache.touch_with_class(is_tc, key);
                }
                times.lir_hits = times.lir_hits.saturating_add(1);
                let est = u64::try_from(built_lir_size_hint(&im.built)).unwrap_or(u64::MAX);
                fallback_slab.insert(row, im.built, im.declared);
                if let Some(slot) = sources.as_mut_slice().get_mut(u) {
                    *slot = MissedLirSource::FallbackSlab;
                }
                if let Some(slot) = body_bytes_est.as_mut_slice().get_mut(u) {
                    *slot = est;
                }
                continue;
            }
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
                raw_to_decode.push((u, row, key, buf));
            } else {
                with alloc = alloc {
                    missing_nodes.0.push(u);
                }
                with alloc = alloc {
                    missing_rows.0.push(row);
                }
            }
        }

        if !raw_to_decode.is_empty() {
            let raw_slice = raw_to_decode.as_slice();
            let decoded_vec = runner
                .par_map(raw_slice.len(), shared, |i, _scratch| -> Result<(usize, usize, BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>), ParDecodeErr> {
                    let Some((u, row, key, buf)) = raw_slice.get(i) else {
                        return Err(ParDecodeErr::BadIndex(u32::try_from(i).unwrap_or(u32::MAX)));
                    };
                    let (built, declared) = decode_built_lir(buf.as_slice(), shared)
                        .map_err(|error| ParDecodeErr::Corrupt { key: *key, error })?;
                    Ok((*u, *row, built, declared))
                })
                .map_err(ExportLtoError::Optimize)?;
            drop(raw_to_decode);
            for item in decoded_vec {
                let (u, row, built, declared) = match item {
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
                let est = u64::try_from(built_lir_size_hint(&built)).unwrap_or(u64::MAX);
                fallback_slab.insert(row, built, declared);
                if let Some(slot) = sources.as_mut_slice().get_mut(u) {
                    *slot = MissedLirSource::FallbackSlab;
                }
                if let Some(slot) = body_bytes_est.as_mut_slice().get_mut(u) {
                    *slot = est;
                }
            }
        }

        if !missing_rows.0.is_empty() {
            times.lir_misses = times.lir_misses.saturating_add(missing_rows.0.len());
            let built_batch =
                lir_builder.build_lir_batch(missing_rows.0.as_slice(), machine, shared, alloc)?;
            let mut lir_puts_owned: Vec<(bool, [u8; 32], Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>> =
                Vec::with_capacity_in(missing_nodes.0.len(), shared);
            for ((&u, &row), (built, declared)) in
                missing_nodes.0.iter().zip(missing_rows.0.iter()).zip(built_batch.into_iter())
            {
                if let Some(key) = nodes.lir_keys().get(u).copied().flatten()
                    && let Some(encoded) = encode_built_lir(&built, declared.as_slice(), shared)
                {
                    let is_tc = nodes.flags().get(u).is_some_and(|f| f.has(NodeFlags::TOOLCHAIN));
                    lir_puts_owned.push((is_tc, key, encoded));
                }
                let est = u64::try_from(built_lir_size_hint(&built)).unwrap_or(u64::MAX);
                fallback_slab.insert(row, built, declared);
                if let Some(slot) = sources.as_mut_slice().get_mut(u) {
                    *slot = MissedLirSource::FallbackSlab;
                }
                if let Some(slot) = body_bytes_est.as_mut_slice().get_mut(u) {
                    *slot = est;
                }
            }
            with alloc = alloc {
                put_owned_batch(cache, &lir_puts_owned);
            }
        }
    }

    times.bfs_ns = times.bfs_ns.saturating_add(cache.now_ns().saturating_sub(t_lir));
    Ok(PreparedMissedLir { sources, body_bytes_est, fallback_slab })
}

#[expect(clippy::too_many_arguments, reason = "Phase D transitive liveness, dead-strip skipping, and parallel surviving deferred emit")]
fn finish_deferred_emit_phase<'w, 'wa, 'a, 'id, B, R, C>(
    num_nodes: usize,
    eligible_rows: &[usize],
    nodes: &mut NodeTable<'id>,
    node_by_sym: &SymIndexMap,
    node_lto_keys: &[Option<[u8; 32]>],
    adj_offsets: &[u32],
    adj: &[u32],
    frontier: &mut CapMap<[u8; 32], InlineBody>,
    deferred_meta: &mut CapMap<usize, DeferredMeta>,
    deferred_cached_nodes: &mut Vec<usize, SharedAlloc<'static>>,
    machine: Machine,
    tls_getter: Symbol,
    tls_desc: Symbol,
    walk_sym_index_ref: &CapMap<[u8; 32], usize>,
    walk_func_decls_slice: &[(ItemKey, &[u8])],
    lir_builder: &mut B,
    runner: &R,
    cache: &C,
    optimized_bodies: &mut usize,
    total_inlined: &mut usize,
    skipped_dead_emit: &mut usize,
    pgo_log: &mut PgoLog<'a>,
    extra_walk: &mut ExtraWalkSink<'w, 'wa, 'a>,
    out_rows: &mut Vec<LtoRowResult, SharedAlloc<'static>>,
    rep_emit_records: &mut CapMap<usize, RepEmitRecord>,
    rep_needs_record: &[bool],
    dedup_rep_of: &[Option<usize>],
    times: &mut ExportLtoTimes,
    shared: SharedAlloc<'static>,
    alloc: Alloc<'a>,
) -> Result<(), ExportLtoError>
where
    B: ExportLirBuilder,
    R: LtoRunner,
    C: ExportLtoCache,
{
    let t_defer = cache.now_ns();
    let mut live_worklist = guard(CapVec::new(), alloc);
    let mut seen_live_prop = with alloc = alloc {
        guard(CapSet::with_capacity(64), alloc)
    };
    for u in 0..num_nodes {
        let f = nodes.flags().get(u).copied().unwrap_or(NodeFlags::EMPTY);
        if f.has(NodeFlags::DEFERRED | NodeFlags::DEFERRED_CACHED)
            && f.has(NodeFlags::LIVE_AFTER_INLINE)
            && (with alloc = alloc { seen_live_prop.0.insert(u) })
        {
            with alloc = alloc {
                live_worklist.0.push(u);
            }
        }
    }
    let mut loaded_ibs = with alloc = Alloc::from(shared) {
        guard(CapMap::<usize, InlineBody>::with_capacity(64), alloc)
    };
    let mut load_deferred_ib = |u: usize,
                                sym: Symbol,
                                lto_key: Option<[u8; 32]>,
                                frontier: &mut CapMap<[u8; 32], InlineBody>,
                                deferred_meta: &mut CapMap<usize, DeferredMeta>|
     -> Result<InlineBody, ExportLtoError> {
        if let Some(meta) = deferred_meta.get_mut(&u)
            && let Some(ib) = meta.unkeyed_ib.take()
        {
            return Ok(ib);
        }
        if let Some(ib) = frontier.remove(&sym.0) {
            return Ok(ib);
        }
        let Some(k) = lto_key else {
            return Err(ExportLtoError::DecodeRecord {
                symbol: sym.0,
                what: "missing unkeyed deferred InlineBody",
            });
        };
        let ik = inline_only_lto_key(k);
        let mut decoded: Option<Option<InlineBody>> = None;
        let hit = cache_get_slice_or_copy(cache, ik, shared, |bytes| {
            decoded = Some(
                decode_lto_scc_header(bytes)
                    .and_then(|hdr| hdr.inline_body_bytes)
                    .and_then(|ib| decode_inline_body(ib, shared)),
            );
        });
        if !hit {
            return Err(ExportLtoError::CacheRecordGone { key: ik });
        }
        decoded
            .flatten()
            .ok_or(ExportLtoError::CorruptCache { what: "BLZOLT01 InlineOnly", key: ik })
    };

    while let Some(u) = live_worklist.0.pop() {
        if let Some(meta) = deferred_meta.get(&u) {
            for &dep in meta.post_lto_deps.iter() {
                let target = dedup_rep_of.get(dep).copied().flatten().unwrap_or(dep);
                if let Some(slot) = nodes.flags_mut().get_mut(dep) {
                    slot.set(NodeFlags::LIVE_AFTER_INLINE);
                }
                if let Some(slot) = nodes.flags_mut().get_mut(target)
                    && slot.has(NodeFlags::DEFERRED | NodeFlags::DEFERRED_CACHED)
                {
                    slot.set(NodeFlags::LIVE_AFTER_INLINE);
                    if (with alloc = alloc { seen_live_prop.0.insert(target) }) {
                        with alloc = alloc {
                            live_worklist.0.push(target);
                        }
                    }
                }
            }
        } else if nodes.flags().get(u).is_some_and(|f| f.has(NodeFlags::DEFERRED_CACHED)) {
            let Some(&row) = eligible_rows.get(u) else { continue };
            let Some(&sym) = nodes.symbols().get(u) else { continue };
            let flags = nodes.flags().get(u).copied().unwrap_or(NodeFlags::EMPTY);
            let is_ws = flags.has(NodeFlags::WORKSPACE);
            let is_tc = flags.has(NodeFlags::TOOLCHAIN);
            let lto_key = node_lto_keys.get(u).copied().flatten();
            let mut absorbed_cached = false;
            if let Some(k) = lto_key {
                let mut hit_err: Option<ExportLtoError> = None;
                let mut newly_live = guard(CapVec::new(), alloc);
                let hit = cache_get_slice_or_copy(cache, k, shared, |bytes| {
                    let Some(hdr) = decode_lto_scc_header(bytes) else {
                        hit_err = Some(ExportLtoError::CorruptCache { what: "BLZOLT01", key: k });
                        return;
                    };
                    if hdr.status == CachedLtoStatus::Optimized {
                        let mut hit_sink = CachedHitSink {
                            nodes,
                            node_by_sym,
                            adj_offsets,
                            adj,
                            optimized_bodies,
                            total_inlined,
                            pgo: pgo_log,
                            extra: extra_walk,
                            out_rows,
                            deferred_cached_nodes,
                        };
                        hit_sink.absorb(u, row, sym, is_ws, k, &hdr);
                        hdr.each_target_func_decl(|_, n| {
                            let fsym = crate::symbols::fn_symbol_of_name(n);
                            if let Some(tu) = find_body_idx(node_by_sym, fsym.0) {
                                with alloc = alloc {
                                    newly_live.0.push(tu);
                                }
                            }
                        });
                        hdr.each_extra_declared(|_, n| {
                            let fsym = crate::symbols::fn_symbol_of_name(n);
                            if let Some(tu) = find_body_idx(node_by_sym, fsym.0) {
                                with alloc = alloc {
                                    newly_live.0.push(tu);
                                }
                            }
                        });
                        absorbed_cached = true;
                    }
                });
                if let Some(err) = hit_err {
                    return Err(err);
                }
                if hit && absorbed_cached {
                    cache.touch_with_class(is_tc, k);
                    for &dep in newly_live.0.iter() {
                        let target = dedup_rep_of.get(dep).copied().flatten().unwrap_or(dep);
                        if let Some(slot) = nodes.flags_mut().get_mut(dep) {
                            slot.set(NodeFlags::LIVE_AFTER_INLINE);
                        }
                        if let Some(slot) = nodes.flags_mut().get_mut(target)
                            && slot.has(NodeFlags::DEFERRED | NodeFlags::DEFERRED_CACHED)
                        {
                            slot.set(NodeFlags::LIVE_AFTER_INLINE);
                            if (with alloc = alloc { seen_live_prop.0.insert(target) }) {
                                with alloc = alloc {
                                    live_worklist.0.push(target);
                                }
                            }
                        }
                    }
                }
            }
            if !absorbed_cached && !loaded_ibs.0.contains_key(&u) {
                let ib = load_deferred_ib(u, sym, lto_key, frontier, deferred_meta)?;
                let deps = collect_post_lto_func_deps(
                    u,
                    ib.func.view(),
                    ib.funcs.as_slice(),
                    ib.vtable_data.as_slice(),
                    node_by_sym,
                    shared,
                );
                for dep in deps {
                    let target = dedup_rep_of.get(dep).copied().flatten().unwrap_or(dep);
                    if let Some(slot) = nodes.flags_mut().get_mut(dep) {
                        slot.set(NodeFlags::LIVE_AFTER_INLINE);
                    }
                    if let Some(slot) = nodes.flags_mut().get_mut(target)
                        && slot.has(NodeFlags::DEFERRED | NodeFlags::DEFERRED_CACHED)
                    {
                        slot.set(NodeFlags::LIVE_AFTER_INLINE);
                        if (with alloc = alloc { seen_live_prop.0.insert(target) }) {
                            with alloc = alloc {
                                live_worklist.0.push(target);
                            }
                        }
                    }
                }
                with alloc = Alloc::from(shared) {
                    loaded_ibs.0.insert(u, ib);
                }
            }
        }
    }

    let mut surviving: Vec<SurvivingDeferredInput, SharedAlloc<'static>> = Vec::new_in(shared);
    for u in 0..num_nodes {
        let flags = nodes.flags().get(u).copied().unwrap_or(NodeFlags::EMPTY);
        if !flags.has(NodeFlags::DEFERRED | NodeFlags::DEFERRED_CACHED)
            || flags.has(NodeFlags::EMITTED)
            || flags.has(NodeFlags::DEAD_STRIPPED)
        {
            continue;
        }
        let Some(&row) = eligible_rows.get(u) else { continue };
        let Some(&sym) = nodes.symbols().get(u) else { continue };
        if !flags.has(NodeFlags::LIVE_AFTER_INLINE) {
            if let Some(slot) = nodes.flags_mut().get_mut(u) {
                slot.set(NodeFlags::DEAD_STRIPPED);
            }
            *skipped_dead_emit = skipped_dead_emit.saturating_add(1);
            out_rows.push(LtoRowResult::DeadStripped { row, symbol: sym });
            continue;
        }
        let lto_key = node_lto_keys.get(u).copied().flatten();
        let ib = if let Some(ib) = loaded_ibs.0.remove(&u) {
            ib
        } else {
            load_deferred_ib(u, sym, lto_key, frontier, deferred_meta)?
        };
        let (emit_profile, inlined_bodies, pgo_body_weight) = if let Some(meta) = deferred_meta.remove(&u) {
            (meta.emit_profile, meta.inlined_bodies, meta.pgo_body_weight)
        } else {
            let key = inline_only_lto_key(lto_key.ok_or(ExportLtoError::DecodeRecord {
                symbol: sym.0,
                what: "missing cached deferred InlineOnly key",
            })?);
            let mut metadata = None;
            let mut parse_meta = |bytes: &[u8]| {
                metadata = decode_lto_scc_header(bytes).and_then(|hdr| {
                    Some((hdr.deferred_emit_profile?, u32_idx(hdr.inlined_bodies), hdr.pgo_body_weight))
                });
            };
            let hit = cache
                .sync_reader()
                .is_some_and(|sr| sr.get_slice_with(key, &mut parse_meta))
                || cache_get_slice_or_copy(cache, key, shared, parse_meta);
            if !hit {
                return Err(ExportLtoError::CacheRecordGone { key });
            }
            metadata.ok_or(ExportLtoError::CorruptCache { what: "BLZOLT01 InlineOnly", key })?
        };
        let escape_mask = nodes.escape_masks().get(u).copied().unwrap_or(u64::MAX);
        surviving.push(SurvivingDeferredInput {
            node_idx: u,
            row,
            symbol: sym,
            is_workspace: flags.has(NodeFlags::WORKSPACE),
            is_toolchain: flags.has(NodeFlags::TOOLCHAIN),
            emit_profile,
            lto_key,
            inlined_bodies,
            pgo_body_weight,
            escape_mask,
            ib,
        });
    }
    drop(loaded_ibs);

    if !surviving.is_empty() {
        let bound_routines = lir_builder
            .prepare_routines()
            .map_err(|error| ExportLtoError::Record { symbol: [0u8; 32], error })?;
        let surv_results = emit_surviving_deferred_par(
            runner,
            surviving.as_slice(),
            bound_routines,
            machine,
            tls_getter,
            tls_desc,
            walk_sym_index_ref,
            walk_func_decls_slice,
            shared,
        )?;

        let mut surv_puts: Vec<(bool, [u8; 32], Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>> =
            Vec::with_capacity_in(surv_results.len(), shared);
        for res in surv_results {
            let item = res.map_err(ExportLtoError::from)?;
            if let Some(what) = item.decode_err {
                return Err(ExportLtoError::DecodeRecord { symbol: item.symbol.0, what });
            }
            for (t, n) in item.extra_declared.iter() {
                let fsym = crate::symbols::fn_symbol_of_name(n.as_slice());
                extra_walk.record_func_checked(item.row, fsym, *t, n.as_slice());
            }
            for (sym, tabled, name_vec) in item.extra_walk_funcs.iter() {
                extra_walk.record_func_with_sym(item.row, *sym, *tabled, name_vec.as_slice());
            }
            for &(sym, s_item) in item.extra_walk_statics.iter() {
                extra_walk.record_static_with_sym(sym, s_item);
            }
            for &(sym, t_item) in item.extra_walk_tls.iter() {
                extra_walk.record_tls_with_sym(sym, t_item);
            }
            for t in item.unresolved_targets.iter().copied() {
                let ok = match t.space {
                    Space::Func => extra_walk.has_instance(&t.symbol),
                    Space::Static => extra_walk.has_static(&t.symbol),
                    Space::Tls => extra_walk.has_tls(&t.symbol),
                    Space::Vtable | Space::Outside | Space::WeakOutside => true,
                };
                if !ok {
                    return Err(ExportLtoError::MissingDeclared { from: item.symbol.0, target: t });
                }
            }
            times.emit_misses = times.emit_misses.saturating_add(1);
            match item.emit_profile {
                EmitProfile::Opt => {
                    times.hot_pgo_opt_bodies = times.hot_pgo_opt_bodies.saturating_add(1);
                }
                EmitProfile::MidOpt => {
                    times.mid_opt_bodies = times.mid_opt_bodies.saturating_add(1);
                }
                EmitProfile::Fast => {
                    times.cold_fast_bodies = times.cold_fast_bodies.saturating_add(1);
                }
            }
            match item.direct_isel {
                Some(DirectIselAttempt::Hit | DirectIselAttempt::AirStreamHit) => {
                    times.direct_isel_hits = times.direct_isel_hits.saturating_add(1);
                }
                Some(DirectIselAttempt::Unsupported) => {
                    times.direct_isel_unsupported = times.direct_isel_unsupported.saturating_add(1);
                }
                None => {}
            }
            *optimized_bodies = optimized_bodies.saturating_add(1);
            *total_inlined = total_inlined.saturating_add(item.inlined_bodies);
            if let Some(slot) = nodes.flags_mut().get_mut(item.node_idx) {
                slot.set(NodeFlags::EMITTED);
            }
            pgo_log.record_body(item.heat, item.pgo_body_weight);
            let out_row_idx = out_rows.len();
            if rep_needs_record.get(item.node_idx).copied().unwrap_or(false) {
                with alloc = Alloc::from(shared) {
                    rep_emit_records.insert(
                        item.node_idx,
                        RepEmitRecord {
                            out_row_idx,
                            heat: item.heat,
                            pgo_body_weight: item.pgo_body_weight,
                            inlined_bodies: item.inlined_bodies,
                            hot_callees: Vec::new_in(shared),
                            force_emitted: false,
                        },
                    );
                }
            }
            if let (Some(key), Some(encoded)) = (item.lto_key, item.pre_encoded) {
                surv_puts.push((item.is_toolchain, key, encoded));
                out_rows.push(LtoRowResult::Cached {
                    row: item.row,
                    symbol: item.symbol,
                    cache_key: key,
                    inlined_bodies: item.inlined_bodies,
                });
            } else {
                out_rows.push(LtoRowResult::Inline(LtoBodyOut {
                    row: item.row,
                    symbol: item.symbol,
                    record: item.record,
                    vtable_data: item.vtable_data,
                    extra_declared: item.extra_declared,
                    inlined_bodies: item.inlined_bodies,
                }));
            }
        }
        with alloc = alloc {
            put_owned_batch(cache, &surv_puts);
        }
    }
    times.emit_ns = times.emit_ns.saturating_add(cache.now_ns().saturating_sub(t_defer));
    Ok(())
}

#[expect(clippy::too_many_arguments, reason = "global upfront parallel + serial BLZOLT01 SCC cache-hit probe (zero wavefront barriers)")]
fn probe_all_sccs_cache_hits<'w, 'wa, 'a, 'id, R, C>(
    sccs: &SccOrder<Alloc<'a>>,
    node_lto_keys: &[Option<[u8; 32]>],
    eligible_rows: &[usize],
    nodes: &mut NodeTable<'id>,
    node_by_sym: &SymIndexMap,
    adj_offsets: &[u32],
    adj: &[u32],
    deferred_cached_nodes: &mut Vec<usize, SharedAlloc<'static>>,
    optimized_bodies: &mut usize,
    total_inlined: &mut usize,
    cached_sccs: &mut usize,
    rebuilt_sccs: &mut usize,
    pgo_log: &mut PgoLog<'a>,
    extra_walk: &mut ExtraWalkSink<'w, 'wa, 'a>,
    out_rows: &mut Vec<LtoRowResult, SharedAlloc<'static>>,
    times: &mut ExportLtoTimes,
    allow_inline_only_probe: bool,
    sync_reader: Option<&dyn ExportLtoSyncReader>,
    progress: Option<&dyn LtoProgressSink>,
    runner: &R,
    cache: &C,
    shared: SharedAlloc<'static>,
    alloc: Alloc<'a>,
) -> Result<Guarded<'a, CapVec<bool>>, ExportLtoError>
where
    R: LtoRunner,
    C: ExportLtoCache,
{
    let num_sccs = sccs.len();
    let mut scc_cached = with alloc = alloc {
        guard(CapVec::<bool>::from_elem(false, num_sccs), alloc)
    };
    if num_sccs == 0 {
        return Ok(scc_cached);
    }

    if let Some(reader) = sync_reader
        && num_sccs >= 16
    {
        let mut all_sccs = with alloc = alloc {
            guard(CapVec::with_capacity(num_sccs), alloc)
        };
        for scc_idx in 0..num_sccs {
            with alloc = alloc {
                all_sccs.0.push(scc_idx);
            }
        }
        let probed = par_probe_ready_wave(
            runner,
            reader,
            all_sccs.0.as_slice(),
            sccs.nodes.as_slice(),
            sccs.offsets.as_slice(),
            node_lto_keys,
            eligible_rows,
            nodes.symbols(),
            nodes.flags(),
            node_by_sym,
            allow_inline_only_probe,
            shared,
        )?;
        for (scc_idx, outcome) in probed.into_iter().enumerate() {
            match outcome {
                ParProbeScc::Corrupt(key) => {
                    return Err(ExportLtoError::CorruptCache { what: "BLZOLT01", key });
                }
                ParProbeScc::Miss => {
                    *rebuilt_sccs = rebuilt_sccs.saturating_add(1);
                }
                ParProbeScc::Hit(members) => {
                    let comp_len = members.len();
                    for m in members {
                        cache.touch_with_class(m.is_tc, m.chosen_key);
                        times.emit_hits = times.emit_hits.saturating_add(1);
                        if let Some(slot) = nodes.clobbers_mut().get_mut(m.u) {
                            *slot = m.clobbers;
                        }
                        if let Some(slot) = nodes.escape_masks_mut().get_mut(m.u) {
                            *slot = m.escape_mask;
                        }
                        if let Some(slot) = nodes.flags_mut().get_mut(m.u) {
                            slot.set_to(NodeFlags::HAS_INLINE_BODY, m.has_inline_body);
                        }
                        match m.status {
                            CachedLtoStatus::Skipped => {
                                let start = u32_idx(adj_offsets.get(m.u).copied().unwrap_or(0));
                                let end = u32_idx(adj_offsets.get(m.u.saturating_add(1)).copied().unwrap_or(0));
                                let flags = nodes.flags_mut();
                                for &callee_u32 in adj.get(start..end).unwrap_or(&[]) {
                                    let v = u32_idx(callee_u32);
                                    if let Some(slot) = flags.get_mut(v) {
                                        slot.set(NodeFlags::LIVE_AFTER_INLINE);
                                    }
                                }
                            }
                            CachedLtoStatus::InlineOnly => {
                                if let Some(slot) = nodes.flags_mut().get_mut(m.u) {
                                    slot.set(NodeFlags::DEFERRED_CACHED);
                                }
                                deferred_cached_nodes.push(m.u);
                            }
                            CachedLtoStatus::Optimized => {
                                if let Some(slot) = nodes.flags_mut().get_mut(m.u) {
                                    slot.set(NodeFlags::EMITTED);
                                }
                                for tu in m.live_targets {
                                    if let Some(slot) = nodes.flags_mut().get_mut(tu) {
                                        slot.set(NodeFlags::LIVE_AFTER_INLINE);
                                    }
                                }
                                *optimized_bodies = optimized_bodies.saturating_add(1);
                                let inlined = u32_idx(m.inlined_bodies);
                                *total_inlined = total_inlined.saturating_add(inlined);
                                pgo_log.record_body(m.heat, m.pgo_body_weight);
                                for csym in m.hot_callees {
                                    pgo_log.record_hot_edge(m.sym, csym);
                                }
                                for (t, n) in m.extra_declared {
                                    extra_walk.record_func(m.row, t, n.as_slice());
                                }
                                for (t, n) in m.target_func_decls {
                                    extra_walk.record_func(m.row, t, n.as_slice());
                                }
                                for item in m.target_statics {
                                    extra_walk.record_static(item);
                                }
                                for item in m.target_tls {
                                    extra_walk.record_tls(item);
                                }
                                out_rows.push(LtoRowResult::Cached {
                                    row: m.row,
                                    symbol: m.sym,
                                    cache_key: m.chosen_key,
                                    inlined_bodies: inlined,
                                });
                            }
                        }
                    }
                    if let Some(slot) = scc_cached.0.get_mut(scc_idx) {
                        *slot = true;
                    }
                    *cached_sccs = cached_sccs.saturating_add(1);
                    if let Some(sink) = progress {
                        sink.add_completed(comp_len);
                    }
                    let comp = sccs.component(scc_idx);
                    let (_, _, _, _, node_sccs, remaining_callers, _) = nodes.columns_mut();
                    for &node_u32 in comp {
                        let u = u32_idx(node_u32);
                        let start = u32_idx(adj_offsets.get(u).copied().unwrap_or(0));
                        let end = u32_idx(adj_offsets.get(u.saturating_add(1)).copied().unwrap_or(0));
                        for &callee_u32 in adj.get(start..end).unwrap_or(&[]) {
                            let v = u32_idx(callee_u32);
                            if node_sccs.get(v).map(|&s| u32_idx(s)) != Some(scc_idx)
                                && let Some(rc) = remaining_callers.get_mut(v)
                            {
                                *rc = rc.saturating_sub(1);
                            }
                        }
                    }
                }
            }
        }
        return Ok(scc_cached);
    }

    let mut scc_hit_keys = guard(CapVec::new(), alloc);
    let mut hit_sink = CachedHitSink {
        nodes,
        node_by_sym,
        adj_offsets,
        adj,
        optimized_bodies,
        total_inlined,
        pgo: pgo_log,
        extra: extra_walk,
        out_rows,
        deferred_cached_nodes,
    };

    for scc_idx in 0..num_sccs {
        let comp = sccs.component(scc_idx);
        let mut scc_hit = false;

        if let [node_u32] = *comp {
            let u = u32_idx(node_u32);
            if let Some(Some(lto_key)) = node_lto_keys.get(u).copied()
                && let Some(&row) = eligible_rows.get(u)
                && let Some(&sym) = hit_sink.nodes.symbols().get(u)
            {
                let flags = hit_sink.nodes.flags().get(u).copied().unwrap_or(NodeFlags::EMPTY);
                let is_ws = flags.has(NodeFlags::WORKSPACE);
                let is_tc = flags.has(NodeFlags::TOOLCHAIN);
                let lir_only = flags.has(NodeFlags::LIR_ONLY);
                let can_defer = allow_inline_only_probe && !flags.has(NodeFlags::ROOT | NodeFlags::ADDR_TAKEN);

                let mut hit_key: Option<[u8; 32]> = None;
                let mut hit_err: Option<ExportLtoError> = None;
                let _ = cache_get_slice_or_copy(cache, lto_key, shared, |bytes| {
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
                        CachedLtoStatus::InlineOnly => {
                            hit_err = Some(ExportLtoError::CorruptCache { what: "BLZOLT01", key: lto_key });
                        }
                    }
                });
                if let Some(err) = hit_err {
                    return Err(err);
                }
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
                if hit_key.is_none() && can_defer {
                    let ik = inline_only_lto_key(lto_key);
                    let _ = cache_get_slice_or_copy(cache, ik, shared, |bytes| {
                        let Some(hdr) = decode_lto_scc_header(bytes) else {
                            hit_err = Some(ExportLtoError::CorruptCache { what: "BLZOLT01", key: ik });
                            return;
                        };
                        if hdr.status == CachedLtoStatus::InlineOnly {
                            hit_sink.absorb(u, row, sym, is_ws, ik, &hdr);
                            hit_key = Some(ik);
                        } else {
                            hit_err = Some(ExportLtoError::CorruptCache { what: "BLZOLT01", key: ik });
                        }
                    });
                    if let Some(err) = hit_err {
                        return Err(err);
                    }
                }
                if let Some(chosen_key) = hit_key {
                    cache.touch_with_class(is_tc, chosen_key);
                    times.emit_hits = times.emit_hits.saturating_add(1);
                    *cached_sccs = cached_sccs.saturating_add(1);
                    if let Some(sink) = progress {
                        sink.add_completed(1);
                    }
                    scc_hit = true;
                }
            }
        } else {
            let mut scc_all_hit = true;
            scc_hit_keys.0.clear();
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
                with alloc = alloc {
                    scc_hit_keys.0.push(chosen_key);
                }
            }
            if scc_all_hit {
                for (&node_u32, &chosen_key) in comp.iter().zip(scc_hit_keys.0.iter()) {
                    let u = u32_idx(node_u32);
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
                *cached_sccs = cached_sccs.saturating_add(1);
                if let Some(sink) = progress {
                    sink.add_completed(comp.len());
                }
                scc_hit = true;
            }
        }

        if scc_hit {
            if let Some(slot) = scc_cached.0.get_mut(scc_idx) {
                *slot = true;
            }
            let (_, _, _, _, node_sccs, remaining_callers, _) = hit_sink.nodes.columns_mut();
            for &node_u32 in comp {
                let u = u32_idx(node_u32);
                let start = u32_idx(adj_offsets.get(u).copied().unwrap_or(0));
                let end = u32_idx(adj_offsets.get(u.saturating_add(1)).copied().unwrap_or(0));
                for &callee_u32 in adj.get(start..end).unwrap_or(&[]) {
                    let v = u32_idx(callee_u32);
                    if node_sccs.get(v).map(|&s| u32_idx(s)) != Some(scc_idx)
                        && let Some(rc) = remaining_callers.get_mut(v)
                    {
                        *rc = rc.saturating_sub(1);
                    }
                }
            }
        } else {
            *rebuilt_sccs = rebuilt_sccs.saturating_add(1);
}
    }
    Ok(scc_cached)
}

/// Outcome of one member inside a missed SCC executed by [`execute_missed_scc`].
enum SccMemberOutcome {
    Skipped {
        node_idx: usize,
        is_toolchain: bool,
        lto_key: Option<[u8; 32]>,
        encoded_skipped: Option<Vec<u8, SharedAlloc<'static>>>,
    },
    ForceDeadStripped {
        node_idx: usize,
        row: usize,
        symbol: Symbol,
    },
    Deferred(DeferredEmitItem),
    Emitted(EmittedBatchItem),
}

/// Completed output of one missed SCC published lock-free into [`DagOutputs`] for immediate
/// consumption by caller SCCs without any batch barrier.
struct SccCompleted {
    members: Vec<SccMemberOutcome, SharedAlloc<'static>>,
    lir_hits: usize,
    inline_ns: u64,
    emit_ns: u64,
    touched_lir_keys: Vec<(bool, [u8; 32]), SharedAlloc<'static>>,
}

impl SccCompleted {
    #[inline]
    fn find_inline_body(&self, sym: &[u8; 32]) -> Option<&InlineBody> {
        for m in self.members.iter() {
            match m {
                SccMemberOutcome::Deferred(d) if d.symbol.0 == *sym => {
                    return Some(&d.inline_body);
                }
                SccMemberOutcome::Emitted(e) if e.symbol.0 == *sym => {
                    return e.inline_body.as_ref();
                }
                _ => {}
            }
        }
        None
    }

    #[inline]
    fn clobbers_of(&self, node_idx: usize) -> Option<CallClobbers> {
        for m in self.members.iter() {
            match m {
                SccMemberOutcome::Skipped { node_idx: u, .. } if *u == node_idx => {
                    return Some(CallClobbers::C_ABI_ARM64);
                }
                SccMemberOutcome::Deferred(d) if d.node_idx == node_idx => {
                    return Some(d.clobbers);
                }
                SccMemberOutcome::Emitted(e) if e.node_idx == node_idx => {
                    return Some(e.clobbers);
                }
                _ => {}
            }
        }
        None
    }

    #[inline]
    fn escape_mask_of(&self, node_idx: usize) -> Option<u64> {
        for m in self.members.iter() {
            match m {
                SccMemberOutcome::Skipped { node_idx: u, .. } if *u == node_idx => {
                    return Some(u64::MAX);
                }
                SccMemberOutcome::Deferred(d) if d.node_idx == node_idx => {
                    return Some(d.escape_mask);
                }
                SccMemberOutcome::Emitted(e) if e.node_idx == node_idx => {
                    return Some(e.escape_mask);
                }
                _ => {}
            }
        }
        None
    }
}

/// `Send + Sync` error returned by a continuous Kahn DAG worker ([`execute_missed_scc`]).
/// Covers every error reachable inside worker SCC execution (excluding coordinator-only `BuildLir`).
enum DagSccErr {
    Optimize(SimplifyError),
    StageB { symbol: [u8; 32], error: StageBOptError },
    Par(ParLtoErr),
    CorruptBuiltLir { key: [u8; 32], error: super::BuiltLirDecodeError },
    DecodeRecord { symbol: [u8; 32], what: &'static str },
    MissingBuiltLir { symbol: [u8; 32] },
}

impl From<DagSccErr> for ExportLtoError {
    fn from(err: DagSccErr) -> Self {
        match err {
            DagSccErr::Optimize(e) => ExportLtoError::Optimize(e),
            DagSccErr::StageB { symbol, error } => ExportLtoError::StageB { symbol, error },
            DagSccErr::Par(e) => ExportLtoError::from(e),
            DagSccErr::CorruptBuiltLir { key, error } => ExportLtoError::CorruptBuiltLir { key, error },
            DagSccErr::DecodeRecord { symbol, what } => ExportLtoError::DecodeRecord { symbol, what },
            DagSccErr::MissingBuiltLir { symbol } => ExportLtoError::MissingBuiltLir { symbol },
        }
    }
}

fn into_dag_scc_err(err: ExportLtoError) -> DagSccErr {
    match err {
        ExportLtoError::Optimize(e) => DagSccErr::Optimize(e),
        ExportLtoError::StageB { symbol, error } => DagSccErr::StageB { symbol, error },
        ExportLtoError::Verify { symbol, error } => DagSccErr::Par(ParLtoErr::Verify { symbol, error }),
        ExportLtoError::UnresolvedImport { symbol, source } => {
            DagSccErr::Par(ParLtoErr::UnresolvedImport { symbol, source })
        }
        ExportLtoError::ImportCycle { symbol } => DagSccErr::Par(ParLtoErr::ImportCycle { symbol }),
        ExportLtoError::BadRef { symbol, what, ref_id } => {
            DagSccErr::Par(ParLtoErr::BadRef { symbol, what, ref_id })
        }
        ExportLtoError::RefKindMismatch { symbol, ref_id } => {
            DagSccErr::Par(ParLtoErr::RefKindMismatch { symbol, ref_id })
        }
        ExportLtoError::Record { symbol, error } => DagSccErr::Par(ParLtoErr::Record { symbol, error }),
        ExportLtoError::CorruptBuiltLir { key, error } => DagSccErr::CorruptBuiltLir { key, error },
        ExportLtoError::DecodeRecord { symbol, what } => DagSccErr::DecodeRecord { symbol, what },
        ExportLtoError::MissingBuiltLir { symbol } => DagSccErr::MissingBuiltLir { symbol },
        _ => DagSccErr::DecodeRecord {
            symbol: [0u8; 32],
            what: "unexpected coordinator-only LTO error in DAG worker",
        },
    }
}

/// Result published by one task in the continuous Kahn DAG (`runner.par_dag`).
enum SccDagOutput {
    /// Cached relay SCC (keeps transitive ordering) or short-circuited after an earlier error.
    Relay,
    /// Completed missed SCC with its post-LTO records and `InlineBody`s.
    Ok(SccCompleted),
    /// First fatal error encountered while processing this SCC.
    Err(DagSccErr),
}

/// Returns `true` iff `sym` has any persisted `BPG1` PGO weight, call-site weight, or
/// indirect-call profile entries (soundness: never fold PGO-profiled/instrumented bodies).
fn node_has_pgo_data(sym: Symbol, persisted_pgo: Option<&PgoSiteTable<SharedAlloc<'static>>>) -> bool {
    let Some(pgo) = persisted_pgo else {
        return false;
    };
    let bid = BodyId(sym.0);
    if pgo.body_weight(bid) > 0 {
        return true;
    }
    let sites = pgo.site_entries();
    let start = sites.partition_point(|s| s.caller < bid);
    if sites.get(start).is_some_and(|s| s.caller == bid) {
        return true;
    }
    !pgo.indirect_sites_for(bid).is_empty()
}

/// Computes longest-path SCC depth (`0` for leaf SCCs, `1 + max(callee_depth)` otherwise) in
/// `O(V + E)` over Tarjan's reverse-topological SCC order (`0..num_sccs`).
fn compute_scc_depths<'a>(
    num_sccs: usize,
    scc_callers_offsets: &[usize],
    scc_callers: &[u32],
    alloc: Alloc<'a>,
) -> Guarded<'a, CapVec<u32>> {
    let mut depths = with alloc = alloc {
        guard(CapVec::<u32>::from_elem(0, num_sccs), alloc)
    };
    for scc_idx in 0..num_sccs {
        let next_depth = depths.0.get(scc_idx).copied().unwrap_or(0).saturating_add(1);
        let c_start = scc_callers_offsets.get(scc_idx).copied().unwrap_or(0);
        let c_end = scc_callers_offsets.get(scc_idx.saturating_add(1)).copied().unwrap_or(c_start);
        for &caller_u32 in scc_callers.get(c_start..c_end).unwrap_or(&[]) {
            if let Some(slot) = depths.0.get_mut(u32_idx(caller_u32))
                && next_depth > *slot
            {
                *slot = next_depth;
            }
        }
    }
    depths
}

/// Result of Unlock #1 Phase 1 pre-emit `BLZLIR02` / `BuiltLir` content-hash dedup across missed
/// non-PGO singleton SCCs.
struct PreEmitDedupPlan<'a> {
    /// `rep_of[u] = Some(rep)` iff singleton missed node `u` folds onto deterministic lowest-symbol
    /// representative `rep` (`rep != u`, `rep_of[rep] == None`).
    rep_of: Guarded<'a, CapVec<Option<usize>>>,
    /// `aliases_diff_sym[u] = true` iff `u`'s fold relies on self-recursion rewriting or Pass-2
    /// alias rewriting (so `rep`'s `CodeRecord` references a distinct symbol; `u` reuses `rep`'s
    /// code for this build without persisting under `u`'s own `lto_key` or aliasing `InlineBody`).
    aliases_diff_sym: Guarded<'a, CapVec<bool>>,
    /// `rep_has_dups[rep] = true` iff at least one duplicate folded onto `rep`.
    rep_has_dups: Guarded<'a, CapVec<bool>>,
    /// `has_live_dup[rep] = true` iff at least one duplicate folded onto `rep` has
    /// `ROOT | ADDR_TAKEN | LIVE_AFTER_INLINE`.
    has_live_dup: Guarded<'a, CapVec<bool>>,
    /// `scc_rep[dup_scc] = Some(rep_scc)` for every deduped singleton SCC.
    scc_rep: Guarded<'a, CapVec<Option<usize>>>,
    /// Total folded singleton duplicate count.
    folded_count: usize,
}

/// Runs Unlock #1 Phase 1 pre-emit canonical BLAKE3 LIR dedup over missed non-PGO singleton SCCs:
/// - Pass 1 hashes `(is_workspace, is_lir_only, func_bytes, funcs [self -> sentinel], statics,
///   c_statics, vtables, vtable_data, tls, traps, c_text, adj callees)` directly from zero-copy
///   `BLZLIR02` mmap bytes (`SyncMmap`) or in-memory `BuiltLir` (`OptsInMemorySlab` /
///   `FallbackSlab`), selecting the deterministic lowest-symbol representative (`sym.0`).
/// - Pass 2 (mold-ICF style) re-hashes remaining depth > 0 singletons through Pass 1's alias map,
///   folding callers whose only difference was calling Pass-1-deduped callees.
/// - Guards every fold with `scc_depths[rep_scc] == scc_depths[dup_scc]` so redirecting
///   `dup_scc -> caller` edges to `rep_scc -> caller` is strictly acyclic by construction.
#[expect(clippy::too_many_arguments, reason = "pre-emit parallel BLAKE3 content-hash dedup over missed singleton SCCs")]
fn pre_emit_dedup_missed_singletons<'a, R: LtoRunner>(
    missed_nodes: &[usize],
    num_nodes: usize,
    num_sccs: usize,
    eligible_rows: &[usize],
    sccs: &SccOrder<Alloc<'a>>,
    scc_depths: &[u32],
    nodes: &mut NodeTable<'_>,
    adj_offsets: &[u32],
    adj: &[u32],
    prepared_lir: &PreparedMissedLir<'_>,
    in_memory_lir: Option<&InMemoryLirSlab>,
    sync_reader: Option<&dyn ExportLtoSyncReader>,
    persisted_pgo: Option<&PgoSiteTable<SharedAlloc<'static>>>,
    runner: &R,
    shared: SharedAlloc<'static>,
    alloc: Alloc<'a>,
) -> Result<PreEmitDedupPlan<'a>, ExportLtoError> {
    let mut rep_of = with alloc = alloc {
        guard(CapVec::<Option<usize>>::from_elem(None, num_nodes), alloc)
    };
    let mut aliases_diff_sym = with alloc = alloc {
        guard(CapVec::<bool>::from_elem(false, num_nodes), alloc)
    };
    let mut rep_has_dups = with alloc = alloc {
        guard(CapVec::<bool>::from_elem(false, num_nodes), alloc)
    };
    let mut has_live_dup = with alloc = alloc {
        guard(CapVec::<bool>::from_elem(false, num_nodes), alloc)
    };
    let mut scc_rep = with alloc = alloc {
        guard(CapVec::<Option<usize>>::from_elem(None, num_sccs), alloc)
    };

    let mut eligible = with alloc = alloc {
        guard(CapVec::with_capacity(missed_nodes.len()), alloc)
    };
    {
        let node_symbols = nodes.symbols();
        let node_sccs = nodes.sccs();
        for &u in missed_nodes {
            let scc_idx = u32_idx(node_sccs.get(u).copied().unwrap_or(u32::MAX));
            if sccs.component(scc_idx).len() != 1 {
                continue;
            }
            let Some(&sym) = node_symbols.get(u) else {
                continue;
            };
            if node_has_pgo_data(sym, persisted_pgo) {
                continue;
            }
            let src = prepared_lir.sources.as_slice().get(u).copied().unwrap_or(MissedLirSource::None);
            if matches!(
                src,
                MissedLirSource::OptsInMemorySlab
                    | MissedLirSource::FallbackSlab
                    | MissedLirSource::SyncMmap
            ) {
                with alloc = alloc {
                    eligible.0.push(u);
                }
            }
        }
    }

    if eligible.0.len() < 2 {
        return Ok(PreEmitDedupPlan {
            rep_of,
            aliases_diff_sym,
            rep_has_dups,
            has_live_dup,
            scc_rep,
            folded_count: 0,
        });
    }

    let hash_batch = |candidates: &[usize],
                      alias_map: Option<&Map<[u8; 32], Symbol, FixedState, SharedAlloc<'static>>>,
                      node_symbols: &[Symbol],
                      node_lir_keys: &[Option<[u8; 32]>],
                      node_flags: &[NodeFlags]|
     -> Result<Vec<Option<PreEmitLirHash>, SharedAlloc<'static>>, ExportLtoError> {
        let sources = prepared_lir.sources.as_slice();
        let fallback_slab = &prepared_lir.fallback_slab;
        runner
            .par_map(candidates.len(), shared, |pos, scratch| -> Option<PreEmitLirHash> {
                let &u = candidates.get(pos)?;
                let &row = eligible_rows.get(u)?;
                let &sym = node_symbols.get(u)?;
                let flags = node_flags.get(u).copied().unwrap_or(NodeFlags::EMPTY);
                let is_ws = flags.has(NodeFlags::WORKSPACE);
                let is_lir_only = flags.has(NodeFlags::LIR_ONLY);
                let a_start = u32_idx(adj_offsets.get(u).copied().unwrap_or(0));
                let a_end = u32_idx(adj_offsets.get(u.saturating_add(1)).copied().unwrap_or(0));
                let edges = adj.get(a_start..a_end).unwrap_or(&[]);
                let mut adj_syms = with alloc = scratch {
                    guard(CapVec::with_capacity(edges.len()), alloc)
                };
                for &callee_u32 in edges {
                    if let Some(&csym) = node_symbols.get(u32_idx(callee_u32)) {
                        with alloc = scratch {
                            adj_syms.0.push(csym);
                        }
                    }
                }
                let src = sources.get(u).copied().unwrap_or(MissedLirSource::None);
                match src {
                    MissedLirSource::OptsInMemorySlab => in_memory_lir?.with_ref(row, |im| {
                        hash_built_lir_for_dedup(
                            &im.built,
                            sym,
                            is_ws,
                            is_lir_only,
                            adj_syms.0.as_slice(),
                            alias_map,
                            scratch,
                        )
                    })?,
                    MissedLirSource::FallbackSlab => fallback_slab.with_ref(row, |im| {
                        hash_built_lir_for_dedup(
                            &im.built,
                            sym,
                            is_ws,
                            is_lir_only,
                            adj_syms.0.as_slice(),
                            alias_map,
                            scratch,
                        )
                    })?,
                    MissedLirSource::SyncMmap => {
                        let reader = sync_reader?;
                        let key = node_lir_keys.get(u).copied().flatten()?;
                        let mut out: Option<PreEmitLirHash> = None;
                        let hit = reader.get_slice_with(key, &mut |bytes| {
                            out = hash_blzlir02_bytes_for_dedup(
                                bytes,
                                sym,
                                is_ws,
                                is_lir_only,
                                adj_syms.0.as_slice(),
                                alias_map,
                                scratch,
                            );
                        });
                        if hit { out } else { None }
                    }
                    MissedLirSource::SyncInMemory | MissedLirSource::None => None,
                }
            })
            .map_err(ExportLtoError::Optimize)
    };

    // Pass 1: Direct canonical BLAKE3 LIR content-hash dedup (no alias map yet).
    let pass1_hashes = hash_batch(
        eligible.0.as_slice(),
        None,
        nodes.symbols(),
        nodes.lir_keys(),
        nodes.flags(),
    )?;

    let mut pass1_aliases: Map<[u8; 32], Symbol, FixedState, SharedAlloc<'static>> =
        Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: Some(64) });
    let mut folded_count = 0usize;

    {
        let node_symbols = nodes.symbols();
        let node_sccs = nodes.sccs();
        // Map `digest -> (lowest_sym_node, lowest_sym)` deterministically.
        let mut best_by_digest = with alloc = alloc {
            guard(CapMap::<[u8; 32], (usize, Symbol)>::with_capacity(eligible.0.len()), alloc)
        };
        for (&u, h_opt) in eligible.0.iter().zip(pass1_hashes.iter()) {
            let Some(h) = h_opt else { continue };
            let Some(&sym) = node_symbols.get(u) else { continue };
            match best_by_digest.0.get_mut(&h.digest) {
                Some(entry) => {
                    if sym.0 < entry.1.0 {
                        *entry = (u, sym);
                    }
                }
                None => {
                    with alloc = alloc {
                        best_by_digest.0.insert(h.digest, (u, sym));
                    }
                }
            }
        }
        for (&u, h_opt) in eligible.0.iter().zip(pass1_hashes.iter()) {
            let Some(h) = h_opt else { continue };
            let Some(&(rep, rep_sym)) = best_by_digest.0.get(&h.digest) else { continue };
            if rep == u {
                continue;
            }
            let u_scc = u32_idx(node_sccs.get(u).copied().unwrap_or(0));
            let r_scc = u32_idx(node_sccs.get(rep).copied().unwrap_or(0));
            if scc_depths.get(u_scc) != scc_depths.get(r_scc) {
                continue;
            }
            if let Some(slot) = rep_of.0.get_mut(u) {
                *slot = Some(rep);
            }
            if let Some(slot) = aliases_diff_sym.0.get_mut(u) {
                *slot = h.is_self_recursive;
            }
            if let Some(&u_sym) = node_symbols.get(u) {
                pass1_aliases.insert(u_sym.0, rep_sym);
            }
            folded_count = folded_count.saturating_add(1);
        }
    }
    drop(pass1_hashes);

    // Pass 2 (mold-ICF style over Pass 1's alias map): re-hash remaining depth > 0 singletons.
    if !pass1_aliases.is_empty() {
        let mut pass2_cands = guard(CapVec::new(), alloc);
        {
            let node_sccs = nodes.sccs();
            for &u in eligible.0.iter() {
                if rep_of.0.get(u).copied().flatten().is_some() {
                    continue;
                }
                let u_scc = u32_idx(node_sccs.get(u).copied().unwrap_or(0));
                if scc_depths.get(u_scc).copied().unwrap_or(0) > 0 {
                    with alloc = alloc {
                        pass2_cands.0.push(u);
                    }
                }
            }
        }
        if pass2_cands.0.len() >= 2 {
            let pass2_hashes = hash_batch(
                pass2_cands.0.as_slice(),
                Some(&pass1_aliases),
                nodes.symbols(),
                nodes.lir_keys(),
                nodes.flags(),
            )?;
            let node_symbols = nodes.symbols();
            let node_sccs = nodes.sccs();
            let mut best_by_digest = with alloc = alloc {
                guard(CapMap::<[u8; 32], (usize, Symbol)>::with_capacity(pass2_cands.0.len()), alloc)
            };
            for (&u, h_opt) in pass2_cands.0.iter().zip(pass2_hashes.iter()) {
                let Some(h) = h_opt else { continue };
                let Some(&sym) = node_symbols.get(u) else { continue };
                match best_by_digest.0.get_mut(&h.digest) {
                    Some(entry) => {
                        if sym.0 < entry.1.0 {
                            *entry = (u, sym);
                        }
                    }
                    None => {
                        with alloc = alloc {
                            best_by_digest.0.insert(h.digest, (u, sym));
                        }
                    }
                }
            }
            for (&u, h_opt) in pass2_cands.0.iter().zip(pass2_hashes.iter()) {
                let Some(h) = h_opt else { continue };
                let Some(&(rep, _)) = best_by_digest.0.get(&h.digest) else { continue };
                if rep == u {
                    continue;
                }
                let u_scc = u32_idx(node_sccs.get(u).copied().unwrap_or(0));
                let r_scc = u32_idx(node_sccs.get(rep).copied().unwrap_or(0));
                if scc_depths.get(u_scc) != scc_depths.get(r_scc) {
                    continue;
                }
                if let Some(slot) = rep_of.0.get_mut(u) {
                    *slot = Some(rep);
                }
                if let Some(slot) = aliases_diff_sym.0.get_mut(u) {
                    *slot = h.is_self_recursive || h.used_alias;
                }
                folded_count = folded_count.saturating_add(1);
            }
        }
    }

    // Path-compress `rep_of` (in case a Pass-1 rep folded in Pass 2), populate `rep_has_dups`,
    // `has_live_dup`, `scc_rep`, and transfer `remaining_callers` to `rep` for non-aliased folds.
    if folded_count > 0 {
        for u in 0..num_nodes {
            let Some(mut cur) = rep_of.0.get(u).copied().flatten() else {
                continue;
            };
            let mut diff_sym = aliases_diff_sym.0.get(u).copied().unwrap_or(false);
            let mut hops = 0usize;
            while let Some(next) = rep_of.0.get(cur).copied().flatten() {
                diff_sym |= aliases_diff_sym.0.get(cur).copied().unwrap_or(false);
                cur = next;
                hops = hops.saturating_add(1);
                if hops > 8 {
                    break;
                }
            }
            if let Some(slot) = rep_of.0.get_mut(u) {
                *slot = Some(cur);
            }
            if let Some(slot) = aliases_diff_sym.0.get_mut(u) {
                *slot = diff_sym;
            }
            if let Some(slot) = rep_has_dups.0.get_mut(cur) {
                *slot = true;
            }
            let u_scc = u32_idx(nodes.sccs().get(u).copied().unwrap_or(0));
            let r_scc = u32_idx(nodes.sccs().get(cur).copied().unwrap_or(0));
            if let Some(slot) = scc_rep.0.get_mut(u_scc) {
                *slot = Some(r_scc);
            }
            let u_flags = nodes.flags().get(u).copied().unwrap_or(NodeFlags::EMPTY);
            if u_flags.has(NodeFlags::ROOT | NodeFlags::ADDR_TAKEN | NodeFlags::LIVE_AFTER_INLINE)
                && let Some(slot) = has_live_dup.0.get_mut(cur)
            {
                *slot = true;
            }
            let u_rem = nodes.remaining_callers().get(u).copied().unwrap_or(0);
            if !diff_sym {
                if u_rem > 0
                    && let Some(slot) = nodes.remaining_callers_mut().get_mut(cur)
                {
                    *slot = slot.saturating_add(u_rem);
                }
            } else if u_rem > 0
                && let Some(slot) = has_live_dup.0.get_mut(cur)
            {
                // A `diff_sym` duplicate (`is_self_recursive` or Pass-2 aliased) cannot be inlined
                // by its callers, so any remaining caller of `u` prevents `cur` from being
                // prematurely `ForceDeadStripped` during Stage D.
                *slot = true;
            }
        }
    }

    Ok(PreEmitDedupPlan {
        rep_of,
        aliases_diff_sym,
        rep_has_dups,
        has_live_dup,
        scc_rep,
        folded_count,
    })
}

/// Materializes all pre-emit LIR deduped duplicate rows deterministically after Stage D and
/// Phase D, reusing each representative's emitted `CodeRecord` / `BLZOLT01` cache entry (or
/// `DeadStripped` / `Skipped` outcome) with zero re-optimization and zero re-emission.
#[expect(clippy::too_many_arguments, reason = "deterministic post-Phase-D materialization of pre-emit LIR dedup duplicates")]
fn materialize_dedup_duplicates<'a, C: ExportLtoCache>(
    num_nodes: usize,
    eligible_rows: &[usize],
    nodes: &mut NodeTable<'_>,
    node_lto_keys: &[Option<[u8; 32]>],
    dedup_plan: &PreEmitDedupPlan<'_>,
    rep_emit_records: &CapMap<usize, RepEmitRecord>,
    optimized_bodies: &mut usize,
    skipped_dead_emit: &mut usize,
    total_inlined: &mut usize,
    pgo_log: &mut PgoLog<'a>,
    out_rows: &mut Vec<LtoRowResult, SharedAlloc<'static>>,
    times: &mut ExportLtoTimes,
    progress: Option<&dyn LtoProgressSink>,
    cache: &C,
    shared: SharedAlloc<'static>,
    alloc: Alloc<'a>,
) {
    if dedup_plan.folded_count == 0 {
        return;
    }
    let mut dedup_puts: Vec<(bool, [u8; 32], Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>> =
        Vec::new_in(shared);

    for u in 0..num_nodes {
        let Some(rep) = dedup_plan.rep_of.0.get(u).copied().flatten() else {
            continue;
        };
        let Some(&dup_row) = eligible_rows.get(u) else { continue };
        let Some(&dup_sym) = nodes.symbols().get(u) else { continue };
        let dup_flags = nodes.flags().get(u).copied().unwrap_or(NodeFlags::EMPTY);
        let dup_is_ws = dup_flags.has(NodeFlags::WORKSPACE);
        let dup_is_tc = dup_flags.has(NodeFlags::TOOLCHAIN);
        let diff_sym = dedup_plan.aliases_diff_sym.0.get(u).copied().unwrap_or(true);
        let rep_flags = nodes.flags().get(rep).copied().unwrap_or(NodeFlags::EMPTY);

        times.pre_emit_lir_dedup_folded = times.pre_emit_lir_dedup_folded.saturating_add(1);
        if let Some(sink) = progress {
            sink.add_completed(1);
        }

        if rep_flags.has(NodeFlags::DEAD_STRIPPED) {
            if let Some(slot) = nodes.flags_mut().get_mut(u) {
                slot.set(NodeFlags::DEAD_STRIPPED);
            }
            *skipped_dead_emit = skipped_dead_emit.saturating_add(1);
            out_rows.push(LtoRowResult::DeadStripped { row: dup_row, symbol: dup_sym });
            if !diff_sym
                && let (Some(rep_k), Some(dup_k)) = (
                    node_lto_keys.get(rep).copied().flatten(),
                    node_lto_keys.get(u).copied().flatten(),
                )
            {
                let mut copied: Option<Vec<u8, SharedAlloc<'static>>> = None;
                let _ = cache_get_slice_or_copy(cache, inline_only_lto_key(rep_k), shared, |bytes| {
                    let mut buf = Vec::with_capacity_in(bytes.len(), shared);
                    buf.extend_from_slice(bytes);
                    copied = Some(buf);
                });
                if let Some(buf) = copied {
                    dedup_puts.push((dup_is_tc, inline_only_lto_key(dup_k), buf));
                }
            }
            continue;
        }

        if rep_flags.has(NodeFlags::EMITTED)
            && let Some(rep_rec) = rep_emit_records.get(&rep)
        {
            let rep_clob = nodes.clobbers().get(rep).copied().unwrap_or(CallClobbers::C_ABI_ARM64);
            let rep_esc = nodes.escape_masks().get(rep).copied().unwrap_or(u64::MAX);
            if let Some(slot) = nodes.clobbers_mut().get_mut(u) {
                *slot = rep_clob;
            }
            if let Some(slot) = nodes.escape_masks_mut().get_mut(u) {
                *slot = rep_esc;
            }
            if let Some(slot) = nodes.flags_mut().get_mut(u) {
                slot.set(NodeFlags::EMITTED);
            }
            *optimized_bodies = optimized_bodies.saturating_add(1);
            *total_inlined = total_inlined.saturating_add(rep_rec.inlined_bodies);
            let mut dup_heat = rep_rec.heat;
            dup_heat.symbol = dup_sym;
            dup_heat.is_seed = dup_is_ws;
            pgo_log.record_body(dup_heat, rep_rec.pgo_body_weight);
            for &csym in rep_rec.hot_callees.iter() {
                pgo_log.record_hot_edge(dup_sym, csym);
            }

            let dup_result = match out_rows.get(rep_rec.out_row_idx) {
                Some(LtoRowResult::Cached { cache_key: rep_key, inlined_bodies, .. }) => {
                    let rep_key = *rep_key;
                    let inlined_bodies = *inlined_bodies;
                    let mut chosen_key = rep_key;
                    if !diff_sym
                        && let Some(dk) = node_lto_keys.get(u).copied().flatten()
                    {
                        let dup_persist_key = if rep_rec.force_emitted {
                            force_emit_lto_key(dk)
                        } else {
                            dk
                        };
                        if dup_persist_key != rep_key {
                            let mut copied: Option<Vec<u8, SharedAlloc<'static>>> = None;
                            let hit = cache_get_slice_or_copy(cache, rep_key, shared, |bytes| {
                                let mut buf = Vec::with_capacity_in(bytes.len(), shared);
                                buf.extend_from_slice(bytes);
                                copied = Some(buf);
                            });
                            if hit && let Some(buf) = copied {
                                dedup_puts.push((dup_is_tc, dup_persist_key, buf));
                                chosen_key = dup_persist_key;
                            }
                        }
                    }
                    Some(LtoRowResult::Cached {
                        row: dup_row,
                        symbol: dup_sym,
                        cache_key: chosen_key,
                        inlined_bodies,
                    })
                }
                Some(LtoRowResult::Inline(body)) => {
                    let mut rec_copy: Vec<u8, SharedAlloc<'static>> =
                        Vec::with_capacity_in(body.record.len(), shared);
                    rec_copy.extend_from_slice(body.record.as_slice());
                    let mut vt_copy: Vec<(Symbol, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>> =
                        Vec::with_capacity_in(body.vtable_data.len(), shared);
                    for (vsym, bytes) in body.vtable_data.iter() {
                        let mut b = Vec::with_capacity_in(bytes.len(), shared);
                        b.extend_from_slice(bytes.as_slice());
                        vt_copy.push((*vsym, b));
                    }
                    let mut ext_copy: Vec<(ItemKey, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>> =
                        Vec::with_capacity_in(body.extra_declared.len(), shared);
                    for (item, name) in body.extra_declared.iter() {
                        let mut n = Vec::with_capacity_in(name.len(), shared);
                        n.extend_from_slice(name.as_slice());
                        ext_copy.push((*item, n));
                    }
                    Some(LtoRowResult::Inline(LtoBodyOut {
                        row: dup_row,
                        symbol: dup_sym,
                        record: rec_copy,
                        vtable_data: vt_copy,
                        extra_declared: ext_copy,
                        inlined_bodies: body.inlined_bodies,
                    }))
                }
                Some(LtoRowResult::DeadStripped { .. }) | None => None,
            };
            if let Some(res) = dup_result {
                out_rows.push(res);
            }
            continue;
        }

        // `rep` was Skipped (baseline `HomeCodeStore` record kept): mirror tombstone if safe.
        if !diff_sym
            && let Some(dk) = node_lto_keys.get(u).copied().flatten()
        {
            dedup_puts.push((dup_is_tc, dk, encode_lto_scc_skipped(shared)));
        }
    }

    with alloc = alloc {
        put_owned_batch(cache, &dedup_puts);
    }
}

/// Zero-lock read-only view combining Phase-A cached `InlineBody`s and Release/Acquire published
/// lower-SCC `DagOutputs` from earlier tasks in the same continuous Kahn DAG.
struct DagFrontierView<'a> {
    cached_frontier: &'a CapMap<[u8; 32], InlineBody>,
    dag_outputs: &'a dyn DagOutputs<SccDagOutput>,
    node_by_sym: &'a SymIndexMap,
    node_symbols: &'a [Symbol],
    node_sccs: &'a [u32],
    node_clobbers: &'a [CallClobbers],
    node_escape_masks: &'a [u64],
    dedup_rep_of: &'a [Option<usize>],
    dedup_aliases_diff_sym: &'a [bool],
    scc_to_active: &'a [u32],
    has_any_lower_callees: bool,
}

impl FrontierView for DagFrontierView<'_> {
    #[inline]
    fn get_inline_body(&self, sym: &[u8; 32]) -> Option<&InlineBody> {
        if let Some(ib) = self.cached_frontier.get(sym) {
            return Some(ib);
        }
        let u = find_body_idx(self.node_by_sym, *sym)?;
        let (eff_u, eff_sym) = if let Some(rep) = self.dedup_rep_of.get(u).copied().flatten() {
            if self.dedup_aliases_diff_sym.get(u).copied().unwrap_or(true) {
                return None;
            }
            (rep, &self.node_symbols.get(rep)?.0)
        } else {
            (u, sym)
        };
        let scc_idx = u32_idx(*self.node_sccs.get(eff_u)?);
        let active_id = *self.scc_to_active.get(scc_idx)?;
        if active_id == u32::MAX {
            return None;
        }
        match self.dag_outputs.get(u32_idx(active_id))? {
            SccDagOutput::Ok(done) => done.find_inline_body(eff_sym),
            SccDagOutput::Relay | SccDagOutput::Err(_) => None,
        }
    }

    #[inline]
    fn may_have_inline_bodies(&self) -> bool {
        self.has_any_lower_callees || !self.cached_frontier.is_empty()
    }
}

impl ClobbersLookup for DagFrontierView<'_> {
    #[inline]
    fn clobbers_of(&self, node_idx: usize) -> Option<CallClobbers> {
        let eff_u = if let Some(rep) = self.dedup_rep_of.get(node_idx).copied().flatten() {
            if self.dedup_aliases_diff_sym.get(node_idx).copied().unwrap_or(true) {
                return None;
            }
            rep
        } else {
            node_idx
        };
        if let Some(&scc_u32) = self.node_sccs.get(eff_u)
            && let Some(&active_id) = self.scc_to_active.get(u32_idx(scc_u32))
            && active_id != u32::MAX
            && let Some(SccDagOutput::Ok(done)) = self.dag_outputs.get(u32_idx(active_id))
            && let Some(clob) = done.clobbers_of(eff_u)
        {
            return Some(clob);
        }
        self.node_clobbers.get(eff_u).copied()
    }

    #[inline]
    fn escape_mask_of(&self, node_idx: usize) -> Option<u64> {
        let eff_u = if let Some(rep) = self.dedup_rep_of.get(node_idx).copied().flatten() {
            if self.dedup_aliases_diff_sym.get(node_idx).copied().unwrap_or(true) {
                return None;
            }
            rep
        } else {
            node_idx
        };
        if let Some(&scc_u32) = self.node_sccs.get(eff_u)
            && let Some(&active_id) = self.scc_to_active.get(u32_idx(scc_u32))
            && active_id != u32::MAX
            && let Some(SccDagOutput::Ok(done)) = self.dag_outputs.get(u32_idx(active_id))
            && let Some(mask) = done.escape_mask_of(eff_u)
        {
            return Some(mask);
        }
        self.node_escape_masks.get(eff_u).copied()
    }
}

/// Executes ONE missed Tarjan SCC end-to-end inside a continuous Kahn DAG worker:
/// 1. Load pre-LTO `BuiltLir` (direct zero-decode in-memory handoff or lazy mmap `BLZLIR02` decode),
/// 2. Filter cold/noreturn/oversized bodies,
/// 3. Classify hot/cold + build SCC PGO + SCC-pure devirt + ThinLTO/ColdFast + Zero-ABI,
/// 4. Emit every kept member in LPT order + verify targets + encode `BLZOLT01` + SCC clobber union.
#[expect(clippy::too_many_arguments, reason = "end-to-end single-SCC continuous Kahn worker execution over read-only DAG snapshot")]
fn execute_missed_scc<F: FrontierView + ClobbersLookup + ?Sized>(
    scc_idx: usize,
    comp: &[u32],
    eligible_rows: &[usize],
    node_symbols: &[Symbol],
    node_lir_keys: &[Option<[u8; 32]>],
    node_sccs: &[u32],
    node_flags: &[NodeFlags],
    node_remaining_callers: &[u32],
    node_lto_keys: &[Option<[u8; 32]>],
    dedup_has_live_dup: &[bool],
    node_by_sym: &SymIndexMap,
    scc_offsets: &[u32],
    adj_offsets: &[u32],
    adj: &[u32],
    lir_sources: &[MissedLirSource],
    in_memory_lir: Option<&InMemoryLirSlab>,
    fallback_slab: &InMemoryLirSlab,
    sync_reader: Option<&dyn ExportLtoSyncReader>,
    dag_frontier: &F,
    persisted_pgo: Option<&PgoSiteTable<SharedAlloc<'static>>>,
    effective_hot_threshold: u64,
    walk_sym_index_ref: &CapMap<[u8; 32], usize>,
    walk_func_decls_slice: &[(ItemKey, &[u8])],
    bound_routines: Option<BoundRef<'_>>,
    empty_func: &blaze_lir::Func<SharedAlloc<'static>>,
    opts: &ExportLtoOpts<'_>,
    machine: Machine,
    is_arm64: bool,
    tls_getter: Symbol,
    tls_desc: Symbol,
    progress: Option<&dyn LtoProgressSink>,
    scratch: Alloc<'_>,
    shared: SharedAlloc<'static>,
) -> Result<SccCompleted, DagSccErr> {
    let now_ns = || sync_reader.map_or(0, |reader| reader.now_ns());
    let is_thin = opts.lto_mode == ExportLtoMode::Thin;
    let cold_policy = if is_thin {
        InlinePolicy { max_depth: 1, ..COLD_LEAF_INLINE_POLICY }
    } else {
        COLD_LEAF_INLINE_POLICY
    };
    let cold_max_adj_hops = if is_thin {
        1
    } else {
        COLD_LEAF_INLINE_POLICY.max_depth.saturating_add(1)
    };
    let hot_max_adj_hops = if is_thin { 1 } else { opts.policy.max_depth.saturating_add(1) };
    let comp_len = comp.len();
    let is_single_scc = comp_len == 1;
    let mut members_out: Vec<SccMemberOutcome, SharedAlloc<'static>> =
        Vec::with_capacity_in(comp_len, shared);
    let mut touched_lir_keys: Vec<(bool, [u8; 32]), SharedAlloc<'static>> = Vec::new_in(shared);
    let mut worker_lir_hits = 0usize;

    let mut scc_origins: Vec<BatchOrigin, SharedAlloc<'static>> = Vec::with_capacity_in(comp_len, shared);
    let mut mod_bodies: Vec<ModuleBody<SharedAlloc<'static>>, SharedAlloc<'static>> =
        Vec::with_capacity_in(comp_len, shared);
    let mut scc_by_sym: SymIndexMap =
        Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: Some(comp_len) });

    for &node_u32 in comp {
        let u = u32_idx(node_u32);
        let Some(&row) = eligible_rows.get(u) else { continue };
        let Some(&sym) = node_symbols.get(u) else { continue };
        let flags = node_flags.get(u).copied().unwrap_or(NodeFlags::EMPTY);
        let lir_only = flags.has(NodeFlags::LIR_ONLY);
        let is_ws = flags.has(NodeFlags::WORKSPACE);
        let is_tc = flags.has(NodeFlags::TOOLCHAIN);
        let lto_key = node_lto_keys.get(u).copied().flatten();
        let src = lir_sources.get(u).copied().unwrap_or(MissedLirSource::None);

        let loaded: Option<InMemoryBuiltLir> = match src {
            MissedLirSource::OptsInMemorySlab => {
                let im = in_memory_lir.and_then(|s| s.take(row));
                if im.is_some() {
                    worker_lir_hits = worker_lir_hits.saturating_add(1);
                    if let Some(key) = node_lir_keys.get(u).copied().flatten() {
                        touched_lir_keys.push((is_tc, key));
                    }
                }
                im
            }
            MissedLirSource::SyncInMemory => {
                let im = sync_reader.and_then(|r| r.take_in_memory_lir(row));
                if im.is_some() {
                    worker_lir_hits = worker_lir_hits.saturating_add(1);
                    if let Some(key) = node_lir_keys.get(u).copied().flatten() {
                        touched_lir_keys.push((is_tc, key));
                    }
                }
                im
            }
            MissedLirSource::FallbackSlab => fallback_slab.take(row),
            MissedLirSource::SyncMmap => {
                let Some(reader) = sync_reader else {
                    return Err(DagSccErr::MissingBuiltLir { symbol: sym.0 });
                };
                let Some(key) = node_lir_keys.get(u).copied().flatten() else {
                    return Err(DagSccErr::MissingBuiltLir { symbol: sym.0 });
                };
                let mut res: Option<Result<(BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>), super::BuiltLirDecodeError>> = None;
                let hit = reader.get_slice_with(key, &mut |bytes| {
                    res = Some(decode_built_lir(bytes, shared));
                });
                if !hit {
                    return Err(DagSccErr::MissingBuiltLir { symbol: sym.0 });
                }
                match res {
                    Some(Ok((built, declared))) => {
                        worker_lir_hits = worker_lir_hits.saturating_add(1);
                        touched_lir_keys.push((is_tc, key));
                        Some(InMemoryBuiltLir { built, declared })
                    }
                    Some(Err(error)) => {
                        return Err(DagSccErr::CorruptBuiltLir { key, error });
                    }
                    None => return Err(DagSccErr::MissingBuiltLir { symbol: sym.0 }),
                }
            }
            MissedLirSource::None => None,
        };

        let Some(InMemoryBuiltLir { built, declared }) = loaded else {
            if lir_only {
                return Err(DagSccErr::DecodeRecord {
                    symbol: sym.0,
                    what: "LIR-only row missing BuiltLir",
                });
            }
            continue;
        };

        let view = built.func.view();
        let normal_keep = if is_ws {
            let is_noreturn = (view.head.attrs & FnAttrs::NORETURN) != 0;
            !is_noreturn && view.len() <= opts.max_caller_insts.max(65_536)
        } else {
            should_keep_non_seed(view.head.attrs, view.len(), false, 24, opts)
        };
        if !normal_keep && !lir_only {
            let encoded_skipped = lto_key.map(|_| encode_lto_scc_skipped(shared));
            members_out.push(SccMemberOutcome::Skipped {
                node_idx: u,
                is_toolchain: is_tc,
                lto_key,
                encoded_skipped,
            });
            if let Some(sink) = progress {
                sink.add_completed(1);
            }
            continue;
        }
        let force_emitted = !normal_keep && lir_only;
        if !is_thin
            && force_emitted
            && is_single_scc
            && !flags.has(NodeFlags::ROOT | NodeFlags::ADDR_TAKEN | NodeFlags::LIVE_AFTER_INLINE)
            && !dedup_has_live_dup.get(u).copied().unwrap_or(false)
            && node_remaining_callers.get(u).copied().unwrap_or(0) == 0
        {
            members_out.push(SccMemberOutcome::ForceDeadStripped {
                node_idx: u,
                row,
                symbol: sym,
            });
            if let Some(sink) = progress {
                sink.add_completed(1);
            }
            continue;
        }

        let orig_unreachables = view
            .ops
            .iter()
            .filter(|&&op| Op::from_byte(op) == Some(Op::Unreachable))
            .count();
        let mut orig_refs: Vec<RefRec, SharedAlloc<'static>> =
            Vec::with_capacity_in(built.func.refs.len(), shared);
        orig_refs.extend_from_slice(built.func.refs.as_slice());

        let b_idx = scc_origins.len();
        scc_by_sym.insert(sym.0, b_idx);
        mod_bodies.push(ModuleBody { id: BodyId(sym.0), func: built.func });
        scc_origins.push(BatchOrigin {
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

    if scc_origins.is_empty() {
        return Ok(SccCompleted {
            members: members_out,
            lir_hits: worker_lir_hits,
            inline_ns: 0,
            emit_ns: 0,
            touched_lir_keys,
        });
    }

    let seq_runner = SequentialLtoRunner;
    let (scc_profiles, pre_loop_heats) = classify_batch_emit_profiles(
        mod_bodies.as_slice(),
        scc_origins.as_slice(),
        opts.tier_policy,
        persisted_pgo,
        effective_hot_threshold,
        shared,
        scratch,
        &seq_runner,
    )
    .map_err(into_dag_scc_err)?;
    let bn = scc_origins.len();
    let hot_count = scc_profiles.0.iter().filter(|&&p| p != EmitProfile::Fast).count();
    let mut inline_ns = 0u64;
    let mut stage_b_rewritten = Vec::new_in(scratch);
    if hot_count > 0 && matches!(machine.arch, Arch::Arm64 | Arch::X86_64) {
        let directory = LtoFrontierBodies {
            batch_origins: scc_origins.as_slice(),
            batch_by_sym: &scc_by_sym,
            node_by_sym,
            node_sccs,
            adj_offsets,
            adj,
            max_adj_hops: 1,
            cold_batch_funcs: &[],
            allow_intra_batch: false,
            frontier: dag_frontier,
            empty_func,
        };
        for ((body, origin), &profile) in mod_bodies.iter_mut()
            .zip(scc_origins.iter())
            .zip(scc_profiles.0.iter())
        {
            // Stage B provides no trap-ordinal map for its rewrites.
            if !origin.traps.is_empty() {
                continue;
            }
            let level = match profile {
                EmitProfile::Opt => OptLevel::O3,
                EmitProfile::MidOpt => OptLevel::O2,
                EmitProfile::Fast => continue,
            };
            let admitted = opts.stage_b_admitted.binary_search(&body.id).is_ok();
            if optimize_export_stage_b(
                body, level, machine, &directory, persisted_pgo.filter(|_| admitted), scratch, shared,
            )
            .map_err(|error| DagSccErr::StageB { symbol: body.id.0, error })?
            {
                stage_b_rewritten.push(body.id);
            }
        }
        stage_b_rewritten.sort_unstable();
    }
    let scc_pgo: Option<PgoSiteTable<SharedAlloc<'static>>> = if hot_count == 0 {
        None
    } else {
        Some(
            build_batch_pgo_par(
                mod_bodies.as_slice(), persisted_pgo, stage_b_rewritten.as_slice(), shared, &seq_runner,
            )
                .map_err(into_dag_scc_err)?,
        )
    };

    let lto_bodies: Vec<BatchLtoBody, SharedAlloc<'static>> = if hot_count == 0 {
        let mut cold_indices = with alloc = scratch {
            guard(CapVec::<usize>::with_capacity(bn), alloc)
        };
        for b_idx in 0..bn {
            with alloc = scratch {
                cold_indices.0.push(b_idx);
            }
        }
        let t_inline = now_ns();
        let optimized_cold = optimize_cold_fast_bodies_par(
            cold_indices.0.as_slice(),
            ColdFuncSource::All(mod_bodies.as_slice()),
            scc_origins.as_slice(),
            &scc_by_sym,
            node_by_sym,
            node_sccs,
            adj_offsets,
            adj,
            dag_frontier,
            cold_policy,
            cold_max_adj_hops,
            empty_func,
            progress,
            shared,
            &seq_runner,
        )
        .map_err(into_dag_scc_err)?;
        let elapsed = now_ns().saturating_sub(t_inline);
        inline_ns = elapsed;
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
        let scc_pgo_ref = scc_pgo.as_ref().ok_or_else(|| DagSccErr::DecodeRecord {
            symbol: scc_origins.first().map_or([0u8; 32], |o| o.symbol.0),
            what: "missing SCC PGO table for non-ColdFast SCC",
        })?;
        if !is_thin {
            with alloc = scratch {
                devirt_batch_cha_and_vtable(
                    mod_bodies.as_mut_slice(),
                    scc_origins.as_mut_slice(),
                    &scc_by_sym,
                    node_symbols,
                    node_sccs,
                    adj_offsets,
                    adj,
                    scc_profiles.0.as_slice(),
                    dag_frontier,
                    shared,
                )
                .map_err(into_dag_scc_err)?;
            }
        }
        let reg_budget = match machine.arch {
            Arch::X86_64 => RegBudget::X86_64,
            _ => RegBudget::AARCH64,
        };
        if hot_count == bn {
            let mut hot_rows = with alloc = scratch {
                guard(CapVec::<usize>::with_capacity(bn), alloc)
            };
            for orig in scc_origins.iter() {
                with alloc = scratch {
                    hot_rows.0.push(orig.row);
                }
            }
            let lto_watch = ProgressLtoNodeWatch {
                sink: progress,
                node_rows: hot_rows.0.as_slice(),
            };
            let bodies_overlay = LtoFrontierBodies {
                batch_origins: scc_origins.as_slice(),
                batch_by_sym: &scc_by_sym,
                node_by_sym,
                node_sccs,
                adj_offsets,
                adj,
                max_adj_hops: hot_max_adj_hops,
                cold_batch_funcs: &[],
                allow_intra_batch: !is_thin,
                frontier: dag_frontier,
                empty_func,
            };
            let t_inline = now_ns();
            let lto = lto_optimize_module_par_with_budget_and_watch(
                mod_bodies,
                &bodies_overlay,
                scc_pgo_ref,
                opts.policy,
                reg_budget,
                shared,
                &seq_runner,
                &lto_watch,
            )
            .map_err(DagSccErr::Optimize)?;
            let elapsed = now_ns().saturating_sub(t_inline);
            inline_ns = elapsed;
            let mut out = Vec::with_capacity_in(lto.bodies.len(), shared);
            for opt in lto.bodies {
                out.push(BatchLtoBody::Hot(opt));
            }
            out
        } else {
            let mut hot_mod_bodies: Vec<ModuleBody<SharedAlloc<'static>>, SharedAlloc<'static>> =
                Vec::with_capacity_in(hot_count, shared);
            let mut hot_rows = with alloc = scratch {
                guard(CapVec::<usize>::with_capacity(hot_count), alloc)
            };
            let mut cold_batch_funcs: Vec<
                Option<blaze_lir::Func<SharedAlloc<'static>>>,
                SharedAlloc<'static>,
            > = Vec::with_capacity_in(bn, shared);
            let mut cold_indices = with alloc = scratch {
                guard(CapVec::<usize>::with_capacity(bn.saturating_sub(hot_count)), alloc)
            };
            for (b_idx, mb) in mod_bodies.into_iter().enumerate() {
                if scc_profiles.0.get(b_idx).copied().unwrap_or(EmitProfile::Fast) != EmitProfile::Fast {
                    hot_mod_bodies.push(mb);
                    if let Some(orig) = scc_origins.get(b_idx) {
                        with alloc = scratch {
                            hot_rows.0.push(orig.row);
                        }
                    }
                    cold_batch_funcs.push(None);
                } else {
                    with alloc = scratch {
                        cold_indices.0.push(b_idx);
                    }
                    cold_batch_funcs.push(Some(mb.func));
                }
            }
            let lto = {
                let lto_watch = ProgressLtoNodeWatch {
                    sink: progress,
                    node_rows: hot_rows.0.as_slice(),
                };
                let bodies_overlay = LtoFrontierBodies {
                    batch_origins: scc_origins.as_slice(),
                    batch_by_sym: &scc_by_sym,
                    node_by_sym,
                    node_sccs,
                    adj_offsets,
                    adj,
                    max_adj_hops: hot_max_adj_hops,
                    cold_batch_funcs: cold_batch_funcs.as_slice(),
                    allow_intra_batch: !is_thin,
                    frontier: dag_frontier,
                    empty_func,
                };
                let t_inline = now_ns();
                let lto = lto_optimize_module_par_with_budget_and_watch(
                    hot_mod_bodies,
                    &bodies_overlay,
                    scc_pgo_ref,
                    opts.policy,
                    reg_budget,
                    shared,
                    &seq_runner,
                    &lto_watch,
                )
                .map_err(DagSccErr::Optimize)?;
                let elapsed = now_ns().saturating_sub(t_inline);
                inline_ns = elapsed;
                lto
            };
            let t_inline = now_ns();
            let optimized_cold = optimize_cold_fast_bodies_par(
                cold_indices.0.as_slice(),
                ColdFuncSource::Filtered(cold_batch_funcs.as_slice()),
                scc_origins.as_slice(),
                &scc_by_sym,
                node_by_sym,
                node_sccs,
                adj_offsets,
                adj,
                dag_frontier,
                cold_policy,
                cold_max_adj_hops,
                empty_func,
                progress,
                shared,
                &seq_runner,
            )
            .map_err(into_dag_scc_err)?;
            let elapsed = now_ns().saturating_sub(t_inline);
            inline_ns = inline_ns.saturating_add(elapsed);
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
                    return Err(DagSccErr::Par(ParLtoErr::BadRef {
                        symbol: scc_origins.get(b_idx).map_or([0u8; 32], |o| o.symbol.0),
                        what: "missing hot LTO body after mixed-SCC merge",
                        ref_id: b_idx.saturate::<u32>(),
                    }));
                }
            }
            out
        }
    };

    let scc_abi_decisions = if is_thin {
        with alloc = scratch {
            guard(
                CapVec::from_elem(
                    BatchFnAbiDecision {
                        scratch_order: None,
                        preserve_all_cold: false,
                        internal_fast: false,
                    },
                    bn,
                ),
                alloc,
            )
        }
    } else {
        plan_batch_zero_abi(
            lto_bodies.as_slice(),
            scc_origins.as_slice(),
            &scc_by_sym,
            dag_frontier,
            node_sccs,
            node_flags,
            scc_profiles.0.as_slice(),
            machine,
            scratch,
        )
    };
    let max_adj_hops = hot_max_adj_hops;
    let emit_order = lpt_emit_order(lto_bodies.as_slice(), scc_origins.as_slice(), scratch);
    let mut emitted_by_bidx: Vec<Option<Result<BatchEmitOutcome, ParLtoErr>>, SharedAlloc<'static>> =
        Vec::with_capacity_in(bn, shared);
    for _ in 0..bn {
        emitted_by_bidx.push(None);
    }
    let t_emit = now_ns();
    for &b_idx in emit_order.0.iter() {
        let res = emit_single_body_item(
            b_idx,
            scc_origins.as_slice(),
            lto_bodies.as_slice(),
            scc_profiles.0.as_slice(),
            pre_loop_heats.0.as_slice(),
            &scc_by_sym,
            dag_frontier,
            scc_pgo.as_ref(),
            persisted_pgo,
            node_by_sym,
            dag_frontier,
            node_sccs,
            node_flags,
            node_remaining_callers,
            scc_offsets,
            adj_offsets,
            adj,
            max_adj_hops,
            scc_abi_decisions.0.as_slice(),
            walk_sym_index_ref,
            walk_func_decls_slice,
            bound_routines,
            opts,
            machine,
            is_arm64,
            tls_getter,
            tls_desc,
            progress,
            scratch,
            shared,
        );
        if let Some(slot) = emitted_by_bidx.get_mut(b_idx) {
            *slot = Some(res);
        }
    }
    let emit_ns = now_ns().saturating_sub(t_emit);

    let mut emitted_items: Vec<BatchEmitOutcome, SharedAlloc<'static>> = Vec::with_capacity_in(bn, shared);
    for (b_idx, slot) in emitted_by_bidx.into_iter().enumerate() {
        let Some(res) = slot else {
            return Err(DagSccErr::Par(ParLtoErr::BadRef {
                symbol: scc_origins.get(b_idx).map_or([0u8; 32], |o| o.symbol.0),
                what: "missing LTO SCC emit item",
                ref_id: b_idx.saturate::<u32>(),
            }));
        };
        emitted_items.push(res.map_err(DagSccErr::Par)?);
    }

    // Multi-node recursive SCC: compute conservative SCC-union `CallClobbers` and patch
    // pre-encoded `BLZOLT01` headers right on the worker before publishing to caller SCCs!
    if comp_len > 1 {
        let _ = scc_idx;
        let mut scc_union = CallClobbers::EMPTY;
        for outcome in emitted_items.iter() {
            if let BatchEmitOutcome::Emitted(item) = outcome {
                scc_union.clobbered = scc_union.clobbered.union(item.clobbers.clobbered);
            }
        }
        for outcome in emitted_items.iter_mut() {
            if let BatchEmitOutcome::Emitted(item) = outcome {
                item.clobbers = scc_union;
                if let Some(ref mut encoded) = item.pre_encoded {
                    patch_lto_scc_clobbers(encoded.as_mut_slice(), scc_union);
                }
            }
        }
    }

    for outcome in emitted_items {
        match outcome {
            BatchEmitOutcome::Deferred(d) => members_out.push(SccMemberOutcome::Deferred(d)),
            BatchEmitOutcome::Emitted(e) => members_out.push(SccMemberOutcome::Emitted(e)),
        }
    }

    Ok(SccCompleted {
        members: members_out,
        lir_hits: worker_lir_hits,
        inline_ns,
        emit_ns,
        touched_lir_keys,
    })
}

#[expect(clippy::too_many_arguments, reason = "deterministic ascending-SCC absorption of continuous Kahn DAG outputs and batched BLZOLT01 persistence")]
fn absorb_dag_scc_outputs<'w, 'wa, 'a, 'id, C: ExportLtoCache>(
    dag_results: Vec<SccDagOutput, SharedAlloc<'static>>,
    nodes: &mut NodeTable<'id>,
    adj_offsets: &[u32],
    adj: &[u32],
    frontier: &mut CapMap<[u8; 32], InlineBody>,
    frontier_bytes: &mut usize,
    deferred_meta: &mut CapMap<usize, DeferredMeta>,
    optimized_bodies: &mut usize,
    skipped_dead_emit: &mut usize,
    total_inlined: &mut usize,
    pgo_log: &mut PgoLog<'a>,
    extra_walk: &mut ExtraWalkSink<'w, 'wa, 'a>,
    out_rows: &mut Vec<LtoRowResult, SharedAlloc<'static>>,
    rep_emit_records: &mut CapMap<usize, RepEmitRecord>,
    rep_needs_record: &[bool],
    times: &mut ExportLtoTimes,
    cache: &C,
    shared: SharedAlloc<'static>,
    alloc: Alloc<'a>,
) -> Result<(u64, u64), ExportLtoError> {
    let mut batch_puts_owned: Vec<(bool, [u8; 32], Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>> =
        Vec::new_in(shared);

    let mut inline_ns = 0u64;
    let mut emit_ns = 0u64;
    for scc_out in dag_results {
        let done = match scc_out {
            SccDagOutput::Relay => continue,
            SccDagOutput::Err(err) => return Err(err.into()),
            SccDagOutput::Ok(done) => done,
        };
        times.lir_hits = times.lir_hits.saturating_add(done.lir_hits);
        inline_ns = inline_ns.saturating_add(done.inline_ns);
        emit_ns = emit_ns.saturating_add(done.emit_ns);
        for (is_tc, key) in done.touched_lir_keys {
            cache.touch_with_class(is_tc, key);
        }
        for member in done.members {
            match member {
                SccMemberOutcome::Skipped {
                    node_idx: u,
                    is_toolchain,
                    lto_key,
                    encoded_skipped,
                } => {
                    if let Some(slot) = nodes.clobbers_mut().get_mut(u) {
                        *slot = CallClobbers::C_ABI_ARM64;
                    }
                    if let Some(slot) = nodes.escape_masks_mut().get_mut(u) {
                        *slot = u64::MAX;
                    }
                    if let Some(slot) = nodes.flags_mut().get_mut(u) {
                        slot.set_to(NodeFlags::HAS_INLINE_BODY, false);
                    }
                    let start = u32_idx(adj_offsets.get(u).copied().unwrap_or(0));
                    let end = u32_idx(adj_offsets.get(u.saturating_add(1)).copied().unwrap_or(0));
                    let nflags = nodes.flags_mut();
                    for &callee_u32 in adj.get(start..end).unwrap_or(&[]) {
                        let v = u32_idx(callee_u32);
                        if let Some(slot) = nflags.get_mut(v) {
                            slot.set(NodeFlags::LIVE_AFTER_INLINE);
                        }
                    }
                    times.emit_misses = times.emit_misses.saturating_add(1);
                    if let (Some(key), Some(encoded)) = (lto_key, encoded_skipped) {
                        batch_puts_owned.push((is_toolchain, key, encoded));
                    }
                }
                SccMemberOutcome::ForceDeadStripped { node_idx: u, row, symbol } => {
                    if let Some(slot) = nodes.flags_mut().get_mut(u) {
                        slot.set(NodeFlags::DEAD_STRIPPED);
                        slot.set_to(NodeFlags::HAS_INLINE_BODY, false);
                    }
                    *skipped_dead_emit = skipped_dead_emit.saturating_add(1);
                    out_rows.push(LtoRowResult::DeadStripped { row, symbol });
                }
                SccMemberOutcome::Deferred(d) => {
                    let u = d.node_idx;
                    if let Some(slot) = nodes.clobbers_mut().get_mut(u) {
                        *slot = d.clobbers;
                    }
                    if let Some(slot) = nodes.escape_masks_mut().get_mut(u) {
                        *slot = d.escape_mask;
                    }
                    if let Some(slot) = nodes.flags_mut().get_mut(u) {
                        slot.set(NodeFlags::DEFERRED | NodeFlags::HAS_INLINE_BODY);
                    }
                    if let (Some(k), Some(encoded)) = (d.lto_key, d.pre_encoded) {
                        batch_puts_owned.push((d.is_toolchain, inline_only_lto_key(k), encoded));
                    }
                    let unkeyed_ib = if d.lto_key.is_none() {
                        Some(d.inline_body)
                    } else {
                        if frontier_bytes.saturating_add(d.inline_body.approx_bytes)
                            <= MAX_FRONTIER_INLINE_BYTES
                        {
                            *frontier_bytes = frontier_bytes.saturating_add(d.inline_body.approx_bytes);
                            with alloc = Alloc::from(shared) {
                                frontier.insert(d.symbol.0, d.inline_body);
                            }
                        }
                        None
                    };
                    with alloc = Alloc::from(shared) {
                        deferred_meta.insert(
                            u,
                            DeferredMeta {
                                emit_profile: d.emit_profile,
                                inlined_bodies: d.inlined_bodies,
                                pgo_body_weight: d.pgo_body_weight,
                                post_lto_deps: d.post_lto_deps,
                                unkeyed_ib,
                            },
                        );
                    }
                }
                SccMemberOutcome::Emitted(item) => {
                    if let Some(what) = item.decode_err {
                        return Err(ExportLtoError::DecodeRecord { symbol: item.symbol.0, what });
                    }
                    for (t, n) in item.extra_declared.iter() {
                        let fsym = crate::symbols::fn_symbol_of_name(n.as_slice());
                        extra_walk.record_func_checked(item.row, fsym, *t, n.as_slice());
                    }
                    for (sym, tabled, name_vec) in item.extra_walk_funcs.iter() {
                        extra_walk.record_func_with_sym(item.row, *sym, *tabled, name_vec.as_slice());
                    }
                    for &(sym, s_item) in item.extra_walk_statics.iter() {
                        extra_walk.record_static_with_sym(sym, s_item);
                    }
                    for &(sym, t_item) in item.extra_walk_tls.iter() {
                        extra_walk.record_tls_with_sym(sym, t_item);
                    }
                    for t in item.unresolved_targets.iter().copied() {
                        let ok = match t.space {
                            Space::Func => extra_walk.has_instance(&t.symbol),
                            Space::Static => extra_walk.has_static(&t.symbol),
                            Space::Tls => extra_walk.has_tls(&t.symbol),
                            Space::Vtable | Space::Outside | Space::WeakOutside => true,
                        };
                        if !ok {
                            return Err(ExportLtoError::MissingDeclared { from: item.symbol.0, target: t });
                        }
                    }

                    let u = item.node_idx;
                    times.emit_misses = times.emit_misses.saturating_add(1);
                    match item.emit_profile {
                        EmitProfile::Opt => {
                            times.hot_pgo_opt_bodies = times.hot_pgo_opt_bodies.saturating_add(1);
                        }
                        EmitProfile::MidOpt => {
                            times.mid_opt_bodies = times.mid_opt_bodies.saturating_add(1);
                        }
                        EmitProfile::Fast => {
                            times.cold_fast_bodies = times.cold_fast_bodies.saturating_add(1);
                        }
                    }
                    match item.direct_isel {
                        Some(DirectIselAttempt::Hit | DirectIselAttempt::AirStreamHit) => {
                            times.direct_isel_hits = times.direct_isel_hits.saturating_add(1);
                        }
                        Some(DirectIselAttempt::Unsupported) => {
                            times.direct_isel_unsupported =
                                times.direct_isel_unsupported.saturating_add(1);
                        }
                        None => {}
                    }
                    *optimized_bodies = optimized_bodies.saturating_add(1);
                    *total_inlined = total_inlined.saturating_add(item.inlined_bodies);
                    if let Some(slot) = nodes.clobbers_mut().get_mut(u) {
                        *slot = item.clobbers;
                    }
                    if let Some(slot) = nodes.escape_masks_mut().get_mut(u) {
                        *slot = item.escape_mask;
                    }
                    let has_ib = item.inline_body.is_some();
                    {
                        let flags_mut = nodes.flags_mut();
                        if let Some(slot) = flags_mut.get_mut(u) {
                            slot.set_to(NodeFlags::HAS_INLINE_BODY, has_ib);
                            slot.set(NodeFlags::EMITTED);
                        }
                        for tu in item.live_target_nodes {
                            if let Some(slot) = flags_mut.get_mut(tu) {
                                slot.set(NodeFlags::LIVE_AFTER_INLINE);
                            }
                        }
                    }
                    pgo_log.record_body(item.heat, item.pgo_body_weight);
                    for &csym in item.hot_callees.iter() {
                        pgo_log.record_hot_edge(item.symbol, csym);
                    }

                    let out_row_idx = out_rows.len();
                    if rep_needs_record.get(u).copied().unwrap_or(false) {
                        with alloc = Alloc::from(shared) {
                            rep_emit_records.insert(
                                u,
                                RepEmitRecord {
                                    out_row_idx,
                                    heat: item.heat,
                                    pgo_body_weight: item.pgo_body_weight,
                                    inlined_bodies: item.inlined_bodies,
                                    hot_callees: item.hot_callees,
                                    force_emitted: item.force_emitted,
                                },
                            );
                        }
                    }

                    let persist_key = item
                        .lto_key
                        .map(|k| if item.force_emitted { force_emit_lto_key(k) } else { k });
                    if let (Some(key), Some(encoded)) = (persist_key, item.pre_encoded) {
                        batch_puts_owned.push((item.is_toolchain, key, encoded));
                        out_rows.push(LtoRowResult::Cached {
                            row: item.row,
                            symbol: item.symbol,
                            cache_key: key,
                            inlined_bodies: item.inlined_bodies,
                        });
                    } else {
                        out_rows.push(LtoRowResult::Inline(LtoBodyOut {
                            row: item.row,
                            symbol: item.symbol,
                            record: item.record,
                            vtable_data: item.vtable_data,
                            extra_declared: item.extra_declared,
                            inlined_bodies: item.inlined_bodies,
                        }));
                    }
                }
            }
        }
    }

    with alloc = alloc {
        put_owned_batch(cache, &batch_puts_owned);
    }
    Ok((inline_ns, emit_ns))
}

/// Compact per-item ThinLTO inline summary persisted under `BLZTNS01` (41 bytes fixed).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct ThinNodeSummary {
    is_inline_candidate: bool,
    summary_hash: [u8; 32],
}

fn encode_thin_summary(summary: ThinNodeSummary) -> [u8; 41] {
    let mut out = [0u8; 41];
    out[..8].copy_from_slice(LTO_THIN_SUMMARY_MAGIC);
    out[8] = u8::from(summary.is_inline_candidate);
    out[9..41].copy_from_slice(&summary.summary_hash);
    out
}

fn decode_thin_summary(bytes: &[u8]) -> Option<ThinNodeSummary> {
    if bytes.len() != 41 || bytes.get(..8) != Some(LTO_THIN_SUMMARY_MAGIC.as_slice()) {
        return None;
    }
    let is_inline_candidate = match *bytes.get(8)? {
        0 => false,
        1 => true,
        _ => return None,
    };
    let summary_hash: [u8; 32] = bytes.get(9..41)?.try_into().ok()?;
    Some(ThinNodeSummary { is_inline_candidate, summary_hash })
}

fn is_thin_inline_candidate(summary: &FnSummary, opts: &ExportLtoOpts<'_>) -> bool {
    if summary.is_cold
        || summary.has_forbidden_ops
        || !summary.has_return
        || summary.inline_attr == Inline::Never
    {
        return false;
    }
    if summary.has_loops && !opts.policy.allow_loops && summary.inline_attr != Inline::Always {
        return false;
    }
    if !opts.policy.allow_external_refs && !summary.is_closed {
        return false;
    }
    let cap = if summary.inline_attr == Inline::Always {
        u32::try_from(opts.max_always_inline_insts).unwrap_or(u32::MAX)
    } else {
        opts.policy.max_callee_insts
    };
    summary.insts <= cap
}

fn thin_summary_base_digest(producer: LtoProducerId, opts: &ExportLtoOpts<'_>) -> [u8; 32] {
    let mut h = blaze_ids::Hasher::new(EXPORT_LTO_THIN_SUMMARY_DOMAIN);
    h.update(LTO_THIN_SUMMARY_MAGIC);
    h.update(&blaze_lir::persist::SCHEMA.0.0);
    h.update(producer.as_bytes());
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
    h.update(&opts.policy.max_callee_insts.to_le_bytes());
    h.update(&[u8::from(opts.policy.allow_external_refs), u8::from(opts.policy.allow_loops)]);
    h.finish().0
}

fn thin_summary_key(base_digest: [u8; 32], sym: Symbol, lir_key: [u8; 32]) -> [u8; 32] {
    let mut h = blaze_ids::Hasher::new(EXPORT_LTO_THIN_SUMMARY_DOMAIN);
    h.update(&base_digest);
    h.update(&sym.0);
    h.update(&lir_key);
    h.finish().0
}

fn build_singleton_sccs<'a>(num_nodes: usize, alloc: Alloc<'a>) -> SccOrder<Alloc<'a>> {
    let mut nodes = Vec::with_capacity_in(num_nodes, alloc);
    let mut offsets = Vec::with_capacity_in(num_nodes.saturating_add(1), alloc);
    for u in 0..num_nodes {
        let u_u32 = u.saturate::<u32>();
        nodes.push(u_u32);
        offsets.push(u_u32);
    }
    offsets.push(num_nodes.saturate::<u32>());
    SccOrder { nodes, offsets }
}

/// Computes item-incremental `LtoMode::Thin` store keys strictly from each function's own LIR
/// digest, local tier/PGO/target options, and its direct callees' [`ThinNodeSummary`] tokens
/// (opaque `(sym, 0)` for non-inlineable callees; `(sym, 1, summary_hash, callee_lir_key)` for
/// inlineable direct callees — zero transitive Merkle cascade and zero global state!).
#[expect(clippy::too_many_arguments, reason = "item-incremental ThinLTO key computation over node table, direct call edges, per-item summaries, options, routines, and PGO")]
fn compute_thin_lto_keys<'a>(
    nodes: &NodeTable<'_>,
    adj_offsets: &[u32],
    adj: &[u32],
    summaries: &[Option<ThinNodeSummary>],
    producer: Option<LtoProducerId>,
    thin_opts: &ExportLtoOpts<'_>,
    bound_routines: Option<BoundRef<'_>>,
    persisted_pgo: Option<&PgoSiteTable<SharedAlloc<'static>>>,
    effective_hot_threshold: u64,
    alloc: Alloc<'a>,
) -> Guarded<'a, CapVec<Option<[u8; 32]>>> {
    let num_nodes = nodes.len();
    let node_symbols = nodes.symbols();
    let node_lir_keys = nodes.lir_keys();
    let node_flags = nodes.flags();
    let mut lto_keys = with alloc = alloc {
        guard(CapVec::from_elem(None, num_nodes), alloc)
    };
    let Some(producer) = producer else {
        return lto_keys;
    };

    let mut base_hasher = blaze_ids::Hasher::new(EXPORT_LTO_THIN_KEY_DOMAIN);
    hash_policy_and_opts(&mut base_hasher, producer, thin_opts, bound_routines);
    base_hasher.update(&effective_hot_threshold.to_le_bytes());
    let base_digest = base_hasher.finish().0;

    let mut direct_callees = guard(CapVec::<(Symbol, bool, [u8; 32], [u8; 32])>::new(), alloc);

    for u in 0..num_nodes {
        let Some(Some(lk)) = node_lir_keys.get(u).copied() else {
            continue;
        };
        let sym = node_symbols.get(u).copied().unwrap_or(Symbol([0u8; 32]));
        let flags = node_flags.get(u).copied().unwrap_or(NodeFlags::EMPTY);
        let member_flags = u8::from(flags.has(NodeFlags::WORKSPACE))
            | (u8::from(flags.has(NodeFlags::ROOT)) << 1);

        direct_callees.0.clear();
        let mut all_keyed = true;
        let start = u32_idx(adj_offsets.get(u).copied().unwrap_or(0));
        let end = u32_idx(adj_offsets.get(u.saturating_add(1)).copied().unwrap_or(0));
        for &callee_u32 in adj.get(start..end).unwrap_or(&[]) {
            let v = u32_idx(callee_u32);
            if v == u {
                continue;
            }
            let csym = node_symbols.get(v).copied().unwrap_or(Symbol([0u8; 32]));
            let sum = summaries.get(v).copied().flatten();
            if let Some(s) = sum
                && s.is_inline_candidate
            {
                let Some(Some(v_lk)) = node_lir_keys.get(v).copied() else {
                    all_keyed = false;
                    break;
                };
                with alloc = alloc {
                    direct_callees.0.push((csym, true, s.summary_hash, v_lk));
                }
            } else {
                with alloc = alloc {
                    direct_callees.0.push((csym, false, [0u8; 32], [0u8; 32]));
                }
            }
        }
        if !all_keyed {
            continue;
        }

        direct_callees.0.sort_unstable_by(|a, b| a.0.0.cmp(&b.0.0));
        let mut kept = 0usize;
        for read in 0..direct_callees.0.len() {
            let entry = direct_callees.0[read];
            if kept == 0 || direct_callees.0[kept - 1].0 != entry.0 {
                direct_callees.0[kept] = entry;
                kept += 1;
            }
        }
        direct_callees.0.truncate(kept);

        let mut h = blaze_ids::Hasher::new(EXPORT_LTO_THIN_KEY_DOMAIN);
        h.update(&base_digest);
        h.update(&sym.0);
        h.update(&lk);
        h.update(&[member_flags]);
        h.update(&[u8::from(thin_opts.stage_b_admitted.binary_search(&BodyId(sym.0)).is_ok())]);
        let (bw, sites_slice, indirect_slice) = match persisted_pgo {
            Some(pgo) => {
                let bid = BodyId(sym.0);
                let bw = pgo.body_weight(bid);
                let sites = pgo.site_entries();
                let s_start = sites.partition_point(|s| s.caller < bid);
                let mut s_end = s_start;
                while sites.get(s_end).is_some_and(|s| s.caller == bid) {
                    s_end += 1;
                }
                (bw, sites.get(s_start..s_end).unwrap_or(&[]), pgo.indirect_sites_for(bid))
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
        h.update(&u64::try_from(direct_callees.0.len()).unwrap_or(u64::MAX).to_le_bytes());
        for &(csym, inlineable, summary_hash, callee_lk) in direct_callees.0.iter() {
            h.update(&csym.0);
            if inlineable {
                h.update(&[1u8]);
                h.update(&summary_hash);
                h.update(&callee_lk);
            } else {
                h.update(&[0u8]);
            }
        }
        if let Some(slot) = lto_keys.0.get_mut(u) {
            *slot = Some(h.finish().0);
        }
    }

    lto_keys
}

/// Read-only `Sync` frontier for `LtoMode::Thin`: exposes ONLY direct inlineable callees'
/// pre-inline `InlineBody`s and always returns `None` for cross-function `CallClobbers` and
/// `escape_mask` so non-inlined callees never couple into a caller's cached `CodeRecord` (Rule 21).
struct ThinFrontierView<'a> {
    frontier: &'a CapMap<[u8; 32], InlineBody>,
}

impl FrontierView for ThinFrontierView<'_> {
    #[inline]
    fn get_inline_body(&self, sym: &[u8; 32]) -> Option<&InlineBody> {
        self.frontier.get(sym)
    }

    #[inline]
    fn may_have_inline_bodies(&self) -> bool {
        !self.frontier.is_empty()
    }
}

impl ClobbersLookup for ThinFrontierView<'_> {
    #[inline]
    fn clobbers_of(&self, _node_idx: usize) -> Option<CallClobbers> {
        None
    }

    #[inline]
    fn escape_mask_of(&self, _node_idx: usize) -> Option<u64> {
        None
    }
}

fn build_pre_inline_body(
    im: &InMemoryBuiltLir,
    tls_getter: Symbol,
    shared: SharedAlloc<'static>,
    scratch: Alloc<'_>,
) -> InlineBody {
    let built = &im.built;
    let mut funcs = Vec::with_capacity_in(built.funcs.len(), shared);
    funcs.extend_from_slice(built.funcs.as_slice());
    let mut statics = Vec::with_capacity_in(built.statics.len(), shared);
    statics.extend_from_slice(built.statics.as_slice());
    let mut c_statics = Vec::with_capacity_in(built.c_statics.len(), shared);
    c_statics.extend_from_slice(built.c_statics.as_slice());
    let mut vtables = Vec::with_capacity_in(built.vtables.len(), shared);
    vtables.extend_from_slice(built.vtables.as_slice());
    let mut vtable_data = Vec::with_capacity_in(built.vtable_data.len(), shared);
    for (vsym, bytes) in built.vtable_data.iter() {
        push_vtable_datum(&mut vtable_data, *vsym, bytes.as_slice(), shared);
    }
    let mut tls = Vec::with_capacity_in(built.tls.len(), shared);
    tls.extend_from_slice(built.tls.as_slice());
    let mut c_text = Vec::with_capacity_in(built.c_text.len(), shared);
    c_text.extend_from_slice(built.c_text.as_slice());

    let mut seen = with alloc = scratch {
        guard(CapSet::<Symbol>::with_capacity(im.declared.len().max(8)), alloc)
    };
    let mut declared: Vec<DeclaredRow, SharedAlloc<'static>> =
        Vec::with_capacity_in(im.declared.len(), shared);
    for (t, n) in im.declared.iter() {
        let fsym = crate::symbols::fn_symbol_of_name(n.as_slice());
        if fsym != tls_getter && (with alloc = scratch { seen.0.insert(fsym) }) {
            let mut copy = Vec::with_capacity_in(n.len(), shared);
            copy.extend_from_slice(n.as_slice());
            declared.push((*t, copy));
        }
    }
    declared.sort_unstable_by(|a, b| (a.0, a.1.as_slice()).cmp(&(b.0, b.1.as_slice())));

    let mut ib = InlineBody {
        func: built.func.view().to_func_in(shared),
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
    ib
}

/// Loads `BuiltLir` payloads for `nodes_to_load` once into `dest_slab` with zero double-decode
/// and zero double-`take` from `in_memory_lir` or `lir_builder`.
#[expect(clippy::too_many_arguments, reason = "loads missing BuiltLir rows into one reusable slab for ThinLTO summary + emit")]
fn load_lirs_into_slab<'a, B, R, C>(
    nodes_to_load: &[usize],
    num_nodes: usize,
    walk_len: usize,
    eligible_rows: &[usize],
    nodes: &NodeTable<'_>,
    in_memory_lir: Option<&InMemoryLirSlab>,
    sync_reader: Option<&dyn ExportLtoSyncReader>,
    cache: &C,
    lir_builder: &mut B,
    machine: Machine,
    runner: &R,
    times: &mut ExportLtoTimes,
    dest_slab: &mut InMemoryLirSlab,
    shared: SharedAlloc<'static>,
    alloc: Alloc<'a>,
) -> Result<(), ExportLtoError>
where
    B: ExportLirBuilder,
    R: LtoRunner,
    C: ExportLtoCache,
{
    if nodes_to_load.is_empty() {
        return Ok(());
    }
    let prepared = prepare_missed_lir_sources(
        nodes_to_load,
        num_nodes,
        walk_len,
        eligible_rows,
        nodes,
        in_memory_lir,
        sync_reader,
        cache,
        lir_builder,
        machine,
        runner,
        times,
        shared,
        alloc,
    )?;

    let mut mmap_nodes = guard(CapVec::<usize>::new(), alloc);
    for &u in nodes_to_load {
        let Some(&row) = eligible_rows.get(u) else {
            continue;
        };
        let is_tc = nodes.flags().get(u).is_some_and(|f| f.has(NodeFlags::TOOLCHAIN));
        let lir_key = nodes.lir_keys().get(u).copied().flatten();
        match prepared.sources.as_slice().get(u).copied().unwrap_or(MissedLirSource::None) {
            MissedLirSource::FallbackSlab => {
                if let Some(im) = prepared.fallback_slab.take(row) {
                    dest_slab.insert(row, im.built, im.declared);
                }
            }
            MissedLirSource::OptsInMemorySlab => {
                if let Some(im) = in_memory_lir.and_then(|s| s.take(row)) {
                    times.lir_hits = times.lir_hits.saturating_add(1);
                    if let Some(key) = lir_key {
                        cache.touch_with_class(is_tc, key);
                    }
                    dest_slab.insert(row, im.built, im.declared);
                }
            }
            MissedLirSource::SyncInMemory => {
                if let Some(im) = sync_reader.and_then(|r| r.take_in_memory_lir(row)) {
                    times.lir_hits = times.lir_hits.saturating_add(1);
                    if let Some(key) = lir_key {
                        cache.touch_with_class(is_tc, key);
                    }
                    dest_slab.insert(row, im.built, im.declared);
                }
            }
            MissedLirSource::SyncMmap => {
                with alloc = alloc {
                    mmap_nodes.0.push(u);
                }
            }
            MissedLirSource::None => {}
        }
    }

    if !mmap_nodes.0.is_empty()
        && let Some(reader) = sync_reader
    {
        let mmap_slice = mmap_nodes.0.as_slice();
        let node_lir_keys = nodes.lir_keys();
        let node_symbols = nodes.symbols();
        let decoded = runner
            .par_map(
                mmap_slice.len(),
                shared,
                |pos, _scratch| -> Result<(usize, usize, [u8; 32], BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>), DagSccErr> {
                    let Some(&u) = mmap_slice.get(pos) else {
                        return Err(DagSccErr::MissingBuiltLir { symbol: [0u8; 32] });
                    };
                    let sym = node_symbols.get(u).map_or([0u8; 32], |s| s.0);
                    let Some(&row) = eligible_rows.get(u) else {
                        return Err(DagSccErr::MissingBuiltLir { symbol: sym });
                    };
                    let Some(Some(key)) = node_lir_keys.get(u).copied() else {
                        return Err(DagSccErr::MissingBuiltLir { symbol: sym });
                    };
                    let mut res: Option<Result<(BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>), super::BuiltLirDecodeError>> = None;
                    let hit = reader.get_slice_with(key, &mut |bytes| {
                        res = Some(decode_built_lir(bytes, shared));
                    });
                    if !hit {
                        return Err(DagSccErr::MissingBuiltLir { symbol: sym });
                    }
                    match res {
                        Some(Ok((built, declared))) => Ok((u, row, key, built, declared)),
                        Some(Err(error)) => Err(DagSccErr::CorruptBuiltLir { key, error }),
                        None => Err(DagSccErr::MissingBuiltLir { symbol: sym }),
                    }
                },
            )
            .map_err(ExportLtoError::Optimize)?;
        for item in decoded {
            let (u, row, key, built, declared) = item.map_err(ExportLtoError::from)?;
            let is_tc = nodes.flags().get(u).is_some_and(|f| f.has(NodeFlags::TOOLCHAIN));
            times.lir_hits = times.lir_hits.saturating_add(1);
            cache.touch_with_class(is_tc, key);
            dest_slab.insert(row, built, declared);
        }
    }

    Ok(())
}

/// Item-incremental `LtoMode::Thin` export driver:
/// 1. Resolves compact per-item `BLZTNS01` inline summaries (0 ms mmap hit on unchanged functions).
/// 2. Keys each function's `BLZOLT01` record strictly by `(own_lir_key, direct_callee_summaries,
///    opt_tier, target)` — zero transitive Merkle cascade and zero global cutoff/ICF coupling.
/// 3. Probes `BLZOLT01` across all functions; unchanged functions hit cache directly.
/// 4. Runs ONLY missed functions in ONE flat embarrassingly parallel LPT-ordered `runner.par_map`
///    pass with 1-hop pre-inline callee bodies, then absorbs & persists deterministically.
#[expect(clippy::too_many_arguments, reason = "item-incremental ThinLTO pipeline over walk, indexed nodes, call graph, LIR builder, options, runner, and cache")]
fn optimize_export_thin_par<'a, 'b, 'id, B, R, C>(
    walk: &Walk<'_>,
    eligible_rows: &[usize],
    nodes: &mut NodeTable<'id>,
    node_by_sym: &SymIndexMap,
    adj_offsets: &[u32],
    adj: &[u32],
    lir_builder: &mut B,
    opts: ExportLtoOpts<'b>,
    t_graph: u64,
    mut times: ExportLtoTimes,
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
    let num_nodes = eligible_rows.len();
    let progress = cache.progress_sink();
    let sync_reader = cache.sync_reader();
    let thin_opts = ExportLtoOpts {
        policy: InlinePolicy { max_depth: 1, ..opts.policy },
        ..opts
    };

    {
        let (_, _, _, _, node_sccs, _, node_flags) = nodes.columns_mut();
        for (u, &row) in eligible_rows.iter().enumerate() {
            if let Some(slot) = node_sccs.get_mut(u) {
                *slot = u.saturate::<u32>();
            }
            if walk.declarer(row).is_none()
                && let Some(slot) = node_flags.get_mut(u)
            {
                slot.set(NodeFlags::ROOT | NodeFlags::EXTERNAL_REF | NodeFlags::ADDR_TAKEN);
            }
        }
    }

    let t_pgo_dec = cache.now_ns();
    let persisted_pgo = match thin_opts.pgo_bytes {
        Some(bytes) => Some(PgoSiteTable::decode(bytes, shared).map_err(ExportLtoError::PgoRecord)?),
        None => None,
    };
    // ThinLTO uses the local per-item threshold (never a global cumulative cutoff across all
    // reachable functions) so editing one unrelated function's PGO never invalidates the whole
    // workspace (Rule 21).
    let effective_hot_threshold = match thin_opts.tier_policy.resolve(persisted_pgo.is_some()) {
        AotTierPolicy::OptAll => 0,
        AotTierPolicy::PgoGated { min_pgo_weight, .. } => min_pgo_weight,
    };
    let pgo_ns = cache.now_ns().saturating_sub(t_pgo_dec);
    times.pgo_ns = times.pgo_ns.saturating_add(pgo_ns);

    // Stage 1: Resolve per-item `BLZTNS01` inline summaries (parallel mmap probe on warm/unchanged
    // items; LIR decode ONLY for items whose own `lir_key` missed `BLZTNS01`).
    let producer_digest = cache.producer_digest();
    let summary_base = producer_digest.map(|prod| thin_summary_base_digest(prod, &thin_opts));
    let mut summary_keys = with alloc = alloc {
        guard(CapVec::<Option<[u8; 32]>>::from_elem(None, num_nodes), alloc)
    };
    if let Some(base) = summary_base {
        let syms = nodes.symbols();
        let lirs = nodes.lir_keys();
        for u in 0..num_nodes {
            if let (Some(&sym), Some(Some(lk))) = (syms.get(u), lirs.get(u).copied())
                && let Some(slot) = summary_keys.0.get_mut(u)
            {
                *slot = Some(thin_summary_key(base, sym, lk));
            }
        }
    }

    let mut summaries = with alloc = alloc {
        guard(CapVec::<Option<ThinNodeSummary>>::from_elem(None, num_nodes), alloc)
    };
    let mut summary_missed_nodes = guard(CapVec::<usize>::new(), alloc);

    if let Some(reader) = sync_reader
        && num_nodes >= 16
        && summary_base.is_some()
    {
        let sk_slice = summary_keys.0.as_slice();
        let probed = runner
            .par_map(num_nodes, shared, |u, _scratch| -> Result<Option<ThinNodeSummary>, [u8; 32]> {
                let Some(Some(sk)) = sk_slice.get(u).copied() else {
                    return Ok(None);
                };
                let mut dec: Option<Option<ThinNodeSummary>> = None;
                let hit = reader.get_slice_with(sk, &mut |bytes| {
                    dec = Some(decode_thin_summary(bytes));
                });
                if !hit {
                    return Ok(None);
                }
                match dec {
                    Some(Some(sum)) => Ok(Some(sum)),
                    _ => Err(sk),
                }
            })
            .map_err(ExportLtoError::Optimize)?;
        for (u, item) in probed.into_iter().enumerate() {
            match item {
                Ok(Some(sum)) => {
                    if let Some(Some(sk)) = summary_keys.0.get(u).copied() {
                        let is_tc = nodes.flags().get(u).is_some_and(|f| f.has(NodeFlags::TOOLCHAIN));
                        cache.touch_with_class(is_tc, sk);
                    }
                    if let Some(slot) = summaries.0.get_mut(u) {
                        *slot = Some(sum);
                    }
                }
                Ok(None) => {
                    with alloc = alloc {
                        summary_missed_nodes.0.push(u);
                    }
                }
                Err(key) => {
                    return Err(ExportLtoError::CorruptCache { what: "BLZTNS01", key });
                }
            }
        }
    } else {
        for u in 0..num_nodes {
            if let Some(Some(sk)) = summary_keys.0.get(u).copied() {
                let mut dec: Option<Option<ThinNodeSummary>> = None;
                let hit = cache_get_slice_or_copy(cache, sk, shared, |bytes| {
                    dec = Some(decode_thin_summary(bytes));
                });
                if hit {
                    let Some(Some(sum)) = dec else {
                        return Err(ExportLtoError::CorruptCache { what: "BLZTNS01", key: sk });
                    };
                    let is_tc = nodes.flags().get(u).is_some_and(|f| f.has(NodeFlags::TOOLCHAIN));
                    cache.touch_with_class(is_tc, sk);
                    if let Some(slot) = summaries.0.get_mut(u) {
                        *slot = Some(sum);
                    }
                    continue;
                }
            }
            with alloc = alloc {
                summary_missed_nodes.0.push(u);
            }
        }
    }

    let mut thin_lir_slab = InMemoryLirSlab::with_rows_in(0, shared);
    let mut thin_lir_slab_sized = false;
    if !summary_missed_nodes.0.is_empty() {
        thin_lir_slab = InMemoryLirSlab::with_rows_in(walk.len(), shared);
        thin_lir_slab_sized = true;
        load_lirs_into_slab(
            summary_missed_nodes.0.as_slice(),
            num_nodes,
            walk.len(),
            eligible_rows,
            nodes,
            thin_opts.in_memory_lir,
            sync_reader,
            cache,
            lir_builder,
            thin_opts.machine,
            runner,
            &mut times,
            &mut thin_lir_slab,
            shared,
            alloc,
        )?;
        let missed_slice = summary_missed_nodes.0.as_slice();
        let slab_ref = &thin_lir_slab;
        let computed = runner
            .par_map(missed_slice.len(), shared, |pos, scratch| -> Option<ThinNodeSummary> {
                let &u = missed_slice.get(pos)?;
                let &row = eligible_rows.get(u)?;
                slab_ref.with_ref(row, |im| {
                    let sum = FnSummary::compute(im.built.func.view(), &scratch);
                    ThinNodeSummary {
                        is_inline_candidate: is_thin_inline_candidate(&sum, &thin_opts),
                        summary_hash: sum.summary_hash,
                    }
                })
            })
            .map_err(ExportLtoError::Optimize)?;
        let mut encoded_summaries: Vec<(bool, [u8; 32], [u8; 41]), SharedAlloc<'static>> =
            Vec::new_in(shared);
        for (&u, sum_opt) in missed_slice.iter().zip(computed.into_iter()) {
            if let Some(sum) = sum_opt {
                if let Some(slot) = summaries.0.get_mut(u) {
                    *slot = Some(sum);
                }
                if let Some(Some(sk)) = summary_keys.0.get(u).copied() {
                    let is_tc = nodes.flags().get(u).is_some_and(|f| f.has(NodeFlags::TOOLCHAIN));
                    encoded_summaries.push((is_tc, sk, encode_thin_summary(sum)));
                }
            }
        }
        if !encoded_summaries.is_empty() {
            let mut batch_refs = with alloc = alloc {
                guard(CapVec::<(bool, [u8; 32], &[u8])>::with_capacity(encoded_summaries.len()), alloc)
            };
            for (is_tc, key, bytes) in encoded_summaries.iter() {
                with alloc = alloc {
                    batch_refs.0.push((*is_tc, *key, bytes.as_slice()));
                }
            }
            cache.put_batch(batch_refs.0.as_slice());
        }
    }
    drop(summary_missed_nodes);
    drop(summary_keys);

    // Stage 2: Compute item-incremental ThinLTO keys and probe `BLZOLT01` across all functions.
    let node_lto_keys = {
        let bound_routines = lir_builder
            .prepare_routines()
            .map_err(|error| ExportLtoError::Record { symbol: [0u8; 32], error })?;
        compute_thin_lto_keys(
            nodes,
            adj_offsets,
            adj,
            summaries.0.as_slice(),
            producer_digest,
            &thin_opts,
            bound_routines,
            persisted_pgo.as_ref(),
            effective_hot_threshold,
            alloc,
        )
    };
    times.bfs_ns = times.bfs_ns.saturating_add(
        cache.now_ns().saturating_sub(t_graph).saturating_sub(pgo_ns),
    );

    let mut walk_sym_index = with alloc = Alloc::from(shared) {
        guard(CapMap::<[u8; 32], usize>::with_capacity(walk.len()), alloc)
    };
    let mut walk_func_decls: Vec<(ItemKey, &[u8]), SharedAlloc<'static>> =
        Vec::with_capacity_in(walk.len(), shared);
    for r in 0..walk.len() {
        with alloc = Alloc::from(shared) {
            walk_sym_index.0.insert(walk.symbol(r).0, r);
        }
        walk_func_decls.push((walk.tabled(r), walk.name(r)));
    }
    let walk_sym_index_ref = &walk_sym_index.0;
    let walk_func_decls_slice = walk_func_decls.as_slice();

    let sccs = build_singleton_sccs(num_nodes, alloc);
    let mut deferred_cached_nodes: Vec<usize, SharedAlloc<'static>> = Vec::new_in(shared);
    let mut out_rows: Vec<LtoRowResult, SharedAlloc<'static>> = Vec::with_capacity_in(num_nodes, shared);
    let mut pgo_log = PgoLog::with_capacity_in(num_nodes, alloc);
    let mut total_inlined = 0usize;
    let mut optimized_bodies = 0usize;
    let mut skipped_dead_emit = 0usize;
    let mut cached_sccs = 0usize;
    let mut rebuilt_sccs = 0usize;

    let tls_getter = crate::symbols::tls_getter_symbol();
    let tls_desc = crate::symbols::tls_desc_symbol();
    let mut extra_walk = ExtraWalkSink::new_in(walk, tls_getter, tls_desc, shared, alloc);

    let scc_cached = probe_all_sccs_cache_hits(
        &sccs,
        node_lto_keys.0.as_slice(),
        eligible_rows,
        nodes,
        node_by_sym,
        adj_offsets,
        adj,
        &mut deferred_cached_nodes,
        &mut optimized_bodies,
        &mut total_inlined,
        &mut cached_sccs,
        &mut rebuilt_sccs,
        &mut pgo_log,
        &mut extra_walk,
        &mut out_rows,
        &mut times,
        false,
        sync_reader,
        progress,
        runner,
        cache,
        shared,
        alloc,
    )?;

    let cached_opt_hits = optimized_bodies;
    times.lto_thin_cache_hits = cached_opt_hits;

    // Stage 3: Re-optimize and emit ONLY missed functions in ONE flat parallel LPT pass.
    if rebuilt_sccs > 0 {
        let mut missed_nodes = with alloc = alloc {
            guard(CapVec::<usize>::with_capacity(rebuilt_sccs), alloc)
        };
        let mut needed_callee_mark = with alloc = alloc {
            guard(CapVec::<bool>::from_elem(false, num_nodes), alloc)
        };
        let mut needed_callees = guard(CapVec::<usize>::new(), alloc);
        for u in 0..num_nodes {
            if !scc_cached.0.get(u).copied().unwrap_or(false) {
                with alloc = alloc {
                    missed_nodes.0.push(u);
                }
                let start = u32_idx(adj_offsets.get(u).copied().unwrap_or(0));
                let end = u32_idx(adj_offsets.get(u.saturating_add(1)).copied().unwrap_or(0));
                for &callee_u32 in adj.get(start..end).unwrap_or(&[]) {
                    let v = u32_idx(callee_u32);
                    if v != u
                        && summaries.0.get(v).copied().flatten().is_some_and(|s| s.is_inline_candidate)
                        && let Some(mark) = needed_callee_mark.0.get_mut(v)
                        && !*mark
                    {
                        *mark = true;
                        with alloc = alloc {
                            needed_callees.0.push(v);
                        }
                    }
                }
            }
        }
        drop(needed_callee_mark);

        let mut extra_to_load = guard(CapVec::<usize>::new(), alloc);
        let mut seen_load = with alloc = alloc {
            guard(CapVec::<bool>::from_elem(false, num_nodes), alloc)
        };
        for &u in missed_nodes.0.iter().chain(needed_callees.0.iter()) {
            let Some(&row) = eligible_rows.get(u) else {
                continue;
            };
            if !thin_lir_slab.has_row(row)
                && let Some(slot) = seen_load.0.get_mut(u)
                && !*slot
            {
                *slot = true;
                with alloc = alloc {
                    extra_to_load.0.push(u);
                }
            }
        }
        drop(seen_load);

        if !extra_to_load.0.is_empty() {
            if !thin_lir_slab_sized && !walk.is_empty() {
                thin_lir_slab = InMemoryLirSlab::with_rows_in(walk.len(), shared);
            }
            load_lirs_into_slab(
                extra_to_load.0.as_slice(),
                num_nodes,
                walk.len(),
                eligible_rows,
                nodes,
                thin_opts.in_memory_lir,
                sync_reader,
                cache,
                lir_builder,
                thin_opts.machine,
                runner,
                &mut times,
                &mut thin_lir_slab,
                shared,
                alloc,
            )?;
        }
        drop(extra_to_load);

        // Build immutable pre-inline `InlineBody` frontier for direct inlineable callees of missed
        // functions BEFORE missed workers `take` their own `BuiltLir` from `thin_lir_slab`.
        let mut thin_frontier_map = with alloc = Alloc::from(shared) {
            guard(CapMap::<[u8; 32], InlineBody>::with_capacity(needed_callees.0.len().max(16)), alloc)
        };
        if !needed_callees.0.is_empty() {
            let callees_slice = needed_callees.0.as_slice();
            let slab_ref = &thin_lir_slab;
            let node_symbols = nodes.symbols();
            let built_ibs = runner
                .par_map(callees_slice.len(), shared, |pos, scratch| -> Option<([u8; 32], InlineBody)> {
                    let &v = callees_slice.get(pos)?;
                    let &row = eligible_rows.get(v)?;
                    let &sym = node_symbols.get(v)?;
                    let ib = slab_ref.with_ref(row, |im| {
                        build_pre_inline_body(im, tls_getter, shared, scratch)
                    })?;
                    Some((sym.0, ib))
                })
                .map_err(ExportLtoError::Optimize)?;
            for item in built_ibs.into_iter().flatten() {
                with alloc = Alloc::from(shared) {
                    thin_frontier_map.0.insert(item.0, item.1);
                }
            }
        }
        drop(needed_callees);

        // Sort missed nodes heaviest-first (LPT) for optimal parallel load balance, then remap
        // outputs back to exact ascending node index order for bit-deterministic persistence.
        let mut lpt_missed = with alloc = alloc {
            guard(CapVec::<(usize, usize)>::with_capacity(missed_nodes.0.len()), alloc)
        };
        for (pos, &u) in missed_nodes.0.iter().enumerate() {
            let est = eligible_rows
                .get(u)
                .and_then(|&row| thin_lir_slab.size_hint(row))
                .unwrap_or(1);
            with alloc = alloc {
                lpt_missed.0.push((pos, est));
            }
        }
        lpt_missed.0.sort_unstable_by(|&(pa, ea), &(pb, eb)| eb.cmp(&ea).then_with(|| pa.cmp(&pb)));

        let empty_func = blaze_lir::Func::new_in(
            blaze_lir::func::Head { ptr_bits: 64, sig: 0, attrs: 0 },
            shared,
        );
        let machine = thin_opts.machine;
        let is_arm64 = machine.arch == Arch::Arm64;
        let lir_sources = with alloc = alloc {
            guard(CapVec::<MissedLirSource>::from_elem(MissedLirSource::FallbackSlab, num_nodes), alloc)
        };
        let dedup_has_live_dup = with alloc = alloc {
            guard(CapVec::<bool>::from_elem(false, num_nodes), alloc)
        };
        let t_par = cache.now_ns();
        let par_results = {
            let bound_routines = lir_builder
                .prepare_routines()
                .map_err(|error| ExportLtoError::Record { symbol: [0u8; 32], error })?;
            let any_err = core::sync::atomic::AtomicBool::new(false);
            let any_err_ref = &any_err;
            let lpt_slice = lpt_missed.0.as_slice();
            let missed_slice = missed_nodes.0.as_slice();
            let node_symbols_slice = nodes.symbols();
            let node_lir_keys_slice = nodes.lir_keys();
            let node_sccs_slice = nodes.sccs();
            let node_flags_slice = nodes.flags();
            let node_remaining_callers_slice = nodes.remaining_callers();
            let node_lto_keys_slice = node_lto_keys.0.as_slice();
            let scc_offsets_slice = sccs.offsets.as_slice();
            let lir_sources_slice = lir_sources.0.as_slice();
            let dedup_has_live_dup_slice = dedup_has_live_dup.0.as_slice();
            let thin_frontier = ThinFrontierView { frontier: &thin_frontier_map.0 };
            let thin_frontier_ref = &thin_frontier;
            let slab_ref = &thin_lir_slab;
            let persisted_pgo_ref = persisted_pgo.as_ref();
            let empty_func_ref = &empty_func;

            runner
                .par_map(lpt_slice.len(), shared, |idx, scratch| -> (usize, SccDagOutput) {
                    let Some(&(orig_pos, _)) = lpt_slice.get(idx) else {
                        return (usize::MAX, SccDagOutput::Relay);
                    };
                    if any_err_ref.load(core::sync::atomic::Ordering::Relaxed) {
                        return (orig_pos, SccDagOutput::Relay);
                    }
                    let Some(&u) = missed_slice.get(orig_pos) else {
                        return (orig_pos, SccDagOutput::Relay);
                    };
                    let comp = [u.saturate::<u32>()];
                    match execute_missed_scc(
                        u,
                        &comp,
                        eligible_rows,
                        node_symbols_slice,
                        node_lir_keys_slice,
                        node_sccs_slice,
                        node_flags_slice,
                        node_remaining_callers_slice,
                        node_lto_keys_slice,
                        dedup_has_live_dup_slice,
                        node_by_sym,
                        scc_offsets_slice,
                        adj_offsets,
                        adj,
                        lir_sources_slice,
                        None,
                        slab_ref,
                        sync_reader,
                        thin_frontier_ref,
                        persisted_pgo_ref,
                        effective_hot_threshold,
                        walk_sym_index_ref,
                        walk_func_decls_slice,
                        bound_routines,
                        empty_func_ref,
                        &thin_opts,
                        machine,
                        is_arm64,
                        tls_getter,
                        tls_desc,
                        progress,
                        scratch,
                        shared,
                    ) {
                        Ok(done) => (orig_pos, SccDagOutput::Ok(done)),
                        Err(err) => {
                            any_err_ref.store(true, core::sync::atomic::Ordering::Relaxed);
                            (orig_pos, SccDagOutput::Err(err))
                        }
                    }
                })
                .map_err(ExportLtoError::Optimize)?
        };
        let t_absorb = cache.now_ns();
        let par_wall_ns = t_absorb.saturating_sub(t_par);
        drop(thin_frontier_map);
        drop(thin_lir_slab);

        let mut ordered_slots: Vec<Option<SccDagOutput>, SharedAlloc<'static>> =
            Vec::with_capacity_in(missed_nodes.0.len(), shared);
        for _ in 0..missed_nodes.0.len() {
            ordered_slots.push(None);
        }
        for (orig_pos, out) in par_results {
            if let Some(slot) = ordered_slots.get_mut(orig_pos) {
                *slot = Some(out);
            }
        }
        let mut ordered_results: Vec<SccDagOutput, SharedAlloc<'static>> =
            Vec::with_capacity_in(missed_nodes.0.len(), shared);
        for slot in ordered_slots {
            if let Some(out) = slot {
                ordered_results.push(out);
            }
        }

        let mut unused_frontier = with alloc = Alloc::from(shared) {
            guard(CapMap::<[u8; 32], InlineBody>::new(), alloc)
        };
        let mut unused_frontier_bytes = 0usize;
        let mut unused_deferred_meta = with alloc = Alloc::from(shared) {
            guard(CapMap::<usize, DeferredMeta>::new(), alloc)
        };
        let mut unused_rep_records = with alloc = Alloc::from(shared) {
            guard(CapMap::<usize, RepEmitRecord>::new(), alloc)
        };
        let (worker_inline_ns, worker_emit_ns) = absorb_dag_scc_outputs(
            ordered_results,
            nodes,
            adj_offsets,
            adj,
            &mut unused_frontier.0,
            &mut unused_frontier_bytes,
            &mut unused_deferred_meta.0,
            &mut optimized_bodies,
            &mut skipped_dead_emit,
            &mut total_inlined,
            &mut pgo_log,
            &mut extra_walk,
            &mut out_rows,
            &mut unused_rep_records.0,
            &[],
            &mut times,
            cache,
            shared,
            alloc,
        )?;
        let total_worker_ns = u128::from(worker_inline_ns) + u128::from(worker_emit_ns);
        let (inline_ns, emit_ns) = if par_wall_ns == 0 {
            (worker_inline_ns, worker_emit_ns)
        } else if worker_inline_ns == 0 {
            (0, par_wall_ns)
        } else {
            let inline_share =
                u128::from(par_wall_ns) * u128::from(worker_inline_ns) / total_worker_ns;
            let inline_share = inline_share.saturate::<u64>().max(1);
            (inline_share, par_wall_ns - inline_share)
        };
        times.inline_ns = times.inline_ns.saturating_add(inline_ns);
        times.emit_ns = times.emit_ns
            .saturating_add(emit_ns)
            .saturating_add(cache.now_ns().saturating_sub(t_absorb));
    }
    times.lto_thin_recompiled = optimized_bodies.saturating_sub(cached_opt_hits);

    for (&flags, &sym) in nodes.flags().iter().zip(nodes.symbols().iter()) {
        if flags.has(NodeFlags::LIR_ONLY)
            && !flags.has(NodeFlags::EMITTED)
            && !flags.has(NodeFlags::DEAD_STRIPPED)
        {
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
        skipped_dead_emit,
        total_inlined,
        cached_sccs,
        rebuilt_sccs,
        times,
    })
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
            skipped_dead_emit: 0,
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
            escape_mask: u64::MAX,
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
    let mut adj_offsets = with alloc = alloc {
        guard(CapVec::<u32>::with_capacity(num_nodes.saturating_add(1)), alloc)
    };
    let mut adj = with alloc = alloc {
        guard(CapVec::<u32>::with_capacity(total_edges), alloc)
    };
    with alloc = alloc {
        adj_offsets.0.push(0);
    }
    for edges in per_node_edges.iter() {
        with alloc = alloc {
            adj.0.extend_from_slice(edges.as_slice());
        }
        let off = u32::try_from(adj.0.len()).map_err(|_| ExportLtoError::BadRef {
            symbol: [0u8; 32],
            what: "all-crate call graph CSR offset",
            ref_id: 0,
        })?;
        with alloc = alloc {
            adj_offsets.0.push(off);
        }
    }
    drop(per_node_edges);

    if opts.lto_mode == ExportLtoMode::Thin {
        return optimize_export_thin_par(
            walk,
            eligible_rows,
            &mut *nodes,
            &node_by_sym,
            adj_offsets.0.as_slice(),
            adj.0.as_slice(),
            lir_builder,
            opts,
            t_graph,
            times,
            shared,
            alloc,
            runner,
            cache,
        );
    }

    let sccs = tarjan_sccs(num_nodes, adj_offsets.0.as_slice(), adj.0.as_slice(), alloc);
    let num_sccs = sccs.len();
    {
        let node_sccs = nodes.sccs_mut();
        for scc_idx in 0..num_sccs {
            let scc_u32 = scc_idx.saturate::<u32>();
            for &node_u32 in sccs.component(scc_idx) {
                let u = u32_idx(node_u32);
                if let Some(slot) = node_sccs.get_mut(u) {
                    *slot = scc_u32;
                }
            }
        }
    }

    // Track whether each node is a walk root, referenced by any row outside its own SCC
    // (`EXTERNAL_REF` for SCC-closed `InternalFast`), or address-taken (`ADDR_TAKEN`: walk root,
    // declared by any non-eligible static/TLS/stub row, or declared by an eligible function
    // without a direct call edge in `adj`) so `compute_scc_lto_keys` folds all boundary flags
    // (Rule 21) and non-root, non-address-taken inlineable helpers can be deferred and
    // dead-stripped before machine-code emission.
    let mut row_to_node = with alloc = alloc {
        guard(CapVec::<u32>::from_elem(u32::MAX, walk.len()), alloc)
    };
    {
        let (_, _, _, _, node_sccs, _, node_flags) = nodes.columns_mut();
        for (u, &row) in eligible_rows.iter().enumerate() {
            let u_u32 = u.saturate::<u32>();
            if let Some(slot) = row_to_node.0.get_mut(row) {
                *slot = u_u32;
            }
            if walk.declarer(row).is_none()
                && let Some(slot) = node_flags.get_mut(u)
            {
                slot.set(NodeFlags::ROOT | NodeFlags::EXTERNAL_REF | NodeFlags::ADDR_TAKEN);
            }
        }
        for r in 0..walk.len() {
            let src_node = row_to_node.0
                .get(r)
                .copied()
                .filter(|&n| n != u32::MAX)
                .map(u32_idx);
            let src_scc = src_node.and_then(|u| node_sccs.get(u).copied());
            for &target_row_u32 in walk.declared(r) {
                let target_row = u32_idx(target_row_u32);
                if let Some(&target_node_u32) = row_to_node.0.get(target_row)
                    && target_node_u32 != u32::MAX
                {
                    let target_u = u32_idx(target_node_u32);
                    if let Some(slot) = node_flags.get_mut(target_u) {
                        if src_scc != node_sccs.get(target_u).copied() {
                            slot.set(NodeFlags::EXTERNAL_REF);
                        }
                        let is_non_call_ref = match src_node {
                            None => true,
                            Some(src_u) => {
                                src_u != target_u
                                    && !has_adj_edge(adj_offsets.0.as_slice(), adj.0.as_slice(), src_u, target_u)
                            }
                        };
                        if is_non_call_ref {
                            slot.set(NodeFlags::ADDR_TAKEN);
                        }
                    }
                }
            }
        }
    }
    drop(row_to_node);

    // Build the SCC dependency DAG (reverse CSR `scc_callers`, and cross-SCC caller refcounts)
    // in `O(V + E)` so continuous Kahn forward-wake execution dispatches SCCs with zero batch
    // barriers and upfront LPT critical-path priority.
    let mut scc_caller_deg = with alloc = alloc {
        guard(CapVec::<u32>::from_elem(0, num_sccs), alloc)
    };
    let mut scc_rev_edges = guard(CapVec::<(u32, u32)>::new(), alloc);
    let mut seen_callee_scc = with alloc = alloc {
        guard(CapVec::<u32>::from_elem(u32::MAX, num_sccs), alloc)
    };
    {
        let (_, _, _, _, node_sccs, remaining_callers, _) = nodes.columns_mut();
        for scc_idx in 0..num_sccs {
            let scc_u32 = scc_idx.saturate::<u32>();
            for &node_u32 in sccs.component(scc_idx) {
                let u = u32_idx(node_u32);
                let start = u32_idx(adj_offsets.0.get(u).copied().unwrap_or(0));
                let end = u32_idx(adj_offsets.0.get(u.saturating_add(1)).copied().unwrap_or(0));
                for &callee_u32 in adj.0.get(start..end).unwrap_or(&[]) {
                    let v = u32_idx(callee_u32);
                    let cs = u32_idx(node_sccs.get(v).copied().unwrap_or(0));
                    if cs != scc_idx {
                        if let Some(rc) = remaining_callers.get_mut(v) {
                            *rc = rc.saturating_add(1);
                        }
                        if let Some(mark) = seen_callee_scc.0.get_mut(cs)
                            && *mark != scc_u32
                        {
                            *mark = scc_u32;
                            if let Some(d) = scc_caller_deg.0.get_mut(cs) {
                                *d = d.saturating_add(1);
                            }
                            let cs_u32 = cs.saturate::<u32>();
                            with alloc = alloc {
                                scc_rev_edges.0.push((cs_u32, scc_u32));
                            }
                        }
                    }
                }
            }
        }
    }
    drop(seen_callee_scc);

    let mut scc_callers_offsets = with alloc = alloc {
        guard(CapVec::<usize>::with_capacity(num_sccs.saturating_add(1)), alloc)
    };
    let mut acc = 0usize;
    for &deg in scc_caller_deg.0.iter() {
        with alloc = alloc {
            scc_callers_offsets.0.push(acc);
        }
        acc = acc.saturating_add(u32_idx(deg));
    }
    with alloc = alloc {
        scc_callers_offsets.0.push(acc);
    }
    let mut caller_cursor = with alloc = alloc {
        guard(CapVec::<usize>::with_capacity(num_sccs), alloc)
    };
    if let Some(prefix) = scc_callers_offsets.0.get(..num_sccs) {
        with alloc = alloc {
            caller_cursor.0.extend_from_slice(prefix);
        }
    }
    let mut scc_callers = with alloc = alloc {
        guard(CapVec::<u32>::from_elem(0, acc), alloc)
    };
    for &(callee_scc, caller_scc) in scc_rev_edges.0.iter() {
        let cs = u32_idx(callee_scc);
        if let Some(cur) = caller_cursor.0.get_mut(cs) {
            if let Some(dst) = scc_callers.0.get_mut(*cur) {
                *dst = caller_scc;
            }
            *cur = cur.saturating_add(1);
        }
    }
    drop(scc_rev_edges);
    drop(scc_caller_deg);
    drop(caller_cursor);

    // 2. Decode persisted PGO once, prepare soft-float routines once, and compute deterministic
    //    bottom-up Merkle `BLZOLT01` keys for every SCC (zero LIR decoding!).
    let t_pgo_dec = cache.now_ns();
    let persisted_pgo = match opts.pgo_bytes {
        Some(bytes) => Some(PgoSiteTable::decode(bytes, shared).map_err(ExportLtoError::PgoRecord)?),
        None => None,
    };
    let effective_hot_threshold = match opts.tier_policy.resolve(persisted_pgo.is_some()) {
        AotTierPolicy::OptAll => 0,
        AotTierPolicy::PgoGated { min_pgo_weight, .. } => persisted_pgo.as_ref().map_or(
            min_pgo_weight,
            |pgo| pgo_cumulative_hot_cutoff(pgo, min_pgo_weight, alloc),
        ),
    };
    let pgo_ns = cache.now_ns().saturating_sub(t_pgo_dec);
    times.pgo_ns = times.pgo_ns.saturating_add(pgo_ns);

    let producer_digest = cache.producer_digest();
    let node_lto_keys = {
        let bound_routines = lir_builder
            .prepare_routines()
            .map_err(|error| ExportLtoError::Record { symbol: [0u8; 32], error })?;
        compute_scc_lto_keys(
            &nodes,
            adj_offsets.0.as_slice(),
            adj.0.as_slice(),
            &sccs,
            producer_digest,
            &opts,
            bound_routines,
            persisted_pgo.as_ref(),
            effective_hot_threshold,
            alloc,
        )
    };
    times.bfs_ns = times.bfs_ns.saturating_add(
        cache.now_ns().saturating_sub(t_graph).saturating_sub(pgo_ns),
    );

    // Build a read-only `Sync` symbol -> `(ItemKey, &[u8])` index over `walk` ONCE so parallel
    // LTO emit workers verify every emitted `bzcode10` / `DatumView` target and backfill
    // binary-independent `target_func_decls` BEFORE encoding `BLZOLT01` (zero serial target
    // verification or `BLZOLT01` re-encoding on the coordinator thread, Rule 16).
    let mut walk_sym_index = with alloc = Alloc::from(shared) {
        guard(CapMap::<[u8; 32], usize>::with_capacity(walk.len()), alloc)
    };
    let mut walk_func_decls: Vec<(ItemKey, &[u8]), SharedAlloc<'static>> =
        Vec::with_capacity_in(walk.len(), shared);
    for r in 0..walk.len() {
        with alloc = Alloc::from(shared) {
            walk_sym_index.0.insert(walk.symbol(r).0, r);
        }
        walk_func_decls.push((walk.tabled(r), walk.name(r)));
    }
    let walk_sym_index_ref = &walk_sym_index.0;
    let walk_func_decls_slice = walk_func_decls.as_slice();

    // 3. Continuous streaming Kahn forward-wake execution (ZERO batch barriers, Rule 100):
    //    Stage A: global parallel `BLZOLT01` cache probe across all SCCs upfront.
    //    Stage B: prepare zero-decode in-memory `BuiltLir` / mmap LIR size hints + LPT critical-path
    //             priorities (`weight(scc) = body_bytes_est + max(weight(parent))`).
    //    Stage C: execute the induced missed-SCC DAG in ONE continuous `runner.par_dag` pass where
    //             completing any SCC immediately wakes ready callers with zero batch barrier!
    let mut frontier = with alloc = Alloc::from(shared) {
        guard(CapMap::<[u8; 32], InlineBody>::with_capacity(1024), alloc)
    };
    let mut frontier_bytes = 0usize;

    let mut deferred_meta = with alloc = Alloc::from(shared) {
        guard(CapMap::<usize, DeferredMeta>::with_capacity(256), alloc)
    };
    let mut deferred_cached_nodes: Vec<usize, SharedAlloc<'static>> = Vec::new_in(shared);

    let mut out_rows: Vec<LtoRowResult, SharedAlloc<'static>> = Vec::with_capacity_in(num_nodes, shared);
    let mut pgo_log = PgoLog::with_capacity_in(num_nodes, alloc);
    let mut total_inlined = 0usize;
    let mut optimized_bodies = 0usize;
    let mut skipped_dead_emit = 0usize;
    let mut cached_sccs = 0usize;
    let mut rebuilt_sccs = 0usize;
    let sync_reader = cache.sync_reader();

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

    // Stage A: Global upfront `BLZOLT01` SCC cache probe across all `num_sccs` (zero wavefront barriers!).
    let scc_cached = probe_all_sccs_cache_hits(
        &sccs,
        node_lto_keys.0.as_slice(),
        eligible_rows,
        &mut *nodes,
        &node_by_sym,
        adj_offsets.0.as_slice(),
        adj.0.as_slice(),
        &mut deferred_cached_nodes,
        &mut optimized_bodies,
        &mut total_inlined,
        &mut cached_sccs,
        &mut rebuilt_sccs,
        &mut pgo_log,
        &mut extra_walk,
        &mut out_rows,
        &mut times,
        true,
        sync_reader,
        progress,
        runner,
        cache,
        shared,
        alloc,
    )?;

    let mut dedup_plan: Option<PreEmitDedupPlan<'a>> = None;
    let mut rep_emit_records = with alloc = Alloc::from(shared) {
        guard(CapMap::<usize, RepEmitRecord>::with_capacity(64), alloc)
    };

    if rebuilt_sccs > 0 {
        // Stage B1a: Collect all missed nodes upfront.
        let mut missed_nodes = guard(CapVec::<usize>::new(), alloc);
        for scc_idx in 0..num_sccs {
            if !scc_cached.0.get(scc_idx).copied().unwrap_or(false) {
                for &node_u32 in sccs.component(scc_idx) {
                    with alloc = alloc {
                        missed_nodes.0.push(u32_idx(node_u32));
                    }
                }
            }
        }

        // Stage B2: Route missed LIR sources (direct in-memory `BuiltLir` fast-path -> lazy mmap
        // `BLZLIR02` -> coordinator fallback) and collect upfront O(1) `body_bytes_est` for LPT!
        let prepared_lir = prepare_missed_lir_sources(
            missed_nodes.0.as_slice(),
            num_nodes,
            walk.len(),
            eligible_rows,
            &*nodes,
            opts.in_memory_lir,
            sync_reader,
            cache,
            lir_builder,
            machine,
            runner,
            &mut times,
            shared,
            alloc,
        )?;

        // Stage B2.5 (Unlock #1 Phase 1): Pre-emit canonical BLAKE3 `BLZLIR02` / `BuiltLir`
        // content-hash dedup across missed non-PGO singleton SCCs (Pass 1 + mold-ICF Pass 2).
        let scc_depths = compute_scc_depths(
            num_sccs,
            scc_callers_offsets.0.as_slice(),
            scc_callers.0.as_slice(),
            alloc,
        );
        let plan = pre_emit_dedup_missed_singletons(
            missed_nodes.0.as_slice(),
            num_nodes,
            num_sccs,
            eligible_rows,
            &sccs,
            scc_depths.0.as_slice(),
            &mut *nodes,
            adj_offsets.0.as_slice(),
            adj.0.as_slice(),
            &prepared_lir,
            opts.in_memory_lir,
            sync_reader,
            persisted_pgo.as_ref(),
            runner,
            shared,
            alloc,
        )?;
        drop(scc_depths);
        drop(missed_nodes);

        // Build effective reverse SCC edges redirecting any caller of a deduped singleton SCC
        // `dup_scc` directly onto its canonical representative `rep_scc` (deduplicated; guaranteed
        // strictly acyclic because `scc_depths[rep_scc] == scc_depths[dup_scc] < scc_depths[caller]`).
        let (eff_callers_offsets_owned, eff_callers_owned): (Option<Guarded<'a, CapVec<usize>>>, Option<Guarded<'a, CapVec<u32>>>) =
            if plan.folded_count == 0 {
                (None, None)
            } else {
                let mut rev_pairs = with alloc = alloc {
                    guard(CapVec::<(u32, u32)>::with_capacity(scc_callers.0.len()), alloc)
                };
                for cs in 0..num_sccs {
                    let eff_cs = plan.scc_rep.0.get(cs).copied().flatten().unwrap_or(cs);
                    let start = scc_callers_offsets.0.get(cs).copied().unwrap_or(0);
                    let end = scc_callers_offsets.0.get(cs.saturating_add(1)).copied().unwrap_or(start);
                    for &caller_u32 in scc_callers.0.get(start..end).unwrap_or(&[]) {
                        let caller = u32_idx(caller_u32);
                        // Folded duplicates are removed from the active DAG (never run).
                        if plan.scc_rep.0.get(caller).copied().flatten().is_some() {
                            continue;
                        }
                        if eff_cs != caller {
                            with alloc = alloc {
                                rev_pairs.0.push((eff_cs.saturate::<u32>(), caller_u32));
                            }
                        }
                    }
                }
                rev_pairs.0.sort_unstable();
                dedup_sorted(&mut rev_pairs.0);
                let mut deg = with alloc = alloc {
                    guard(CapVec::<u32>::from_elem(0, num_sccs), alloc)
                };
                for &(callee_u32, _) in rev_pairs.0.iter() {
                    if let Some(d) = deg.0.get_mut(u32_idx(callee_u32)) {
                        *d = d.saturating_add(1);
                    }
                }
                let mut offsets = with alloc = alloc {
                    guard(CapVec::<usize>::with_capacity(num_sccs.saturating_add(1)), alloc)
                };
                let mut sum = 0usize;
                for &d in deg.0.iter() {
                    with alloc = alloc {
                        offsets.0.push(sum);
                    }
                    sum = sum.saturating_add(u32_idx(d));
                }
                with alloc = alloc {
                    offsets.0.push(sum);
                }
                let mut cursor = with alloc = alloc {
                    guard(CapVec::<usize>::with_capacity(num_sccs), alloc)
                };
                if let Some(prefix) = offsets.0.get(..num_sccs) {
                    with alloc = alloc {
                        cursor.0.extend_from_slice(prefix);
                    }
                }
                let mut flat = with alloc = alloc {
                    guard(CapVec::<u32>::from_elem(0, sum), alloc)
                };
                for &(callee_u32, caller_u32) in rev_pairs.0.iter() {
                    if let Some(cur) = cursor.0.get_mut(u32_idx(callee_u32)) {
                        if let Some(dst) = flat.0.get_mut(*cur) {
                            *dst = caller_u32;
                        }
                        *cur = cur.saturating_add(1);
                    }
                }
                (Some(offsets), Some(flat))
            };
        let eff_callers_offsets = eff_callers_offsets_owned
            .as_ref()
            .map(|values| values.0.as_slice())
            .unwrap_or(scc_callers_offsets.0.as_slice());
        let eff_callers = eff_callers_owned
            .as_ref()
            .map(|values| values.0.as_slice())
            .unwrap_or(scc_callers.0.as_slice());

        // Stage B1b: Build the compact induced active SCC DAG (non-deduped missed SCCs + any
        // cached SCC lying on a path between two active missed SCCs as a 0-cost relay).
        let is_active_miss = |scc_idx: usize| -> bool {
            !scc_cached.0.get(scc_idx).copied().unwrap_or(false)
                && plan.scc_rep.0.get(scc_idx).copied().flatten().is_none()
        };
        let mut has_missed_descendant = with alloc = alloc {
            guard(CapVec::<bool>::from_elem(false, num_sccs), alloc)
        };
        for cs in 0..num_sccs {
            if is_active_miss(cs) || has_missed_descendant.0.get(cs).copied().unwrap_or(false) {
                let start = eff_callers_offsets.get(cs).copied().unwrap_or(0);
                let end = eff_callers_offsets.get(cs.saturating_add(1)).copied().unwrap_or(start);
                for &caller_u32 in eff_callers.get(start..end).unwrap_or(&[]) {
                    if let Some(slot) = has_missed_descendant.0.get_mut(u32_idx(caller_u32)) {
                        *slot = true;
                    }
                }
            }
        }
        let mut has_missed_ancestor = with alloc = alloc {
            guard(CapVec::<bool>::from_elem(false, num_sccs), alloc)
        };
        for cs in (0..num_sccs).rev() {
            let start = eff_callers_offsets.get(cs).copied().unwrap_or(0);
            let end = eff_callers_offsets.get(cs.saturating_add(1)).copied().unwrap_or(start);
            let mut any_anc = false;
            for &caller_u32 in eff_callers.get(start..end).unwrap_or(&[]) {
                let caller = u32_idx(caller_u32);
                if is_active_miss(caller)
                    || has_missed_ancestor.0.get(caller).copied().unwrap_or(false)
                {
                    any_anc = true;
                    break;
                }
            }
            if any_anc && let Some(slot) = has_missed_ancestor.0.get_mut(cs) {
                *slot = true;
            }
        }

        let mut active_to_scc = with alloc = alloc {
            guard(CapVec::<usize>::with_capacity(rebuilt_sccs), alloc)
        };
        let mut scc_to_active = with alloc = alloc {
            guard(CapVec::<u32>::from_elem(u32::MAX, num_sccs), alloc)
        };
        let mut cached_callee_seeds = guard(CapVec::<Symbol>::new(), alloc);
        for scc_idx in 0..num_sccs {
            let active_miss = is_active_miss(scc_idx);
            let is_cached = scc_cached.0.get(scc_idx).copied().unwrap_or(false);
            let is_relay = is_cached
                && has_missed_descendant.0.get(scc_idx).copied().unwrap_or(false)
                && has_missed_ancestor.0.get(scc_idx).copied().unwrap_or(false);
            if active_miss || is_relay {
                let active_id = active_to_scc.0.len().saturate::<u32>();
                with alloc = alloc {
                    active_to_scc.0.push(scc_idx);
                }
                if let Some(slot) = scc_to_active.0.get_mut(scc_idx) {
                    *slot = active_id;
                }
            }
            if active_miss {
                for &node_u32 in sccs.component(scc_idx) {
                    let u = u32_idx(node_u32);
                    let start = u32_idx(adj_offsets.0.get(u).copied().unwrap_or(0));
                    let end = u32_idx(adj_offsets.0.get(u.saturating_add(1)).copied().unwrap_or(0));
                    for &callee_u32 in adj.0.get(start..end).unwrap_or(&[]) {
                        let callee_idx = u32_idx(callee_u32);
                        let callee_scc = u32_idx(nodes.sccs().get(callee_idx).copied().unwrap_or(0));
                        if callee_scc != scc_idx
                            && scc_cached.0.get(callee_scc).copied().unwrap_or(false)
                            && nodes.flags().get(callee_idx).is_some_and(|f| f.has(NodeFlags::HAS_INLINE_BODY))
                            && let Some(&csym) = nodes.symbols().get(callee_idx)
                        {
                            with alloc = alloc {
                                cached_callee_seeds.0.push(csym);
                            }
                        }
                    }
                }
            }
        }
        drop(has_missed_descendant);
        drop(has_missed_ancestor);

        // Preload Phase-A cached `InlineBody`s reachable from active missed SCCs so `par_dag`
        // workers read them lock-free without touching non-`Sync` `cache`. Under pure `FastOnly`
        // tiering, cap frontier depth to `COLD_LEAF_INLINE_POLICY.max_depth` (3) instead of 16.
        if !cached_callee_seeds.0.is_empty() {
            let frontier_depth = match opts.tier_policy.resolve(persisted_pgo.is_some()) {
                AotTierPolicy::PgoGated { without_pgo: NoPgoBehavior::FastOnly, .. }
                    if persisted_pgo.is_none() =>
                {
                    u32::from(COLD_LEAF_INLINE_POLICY.max_depth)
                }
                _ => u32::from(opts.policy.max_depth),
            };
            ensure_frontier_inline_bodies(
                cached_callee_seeds.0.as_slice(),
                frontier_depth,
                &node_by_sym,
                nodes.symbols(),
                nodes.sccs(),
                adj_offsets.0.as_slice(),
                adj.0.as_slice(),
                nodes.flags(),
                node_lto_keys.0.as_slice(),
                &mut frontier.0,
                &mut frontier_bytes,
                cache,
                runner,
                shared,
                alloc,
            )?;
        }
        drop(cached_callee_seeds);

        // Stage B3: Compute upfront O(V+E) LPT critical-path priorities:
        // `weight(scc) = self_weight(scc) + max(weight(parent))`
        // and build compact CSR tables for `runner.par_dag`.
        let scc_priorities = compute_scc_lpt_critical_path_priorities(
            &sccs,
            adj_offsets.0.as_slice(),
            eff_callers_offsets,
            eff_callers,
            prepared_lir.body_bytes_est.as_slice(),
            alloc,
        );

        let active_count = active_to_scc.0.len();
        let mut dag_deps_count = with alloc = alloc {
            guard(CapVec::<u32>::from_elem(0, active_count), alloc)
        };
        let mut dag_dependents_offsets = with alloc = alloc {
            guard(CapVec::<u32>::with_capacity(active_count.saturating_add(1)), alloc)
        };
        let mut dag_dependents = guard(CapVec::<u32>::new(), alloc);
        let mut dag_priorities = with alloc = alloc {
            guard(CapVec::<u64>::with_capacity(active_count), alloc)
        };
        for &scc_idx in active_to_scc.0.iter() {
            with alloc = alloc {
                dag_priorities.0.push(scc_priorities.0.get(scc_idx).copied().unwrap_or(1));
            }
            let off = u32::try_from(dag_dependents.0.len()).map_err(|_| ExportLtoError::BadRef {
                symbol: [0u8; 32],
                what: "LTO Kahn DAG dependents CSR offset",
                ref_id: 0,
            })?;
            with alloc = alloc {
                dag_dependents_offsets.0.push(off);
            }
            let c_start = eff_callers_offsets.get(scc_idx).copied().unwrap_or(0);
            let c_end = eff_callers_offsets.get(scc_idx.saturating_add(1)).copied().unwrap_or(c_start);
            for &caller_u32 in eff_callers.get(c_start..c_end).unwrap_or(&[]) {
                let caller_active = scc_to_active.0.get(u32_idx(caller_u32)).copied().unwrap_or(u32::MAX);
                if caller_active != u32::MAX {
                    with alloc = alloc {
                        dag_dependents.0.push(caller_active);
                    }
                    if let Some(dep_slot) = dag_deps_count.0.get_mut(u32_idx(caller_active)) {
                        *dep_slot = dep_slot.saturating_add(1);
                    }
                }
            }
        }
        let final_off = u32::try_from(dag_dependents.0.len()).map_err(|_| ExportLtoError::BadRef {
            symbol: [0u8; 32],
            what: "LTO Kahn DAG dependents CSR end offset",
            ref_id: 0,
        })?;
        with alloc = alloc {
            dag_dependents_offsets.0.push(final_off);
        }

        // Stage C: Execute ALL active missed SCCs in ONE continuous Kahn forward-wake `runner.par_dag`
        // pass — ZERO batch barriers! As soon as any SCC finishes, dependents wake immediately
        // in LPT critical-path priority order and borrow lower-SCC `InlineBody`s, `CallClobbers`,
        // and `escape_mask`s lock-free from `dag_outputs`.
        let t_dag = cache.now_ns();
        let dag_results = {
            let bound_routines = lir_builder
                .prepare_routines()
                .map_err(|error| ExportLtoError::Record { symbol: [0u8; 32], error })?;
            let any_err = core::sync::atomic::AtomicBool::new(false);
            let any_err_ref = &any_err;
            let active_to_scc_slice = active_to_scc.0.as_slice();
            let scc_to_active_slice = scc_to_active.0.as_slice();
            let scc_cached_slice = scc_cached.0.as_slice();
            let dag_deps_slice = dag_deps_count.0.as_slice();
            let scc_nodes_slice = sccs.nodes.as_slice();
            let scc_offsets_slice = sccs.offsets.as_slice();
            let node_symbols_slice = nodes.symbols();
            let node_lir_keys_slice = nodes.lir_keys();
            let node_clobbers_slice = nodes.clobbers();
            let node_escape_masks_slice = nodes.escape_masks();
            let node_sccs_slice = nodes.sccs();
            let node_remaining_callers_slice = nodes.remaining_callers();
            let node_flags_slice = nodes.flags();
            let node_lto_keys_slice = node_lto_keys.0.as_slice();
            let dedup_rep_slice = plan.rep_of.0.as_slice();
            let dedup_diff_sym_slice = plan.aliases_diff_sym.0.as_slice();
            let dedup_has_live_dup_slice = plan.has_live_dup.0.as_slice();
            let adj_offsets_slice = adj_offsets.0.as_slice();
            let adj_slice = adj.0.as_slice();
            let lir_sources_slice = prepared_lir.sources.as_slice();
            let fallback_slab_ref = &prepared_lir.fallback_slab;
            let cached_frontier_ref = &frontier.0;
            let persisted_pgo_ref = persisted_pgo.as_ref();
            let empty_func_ref = &empty_func;
            let node_by_sym_ref = &node_by_sym;

            runner
                .par_dag(
                    active_count,
                    dag_deps_slice,
                    dag_dependents_offsets.0.as_slice(),
                    dag_dependents.0.as_slice(),
                    dag_priorities.0.as_slice(),
                    shared,
                    |task_idx, dag_outputs, scratch| -> SccDagOutput {
                        if any_err_ref.load(core::sync::atomic::Ordering::Relaxed) {
                            return SccDagOutput::Relay;
                        }
                        let Some(&scc_idx) = active_to_scc_slice.get(task_idx) else {
                            return SccDagOutput::Relay;
                        };
                        if scc_cached_slice.get(scc_idx).copied().unwrap_or(false) {
                            return SccDagOutput::Relay;
                        }
                        let start_u32 = scc_offsets_slice.get(scc_idx).copied().unwrap_or(0);
                        let start = u32_idx(start_u32);
                        let end = u32_idx(scc_offsets_slice.get(scc_idx.saturating_add(1)).copied().unwrap_or(start_u32));
                        let comp = scc_nodes_slice.get(start..end).unwrap_or(&[]);
                        let dag_frontier = DagFrontierView {
                            cached_frontier: cached_frontier_ref,
                            dag_outputs,
                            node_by_sym: node_by_sym_ref,
                            node_symbols: node_symbols_slice,
                            node_sccs: node_sccs_slice,
                            node_clobbers: node_clobbers_slice,
                            node_escape_masks: node_escape_masks_slice,
                            dedup_rep_of: dedup_rep_slice,
                            dedup_aliases_diff_sym: dedup_diff_sym_slice,
                            scc_to_active: scc_to_active_slice,
                            has_any_lower_callees: dag_deps_slice.get(task_idx).copied().unwrap_or(0) > 0,
                        };
                        match execute_missed_scc(
                            scc_idx,
                            comp,
                            eligible_rows,
                            node_symbols_slice,
                            node_lir_keys_slice,
                            node_sccs_slice,
                            node_flags_slice,
                            node_remaining_callers_slice,
                            node_lto_keys_slice,
                            dedup_has_live_dup_slice,
                            node_by_sym_ref,
                            scc_offsets_slice,
                            adj_offsets_slice,
                            adj_slice,
                            lir_sources_slice,
                            opts.in_memory_lir,
                            fallback_slab_ref,
                            sync_reader,
                            &dag_frontier,
                            persisted_pgo_ref,
                            effective_hot_threshold,
                            walk_sym_index_ref,
                            walk_func_decls_slice,
                            bound_routines,
                            empty_func_ref,
                            &opts,
                            machine,
                            is_arm64,
                            tls_getter,
                            tls_desc,
                            progress,
                            scratch,
                            shared,
                        ) {
                            Ok(done) => SccDagOutput::Ok(done),
                            Err(err) => {
                                any_err_ref.store(true, core::sync::atomic::Ordering::Relaxed);
                                SccDagOutput::Err(err)
                            }
                        }
                    },
                )
                .map_err(ExportLtoError::Optimize)?
        };
        let t_absorb = cache.now_ns();
        let dag_wall_ns = t_absorb.saturating_sub(t_dag);
        drop(prepared_lir);

        // Stage D: Deterministically absorb all completed SCCs in ascending `scc_idx` order and
        // persist all new `BLZOLT01` records in ONE `put_batch` call (Rule 25).
        let (worker_inline_ns, worker_emit_ns) = absorb_dag_scc_outputs(
            dag_results,
            &mut *nodes,
            adj_offsets.0.as_slice(),
            adj.0.as_slice(),
            &mut frontier.0,
            &mut frontier_bytes,
            &mut deferred_meta.0,
            &mut optimized_bodies,
            &mut skipped_dead_emit,
            &mut total_inlined,
            &mut pgo_log,
            &mut extra_walk,
            &mut out_rows,
            &mut rep_emit_records.0,
            plan.rep_has_dups.0.as_slice(),
            &mut times,
            cache,
            shared,
            alloc,
        )?;
        // Worker spans overlap, so use their ratio to divide the elapsed DAG wall time.
        let total_worker_ns = u128::from(worker_inline_ns) + u128::from(worker_emit_ns);
        let (inline_ns, emit_ns) = if dag_wall_ns == 0 {
            (worker_inline_ns, worker_emit_ns)
        } else if worker_inline_ns == 0 {
            (0, dag_wall_ns)
        } else {
            let inline_share =
                u128::from(dag_wall_ns) * u128::from(worker_inline_ns) / total_worker_ns;
            let inline_share = inline_share.saturate::<u64>().max(1);
            (inline_share, dag_wall_ns - inline_share)
        };
        times.inline_ns = times.inline_ns.saturating_add(inline_ns);
        times.emit_ns = times.emit_ns
            .saturating_add(emit_ns)
            .saturating_add(cache.now_ns().saturating_sub(t_absorb));
        dedup_plan = Some(plan);
    }

    // Propagate liveness from folded pre-emit dedup duplicates to their representatives (and for
    // skipped representatives, mark duplicate `adj` callees live first) BEFORE Phase D!
    if let Some(ref plan) = dedup_plan
        && plan.folded_count > 0
    {
        for u in 0..num_nodes {
            let Some(rep) = plan.rep_of.0.get(u).copied().flatten() else {
                continue;
            };
            let rep_flags = nodes.flags().get(rep).copied().unwrap_or(NodeFlags::EMPTY);
            if !rep_flags.has(
                NodeFlags::EMITTED | NodeFlags::DEAD_STRIPPED | NodeFlags::DEFERRED | NodeFlags::DEFERRED_CACHED,
            ) {
                // `rep` was Skipped (baseline record retained): `u`'s direct `adj` callees remain live.
                let start = u32_idx(adj_offsets.0.get(u).copied().unwrap_or(0));
                let end = u32_idx(adj_offsets.0.get(u.saturating_add(1)).copied().unwrap_or(0));
                let nflags = nodes.flags_mut();
                for &callee_u32 in adj.0.get(start..end).unwrap_or(&[]) {
                    let c = u32_idx(callee_u32);
                    if let Some(slot) = nflags.get_mut(c) {
                        slot.set(NodeFlags::LIVE_AFTER_INLINE);
                    }
                    if let Some(c_rep) = plan.rep_of.0.get(c).copied().flatten()
                        && let Some(slot) = nflags.get_mut(c_rep)
                    {
                        slot.set(NodeFlags::LIVE_AFTER_INLINE);
                    }
                }
            }
        }
        for u in 0..num_nodes {
            let Some(rep) = plan.rep_of.0.get(u).copied().flatten() else {
                continue;
            };
            let u_flags = nodes.flags().get(u).copied().unwrap_or(NodeFlags::EMPTY);
            let rep_flags = nodes.flags().get(rep).copied().unwrap_or(NodeFlags::EMPTY);
            if rep_flags.has(NodeFlags::DEFERRED | NodeFlags::DEFERRED_CACHED)
                && u_flags.has(NodeFlags::ROOT | NodeFlags::ADDR_TAKEN | NodeFlags::LIVE_AFTER_INLINE)
                && let Some(slot) = nodes.flags_mut().get_mut(rep)
            {
                slot.set(NodeFlags::LIVE_AFTER_INLINE);
            }
        }
    }

    // Phase D: Dead-strip unreferenced deferred helpers (ZERO machine-code emission!) and
    // materialize any deferred helpers that retained at least one surviving post-inline reference
    // (transitively) in ONE parallel emit pass.
    if !deferred_meta.0.is_empty() || !deferred_cached_nodes.is_empty() {
        let rep_needs_slice: &[bool] = dedup_plan
            .as_ref()
            .map_or(&[], |p| p.rep_has_dups.0.as_slice());
        let dedup_rep_slice: &[Option<usize>] = dedup_plan
            .as_ref()
            .map_or(&[], |p| p.rep_of.0.as_slice());
        finish_deferred_emit_phase(
            num_nodes,
            eligible_rows,
            &mut *nodes,
            &node_by_sym,
            node_lto_keys.0.as_slice(),
            adj_offsets.0.as_slice(),
            adj.0.as_slice(),
            &mut frontier.0,
            &mut deferred_meta.0,
            &mut deferred_cached_nodes,
            machine,
            tls_getter,
            tls_desc,
            walk_sym_index_ref,
            walk_func_decls_slice,
            lir_builder,
            runner,
            cache,
            &mut optimized_bodies,
            &mut total_inlined,
            &mut skipped_dead_emit,
            &mut pgo_log,
            &mut extra_walk,
            &mut out_rows,
            &mut rep_emit_records.0,
            rep_needs_slice,
            dedup_rep_slice,
            &mut times,
            shared,
            alloc,
        )?;
    }

    // Materialize all pre-emit LIR deduped duplicates deterministically from their representatives.
    if let Some(ref plan) = dedup_plan
        && plan.folded_count > 0
    {
        materialize_dedup_duplicates(
            num_nodes,
            eligible_rows,
            &mut *nodes,
            node_lto_keys.0.as_slice(),
            plan,
            &rep_emit_records.0,
            &mut optimized_bodies,
            &mut skipped_dead_emit,
            &mut total_inlined,
            &mut pgo_log,
            &mut out_rows,
            &mut times,
            progress,
            cache,
            shared,
            alloc,
        );
    }

    // Verify hard invariant: every LIR-only row in `eligible_rows` MUST have produced either
    // emitted opt machine code (`EMITTED`) or a provably dead-stripped skip (`DEAD_STRIPPED`).
    for (&flags, &sym) in nodes.flags().iter().zip(nodes.symbols().iter()) {
        if flags.has(NodeFlags::LIR_ONLY)
            && !flags.has(NodeFlags::EMITTED)
            && !flags.has(NodeFlags::DEAD_STRIPPED)
        {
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
        skipped_dead_emit,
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
    use blaze_tier::record::{BasicDeclares, Emitted, Reloc, declare, encode, seal};
    use blaze_lir::{
        Builder, Full,
        builder::{Param, Variadic},
        func::Conv,
        inline::InlinePolicy,
    };
    use blaze_tier::Os as TierOs;
    use blaze_lir::lto::{SequentialLtoRunner, lto_optimize_module_par};
    use blaze_lir::simplify::SimplifyError;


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
        assert_eq!(sh.escape_mask, u64::MAX);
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

        let escape_mask = 0x0000_0000_0000_000Au64;
        let enc = encode_lto_scc_optimized(
            clob,
            3,
            heat,
            100,
            escape_mask,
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
        assert_eq!(view.escape_mask, escape_mask);
        assert!(view.eligible && view.can_receive_caller_bonus && !view.is_hot_leaf && view.has_own_heat && view.has_inline_body);
        assert_eq!(view.record, b"sealed-code-rec");

        // 3. InlineOnly round-trip preserves the emit profile, escape mask, and inline body.
        for profile in [EmitProfile::Fast, EmitProfile::MidOpt, EmitProfile::Opt] {
            let inline_only = encode_lto_scc_inline_only(clob, 1, heat, 77, 0x05, profile, &ib, shared)
                .expect("encode InlineOnly");
            let io_view = decode_lto_scc_header(inline_only.as_slice()).expect("decode InlineOnly");
            assert_eq!(io_view.status, CachedLtoStatus::InlineOnly);
            assert_eq!(io_view.deferred_emit_profile, Some(profile));
            assert_eq!(io_view.clobbers, clob);
            assert_eq!(io_view.inlined_bodies, 1);
            assert_eq!(io_view.pgo_body_weight, 77);
            assert_eq!(io_view.escape_mask, 0x05);
            assert!(io_view.has_inline_body && io_view.inline_body_bytes.is_some());
            assert!(decode_lto_scc_header(&inline_only[..inline_only.len() - 1]).is_none());
        }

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

        let mut rec = Emitted::new_in(alloc);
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
        for (at, target) in [(0u32, t_call), (12, t_tail), (24, t_addr)] {
            rec.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::GotPage21, target, addend: 0 });
            rec.relocs.push(Reloc { at: at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target, addend: 0 });
        }
        declare(&mut rec, &BasicDeclares).expect("declare");
        let sealed = seal(rec).expect("seal");
        let mut bytes: AVec<'_, u8> = Vec::new_in(alloc);
        encode(&sealed, &mut bytes);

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
                    escape_mask: u64::MAX,
                    scc: node_scc[i],
                    remaining_callers: 0,
                    flags,
                });
            }
            tbl
        };
        let mut base_opts = ExportLtoOpts::for_export_full(blaze_emit::Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs });
        base_opts.machine = arm64_machine();
        let prod = Some(LtoProducerId::for_tests(b"scc-key-base"));

        let base_nodes = make_nodes(base_lir, has_ext_ref);
        let k0 = compute_scc_lto_keys(&base_nodes, &adj_offsets, &adj, &sccs, prod, &base_opts, None, None, 100, alloc);
        assert!(k0.0.iter().all(Option::is_some));

        // 1. Editing callee(1)'s LIR invalidates callee(1) AND caller(0), NOT unrelated(2)!
        let mut edited_callee = base_lir;
        edited_callee[1] = Some([0xFF; 32]);
        let nodes_cal = make_nodes(edited_callee, has_ext_ref);
        let k_cal = compute_scc_lto_keys(&nodes_cal, &adj_offsets, &adj, &sccs, prod, &base_opts, None, None, 100, alloc);
        assert_ne!(k0.0[1], k_cal.0[1], "edited callee key must move");
        assert_ne!(k0.0[0], k_cal.0[0], "caller of edited callee must invalidate transitively");
        assert_eq!(k0.0[2], k_cal.0[2], "unrelated library function must stay cached!");

        // 2. Editing caller(0) alone leaves callee(1) and unrelated(2) cached!
        let mut edited_caller = base_lir;
        edited_caller[0] = Some([0xEE; 32]);
        let nodes_clr = make_nodes(edited_caller, has_ext_ref);
        let k_clr = compute_scc_lto_keys(&nodes_clr, &adj_offsets, &adj, &sccs, prod, &base_opts, None, None, 100, alloc);
        assert_ne!(k0.0[0], k_clr.0[0]);
        assert_eq!(k0.0[1], k_clr.0[1], "callee of edited caller must stay cached!");
        assert_eq!(k0.0[2], k_clr.0[2]);

        // 3. Changing inline policy or host machine features invalidates all keys.
        let mut opts_pol = base_opts;
        opts_pol.policy = InlinePolicy { cost_threshold: base_opts.policy.cost_threshold + 1, ..base_opts.policy };
        let k_pol = compute_scc_lto_keys(&base_nodes, &adj_offsets, &adj, &sccs, prod, &opts_pol, None, None, 100, alloc);
        assert_ne!(k0.0[0], k_pol.0[0]);
        assert_ne!(k0.0[1], k_pol.0[1]);

        let mut opts_mach = base_opts;
        opts_mach.machine.features ^= Machine::SME2;
        let k_mach = compute_scc_lto_keys(&base_nodes, &adj_offsets, &adj, &sccs, prod, &opts_mach, None, None, 100, alloc);
        assert_ne!(k0.0[0], k_mach.0[0]);

        // 4. Persisted PGO on callee(1) invalidates callee(1) + caller(0), NOT unrelated(2)!
        let pgo = PgoSiteTable::new_in(&[], &[BodyWeight { body: BodyId(syms[1].0), weight: 5000 }], 1, shared);
        let k_pgo = compute_scc_lto_keys(&base_nodes, &adj_offsets, &adj, &sccs, prod, &base_opts, None, Some(&pgo), 100, alloc);
        let k_lower_cutoff = compute_scc_lto_keys(&base_nodes, &adj_offsets, &adj, &sccs, prod, &base_opts, None, Some(&pgo), 48, alloc);
        assert_ne!(k_pgo.0[2], k_lower_cutoff.0[2], "effective cutoff must invalidate an SCC with unchanged local PGO");
        assert_ne!(k0.0[1], k_pgo.0[1]);
        assert_ne!(k0.0[0], k_pgo.0[0]);
        assert_eq!(k0.0[2], k_pgo.0[2], "unrelated fn must not be invalidated by another fn's PGO");

        // 5. Flipping Zero-ABI external-ref boundary on callee(1) invalidates callee(1) + caller(0), NOT unrelated(2)!
        let flipped_ext = [true, false, true];
        let nodes_abi = make_nodes(base_lir, flipped_ext);
        let k_abi = compute_scc_lto_keys(&nodes_abi, &adj_offsets, &adj, &sccs, prod, &base_opts, None, None, 100, alloc);
        assert_ne!(k0.0[1], k_abi.0[1], "ABI external-ref flip must invalidate callee SCC");
        assert_ne!(k0.0[0], k_abi.0[0], "caller SCC must invalidate when callee ABI changes");
        assert_eq!(k0.0[2], k_abi.0[2], "unrelated SCC must stay cached on callee ABI flip");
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
            let mut rec = Emitted::new_in(alloc);
            if let Some(c) = callee {
                let t = rec.target(CodeTarget { space: Space::Func, symbol: c });
                rec.code.extend_from_slice(&0x9000_0010u32.to_le_bytes());
                rec.code.extend_from_slice(&0xF940_0210u32.to_le_bytes());
                rec.code.extend_from_slice(&0xD63F_0200u32.to_le_bytes());
                rec.relocs.push(Reloc { at: 0, in_relro: false, kind: RelocKind::GotPage21, target: t, addend: 0 });
                rec.relocs.push(Reloc { at: 4, in_relro: false, kind: RelocKind::GotPageOff12, target: t, addend: 0 });
            }
            rec.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes());
            declare(&mut rec, &BasicDeclares).expect("declare");
            let sealed = seal(rec).expect("seal");
            let mut tmp = Vec::new_in(alloc);
            encode(&sealed, &mut tmp);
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
            built_rows: Guarded<'a, CapVec<usize>>,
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
                    with alloc = self.built_rows.1 {
                        self.built_rows.0.push(r);
                    }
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
            fn producer_digest(&self) -> Option<LtoProducerId> { Some(LtoProducerId::for_tests(b"inlines-cache")) }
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
        let mut opts = ExportLtoOpts::for_export_full(blaze_emit::Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs });
        opts.machine = arm64_machine();
        // Exercise full cross-crate ThinLTO inlining on straight-line bodies without persisted PGO.
        opts.tier_policy = AotTierPolicy::OptAll;

        // 1. Cold run: all 4 rows optimize; non-workspace `lib_outer` inlines `lib_leaf`!
        let mut mb1 = MockBuilder {
            sym_outer,
            sym_leaf,
            main_bump: 1,
            leaf_addend: 7,
            built_rows: guard(CapVec::new(), alloc),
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
            built_rows: guard(CapVec::new(), alloc),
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
        assert!(mb2.built_rows.0.is_empty(), "warm run must never invoke ExportLirBuilder");
        assert!(out2.rows.iter().all(|r| matches!(r, LtoRowResult::Cached { .. })), "warm hits must be zero-copy LtoRowResult::Cached");

        // 3. Edit ONLY ws_main: 3 library rows hit BLZOLT01, ONLY ws_main re-optimizes (reloading lib_outer's InlineBody from BLZOLT01)!
        cache.lir_keys.borrow_mut()[r_main] = Some([0xAA; 32]);
        let mut mb3 = MockBuilder {
            sym_outer,
            sym_leaf,
            main_bump: 42,
            leaf_addend: 7,
            built_rows: guard(CapVec::new(), alloc),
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
        assert_eq!(mb3.built_rows.0.as_slice(), &[r_main], "only ws_main should build LIR");
        let main_inlined_3 = row_inlined(out3.rows.as_slice(), r_main).expect("edited ws_main re-optimized");
        assert!(main_inlined_3 >= 1, "edited ws_main must still inline cached lib_outer via BLZOLT01 InlineBody reload!");

        // 4. Edit lib_leaf: lib_leaf + lib_outer + ws_main invalidate, lib_other stays cached!
        cache.lir_keys.borrow_mut()[r_leaf] = Some([0xBB; 32]);
        let mut mb4 = MockBuilder {
            sym_outer,
            sym_leaf,
            main_bump: 42,
            leaf_addend: 13,
            built_rows: guard(CapVec::new(), alloc),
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
            fn producer_digest(&self) -> Option<LtoProducerId> { Some(LtoProducerId::for_tests(b"force-emit-cache")) }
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

    struct EmptyBodies;
    impl Bodies for EmptyBodies {
        fn body(&self, _id: BodyId) -> Option<blaze_lir::View<'_>> { None }
        fn target(&self, _body: BodyId, _r: RefId) -> Option<Target> { None }
        fn datum(&self, _id: DatumId) -> Option<blaze_lir::body::Datum<'_>> { None }
        fn callee(&self, _body: BodyId, _r: RefId) -> Option<(BodyId, blaze_lir::View<'_>)> { None }
    }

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

    struct NoExportLtoCache;
    impl ExportLtoCache for NoExportLtoCache {}

    #[test]
    fn lpt_scc_and_emit_ordering_puts_heaviest_first_with_stable_tie_breaking_and_bit_identical_output() {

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
        let mut scc_ids = with alloc = alloc {
            guard(CapVec::<usize>::with_capacity(sccs.len()), alloc)
        };
        for s in 0..sccs.len() {
            with alloc = alloc {
                scc_ids.0.push(s);
            }
        }
        lpt_sort_missed_sccs(scc_ids.0.as_mut_slice(), &sccs, &adj_offsets);
        // Verify monotonically non-increasing `(out_degree, comp_len)` and ascending `scc_idx` on ties.
        for pair in scc_ids.0.as_slice().windows(2) {
            let (a, b) = (pair[0], pair[1]);
            let wa = scc_lpt_weight(a, &sccs, &adj_offsets);
            let wb = scc_lpt_weight(b, &sccs, &adj_offsets);
            assert!(
                wa > wb || (wa == wb && a < b),
                "LPT SCC order violated: scc {a} ({wa:?}) before scc {b} ({wb:?})"
            );
        }
        // Heaviest SCC must be the 2-node SCC (out_deg=2, comp_len=2) ahead of node 0 (out_deg=2, comp_len=1).
        let first_w = scc_lpt_weight(scc_ids.0[0], &sccs, &adj_offsets);
        assert_eq!(first_w, (2, 2), "heaviest SCC (out_deg=2, size=2) must come first");
        let second_w = scc_lpt_weight(scc_ids.0[1], &sccs, &adj_offsets);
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
        assert_eq!(order.0.as_slice(), &[2, 3, 1, 0], "LPT emit order must place giant first and break ties by ascending node_idx");

        // 3. End-to-end bit-identical determinism under reverse-execution `LtoRunner` vs `SequentialLtoRunner`.

        let mut walk = Walk::new_in(alloc);
        let r0 = walk.root::<()>((ItemKey(500), b"fn_small"), 16).unwrap();
        let r1 = walk.root::<()>((ItemKey(501), b"fn_mid_b"), 16).unwrap();
        let r2 = walk.root::<()>((ItemKey(502), b"fn_giant"), 16).unwrap();
        let r3 = walk.root::<()>((ItemKey(503), b"fn_mid_a"), 16).unwrap();
        let rows = [r0, r1, r2, r3];


        let mut opts = ExportLtoOpts::for_export_full(blaze_emit::Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs });
        opts.machine = arm64_machine();
        let mut b_seq = ChainBuilder { add_counts, build_chain: &build_chain_func };
        let mut b_rev = ChainBuilder { add_counts, build_chain: &build_chain_func };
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
                escape_mask: u64::MAX,
                scc: node_scc[i],
                remaining_callers: 0,
                flags,
            });
        }
        let prod = Some(LtoProducerId::for_tests(b"tier-policy-keys"));
        let mut opts_pgo_gated =
            ExportLtoOpts::for_export_full(blaze_emit::Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs });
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

        let mut opts_opt_all_no_pgo = opts_pgo_gated;
        opts_opt_all_no_pgo.tier_policy = AotTierPolicy::PgoGated {
            min_pgo_weight: 100,
            promote_unprofiled_loops: true,
            without_pgo: NoPgoBehavior::OptAll,
        };

        let mut opts_opt_all_with_pgo = opts_opt_all;
        opts_opt_all_with_pgo.pgo_bytes = Some(&dummy_pgo);

        let k_gated = compute_scc_lto_keys(&nodes, &adj_offsets, &adj, &sccs, prod, &opts_pgo_gated, None, None, 100, alloc);
        let k_opt_all = compute_scc_lto_keys(&nodes, &adj_offsets, &adj, &sccs, prod, &opts_opt_all, None, None, 0, alloc);
        let k_opt_all_no_pgo = compute_scc_lto_keys(&nodes, &adj_offsets, &adj, &sccs, prod, &opts_opt_all_no_pgo, None, None, 0, alloc);
        let k_static_loops = compute_scc_lto_keys(&nodes, &adj_offsets, &adj, &sccs, prod, &opts_static_loops, None, None, 100, alloc);
        let k_fast_only = compute_scc_lto_keys(&nodes, &adj_offsets, &adj, &sccs, prod, &opts_fast_only, None, None, 100, alloc);
        let k_pgo_flag = compute_scc_lto_keys(&nodes, &adj_offsets, &adj, &sccs, prod, &opts_with_pgo_flag, None, None, 100, alloc);
        let k_pgo_thresh = compute_scc_lto_keys(&nodes, &adj_offsets, &adj, &sccs, prod, &opts_pgo_higher_thresh, None, None, 250, alloc);
        let k_pgo_no_loops = compute_scc_lto_keys(&nodes, &adj_offsets, &adj, &sccs, prod, &opts_pgo_no_unprof_loops, None, None, 100, alloc);
        let k_opt_all_pgo = compute_scc_lto_keys(&nodes, &adj_offsets, &adj, &sccs, prod, &opts_opt_all_with_pgo, None, None, 0, alloc);

        for idx in 0..2 {
            bstd::test::assert_eq!(
                k_gated.0[idx], k_static_loops.0[idx],
                "unprofiled pgo_gated_default defaults to NoPgoBehavior::StaticLoopsOnly and shares its SCC key"
            );
            bstd::test::assert_eq!(
                k_opt_all_no_pgo.0[idx], k_opt_all.0[idx],
                "explicit NoPgoBehavior::OptAll without PGO canonicalizes to OptAll and shares SCC keys"
            );
            bstd::test::assert_ne!(k_gated.0[idx], k_opt_all.0[idx], "default StaticLoopsOnly must isolate SCC key from OptAll (Rule 21)");
            bstd::test::assert_ne!(k_gated.0[idx], k_fast_only.0[idx], "NoPgoBehavior::FastOnly must isolate SCC key (Rule 21)");
            bstd::test::assert_ne!(k_static_loops.0[idx], k_fast_only.0[idx], "distinct NoPgoBehavior variants must isolate SCC key");
            bstd::test::assert_ne!(k_gated.0[idx], k_pgo_flag.0[idx], "pgo_bytes presence bit must isolate SCC key");
            bstd::test::assert_ne!(k_pgo_flag.0[idx], k_opt_all_pgo.0[idx], "PgoGated vs OptAll with PGO must isolate SCC key (Rule 21)");
            bstd::test::assert_ne!(k_pgo_flag.0[idx], k_pgo_thresh.0[idx], "min_pgo_weight change must invalidate SCC key");
            bstd::test::assert_ne!(k_pgo_flag.0[idx], k_pgo_no_loops.0[idx], "promote_unprofiled_loops change must invalidate SCC key");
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

        // 1. Direct unit checks on `classify_body_emit_profile`.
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
        // - Default (`NoPgoBehavior::StaticLoopsOnly`) keeps loop-free straight-line bodies
        //   (including loop-free `#[inline(always)]`) on `EmitProfile::Fast` while routing
        //   simple loops to `EmitProfile::MidOpt` and static hot cores to `EmitProfile::Opt`.
        // - Explicit `AotTierPolicy::OptAll` promotes EVERY non-`#[cold]`, non-`#[noreturn]` body
        //   to `EmitProfile::Opt`.
        // - Explicit `FastOnly` keeps even loops at `EmitProfile::Fast` without PGO.
        assert_eq!(classify_body_emit_profile(normal_fn.view(), default_gated, None, no_loop, 100), EmitProfile::Fast);
        assert_eq!(classify_body_emit_profile(normal_fn.view(), default_gated, None, with_loop, 100), EmitProfile::MidOpt);
        assert_eq!(classify_body_emit_profile(always_fn.view(), default_gated, None, no_loop, 100), EmitProfile::Fast);
        assert_eq!(classify_body_emit_profile(cold_fn.view(), default_gated, None, with_loop, 100), EmitProfile::Fast);
        assert_eq!(classify_body_emit_profile(noreturn_fn.view(), default_gated, None, with_loop, 100), EmitProfile::Fast);
        assert_eq!(classify_body_emit_profile(normal_fn.view(), static_loops_gated, None, no_loop, 100), EmitProfile::Fast);
        assert_eq!(classify_body_emit_profile(normal_fn.view(), static_loops_gated, None, with_loop, 100), EmitProfile::MidOpt);
        assert_eq!(classify_body_emit_profile(always_fn.view(), static_loops_gated, None, no_loop, 100), EmitProfile::Fast);
        assert_eq!(classify_body_emit_profile(normal_fn.view(), fast_only_gated, None, with_loop, 100), EmitProfile::Fast);

        // At the effective PGO cutoff, bodies enter `Opt`. Below it, executed simple loops
        // enter `MidOpt`, and zero-weight simple loops enter `MidOpt` when promotion is enabled.
        assert_eq!(classify_body_emit_profile(normal_fn.view(), default_gated, Some(100), no_loop, 100), EmitProfile::Opt);
        assert_eq!(classify_body_emit_profile(normal_fn.view(), default_gated, Some(99), no_loop, 100), EmitProfile::Fast);
        assert_eq!(classify_body_emit_profile(normal_fn.view(), default_gated, Some(99), with_loop, 100), EmitProfile::MidOpt);
        assert_eq!(classify_body_emit_profile(normal_fn.view(), default_gated, Some(0), with_loop, 100), EmitProfile::MidOpt);
        assert_eq!(classify_body_emit_profile(always_fn.view(), default_gated, Some(0), no_loop, 100), EmitProfile::Fast);
        assert_eq!(classify_body_emit_profile(normal_fn.view(), default_gated, Some(0), no_loop, 100), EmitProfile::Fast);
        assert_eq!(classify_body_emit_profile(normal_fn.view(), fast_only_gated, Some(0), with_loop, 100), EmitProfile::Fast);

        // `#[cold]` and `#[noreturn]` always stay `EmitProfile::Fast` even with PGO or `OptAll`.
        assert_eq!(classify_body_emit_profile(cold_fn.view(), default_gated, Some(1000), with_loop, 100), EmitProfile::Fast);
        assert_eq!(classify_body_emit_profile(noreturn_fn.view(), default_gated, Some(1000), with_loop, 100), EmitProfile::Fast);
        assert_eq!(classify_body_emit_profile(cold_fn.view(), AotTierPolicy::OptAll, Some(1000), with_loop, 0), EmitProfile::Fast);
        assert_eq!(classify_body_emit_profile(normal_fn.view(), AotTierPolicy::OptAll, None, no_loop, 0), EmitProfile::Opt);

        // Unannotated medium leaf (> COLD_LEAF_INLINE_POLICY.cost_threshold = 16) to verify that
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
        //    - Default without PGO (`NoPgoBehavior::StaticLoopsOnly`):
        //      * `loop_caller` enters `MidOpt` and inlines `medium_leaf`; `cold_tiny_caller` inlines
        //        tiny `small_leaf`; `cold_med_caller` skips `medium_leaf`.
        //    - Explicit `AotTierPolicy::OptAll` optimizes all callers and inlines both leaf sizes.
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
        let mut opts_pgo = ExportLtoOpts::for_export_full(blaze_emit::Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs });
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
        assert_eq!(out_pgo.times.hot_pgo_opt_bodies, 1, "strictly BPG1 PGO-hot body enters EmitProfile::Opt");
        assert_eq!(out_pgo.times.mid_opt_bodies, 1, "unprofiled loop body enters EmitProfile::MidOpt");
        assert_eq!(out_pgo.times.cold_fast_bodies, 4, "loop-free cold bodies stay EmitProfile::Fast");
        assert_eq!(out_pgo.times.direct_isel_hits, 4, "all 4 loop-free AArch64 cold bodies must hit DirectFastIselSink (Rule 23)");
        assert_eq!(out_pgo.times.direct_isel_unsupported, 0);
        assert_eq!(out_pgo.times.pre_emit_lir_dedup_folded, 0, "PGO-hot body must never fold with unprofiled body");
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

        // Case B: Zero-PGO (`pgo_bytes: None`) with default `AotTierPolicy::pgo_gated_default()`
        // (`NoPgoBehavior::StaticLoopsOnly`): the simple loop caller enters `MidOpt` and
        // inline `medium_leaf`, tiny straight-line callers inline `<=16`-inst `small_leaf` via
        // `ColdFast`, and loop-free straight-line callers calling `>16`-inst `medium_leaf` route
        // to `EmitProfile::Fast` (`inlined_bodies == 0`, Rule 23).
        let mut opts_no_pgo = ExportLtoOpts::for_export_full(blaze_emit::Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs });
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
        assert_eq!(out_no_pgo.times.hot_pgo_opt_bodies, 0, "unprofiled default StaticLoopsOnly must emit 0 HotPgoOpt bodies");
        assert_eq!(out_no_pgo.times.mid_opt_bodies, 1, "unprofiled loop caller must emit via MidOpt");
        assert_eq!(out_no_pgo.times.pre_emit_lir_dedup_folded, 1, "identical unprofiled hot_caller & cold_med_caller fold via pre-emit dedup");
        assert_eq!(out_no_pgo.times.cold_fast_bodies, 4, "4 unique ColdFast bodies emit after 1 pre-emit dedup fold");
        assert_eq!(out_no_pgo.times.direct_isel_hits, 4, "all 4 unique AArch64 ColdFast bodies must hit DirectFastIselSink (Rule 23)");
        assert_eq!(out_no_pgo.times.direct_isel_unsupported, 0);
        assert!(
            row_inlined(out_no_pgo.rows.as_slice(), r_loop).unwrap_or(0) >= 1,
            "zero-PGO default StaticLoopsOnly loop caller must promote and inline medium_leaf"
        );
        assert!(
            row_inlined(out_no_pgo.rows.as_slice(), r_cold_tiny).unwrap_or(0) >= 1,
            "zero-PGO default StaticLoopsOnly straight-line caller must inline tiny <=16-inst small_leaf"
        );
        bstd::test::assert_eq!(
            row_inlined(out_no_pgo.rows.as_slice(), r_cold_med),
            Some(0),
            "zero-PGO default StaticLoopsOnly loop-free caller must route to Fast and skip >16-inst medium_leaf (Rule 23)"
        );
        bstd::test::assert_eq!(
            row_inlined(out_no_pgo.rows.as_slice(), r_hot),
            Some(0),
            "zero-PGO default StaticLoopsOnly loop-free caller without PGO must route to Fast (Rule 23)"
        );

        // Case C: Explicit `--opt-all` (`AotTierPolicy::OptAll`) still promotes EVERY non-cold
        // caller (including straight-line `hot_caller` and `cold_med_caller`) to full ThinLTO +
        // `EmitProfile::Opt` and inlines `medium_leaf` (> 16 insts).
        let mut opts_opt_all_explicit = opts_no_pgo;
        opts_opt_all_explicit.tier_policy = AotTierPolicy::OptAll;
        let mut builder_c = TierBuilder {
            sym_small,
            sym_med,
            build_straight_caller: &build_straight_caller_fn,
            build_loop_caller: &build_loop_caller_fn,
            build_small_leaf: &build_straight_fn,
            build_med_leaf: &build_medium_leaf_fn,
        };
        let out_opt_all = optimize_export_all_par_with_calls(
            &walk,
            &rows,
            |_| true,
            |_| false,
            |_| true,
            direct_calls,
            &mut builder_c,
            opts_opt_all_explicit,
            shared,
            alloc,
            &SequentialLtoRunner,
            &no_cache,
        )
        .expect("explicit OptAll without PGO must succeed");
        bstd::test::assert_eq!(out_opt_all.optimized_bodies, 6);
        bstd::test::assert_eq!(out_opt_all.times.hot_pgo_opt_bodies, 5, "explicit OptAll emits all 5 unique bodies via EmitProfile::Opt");
        bstd::test::assert_eq!(out_opt_all.times.mid_opt_bodies, 0);
        bstd::test::assert_eq!(out_opt_all.times.cold_fast_bodies, 0);
        bstd::test::assert_eq!(out_opt_all.times.pre_emit_lir_dedup_folded, 1);
        assert!(
            row_inlined(out_opt_all.rows.as_slice(), r_loop).unwrap_or(0) >= 1,
            "explicit OptAll loop caller must inline medium_leaf"
        );
        assert!(
            row_inlined(out_opt_all.rows.as_slice(), r_cold_tiny).unwrap_or(0) >= 1,
            "explicit OptAll straight-line caller must inline small_leaf"
        );
        assert!(
            row_inlined(out_opt_all.rows.as_slice(), r_cold_med).unwrap_or(0) >= 1,
            "explicit OptAll straight-line caller must inline >16-inst medium_leaf"
        );
        assert!(
            row_inlined(out_opt_all.rows.as_slice(), r_hot).unwrap_or(0) >= 1,
            "explicit OptAll straight-line caller must inline >16-inst medium_leaf"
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
        let alloc = blaze_own::testing::heap().alloc();

        // Graph:
        //   chain: node 2 -> node 1 -> node 0 (each body_bytes_est = 2_000 -> leaf 0 has cp = ~6_256)
        //   heavy straggler leaf: node 3 (body_bytes_est = 20_000 -> beats chain!)
        //   tiny leaf: node 4 (body_bytes_est = 100 -> lowest priority!)
        let adj_offsets = [0u32, 0, 1, 2, 2, 2];
        let adj = [0u32, 1];
        let sccs = tarjan_sccs(5, &adj_offsets, &adj, alloc);
        let mut scc_of = [0usize; 5];
        for s in 0..sccs.len() {
            for &n in sccs.component(s) {
                scc_of[n as usize] = s;
            }
        }
        // Build reverse CSR scc_callers: scc(0) -> [scc(1)], scc(1) -> [scc(2)].
        let mut rev_offsets = [0usize; 6];
        let mut rev_edges = [0u32; 2];
        let mut degs = [0usize; 5];
        degs[scc_of[0]] = 1;
        degs[scc_of[1]] = 1;
        let mut acc = 0usize;
        for s in 0..5 {
            rev_offsets[s] = acc;
            acc += degs[s];
        }
        rev_offsets[5] = acc;
        rev_edges[rev_offsets[scc_of[0]]] = scc_of[1] as u32;
        rev_edges[rev_offsets[scc_of[1]]] = scc_of[2] as u32;

        let est = [2_000u64, 2_000, 2_000, 20_000, 100];
        let prios = compute_scc_lpt_critical_path_priorities(
            &sccs,
            &adj_offsets,
            &rev_offsets,
            &rev_edges,
            &est,
            alloc,
        );
        assert!(
            prios.0[scc_of[3]] > prios.0[scc_of[0]],
            "giant straggler leaf (20k) must outrank medium chain (6k)"
        );
        assert!(
            prios.0[scc_of[0]] > prios.0[scc_of[1]] && prios.0[scc_of[1]] > prios.0[scc_of[2]],
            "critical-path priority must accumulate parent weights bottom-up"
        );
        assert!(
            prios.0[scc_of[0]] > prios.0[scc_of[4]],
            "deep chain must outrank tiny isolated leaf"
        );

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
            0x03,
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
        assert_eq!(decoded.escape_mask, 0x03);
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
            producer: LtoProducerId,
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
            fn producer_digest(&self) -> Option<LtoProducerId> {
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
            producer: LtoProducerId::for_tests(b"strict-two-tree-3076"),
            row_lir_keys: row_lir_keys1,
            row_lir_bytes: row_lir_bytes1,
            hide_key: RefCell::new(None),
            records: RefCell::new(Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: Some(16) })),
            two_values: RefCell::new(None),
            shared,
        };

        let mut opts = ExportLtoOpts::for_export_full(blaze_emit::Isa { arch: Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs });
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
            producer: LtoProducerId::for_tests(b"strict-two-tree-3076"),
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
                    escape_mask: u64::MAX,
                    scc: 0,
                    remaining_callers: 0,
                    flags: f,
                },
            );
            let sccs = tarjan_sccs(1, &[0, 0], &[], alloc);
            let pgo_empty = PgoSiteTable::new_in(&[], &[], 1, shared);
            let ind = IndirectSiteEntry::monomorphic(BodyId(sym_c.0), 1, BodyId(sym_leaf.0), 100, 100);
            let pgo_ind = PgoSiteTable::new_with_indirect_in(&[], &[], &[ind], 1, shared);
            let prod_ind = Some(LtoProducerId::for_tests(b"indirect-pgo-key"));
            let k_no_ind = compute_scc_lto_keys(&nodes, &[0, 0], &[], &sccs, prod_ind, &opts, None, Some(&pgo_empty), 0, alloc);
            let k_with_ind = compute_scc_lto_keys(&nodes, &[0, 0], &[], &sccs, prod_ind, &opts, None, Some(&pgo_ind), 0, alloc);
            assert_ne!(k_no_ind.0[0], k_with_ind.0[0], "persisted PGO indirect-site entries must move BLZOLT01 key (Rule 21)");
        });
    }

    #[test]
    fn dead_strip_skips_fully_inlined_non_root_callees_and_preserves_addr_taken_and_live_callees() {
        use core::cell::RefCell;
        use core::sync::atomic::{AtomicUsize, Ordering};
        use blaze_lir::lto::SequentialLtoRunner;

        let shared = blaze_own::testing::heap().shared();
        let alloc = blaze_own::testing::heap().alloc();

        // Graph:
        //   r_main (ROOT): calls r_inlined_helper (tiny, completely inlined away!),
        //                  calls r_live_callee (`#[inline(never)]`, NOT inlined -> must emit!),
        //                  and takes FuncAddr(r_addr_taken) (not in `adj` -> ADDR_TAKEN -> must emit!).
        let mut walk = Walk::new_in(alloc);
        let r_main = walk.root::<()>((ItemKey(9500), b"dead_strip_main"), 16).unwrap();
        let r_helper = walk.root_from::<()>(r_main, (ItemKey(9501), b"dead_strip_helper"), 16).unwrap();
        let r_live = walk.root_from::<()>(r_main, (ItemKey(9502), b"dead_strip_live_callee"), 16).unwrap();
        let r_addr = walk.root_from::<()>(r_main, (ItemKey(9503), b"dead_strip_addr_taken"), 16).unwrap();
        let rows = [r_main, r_helper, r_live, r_addr];

        let sym_helper = walk.symbol(r_helper);
        let sym_live = walk.symbol(r_live);
        let sym_addr = walk.symbol(r_addr);

        let build_leaf = |addend: u128, attrs: FnAttrs| -> BuiltLir<SharedAlloc<'static>> {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            b.set_attrs(attrs);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let k = b.iconst(Ty::I64, addend);
            let y = b.binary(Op::Add, Flags::NONE, x, k);
            b.ret(&[y]);
            BuiltLir {
                func: b.finish_checked().expect("leaf"),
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

        let build_main = || -> (BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>) {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let f_helper = b.reference(RefKind::Func, 0);
            let f_live = b.reference(RefKind::Func, 1);
            let f_addr = b.reference(RefKind::Func, 2);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let a = b.call(Flags::NONE, f_helper, sig, &[x]);
            let c = b.call(Flags::NONE, f_live, sig, &[a]);
            let fp = b.func_addr(f_addr);
            let fp_int = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, fp);
            let out = b.binary(Op::Add, Flags::NONE, c, fp_int);
            b.ret(&[out]);
            let mut funcs = Vec::new_in(shared);
            funcs.push(BuiltCallee::Symbol(sym_helper));
            funcs.push(BuiltCallee::Symbol(sym_live));
            funcs.push(BuiltCallee::Symbol(sym_addr));
            let mut decls = Vec::new_in(shared);
            for (k, name) in [
                (ItemKey(9501), b"dead_strip_helper".as_slice()),
                (ItemKey(9502), b"dead_strip_live_callee".as_slice()),
                (ItemKey(9503), b"dead_strip_addr_taken".as_slice()),
            ] {
                let mut v = Vec::with_capacity_in(name.len(), shared);
                v.extend_from_slice(name);
                decls.push((k, v));
            }
            (
                BuiltLir {
                    func: b.finish_checked().expect("main"),
                    funcs,
                    statics: Vec::new_in(shared),
                    c_statics: Vec::new_in(shared),
                    vtables: Vec::new_in(shared),
                    vtable_data: Vec::new_in(shared),
                    tls: Vec::new_in(shared),
                    traps: Vec::new_in(shared),
                    c_text: Vec::new_in(shared),
                },
                decls,
            )
        };

        let (main_lir, main_decls) = build_main();
        let lir_payloads = [
            encode_built_lir(&main_lir, main_decls.as_slice(), shared).expect("encode main"),
            encode_built_lir(&build_leaf(3, FnAttrs(0)), &[], shared).expect("encode helper"),
            encode_built_lir(&build_leaf(5, FnAttrs(0).with_inline(Inline::Never)), &[], shared).expect("encode live"),
            encode_built_lir(&build_leaf(7, FnAttrs(0)), &[], shared).expect("encode addr"),
        ];
        let lir_keys = [[0xD1; 32], [0xD2; 32], [0xD3; 32], [0xD4; 32]];

        struct SyncSnapshotMock {
            records: Map<[u8; 32], Vec<u8, SharedAlloc<'static>>, FixedState, SharedAlloc<'static>>,
            hits: AtomicUsize,
            began: std::time::Instant,
        }
        impl super::super::ExportLtoSyncReader for SyncSnapshotMock {
            fn now_ns(&self) -> u64 {
                u64::try_from(self.began.elapsed().as_nanos()).unwrap_or(u64::MAX)
            }

            fn get_slice_with(&self, key: [u8; 32], on_hit: &mut dyn FnMut(&[u8])) -> bool {
                if let Some(v) = self.records.get(&key) {
                    self.hits.fetch_add(1, Ordering::Relaxed);
                    on_hit(v.as_slice());
                    true
                } else {
                    false
                }
            }
        }
        struct SyncMemCache {
            lir_keys: [[u8; 32]; 4],
            snap: SyncSnapshotMock,
            puts: RefCell<Map<[u8; 32], Vec<u8, SharedAlloc<'static>>, FixedState, SharedAlloc<'static>>>,
            put_batches: AtomicUsize,
            shared: SharedAlloc<'static>,
        }
        impl ExportLtoCache for SyncMemCache {
            fn producer_digest(&self) -> Option<LtoProducerId> { Some(LtoProducerId::for_tests(b"dead-strip-cache")) }
            fn lir_key(&self, row: usize, _machine: Machine) -> Option<[u8; 32]> { self.lir_keys.get(row).copied() }
            fn sync_reader(&self) -> Option<&dyn super::super::ExportLtoSyncReader> { Some(&self.snap) }
            fn now_ns(&self) -> u64 {
                super::super::ExportLtoSyncReader::now_ns(&self.snap)
            }
            fn get_slice_with(&self, key: [u8; 32], on_hit: &mut dyn FnMut(&[u8])) -> Option<bool> {
                if let Some(v) = self.puts.borrow().get(&key) {
                    on_hit(v.as_slice());
                    return Some(true);
                }
                if let Some(v) = self.snap.records.get(&key) {
                    on_hit(v.as_slice());
                    return Some(true);
                }
                Some(false)
            }
            fn put(&self, key: [u8; 32], bytes: &[u8]) {
                let mut v = Vec::with_capacity_in(bytes.len(), self.shared);
                v.extend_from_slice(bytes);
                self.puts.borrow_mut().insert(key, v);
            }
            fn put_batch(&self, items: &[(bool, [u8; 32], &[u8])]) {
                self.put_batches.fetch_add(1, Ordering::Relaxed);
                for &(_, k, b) in items {
                    self.put(k, b);
                }
            }
        }

        let mut initial_records = Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: Some(16) });
        for (k, bytes) in lir_keys.iter().zip(lir_payloads.into_iter()) {
            initial_records.insert(*k, bytes);
        }
        let cache1 = SyncMemCache {
            lir_keys,
            snap: SyncSnapshotMock {
                records: initial_records,
                hits: AtomicUsize::new(0),
                began: std::time::Instant::now(),
            },
            puts: RefCell::new(Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: Some(16) })),
            put_batches: AtomicUsize::new(0),
            shared,
        };

        struct UnusedBuilder;
        impl ExportLirBuilder for UnusedBuilder {
            fn build_lir_batch(
                &mut self,
                _rows: &[usize],
                _machine: Machine,
                _shared: SharedAlloc<'static>,
                _alloc: Alloc<'_>,
            ) -> Result<Vec<(BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>), SharedAlloc<'static>>, ExportLtoError> {
                panic!("all BLZLIR02 payloads are cached in SyncSnapshotMock");
            }
            fn prepare_routines(&self) -> Result<Option<BoundRef<'_>>, CodeRecordError> { Ok(None) }
        }
        let mut builder = UnusedBuilder;
        let mut opts = ExportLtoOpts::for_export_full(blaze_emit::Isa { arch: Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs });
        opts.machine = arm64_machine();
        opts.tier_policy = AotTierPolicy::OptAll;

        let direct_calls = |row: usize, node_by_sym: &SymIndexMap, out: &mut AVec<'_, u32>| {
            out.clear();
            if row == r_main {
                for sym in [sym_helper, sym_live] {
                    if let Some(&u) = node_by_sym.get(&sym.0)
                        && let Ok(u32_id) = u32::try_from(u)
                    {
                        out.push(u32_id);
                    }
                }
            }
        };

        // Cold run: r_helper is inlined completely into r_main and dead-stripped before emit!
        let out1 = optimize_export_all_par_with_calls(
            &walk,
            &rows,
            |r| r == r_main,
            |_| false,
            |_| true,
            direct_calls,
            &mut builder,
            opts,
            shared,
            alloc,
            &SequentialLtoRunner,
            &cache1,
        )
        .expect("cold dead-strip run");
        bstd::test::assert_eq!(out1.skipped_dead_emit, 1, "fully-inlined non-root helper MUST be dead-stripped (Rule 23)");
        bstd::test::assert_eq!(out1.optimized_bodies, 3, "main, live callee, and addr-taken callee must emit");
        assert!(cache1.snap.hits.load(Ordering::Relaxed) >= 4, "parallel sync_reader must serve BLZLIR02 reads");
        assert!(cache1.put_batches.load(Ordering::Relaxed) >= 1, "BLZOLT01 writes must flow through put_batch");
        assert!(
            out1.rows.iter().any(|r| matches!(r, LtoRowResult::DeadStripped { row, .. } if *row == r_helper)),
            "r_helper must produce LtoRowResult::DeadStripped"
        );
        assert!(
            out1.rows.iter().any(|r| matches!(r, LtoRowResult::Cached { row, .. } if *row == r_live)),
            "un-inlined r_live must still emit a CodeRecord"
        );
        assert!(
            out1.rows.iter().any(|r| matches!(r, LtoRowResult::Cached { row, .. } if *row == r_addr)),
            "FuncAddr-referenced r_addr must still emit a CodeRecord"
        );

        // Warm run: merge puts into snapshot; r_helper hits InlineOnly and stays DeadStripped with 0 LIR reads!
        let mut warm_records = cache1.snap.records;
        for (k, v) in cache1.puts.into_inner().into_iter() {
            warm_records.insert(k, v);
        }
        let cache2 = SyncMemCache {
            lir_keys,
            snap: SyncSnapshotMock {
                records: warm_records,
                hits: AtomicUsize::new(0),
                began: std::time::Instant::now(),
            },
            puts: RefCell::new(Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: Some(16) })),
            put_batches: AtomicUsize::new(0),
            shared,
        };
        let out2 = optimize_export_all_par_with_calls(
            &walk,
            &rows,
            |r| r == r_main,
            |_| false,
            |_| true,
            direct_calls,
            &mut builder,
            opts,
            shared,
            alloc,
            &SequentialLtoRunner,
            &cache2,
        )
        .expect("warm dead-strip run");
        bstd::test::assert_eq!(out2.skipped_dead_emit, 1, "warm run must keep r_helper dead-stripped via InlineOnly cache");
        bstd::test::assert_eq!(out2.times.lir_hits, 0, "warm run must not decode any BLZLIR02");
        bstd::test::assert_eq!(out2.times.emit_misses, 0, "warm run must not re-emit any function");
        assert!(
            out2.rows.iter().any(|r| matches!(r, LtoRowResult::DeadStripped { row, .. } if *row == r_helper)),
            "warm run must return LtoRowResult::DeadStripped for r_helper"
        );
    }

    #[test]
    fn export_lto_propagates_bottom_up_escape_mask_through_blzolt01_and_promotes_rust_alloc() {
        use core::cell::RefCell;
        use blaze_lir::lto::SequentialLtoRunner;

        let shared = blaze_own::testing::heap().shared();
        let alloc = blaze_own::testing::heap().alloc();
        let never_inline = FnAttrs(0).with_inline(Inline::Never);

        // Call graph:
        //   r_good (ROOT) -> r_mid (#[inline(never)]) -> r_leaf (#[inline(never)], non-escaping)
        //   r_bad  (ROOT) -> r_leak (#[inline(never)], stores p to sink -> escaping planted control!)
        let mut walk = Walk::new_in(alloc);
        let r_good = walk.root::<()>((ItemKey(9700), b"esc_caller_good"), 16).unwrap();
        let r_bad = walk.root::<()>((ItemKey(9701), b"esc_caller_bad"), 16).unwrap();
        let r_mid = walk.root_from::<()>(r_good, (ItemKey(9702), b"esc_mid_read"), 16).unwrap();
        let r_leaf = walk.root_from::<()>(r_mid, (ItemKey(9703), b"esc_leaf_read"), 16).unwrap();
        let r_leak = walk.root_from::<()>(r_bad, (ItemKey(9704), b"esc_leak_ptr"), 16).unwrap();
        let rows = [r_good, r_bad, r_mid, r_leaf, r_leak];

        let sym_mid = walk.symbol(r_mid);
        let sym_leaf = walk.symbol(r_leaf);
        let sym_leak = walk.symbol(r_leak);

        let leaf_lir = {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            b.set_attrs(never_inline);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let p = b.param(Ty::PTR);
            let v = b.load(Ty::I64, Flags::NONE, p, 0, blaze_lir::builder::MemAttrs::aligned(3));
            b.ret(&[v]);
            BuiltLir {
                func: b.finish_checked().expect("leaf"),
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

        let (mid_lir, mid_decls) = {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            b.set_attrs(never_inline);
            let r_lf = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let p = b.param(Ty::PTR);
            let v = b.call(Flags::NONE, r_lf, sig, &[p]);
            b.ret(&[v]);
            let mut funcs = Vec::new_in(shared);
            funcs.push(BuiltCallee::Symbol(sym_leaf));
            let mut decls = Vec::new_in(shared);
            let mut name = Vec::new_in(shared);
            name.extend_from_slice(b"esc_leaf_read");
            decls.push((ItemKey(9703), name));
            (
                BuiltLir {
                    func: b.finish_checked().expect("mid"),
                    funcs,
                    statics: Vec::new_in(shared),
                    c_statics: Vec::new_in(shared),
                    vtables: Vec::new_in(shared),
                    vtable_data: Vec::new_in(shared),
                    tls: Vec::new_in(shared),
                    traps: Vec::new_in(shared),
                    c_text: Vec::new_in(shared),
                },
                decls,
            )
        };

        let leak_lir = {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            b.set_attrs(never_inline);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let p = b.param(Ty::PTR);
            let sink = b.param(Ty::PTR);
            b.store(Flags::NONE, p, sink, 0, blaze_lir::builder::MemAttrs::aligned(3));
            b.ret(&[]);
            BuiltLir {
                func: b.finish_checked().expect("leak"),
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

        let (good_lir, good_decls) = {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            let alloc_sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::PTR)],
            );
            let dealloc_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
            let mid_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let r_alloc = b.reference(RefKind::Func, 0);
            let r_dealloc = b.reference(RefKind::Func, 1);
            let r_m = b.reference(RefKind::Func, 2);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let sz = b.iconst(Ty::I64, 16);
            let al = b.iconst(Ty::I64, 8);
            let p = b.call(Flags::NONE, r_alloc, alloc_sig, &[sz, al]);
            b.store(Flags::NONE, x, p, 0, blaze_lir::builder::MemAttrs::aligned(3));
            let res = b.call(Flags::NONE, r_m, mid_sig, &[p]);
            let _ = b.call(Flags::NONE, r_dealloc, dealloc_sig, &[p]);
            b.ret(&[res]);
            let mut c_text = Vec::new_in(shared);
            c_text.extend_from_slice(b"__rust_alloc__rust_dealloc");
            let mut funcs = Vec::new_in(shared);
            funcs.push(BuiltCallee::C { start: 0, len: 12 });
            funcs.push(BuiltCallee::C { start: 12, len: 14 });
            funcs.push(BuiltCallee::Symbol(sym_mid));
            let mut decls = Vec::new_in(shared);
            let mut name = Vec::new_in(shared);
            name.extend_from_slice(b"esc_mid_read");
            decls.push((ItemKey(9702), name));
            (
                BuiltLir {
                    func: b.finish_checked().expect("good"),
                    funcs,
                    statics: Vec::new_in(shared),
                    c_statics: Vec::new_in(shared),
                    vtables: Vec::new_in(shared),
                    vtable_data: Vec::new_in(shared),
                    tls: Vec::new_in(shared),
                    traps: Vec::new_in(shared),
                    c_text,
                },
                decls,
            )
        };

        let (bad_lir, bad_decls) = {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::PTR)],
                &[Param::of(Ty::I64)],
            );
            let alloc_sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::PTR)],
            );
            let dealloc_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
            let leak_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            let r_alloc = b.reference(RefKind::Func, 0);
            let r_dealloc = b.reference(RefKind::Func, 1);
            let r_lk = b.reference(RefKind::Func, 2);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let sink = b.param(Ty::PTR);
            let sz = b.iconst(Ty::I64, 16);
            let al = b.iconst(Ty::I64, 8);
            let p = b.call(Flags::NONE, r_alloc, alloc_sig, &[sz, al]);
            b.store(Flags::NONE, x, p, 0, blaze_lir::builder::MemAttrs::aligned(3));
            let _ = b.call(Flags::NONE, r_lk, leak_sig, &[p, sink]);
            let _ = b.call(Flags::NONE, r_dealloc, dealloc_sig, &[p]);
            b.ret(&[x]);
            let mut c_text = Vec::new_in(shared);
            c_text.extend_from_slice(b"__rust_alloc__rust_dealloc");
            let mut funcs = Vec::new_in(shared);
            funcs.push(BuiltCallee::C { start: 0, len: 12 });
            funcs.push(BuiltCallee::C { start: 12, len: 14 });
            funcs.push(BuiltCallee::Symbol(sym_leak));
            let mut decls = Vec::new_in(shared);
            let mut name = Vec::new_in(shared);
            name.extend_from_slice(b"esc_leak_ptr");
            decls.push((ItemKey(9704), name));
            (
                BuiltLir {
                    func: b.finish_checked().expect("bad"),
                    funcs,
                    statics: Vec::new_in(shared),
                    c_statics: Vec::new_in(shared),
                    vtables: Vec::new_in(shared),
                    vtable_data: Vec::new_in(shared),
                    tls: Vec::new_in(shared),
                    traps: Vec::new_in(shared),
                    c_text,
                },
                decls,
            )
        };

        let lir_keys = [[0xE1; 32], [0xE2; 32], [0xE3; 32], [0xE4; 32], [0xE5; 32]];
        let lir_payloads = [
            encode_built_lir(&good_lir, good_decls.as_slice(), shared).expect("enc good"),
            encode_built_lir(&bad_lir, bad_decls.as_slice(), shared).expect("enc bad"),
            encode_built_lir(&mid_lir, mid_decls.as_slice(), shared).expect("enc mid"),
            encode_built_lir(&leaf_lir, &[], shared).expect("enc leaf"),
            encode_built_lir(&leak_lir, &[], shared).expect("enc leak"),
        ];

        struct EscCache {
            lir_keys: [[u8; 32]; 5],
            records: RefCell<Map<[u8; 32], Vec<u8, SharedAlloc<'static>>, FixedState, SharedAlloc<'static>>>,
            shared: SharedAlloc<'static>,
        }
        impl ExportLtoCache for EscCache {
            fn producer_digest(&self) -> Option<LtoProducerId> { Some(LtoProducerId::for_tests(b"par-dag-cache")) }
            fn lir_key(&self, row: usize, _machine: Machine) -> Option<[u8; 32]> { self.lir_keys.get(row).copied() }
            fn get_slice_with(&self, key: [u8; 32], on_hit: &mut dyn FnMut(&[u8])) -> Option<bool> {
                if let Some(v) = self.records.borrow().get(&key) {
                    on_hit(v.as_slice());
                    return Some(true);
                }
                Some(false)
            }
            fn put(&self, key: [u8; 32], bytes: &[u8]) {
                let mut v = Vec::with_capacity_in(bytes.len(), self.shared);
                v.extend_from_slice(bytes);
                self.records.borrow_mut().insert(key, v);
            }
        }

        let mut map = Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: Some(32) });
        for (k, p) in lir_keys.iter().zip(lir_payloads.into_iter()) {
            map.insert(*k, p);
        }
        let cache = EscCache { lir_keys, records: RefCell::new(map), shared };

        struct UnusedBuilder;
        impl ExportLirBuilder for UnusedBuilder {
            fn build_lir_batch(
                &mut self,
                _rows: &[usize],
                _machine: Machine,
                _shared: SharedAlloc<'static>,
                _alloc: Alloc<'_>,
            ) -> Result<Vec<(BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>), SharedAlloc<'static>>, ExportLtoError> {
                panic!("all BLZLIR02 payloads are pre-populated");
            }
            fn prepare_routines(&self) -> Result<Option<BoundRef<'_>>, CodeRecordError> { Ok(None) }
        }
        let mut builder = UnusedBuilder;
        let mut opts = ExportLtoOpts::for_export_full(blaze_emit::Isa { arch: Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs });
        opts.machine = arm64_machine();
        opts.tier_policy = AotTierPolicy::OptAll;

        let direct_calls = |row: usize, node_by_sym: &SymIndexMap, out: &mut AVec<'_, u32>| {
            out.clear();
            let target = if row == r_good {
                Some(sym_mid)
            } else if row == r_mid {
                Some(sym_leaf)
            } else if row == r_bad {
                Some(sym_leak)
            } else {
                None
            };
            if let Some(sym) = target
                && let Some(&u) = node_by_sym.get(&sym.0)
                && let Ok(u32_id) = u32::try_from(u)
            {
                out.push(u32_id);
            }
        };

        let out = optimize_export_all_par_with_calls(
            &walk,
            &rows,
            |r| r == r_good || r == r_bad,
            |_| false,
            |_| true,
            direct_calls,
            &mut builder,
            opts,
            shared,
            alloc,
            &SequentialLtoRunner,
            &cache,
        )
        .expect("escape export LTO run");

        let key_for = |target_row: usize| -> [u8; 32] {
            out.rows
                .iter()
                .find_map(|r| match r {
                    LtoRowResult::Cached { row, cache_key, .. } if *row == target_row => Some(*cache_key),
                    _ => None,
                })
                .expect("cached row key")
        };

        let recs = cache.records.borrow();
        let leaf_hdr = decode_lto_scc_header(recs.get(&key_for(r_leaf)).unwrap().as_slice()).unwrap();
        let mid_hdr = decode_lto_scc_header(recs.get(&key_for(r_mid)).unwrap().as_slice()).unwrap();
        let leak_hdr = decode_lto_scc_header(recs.get(&key_for(r_leak)).unwrap().as_slice()).unwrap();
        let good_hdr = decode_lto_scc_header(recs.get(&key_for(r_good)).unwrap().as_slice()).unwrap();
        let bad_hdr = decode_lto_scc_header(recs.get(&key_for(r_bad)).unwrap().as_slice()).unwrap();

        assert_eq!(leaf_hdr.escape_mask, 0, "leaf_read must persist escape_mask == 0");
        assert_eq!(mid_hdr.escape_mask, 0, "mid_read must inherit escape_mask == 0 bottom-up from leaf_read");
        assert_eq!(leak_hdr.escape_mask & 1, 1, "leak_ptr param 0 must persist escaping bit");

        // Good caller promoted `__rust_alloc` to local stack slot & elided `__rust_dealloc` -> 0 Outside calls!
        let good_code = read_bzcode10(good_hdr.record).expect("decode good bzcode10");
        let good_outside = (0..good_code.targets())
            .filter(|&i| good_code.target(i).space == Space::Outside)
            .count();
        assert_eq!(
            good_outside, 0,
            "good caller passing __rust_alloc to non-escaping mid_read must stack-promote & elide alloc/dealloc"
        );

        // Planted control: bad caller passes `__rust_alloc` to `leak_ptr` -> retains `__rust_alloc` + `__rust_dealloc`!
        let bad_code = read_bzcode10(bad_hdr.record).expect("decode bad bzcode10");
        let bad_outside = (0..bad_code.targets())
            .filter(|&i| bad_code.target(i).space == Space::Outside)
            .count();
        assert!(
            bad_outside >= 2,
            "escaping bad caller must keep __rust_alloc and __rust_dealloc Outside targets (got {bad_outside})"
        );
    }

    /// Rule-23 causal proof (1/3 + direct in-memory `BuiltLir` fast-path):
    /// In a synthetic DAG with 50 tiny SCCs + 1 giant straggler SCC placed at row 37,
    /// continuous Kahn LPT scheduling dispatches the heavy straggler **first**
    /// (`first_dispatched == heavy_scc`), while `InMemoryLirSlab` hands every `BuiltLir` directly
    /// to workers with **zero** `BLZLIR02` decode and **zero** `ExportLirBuilder` calls.
    #[test]
    fn sota_kahn_lpt_launches_heavy_straggler_first_with_in_memory_built_lir_zero_decode() {
        use blaze_lir::lto::DagReadyHeap;
        use core::cell::RefCell;

        let shared = blaze_own::testing::heap().shared();
        let alloc = blaze_own::testing::heap().alloc();

        let build_body = |adds: usize, seed: usize| -> BuiltLir<SharedAlloc<'static>> {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let mut v = b.param(Ty::I64);
            let one = b.iconst(Ty::I64, 1);
            for k in 0..adds {
                let s = b.binary(Op::Lshr, Flags::NONE, v, one);
                let c = b.iconst(Ty::I64, u128::try_from(k + 5 + seed).unwrap());
                let m = b.binary(Op::Add, Flags::NONE, s, c);
                v = b.binary(Op::Xor, Flags::NONE, v, m);
            }
            b.ret(&[v]);
            BuiltLir {
                func: b.finish_checked().expect("valid synthetic body"),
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

        const TOTAL: usize = 51;
        const HEAVY_ROW_IDX: usize = 37;
        let mut walk = Walk::new_in(alloc);
        let mut rows: AVec<'_, usize> = Vec::with_capacity_in(TOTAL, alloc);
        let mut slab = InMemoryLirSlab::with_rows_in(TOTAL, shared);
        for i in 0..TOTAL {
            let name = [
                b'k',
                b'a',
                b'h',
                b'n',
                b'_',
                b'0' + u8::try_from(i / 10).unwrap(),
                b'0' + u8::try_from(i % 10).unwrap(),
            ];
            let r = walk.root::<()>((ItemKey(10_000 + u128::try_from(i).unwrap()), &name), TOTAL).unwrap();
            rows.push(r);
            let adds = if i == HEAVY_ROW_IDX { 48 } else { 1 };
            slab.insert(r, build_body(adds, i), Vec::new_in(shared));
        }

        // Strict cache & builder that panic if ANY BLZLIR02 lookup or rebuild ever fires.
        struct ZeroDecodeCache;
        impl ExportLtoCache for ZeroDecodeCache {
            fn get(&self, _key: [u8; 32], _alloc: SharedAlloc<'static>) -> Option<Vec<u8, SharedAlloc<'static>>> {
                panic!("in-memory BuiltLir fast-path must never read BLZLIR02 from cache");
            }
            fn get_slice_with(&self, _key: [u8; 32], _on_hit: &mut dyn FnMut(&[u8])) -> Option<bool> {
                panic!("in-memory BuiltLir fast-path must never probe BLZLIR02 from cache");
            }
            fn unkeyed_lir(&self, _row: usize) -> Option<&[u8]> {
                panic!("in-memory BuiltLir fast-path must never decode unkeyed BLZLIR02");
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
            ) -> Result<Vec<(BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>), SharedAlloc<'static>>, ExportLtoError> {
                panic!("in-memory BuiltLir fast-path must never invoke ExportLirBuilder");
            }
            fn prepare_routines(&self) -> Result<Option<BoundRef<'_>>, CodeRecordError> { Ok(None) }
        }

        struct RecordingDagRunner {
            dispatched: RefCell<std::vec::Vec<usize>>,
        }
        impl LtoRunner for RecordingDagRunner {
            fn par_map<T: Send, F>(
                &self,
                count: usize,
                out_alloc: SharedAlloc<'static>,
                f: F,
            ) -> Result<Vec<T, SharedAlloc<'static>>, SimplifyError>
            where
                F: Fn(usize, Alloc<'_>) -> T + Sync,
            {
                SequentialLtoRunner.par_map(count, out_alloc, f)
            }

            fn par_dag<T: Send + Sync, F>(
                &self,
                node_count: usize,
                deps_count: &[u32],
                dependents_offsets: &[u32],
                dependents: &[u32],
                priorities: &[u64],
                out_alloc: SharedAlloc<'static>,
                f: F,
            ) -> Result<Vec<T, SharedAlloc<'static>>, SimplifyError>
            where
                F: Fn(usize, &dyn DagOutputs<T>, Alloc<'_>) -> T + Sync,
            {
                struct SliceOutputs<'a, T> {
                    slots: &'a [Option<T>],
                }
                impl<T: Sync> DagOutputs<T> for SliceOutputs<'_, T> {
                    fn get(&self, task_idx: usize) -> Option<&T> {
                        self.slots.get(task_idx).and_then(Option::as_ref)
                    }
                }
                let mut rem = Vec::with_capacity_in(node_count, out_alloc);
                rem.extend_from_slice(deps_count);
                let mut ready = DagReadyHeap::with_capacity_in(node_count, out_alloc);
                for (u, &deg) in deps_count.iter().enumerate() {
                    if deg == 0 {
                        ready.push(priorities[u], u32::try_from(u).unwrap());
                    }
                }
                let mut slots: Vec<Option<T>, SharedAlloc<'static>> = Vec::with_capacity_in(node_count, out_alloc);
                for _ in 0..node_count {
                    slots.push(None);
                }
                let scratch = out_alloc.local();
                while let Some((_, u_u32)) = ready.pop() {
                    let u = usize::try_from(u_u32).unwrap();
                    self.dispatched.borrow_mut().push(u);
                    let val = {
                        let view = SliceOutputs { slots: slots.as_slice() };
                        f(u, &view, scratch)
                    };
                    slots[u] = Some(val);
                    let s = usize::try_from(dependents_offsets[u]).unwrap();
                    let e = usize::try_from(dependents_offsets[u + 1]).unwrap();
                    for &v_u32 in &dependents[s..e] {
                        let v = usize::try_from(v_u32).unwrap();
                        rem[v] -= 1;
                        if rem[v] == 0 {
                            ready.push(priorities[v], v_u32);
                        }
                    }
                }
                let mut out = Vec::with_capacity_in(node_count, out_alloc);
                for s in slots {
                    out.push(s.expect("slot filled"));
                }
                Ok(out)
            }
        }

        let mut opts = ExportLtoOpts::for_export_full(blaze_emit::Isa { arch: Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs });
        opts.machine = arm64_machine();
        opts.tier_policy = AotTierPolicy::OptAll;
        opts.in_memory_lir = Some(&slab);

        let runner = RecordingDagRunner { dispatched: RefCell::new(std::vec::Vec::new()) };
        let mut builder = UnusedBuilder;
        let out = optimize_export_all_par_with_calls(
            &walk,
            rows.as_slice(),
            |_| true,
            |_| false,
            |_| true,
            |_, _, calls| calls.clear(),
            &mut builder,
            opts,
            shared,
            alloc,
            &runner,
            &ZeroDecodeCache,
        )
        .expect("LPT in-memory Kahn DAG must succeed");

        let dispatched = runner.dispatched.borrow();
        bstd::test::assert_eq!(dispatched.len(), TOTAL, "all 51 SCCs must run in one continuous par_dag");
        bstd::test::assert_eq!(
            dispatched[0],
            HEAVY_ROW_IDX,
            "LPT critical-path scheduler MUST dispatch heavy straggler SCC FIRST ahead of all 50 tiny SCCs"
        );
        bstd::test::assert_eq!(
            slab.hits(),
            TOTAL,
            "every single BuiltLir must flow through zero-decode InMemoryLirSlab handoff"
        );
        bstd::test::assert_eq!(out.optimized_bodies, TOTAL);
        bstd::test::assert_eq!(out.times.lir_hits, TOTAL);
        bstd::test::assert_eq!(out.times.lir_misses, 0);
    }

    /// Rule-23 causal proof (2/3 — ZERO batch barrier):
    /// In a DAG with `caller_a -> leaf_a` and an unrelated `sibling_b`:
    /// On a real 2-thread atomic-Kahn (`fetch_sub(1) == 1`) `par_dag` runner, `sibling_b` blocks
    /// until `caller_a` has ALREADY started; `caller_a` wakes immediately when `leaf_a` finishes
    /// WITHOUT waiting for `sibling_b`, proving zero batch barrier exists!
    #[test]
    fn sota_kahn_zero_batch_barrier_wakes_dependent_caller_immediately_while_sibling_in_flight() {
        use blaze_lir::lto::DagReadyHeap;
        use core::sync::atomic::{AtomicBool, AtomicU32, AtomicUsize, Ordering};

        let shared = blaze_own::testing::heap().shared();
        let alloc = blaze_own::testing::heap().alloc();

        let mut walk = Walk::new_in(alloc);
        let r_leaf_a = walk.root::<()>((ItemKey(11_001), b"kahn_nobarrier_leaf_a"), 16).unwrap();
        let r_caller_a = walk.root::<()>((ItemKey(11_002), b"kahn_nobarrier_caller_a"), 16).unwrap();
        let r_sibling_b = walk.root::<()>((ItemKey(11_003), b"kahn_nobarrier_sibling_b"), 16).unwrap();
        let rows = [r_leaf_a, r_caller_a, r_sibling_b];
        let sym_leaf_a = walk.symbol(r_leaf_a);

        let build_leaf = |k: u128| -> BuiltLir<SharedAlloc<'static>> {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let c = b.iconst(Ty::I64, k);
            let y = b.binary(Op::Add, Flags::NONE, x, c);
            b.ret(&[y]);
            BuiltLir {
                func: b.finish_checked().expect("leaf"),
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
        let build_caller = || -> BuiltLir<SharedAlloc<'static>> {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let ref_leaf = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let y = b.call(Flags::NONE, ref_leaf, sig, &[x]);
            b.ret(&[y]);
            let mut funcs = Vec::new_in(shared);
            funcs.push(BuiltCallee::Symbol(sym_leaf_a));
            BuiltLir {
                func: b.finish_checked().expect("caller"),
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

        let mut slab = InMemoryLirSlab::with_rows_in(3, shared);
        slab.insert(r_leaf_a, build_leaf(11), Vec::new_in(shared));
        slab.insert(r_caller_a, build_caller(), Vec::new_in(shared));
        slab.insert(r_sibling_b, build_leaf(22), Vec::new_in(shared));

        struct NoCache;
        impl ExportLtoCache for NoCache {}
        struct UnusedBuilder;
        impl ExportLirBuilder for UnusedBuilder {
            fn build_lir_batch(
                &mut self,
                _rows: &[usize],
                _machine: Machine,
                _shared: SharedAlloc<'static>,
                _alloc: Alloc<'_>,
            ) -> Result<Vec<(BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>), SharedAlloc<'static>>, ExportLtoError> {
                panic!("in-memory slab serves all rows");
            }
            fn prepare_routines(&self) -> Result<Option<BoundRef<'_>>, CodeRecordError> { Ok(None) }
        }

        // Real 2-thread atomic Kahn `par_dag` runner:
        // - `sibling_b` (task_idx == 2) spins waiting for `caller_a` (task_idx == 1) to start!
        // - If ANY batch barrier existed between `leaf_a` and `caller_a`, `caller_a` would NEVER
        //   start while `sibling_b` is in flight, causing `caller_started_before_sibling_done` to stay false!
        struct AtomicTwoThreadBarrierProbeRunner {
            caller_started: AtomicBool,
            caller_started_before_sibling_done: AtomicBool,
            atomic_wakes: AtomicUsize,
        }
        impl LtoRunner for AtomicTwoThreadBarrierProbeRunner {
            fn max_workers(&self) -> usize { 2 }
            fn par_map<T: Send, F>(
                &self,
                count: usize,
                out_alloc: SharedAlloc<'static>,
                f: F,
            ) -> Result<Vec<T, SharedAlloc<'static>>, SimplifyError>
            where
                F: Fn(usize, Alloc<'_>) -> T + Sync,
            {
                SequentialLtoRunner.par_map(count, out_alloc, f)
            }
            fn par_dag<T: Send + Sync, F>(
                &self,
                node_count: usize,
                deps_count: &[u32],
                dependents_offsets: &[u32],
                dependents: &[u32],
                priorities: &[u64],
                out_alloc: SharedAlloc<'static>,
                f: F,
            ) -> Result<Vec<T, SharedAlloc<'static>>, SimplifyError>
            where
                F: Fn(usize, &dyn DagOutputs<T>, Alloc<'_>) -> T + Sync,
            {
                struct PubOutputs<'a, T> {
                    slots: &'a [bstd::sync::PublishOnce<T>],
                }
                impl<T: Send + Sync> DagOutputs<T> for PubOutputs<'_, T> {
                    fn get(&self, task_idx: usize) -> Option<&T> {
                        self.slots.get(task_idx).and_then(bstd::sync::PublishOnce::get)
                    }
                }
                let mut rem: Vec<AtomicU32, SharedAlloc<'static>> = Vec::with_capacity_in(node_count, out_alloc);
                let mut ready_heap = DagReadyHeap::with_capacity_in(node_count, out_alloc);
                for (u, &deg) in deps_count.iter().enumerate() {
                    rem.push(AtomicU32::new(deg));
                    if deg == 0 {
                        ready_heap.push(priorities[u], u32::try_from(u).unwrap());
                    }
                }
                let mut slots: Vec<bstd::sync::PublishOnce<T>, SharedAlloc<'static>> =
                    Vec::with_capacity_in(node_count, out_alloc);
                for _ in 0..node_count {
                    slots.push(bstd::sync::PublishOnce::new());
                }
                let queue = bstd::sync::Lock::new("test: kahn ready", ready_heap);
                let done_count = AtomicUsize::new(0);
                let rem_ref = rem.as_slice();
                let slots_ref = slots.as_slice();
                let queue_ref = &queue;
                let done_ref = &done_count;
                let f_ref = &f;

                std::thread::scope(|scope| {
                    for _ in 0..2 {
                        scope.spawn(move || {
                            let view = PubOutputs { slots: slots_ref };
                            let scratch = out_alloc.local();
                            while done_ref.load(Ordering::Acquire) < node_count {
                                let popped = queue_ref.try_lock().and_then(|mut q| q.pop());
                                let Some((_, u_u32)) = popped else {
                                    std::thread::yield_now();
                                    continue;
                                };
                                let u = usize::try_from(u_u32).unwrap();
                                // Task 1 is `caller_a` (deps=1); task 2 is unrelated `sibling_b` (deps=0).
                                if deps_count[u] == 1 {
                                    self.caller_started.store(true, Ordering::Release);
                                } else if dependents_offsets[u] == dependents_offsets[u + 1] {
                                    // Unrelated leaf `sibling_b`: wait up to 30s for `caller_a` to start
                                    // (generous bound so first-call JIT of `leaf_a` under load never races;
                                    // if any batch barrier existed, `caller_a` could NEVER start here).
                                    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(30);
                                    while !self.caller_started.load(Ordering::Acquire)
                                        && std::time::Instant::now() < deadline
                                    {
                                        std::thread::sleep(std::time::Duration::from_millis(1));
                                    }
                                    if self.caller_started.load(Ordering::Acquire) {
                                        self.caller_started_before_sibling_done.store(true, Ordering::Release);
                                    }
                                }
                                let val = f_ref(u, &view, scratch);
                                let _ = slots_ref[u].set(val);
                                // Atomic Kahn forward-wake: `fetch_sub(1) == 1` immediately pushes caller!
                                let s = usize::try_from(dependents_offsets[u]).unwrap();
                                let e = usize::try_from(dependents_offsets[u + 1]).unwrap();
                                for &v_u32 in &dependents[s..e] {
                                    let v = usize::try_from(v_u32).unwrap();
                                    if rem_ref[v].fetch_sub(1, Ordering::AcqRel) == 1 {
                                        self.atomic_wakes.fetch_add(1, Ordering::Relaxed);
                                        loop {
                                            if let Some(mut q) = queue_ref.try_lock() {
                                                q.push(priorities[v], v_u32);
                                                break;
                                            }
                                            std::thread::yield_now();
                                        }
                                    }
                                }
                                done_ref.fetch_add(1, Ordering::Release);
                            }
                        });
                    }
                });

                let mut out = Vec::with_capacity_in(node_count, out_alloc);
                for slot in slots {
                    out.push(slot.into_inner().expect("slot published"));
                }
                Ok(out)
            }
        }

        let probe_runner = AtomicTwoThreadBarrierProbeRunner {
            caller_started: AtomicBool::new(false),
            caller_started_before_sibling_done: AtomicBool::new(false),
            atomic_wakes: AtomicUsize::new(0),
        };
        let mut opts = ExportLtoOpts::for_export_full(blaze_emit::Isa { arch: Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs });
        opts.machine = arm64_machine();
        opts.tier_policy = AotTierPolicy::OptAll;
        opts.in_memory_lir = Some(&slab);

        let mut builder = UnusedBuilder;
        let out = optimize_export_all_par_with_calls(
            &walk,
            &rows,
            |_| true,
            |_| false,
            |_| true,
            |row, node_by_sym, calls| {
                calls.clear();
                if row == r_caller_a
                    && let Some(&u) = node_by_sym.get(&sym_leaf_a.0)
                {
                    calls.push(u32::try_from(u).unwrap());
                }
            },
            &mut builder,
            opts,
            shared,
            alloc,
            &probe_runner,
            &NoCache,
        )
        .expect("zero-barrier 2-thread Kahn DAG must succeed");

        assert!(
            probe_runner.caller_started_before_sibling_done.load(Ordering::Acquire),
            "dependent caller_a MUST wake and start IMMEDIATELY when leaf_a finishes without waiting for unrelated sibling_b!"
        );
        bstd::test::assert_eq!(
            probe_runner.atomic_wakes.load(Ordering::Relaxed),
            1,
            "leaf_a completion must atomically wake caller_a via fetch_sub(1) == 1"
        );
        let caller_inlined = out
            .rows
            .iter()
            .find_map(|r| match r {
                LtoRowResult::Inline(b) if b.row == r_caller_a => Some(b.inlined_bodies),
                LtoRowResult::Cached { row, inlined_bodies, .. } if *row == r_caller_a => Some(*inlined_bodies),
                _ => None,
            })
            .expect("caller_a row");
        bstd::test::assert_eq!(caller_inlined, 1, "caller_a must inline leaf_a directly from DagOutputs");
    }

    /// Rule-23 causal proof (3/3 — bit-for-bit determinism `par == seq` AND `in_memory == BLZLIR02`):
    /// Across a multi-SCC DAG containing a 3-level chain, a 2-node mutually recursive SCC, a
    /// deferred dead-stripped helper, and unrelated leaves, parallel atomic Kahn `par_dag` (both
    /// via `BLZLIR02` decode and via `InMemoryLirSlab` direct handoff) produces 100% bit-for-bit
    /// identical `BLZOLT01` records, `rows`, `hot_symbols`, and `profile_digest` to sequential execution.
    #[test]
    fn sota_kahn_par_dag_bit_identical_to_sequential_and_in_memory_matches_blzlir02() {
        use blaze_lir::lto::DagReadyHeap;
        use core::cell::RefCell;
        use core::sync::atomic::{AtomicU32, AtomicUsize, Ordering};

        let shared = blaze_own::testing::heap().shared();
        let alloc = blaze_own::testing::heap().alloc();

        let mut walk = Walk::new_in(alloc);
        let r_root = walk.root::<()>((ItemKey(12_000), b"det_root"), 16).unwrap();
        let r_mid = walk.root::<()>((ItemKey(12_001), b"det_mid"), 16).unwrap();
        let r_leaf = walk.root::<()>((ItemKey(12_002), b"det_leaf"), 16).unwrap();
        let r_helper = walk.root_from::<()>(r_root, (ItemKey(12_003), b"det_dead_helper"), 16).unwrap();
        let r_rec_a = walk.root::<()>((ItemKey(12_004), b"det_rec_a"), 16).unwrap();
        let r_rec_b = walk.root::<()>((ItemKey(12_005), b"det_rec_b"), 16).unwrap();
        let rows = [r_root, r_mid, r_leaf, r_helper, r_rec_a, r_rec_b];

        let sym_mid = walk.symbol(r_mid);
        let sym_leaf = walk.symbol(r_leaf);
        let sym_helper = walk.symbol(r_helper);
        let sym_rec_a = walk.symbol(r_rec_a);
        let sym_rec_b = walk.symbol(r_rec_b);

        let build_leaf = |k: u128| -> BuiltLir<SharedAlloc<'static>> {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let c = b.iconst(Ty::I64, k);
            let y = b.binary(Op::Add, Flags::NONE, x, c);
            b.ret(&[y]);
            BuiltLir {
                func: b.finish_checked().expect("leaf"),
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
        let build_single_call = |target: Symbol, addend: u128| -> BuiltLir<SharedAlloc<'static>> {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let r = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let c = b.iconst(Ty::I64, addend);
            let x2 = b.binary(Op::Add, Flags::NONE, x, c);
            let y = b.call(Flags::NONE, r, sig, &[x2]);
            b.ret(&[y]);
            let mut funcs = Vec::new_in(shared);
            funcs.push(BuiltCallee::Symbol(target));
            BuiltLir {
                func: b.finish_checked().expect("single_call"),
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
        let build_root = || -> BuiltLir<SharedAlloc<'static>> {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let r_m = b.reference(RefKind::Func, 0);
            let r_h = b.reference(RefKind::Func, 1);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let a = b.call(Flags::NONE, r_m, sig, &[x]);
            let y = b.call(Flags::NONE, r_h, sig, &[a]);
            b.ret(&[y]);
            let mut funcs = Vec::new_in(shared);
            funcs.push(BuiltCallee::Symbol(sym_mid));
            funcs.push(BuiltCallee::Symbol(sym_helper));
            BuiltLir {
                func: b.finish_checked().expect("root"),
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
        let build_rec_member = |peer: Symbol, k: u128| -> BuiltLir<SharedAlloc<'static>> {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            b.set_attrs(FnAttrs(0).with_inline(Inline::Never));
            let r_p = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            let recurse = b.create_block(BlockKind::Normal);
            let base = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let zero = b.iconst(Ty::I64, 0);
            let cond = b.icmp(blaze_lir::IntCond::Eq, x, zero);
            b.br(Flags::NONE, cond, (base, &[]), (recurse, &[]));
            b.begin(base);
            let ck = b.iconst(Ty::I64, k);
            b.ret(&[ck]);
            b.begin(recurse);
            let one = b.iconst(Ty::I64, 1);
            let next = b.binary(Op::Sub, Flags::NONE, x, one);
            let res = b.call(Flags::NONE, r_p, sig, &[next]);
            b.ret(&[res]);
            let mut funcs = Vec::new_in(shared);
            funcs.push(BuiltCallee::Symbol(peer));
            BuiltLir {
                func: b.finish_checked().expect("rec_member"),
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

        let make_all_built = || -> [BuiltLir<SharedAlloc<'static>>; 6] {
            [
                build_root(),
                build_single_call(sym_leaf, 3),
                build_leaf(7),
                build_leaf(13),
                build_rec_member(sym_rec_b, 17),
                build_rec_member(sym_rec_a, 19),
            ]
        };
        let lir_keys = [[0xE0; 32], [0xE1; 32], [0xE2; 32], [0xE3; 32], [0xE4; 32], [0xE5; 32]];

        struct DetCache {
            lir_keys: [[u8; 32]; 6],
            lir_bytes: Vec<Vec<u8, SharedAlloc<'static>>, SharedAlloc<'static>>,
            lir_reads: AtomicUsize,
            puts: RefCell<Map<[u8; 32], Vec<u8, SharedAlloc<'static>>, FixedState, SharedAlloc<'static>>>,
            shared: SharedAlloc<'static>,
        }
        impl ExportLtoCache for DetCache {
            fn producer_digest(&self) -> Option<LtoProducerId> { Some(LtoProducerId::for_tests(b"par-dag-cache")) }
            fn lir_key(&self, row: usize, _machine: Machine) -> Option<[u8; 32]> { self.lir_keys.get(row).copied() }
            fn get_slice_with(&self, key: [u8; 32], on_hit: &mut dyn FnMut(&[u8])) -> Option<bool> {
                if let Some(v) = self.puts.borrow().get(&key) {
                    on_hit(v.as_slice());
                    return Some(true);
                }
                for (lk, bytes) in self.lir_keys.iter().zip(self.lir_bytes.iter()) {
                    if *lk == key {
                        self.lir_reads.fetch_add(1, Ordering::Relaxed);
                        on_hit(bytes.as_slice());
                        return Some(true);
                    }
                }
                Some(false)
            }
            fn put(&self, key: [u8; 32], bytes: &[u8]) {
                let mut v = Vec::with_capacity_in(bytes.len(), self.shared);
                v.extend_from_slice(bytes);
                self.puts.borrow_mut().insert(key, v);
            }
        }

        struct ParKahnRunner;
        impl LtoRunner for ParKahnRunner {
            fn max_workers(&self) -> usize { 2 }
            fn par_map<T: Send, F>(
                &self,
                count: usize,
                out_alloc: SharedAlloc<'static>,
                f: F,
            ) -> Result<Vec<T, SharedAlloc<'static>>, SimplifyError>
            where
                F: Fn(usize, Alloc<'_>) -> T + Sync,
            {
                SequentialLtoRunner.par_map(count, out_alloc, f)
            }
            fn par_dag<T: Send + Sync, F>(
                &self,
                node_count: usize,
                deps_count: &[u32],
                dependents_offsets: &[u32],
                dependents: &[u32],
                priorities: &[u64],
                out_alloc: SharedAlloc<'static>,
                f: F,
            ) -> Result<Vec<T, SharedAlloc<'static>>, SimplifyError>
            where
                F: Fn(usize, &dyn DagOutputs<T>, Alloc<'_>) -> T + Sync,
            {
                struct PubOutputs<'a, T> {
                    slots: &'a [bstd::sync::PublishOnce<T>],
                }
                impl<T: Send + Sync> DagOutputs<T> for PubOutputs<'_, T> {
                    fn get(&self, task_idx: usize) -> Option<&T> {
                        self.slots.get(task_idx).and_then(bstd::sync::PublishOnce::get)
                    }
                }
                let mut rem: Vec<AtomicU32, SharedAlloc<'static>> = Vec::with_capacity_in(node_count, out_alloc);
                let mut ready_heap = DagReadyHeap::with_capacity_in(node_count, out_alloc);
                for (u, &deg) in deps_count.iter().enumerate() {
                    rem.push(AtomicU32::new(deg));
                    if deg == 0 {
                        ready_heap.push(priorities[u], u32::try_from(u).unwrap());
                    }
                }
                let mut slots: Vec<bstd::sync::PublishOnce<T>, SharedAlloc<'static>> =
                    Vec::with_capacity_in(node_count, out_alloc);
                for _ in 0..node_count {
                    slots.push(bstd::sync::PublishOnce::new());
                }
                let queue = bstd::sync::Lock::new("test: par kahn ready", ready_heap);
                let done_count = AtomicUsize::new(0);
                let rem_ref = rem.as_slice();
                let slots_ref = slots.as_slice();
                let queue_ref = &queue;
                let done_ref = &done_count;
                let f_ref = &f;

                std::thread::scope(|scope| {
                    for _ in 0..2 {
                        scope.spawn(move || {
                            let view = PubOutputs { slots: slots_ref };
                            let scratch = out_alloc.local();
                            while done_ref.load(Ordering::Acquire) < node_count {
                                let popped = queue_ref.try_lock().and_then(|mut q| q.pop());
                                let Some((_, u_u32)) = popped else {
                                    std::thread::yield_now();
                                    continue;
                                };
                                let u = usize::try_from(u_u32).unwrap();
                                let val = f_ref(u, &view, scratch);
                                let _ = slots_ref[u].set(val);
                                let s = usize::try_from(dependents_offsets[u]).unwrap();
                                let e = usize::try_from(dependents_offsets[u + 1]).unwrap();
                                for &v_u32 in &dependents[s..e] {
                                    let v = usize::try_from(v_u32).unwrap();
                                    if rem_ref[v].fetch_sub(1, Ordering::AcqRel) == 1 {
                                        loop {
                                            if let Some(mut q) = queue_ref.try_lock() {
                                                q.push(priorities[v], v_u32);
                                                break;
                                            }
                                            std::thread::yield_now();
                                        }
                                    }
                                }
                                done_ref.fetch_add(1, Ordering::Release);
                            }
                        });
                    }
                });
                let mut out = Vec::with_capacity_in(node_count, out_alloc);
                for slot in slots {
                    out.push(slot.into_inner().expect("slot published"));
                }
                Ok(out)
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
            ) -> Result<Vec<(BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>), SharedAlloc<'static>>, ExportLtoError> {
                panic!("all LIRs provided by cache or slab");
            }
            fn prepare_routines(&self) -> Result<Option<BoundRef<'_>>, CodeRecordError> { Ok(None) }
        }

        let encode_all = || -> Vec<Vec<u8, SharedAlloc<'static>>, SharedAlloc<'static>> {
            let built = make_all_built();
            let mut v = Vec::with_capacity_in(6, shared);
            for b in built.iter() {
                v.push(encode_built_lir(b, &[], shared).expect("encode BLZLIR02"));
            }
            v
        };

        let direct_calls = |row: usize, node_by_sym: &SymIndexMap, calls: &mut AVec<'_, u32>| {
            calls.clear();
            let targets: &[Symbol] = if row == r_root {
                &[sym_mid, sym_helper]
            } else if row == r_mid {
                &[sym_leaf]
            } else if row == r_rec_a {
                &[sym_rec_b]
            } else if row == r_rec_b {
                &[sym_rec_a]
            } else {
                &[]
            };
            for sym in targets {
                if let Some(&u) = node_by_sym.get(&sym.0) {
                    calls.push(u32::try_from(u).unwrap());
                }
            }
        };

        let mut base_opts = ExportLtoOpts::for_export_full(blaze_emit::Isa { arch: Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs });
        base_opts.machine = arm64_machine();
        base_opts.tier_policy = AotTierPolicy::OptAll;

        // Run 1: Sequential + BLZLIR02 decode.
        let cache_seq = DetCache {
            lir_keys,
            lir_bytes: encode_all(),
            lir_reads: AtomicUsize::new(0),
            puts: RefCell::new(Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: Some(16) })),
            shared,
        };
        let mut builder = UnusedBuilder;
        let out_seq = optimize_export_all_par_with_calls(
            &walk,
            &rows,
            |r| r == r_root,
            |_| false,
            |_| true,
            direct_calls,
            &mut builder,
            base_opts,
            shared,
            alloc,
            &SequentialLtoRunner,
            &cache_seq,
        )
        .expect("seq run");

        // Run 2: 2-thread atomic Kahn par_dag + BLZLIR02 decode.
        let cache_par = DetCache {
            lir_keys,
            lir_bytes: encode_all(),
            lir_reads: AtomicUsize::new(0),
            puts: RefCell::new(Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: Some(16) })),
            shared,
        };
        let out_par = optimize_export_all_par_with_calls(
            &walk,
            &rows,
            |r| r == r_root,
            |_| false,
            |_| true,
            direct_calls,
            &mut builder,
            base_opts,
            shared,
            alloc,
            &ParKahnRunner,
            &cache_par,
        )
        .expect("par run");

        // Run 3: 2-thread atomic Kahn par_dag + InMemoryLirSlab (ZERO BLZLIR02 reads!).
        let mut slab = InMemoryLirSlab::with_rows_in(6, shared);
        for (row, built) in rows.iter().zip(make_all_built().into_iter()) {
            slab.insert(*row, built, Vec::new_in(shared));
        }
        let cache_mem = DetCache {
            lir_keys,
            lir_bytes: Vec::new_in(shared),
            lir_reads: AtomicUsize::new(0),
            puts: RefCell::new(Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: Some(16) })),
            shared,
        };
        let mut mem_opts = base_opts;
        mem_opts.in_memory_lir = Some(&slab);
        let out_mem = optimize_export_all_par_with_calls(
            &walk,
            &rows,
            |r| r == r_root,
            |_| false,
            |_| true,
            direct_calls,
            &mut builder,
            mem_opts,
            shared,
            alloc,
            &ParKahnRunner,
            &cache_mem,
        )
        .expect("in-memory par run");

        bstd::test::assert_eq!(slab.hits(), 6, "in-memory slab must serve all 6 bodies");
        bstd::test::assert_eq!(cache_mem.lir_reads.load(Ordering::Relaxed), 0, "in-memory run must decode 0 BLZLIR02 records");
        bstd::test::assert_eq!(out_seq.skipped_dead_emit, 1, "r_helper must be dead-stripped");

        let summarize_rows = |rows: &[LtoRowResult]| -> std::vec::Vec<(usize, [u8; 32], Option<[u8; 32]>, usize, bool)> {
            rows.iter()
                .map(|r| match r {
                    LtoRowResult::Cached { row, symbol, cache_key, inlined_bodies } => {
                        (*row, symbol.0, Some(*cache_key), *inlined_bodies, false)
                    }
                    LtoRowResult::DeadStripped { row, symbol } => (*row, symbol.0, None, 0, true),
                    LtoRowResult::Inline(b) => (b.row, b.symbol.0, None, b.inlined_bodies, false),
                })
                .collect()
        };

        for (label, other, other_puts) in [
            ("par_dag_blzlir02", &out_par, cache_par.puts.borrow()),
            ("par_dag_in_memory", &out_mem, cache_mem.puts.borrow()),
        ] {
            bstd::test::assert_eq!(other.optimized_bodies, out_seq.optimized_bodies, "{label}: optimized_bodies");
            bstd::test::assert_eq!(other.skipped_dead_emit, out_seq.skipped_dead_emit, "{label}: skipped_dead_emit");
            bstd::test::assert_eq!(other.total_inlined, out_seq.total_inlined, "{label}: total_inlined");
            bstd::test::assert_eq!(other.hot_symbols.as_slice(), out_seq.hot_symbols.as_slice(), "{label}: hot_symbols");
            bstd::test::assert_eq!(other.profile_digest, out_seq.profile_digest, "{label}: profile_digest");
            bstd::test::assert_eq!(
                summarize_rows(other.rows.as_slice()),
                summarize_rows(out_seq.rows.as_slice()),
                "{label}: row summaries must match sequential bit-for-bit"
            );
            let seq_puts = cache_seq.puts.borrow();
            bstd::test::assert_eq!(other_puts.len(), seq_puts.len(), "{label}: BLZOLT01 put count");
            for (k, v) in seq_puts.iter() {
                let ov = other_puts.get(k).expect("same BLZOLT01 key present");
                assert_eq!(
                    ov.as_slice(),
                    v.as_slice(),
                    "{label}: BLZOLT01 record bytes MUST be bit-for-bit identical to sequential"
                );
            }
        }
    }

    /// Rule-23 causal test for Unlock #2B:
    /// - Unprofiled default (`StaticLoopsOnly`): simple loop routes to `EmitProfile::MidOpt`
    ///   (`mid_opt_bodies == 1`, `hot_pgo_opt_bodies == 0`); loop-free `#[inline(always)]` AND
    ///   large-stack (`>= 16 KiB` slots) stay `ColdFast` (`cold_fast_bodies == 3`).
    /// - With `BPG1` PGO: the PGO-hot body routes to `EmitProfile::Opt`
    ///   (`hot_pgo_opt_bodies == 1`), while the unprofiled simple loop stays `EmitProfile::MidOpt`
    ///   (`mid_opt_bodies == 1`).
    #[test]
    fn midopt_default_and_five_percent_pgo_policy_causal_counters() {
        let shared = blaze_own::testing::heap().shared();
        let alloc = blaze_own::testing::heap().alloc();

        let make_loop_fn = || -> BuiltLir<SharedAlloc<'static>> {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            let header = b.create_block(BlockKind::Normal);
            let body = b.create_block(BlockKind::Normal);
            let exit = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let n = b.param(Ty::I64);
            let z = b.iconst(Ty::I64, 0);
            b.jump((header, &[z, z]));
            b.begin(header);
            let i = b.param(Ty::I64);
            let acc = b.param(Ty::I64);
            let cond = b.icmp(blaze_lir::IntCond::Ult, i, n);
            b.br(Flags::NONE, cond, (body, &[]), (exit, &[acc]));
            b.begin(body);
            let one = b.iconst(Ty::I64, 1);
            let next_i = b.binary(Op::Add, Flags::NONE, i, one);
            let next_acc = b.binary(Op::Add, Flags::NONE, acc, i);
            b.jump((header, &[next_i, next_acc]));
            b.begin(exit);
            let res = b.param(Ty::I64);
            b.ret(&[res]);
            BuiltLir {
                func: b.finish_checked().expect("valid loop fn"),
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

        let make_straight = |attrs: FnAttrs, addend: u128, large_slot: bool| -> BuiltLir<SharedAlloc<'static>> {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            b.set_attrs(attrs);
            if large_slot {
                let _ = b.slot(20_480, 16, blaze_lir::func::SlotKind::Named);
            }
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let k = b.iconst(Ty::I64, addend);
            let y = b.binary(Op::Add, Flags::NONE, x, k);
            b.ret(&[y]);
            BuiltLir {
                func: b.finish_checked().expect("valid straight fn"),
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

        let mut walk = Walk::new_in(alloc);
        let r_loop = walk.root::<()>((ItemKey(8100), b"unprof_loop"), 8).unwrap();
        let r_always = walk.root::<()>((ItemKey(8101), b"loop_free_always"), 8).unwrap();
        let r_large_stack = walk.root::<()>((ItemKey(8102), b"large_stack_cold"), 8).unwrap();
        let r_pgo_target = walk.root::<()>((ItemKey(8103), b"pgo_hot_straight"), 8).unwrap();
        let rows = [r_loop, r_always, r_large_stack, r_pgo_target];
        let sym_pgo_target = walk.symbol(r_pgo_target);

        let populate_slab = || {
            let mut slab = InMemoryLirSlab::with_rows_in(4, shared);
            slab.insert(r_loop, make_loop_fn(), Vec::new_in(shared));
            slab.insert(r_always, make_straight(FnAttrs(0).with_inline(Inline::Always), 11, false), Vec::new_in(shared));
            slab.insert(r_large_stack, make_straight(FnAttrs(0), 22, true), Vec::new_in(shared));
            slab.insert(r_pgo_target, make_straight(FnAttrs(0), 33, false), Vec::new_in(shared));
            slab
        };

        struct EmptyCache;
        impl ExportLtoCache for EmptyCache {}
        struct PanicBuilder;
        impl ExportLirBuilder for PanicBuilder {
            fn build_lir_batch(
                &mut self,
                _: &[usize],
                _: Machine,
                _: SharedAlloc<'static>,
                _: Alloc<'_>,
            ) -> Result<Vec<(BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>), SharedAlloc<'static>>, ExportLtoError> {
                panic!("in-memory slab must serve all bodies");
            }
            fn prepare_routines(&self) -> Result<Option<BoundRef<'_>>, CodeRecordError> { Ok(None) }
        }

        // 1. Default unprofiled `--release` (`StaticLoopsOnly`):
        //    - `r_loop` -> `MidOpt` (`mid_opt_bodies == 1`, `hot_pgo_opt_bodies == 0`)
        //    - `r_always` (`#[inline(always)]`), `r_large_stack` (20 KiB slot), `r_pgo_target` -> `ColdFast` (`cold_fast_bodies == 3`)
        let slab1 = populate_slab();
        let mut opts1 = ExportLtoOpts::for_export_full(blaze_emit::Isa { arch: Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs });
        opts1.machine = arm64_machine();
        opts1.in_memory_lir = Some(&slab1);
        let out_unprof = optimize_export_all_par_with_calls(
            &walk,
            &rows,
            |_| true,
            |_| false,
            |_| true,
            |_, _, c| c.clear(),
            &mut PanicBuilder,
            opts1,
            shared,
            alloc,
            &SequentialLtoRunner,
            &EmptyCache,
        )
        .expect("unprofiled StaticLoopsOnly run");
        bstd::test::assert_eq!(out_unprof.times.hot_pgo_opt_bodies, 0, "unprofiled build must emit 0 full Opt bodies");
        bstd::test::assert_eq!(out_unprof.times.mid_opt_bodies, 1, "unprofiled loop must route to MidOpt");
        bstd::test::assert_eq!(out_unprof.times.cold_fast_bodies, 3, "loop-free #[inline(always)] and 20KiB-stack bodies must stay ColdFast");
        bstd::test::assert_eq!(out_unprof.times.pre_emit_lir_dedup_folded, 0);

        // 2. With `BPG1` PGO (`r_pgo_target` weight = 500):
        //    - ONLY `r_pgo_target` routes to `Opt` (`hot_pgo_opt_bodies == 1`)
        //    - `r_loop` (unprofiled loop under BPG1) stays `MidOpt` (`mid_opt_bodies == 1`, NOT `Opt`!)
        //    - `r_always` and `r_large_stack` stay `ColdFast` (`cold_fast_bodies == 2`)
        let pgo_tbl = PgoSiteTable::new_in(&[], &[BodyWeight { body: BodyId(sym_pgo_target.0), weight: 500 }], 1, shared);
        let pgo_bytes = pgo_tbl.encode(shared);
        let slab2 = populate_slab();
        let mut opts2 = opts1;
        opts2.in_memory_lir = Some(&slab2);
        opts2.pgo_bytes = Some(pgo_bytes.as_slice());
        let out_pgo = optimize_export_all_par_with_calls(
            &walk,
            &rows,
            |_| true,
            |_| false,
            |_| true,
            |_, _, c| c.clear(),
            &mut PanicBuilder,
            opts2,
            shared,
            alloc,
            &SequentialLtoRunner,
            &EmptyCache,
        )
        .expect("BPG1 PGO run");
        bstd::test::assert_eq!(out_pgo.times.hot_pgo_opt_bodies, 1, "BPG1 PGO-hot body must route to EmitProfile::Opt");
        bstd::test::assert_eq!(out_pgo.times.mid_opt_bodies, 1, "unprofiled loop under BPG1 must stay EmitProfile::MidOpt");
        bstd::test::assert_eq!(out_pgo.times.cold_fast_bodies, 2, "loop-free #[inline(always)] and large-stack stay ColdFast under BPG1");
    }

    #[test]
    fn release_lto_inlining_timer_and_cumulative_pgo_hot_opt_budget() {
        const HEAVY_BODIES: usize = 200;
        const PROFILED_BODIES: usize = 260;
        const EXTRA_NAMES: [&[u8]; 5] = [
            b"executed_loop", b"inline_loop", b"multi_block_loop", b"cold_caller", b"hinted_leaf",
        ];
        const TOTAL: usize = PROFILED_BODIES + EXTRA_NAMES.len();

        let shared = blaze_own::testing::heap().shared();
        let alloc = blaze_own::testing::heap().alloc();
        let mut walk = Walk::new_in(alloc);
        let mut rows = Vec::with_capacity_in(TOTAL, alloc);
        for i in 0..PROFILED_BODIES {
            let name = [
                b'p',
                b'0' + u8::try_from(i / 100).unwrap(),
                b'0' + u8::try_from(i / 10 % 10).unwrap(),
                b'0' + u8::try_from(i % 10).unwrap(),
            ];
            let item = ItemKey(15_000 + u128::try_from(i).unwrap());
            rows.push(walk.root::<()>((item, &name), TOTAL).unwrap());
        }
        let [
            (executed_loop, _),
            (inline_loop, _),
            (multi_block_loop, _),
            (cold_caller, _),
            (hinted_leaf, leaf_item),
        ] = EXTRA_NAMES.map(|name| {
            let item = ItemKey(15_000 + u128::try_from(rows.len()).unwrap());
            let row = walk.root::<()>((item, name), TOTAL).unwrap();
            rows.push(row);
            (row, item)
        });
        let leaf_sym = walk.symbol(hinted_leaf);
        let direct_calls = |row: usize, node_by_sym: &SymIndexMap, out: &mut AVec<'_, u32>| {
            if row == cold_caller
                && let Some(&node) = node_by_sym.get(&leaf_sym.0)
            {
                out.push(u32::try_from(node).unwrap());
            }
        };
        let build_slab = |active_rows: &[usize]| {
            let mut slab = InMemoryLirSlab::with_rows_in(TOTAL, shared);
            for &row in active_rows {
                let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
                b.set_signature(sig);
                if row == inline_loop || row == hinted_leaf {
                    b.set_attrs(FnAttrs(0).with_inline(Inline::Hint));
                }
                let mut funcs = Vec::new_in(shared);
                let mut decls = Vec::new_in(shared);
                let callee = (row == cold_caller).then(|| {
                    funcs.push(BuiltCallee::Symbol(leaf_sym));
                    let mut name = Vec::new_in(shared);
                    name.extend_from_slice(EXTRA_NAMES[4]);
                    decls.push((leaf_item, name));
                    b.reference(RefKind::Func, 0)
                });
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let x = b.param(Ty::I64);
                if let Some(callee) = callee {
                    let result = b.call(Flags::NONE, callee, sig, &[x]);
                    b.ret(&[result]);
                } else if row == hinted_leaf {
                    let one = b.iconst(Ty::I64, 1);
                    let mut value = x;
                    for step in 1u128..=6 {
                        let shifted = b.binary(Op::Lshr, Flags::NONE, value, one);
                        let salt = b.iconst(Ty::I64, step);
                        let mixed = b.binary(Op::Add, Flags::NONE, shifted, salt);
                        value = b.binary(Op::Xor, Flags::NONE, value, mixed);
                    }
                    b.ret(&[value]);
                } else if row < PROFILED_BODIES {
                    let salt = b.iconst(Ty::I64, u128::try_from(row).unwrap() + 1);
                    let result = b.binary(Op::Add, Flags::NONE, x, salt);
                    b.ret(&[result]);
                } else {
                    let header = b.create_block(BlockKind::Normal);
                    let body = b.create_block(BlockKind::Normal);
                    let exit = b.create_block(BlockKind::Normal);
                    let zero = b.iconst(Ty::I64, 0);
                    b.jump((header, &[zero]));
                    b.begin(header);
                    let i = b.param(Ty::I64);
                    let repeat = b.icmp(blaze_lir::IntCond::Ult, i, x);
                    b.br(Flags::NONE, repeat, (body, &[]), (exit, &[i]));
                    b.begin(body);
                    if row == multi_block_loop {
                        for _ in 0..2 {
                            let next = b.create_block(BlockKind::Normal);
                            b.jump((next, &[]));
                            b.begin(next);
                        }
                    }
                    let one = b.iconst(Ty::I64, 1);
                    let next = b.binary(Op::Add, Flags::NONE, i, one);
                    b.jump((header, &[next]));
                    b.begin(exit);
                    let result = b.param(Ty::I64);
                    b.ret(&[result]);
                }
                let func = b.finish_checked().expect("valid export LTO fixture");
                if row == hinted_leaf {
                    assert!((17..=32).contains(&func.view().len()));
                }
                slab.insert(
                    row,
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
                    decls,
                );
            }
            slab
        };

        use core::sync::atomic::{AtomicU64, Ordering};

        struct ClockCache(AtomicU64);
        impl ExportLtoSyncReader for ClockCache {
            fn get_slice_with(&self, _: [u8; 32], _: &mut dyn FnMut(&[u8])) -> bool {
                panic!("fixture uses the in-memory slab instead of serialized LIR");
            }

            fn now_ns(&self) -> u64 {
                self.0.fetch_add(1_000, Ordering::Relaxed)
            }
        }
        impl ExportLtoCache for ClockCache {
            fn sync_reader(&self) -> Option<&dyn ExportLtoSyncReader> {
                Some(self)
            }

            fn now_ns(&self) -> u64 {
                ExportLtoSyncReader::now_ns(self)
            }
        }
        struct NoLowering;
        impl ExportLirBuilder for NoLowering {
            fn build_lir_batch(
                &mut self,
                _: &[usize],
                _: Machine,
                _: SharedAlloc<'static>,
                _: Alloc<'_>,
            ) -> Result<
                Vec<(BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>), SharedAlloc<'static>>,
                ExportLtoError,
            > {
                panic!("fixture supplies every body in the in-memory slab");
            }

            fn prepare_routines(&self) -> Result<Option<BoundRef<'_>>, CodeRecordError> {
                Ok(None)
            }
        }

        let export = |active_rows: &[usize], pgo_bytes: Option<&[u8]>| {
            let slab = build_slab(active_rows);
            let mut opts = ExportLtoOpts::for_export_full(blaze_emit::Isa {
                arch: Arch::Arm64,
                lse: true,
                os: blaze_emit::Os::MacOs,
            });
            opts.machine = arm64_machine();
            opts.in_memory_lir = Some(&slab);
            opts.pgo_bytes = pgo_bytes;
            if pgo_bytes.is_some() {
                opts.tier_policy = AotTierPolicy::PgoGated {
                    min_pgo_weight: 100,
                    promote_unprofiled_loops: false,
                    without_pgo: NoPgoBehavior::StaticLoopsOnly,
                };
            }
            optimize_export_all_par_with_calls(
                &walk,
                active_rows,
                |_| true,
                |_| false,
                |_| true,
                direct_calls,
                &mut NoLowering,
                opts,
                shared,
                alloc,
                &SequentialLtoRunner,
                &ClockCache(AtomicU64::new(1_000)),
            )
            .expect("export LTO succeeds")
        };

        let explicit = BodyId([1; 32]);
        let site_only = BodyId([2; 32]);
        let explicit_zero = BodyId([3; 32]);
        let pgo = PgoSiteTable::new_in(
            &[
                SiteEntry { caller: site_only, site_inst: 2, weight: 20 },
                SiteEntry { caller: explicit_zero, site_inst: 1, weight: 1_000 },
                SiteEntry { caller: site_only, site_inst: 1, weight: 30 },
                SiteEntry { caller: explicit, site_inst: 1, weight: 1_000 },
            ],
            &[BodyWeight { body: explicit, weight: 100 }, BodyWeight { body: explicit_zero, weight: 0 }],
            1,
            shared,
        );
        assert_eq!(pgo_cumulative_hot_cutoff(&pgo, 0, alloc), 0);
        assert_eq!(pgo_cumulative_hot_cutoff(&pgo, 100, alloc), 50);

        // At weight 1000 the top 200 already exceed 95%. At 200, the cutoff
        // reaches the weight-48 group, and all sixty ties enter Opt.
        for (heavy_weight, expected_cutoff, expected_opt) in
            [(1000, 100, HEAVY_BODIES), (200, 48, PROFILED_BODIES)]
        {
            let mut weights = Vec::with_capacity_in(PROFILED_BODIES + 1, shared);
            for (i, &row) in rows[..PROFILED_BODIES].iter().enumerate() {
                weights.push(BodyWeight {
                    body: BodyId(walk.symbol(row).0),
                    weight: if i < HEAVY_BODIES { heavy_weight } else { 48 },
                });
            }
            weights.push(BodyWeight { body: BodyId(walk.symbol(executed_loop).0), weight: 1 });
            let pgo = PgoSiteTable::new_in(&[], weights.as_slice(), 1, shared);
            assert_eq!(pgo_cumulative_hot_cutoff(&pgo, 100, alloc), expected_cutoff);
            let bytes = pgo.encode(shared);
            let out = export(rows.as_slice(), Some(bytes.as_slice()));
            assert_eq!(out.times.hot_pgo_opt_bodies, expected_opt);
            assert_eq!(out.times.mid_opt_bodies, 1, "the only weighted loop below the cutoff enters MidOpt");
        }

        let unprofiled = export(&rows[PROFILED_BODIES..], None);
        assert_eq!(unprofiled.times.hot_pgo_opt_bodies, 2, "the hinted and four-block loops enter Opt");
        assert_eq!(unprofiled.times.mid_opt_bodies, 1, "the small unannotated loop enters MidOpt");
        assert!(unprofiled.total_inlined > 0);
        let cold_inlined = unprofiled.rows.iter().any(|result| match result {
            LtoRowResult::Inline(body) => body.row == cold_caller && body.inlined_bodies > 0,
            LtoRowResult::Cached { row, inlined_bodies, .. } => *row == cold_caller && *inlined_bodies > 0,
            _ => false,
        });
        assert!(cold_inlined, "ColdFast inlines the hinted leaf above the unannotated cost threshold");
        assert!(unprofiled.times.inline_ns > 0, "SCC worker time is attributed to inline");
    }

    /// Rule-23 causal test for Unlock #1 Phase 1 (Pre-Emit `BLZLIR02` / `BuiltLir` Content-Hash Dedup):
    /// 1. `hash_built_lir_for_dedup` and zero-copy `hash_blzlir02_bytes_for_dedup` produce bit-identical digests.
    /// 2. Two identical distinct LIR functions fold (`pre_emit_lir_dedup_folded == 1`), skipping emit
    ///    on the duplicate (`emit_misses == 1`) while returning valid emitted `bzcode10` records for
    ///    both symbols; plus Pass-2 mold-ICF folds two callers calling those folded leaves!
    /// 3. Self-recursive identical functions fold cleanly via self-recursion sentinel.
    /// 4. Functions differing in a constant, callee, static, or `FnAttrs`, or annotated in `BPG1` PGO,
    ///    NEVER fold (`pre_emit_lir_dedup_folded == 0`).
    #[test]
    fn pre_emit_lir_content_hash_dedup_folds_identical_skips_emit_and_rejects_diffs() {
        let shared = blaze_own::testing::heap().shared();
        let alloc = blaze_own::testing::heap().alloc();

        let make_const_leaf = |k: u128, attrs: FnAttrs, static_item: Option<ItemKey>| -> BuiltLir<SharedAlloc<'static>> {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            b.set_attrs(attrs);
            if static_item.is_some() {
                let _ = b.reference(RefKind::Static, 0);
            }
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let c = b.iconst(Ty::I64, k);
            let y = b.binary(Op::Add, Flags::NONE, x, c);
            b.ret(&[y]);
            let mut statics = Vec::new_in(shared);
            if let Some(it) = static_item {
                statics.push(it);
            }
            BuiltLir {
                func: b.finish_checked().expect("valid leaf"),
                funcs: Vec::new_in(shared),
                statics,
                c_statics: Vec::new_in(shared),
                vtables: Vec::new_in(shared),
                vtable_data: Vec::new_in(shared),
                tls: Vec::new_in(shared),
                traps: Vec::new_in(shared),
                c_text: Vec::new_in(shared),
            }
        };

        let make_caller = |callee_sym: Symbol, callee_item: ItemKey, callee_name: &[u8]| -> (BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>) {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let fref = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let y = b.call(Flags::NONE, fref, sig, &[x]);
            b.ret(&[y]);
            let mut funcs = Vec::new_in(shared);
            funcs.push(BuiltCallee::Symbol(callee_sym));
            let mut cname = Vec::new_in(shared);
            cname.extend_from_slice(callee_name);
            let mut decl = Vec::new_in(shared);
            decl.push((callee_item, cname));
            (
                BuiltLir {
                    func: b.finish_checked().expect("valid caller"),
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

        // 1. Verify bit-identical BLAKE3 digest between in-memory `BuiltLir` and zero-copy `BLZLIR02` bytes!
        let sample = make_const_leaf(77, FnAttrs(0), Some(ItemKey(999)));
        let sample_sym = Symbol::of_name("sample_fn");
        let encoded_sample = encode_built_lir(&sample, &[], shared).expect("encode BLZLIR02");
        let h_mem = hash_built_lir_for_dedup(&sample, sample_sym, true, true, &[], None, alloc)
            .expect("in-memory hash");
        let h_wire = hash_blzlir02_bytes_for_dedup(encoded_sample.as_slice(), sample_sym, true, true, &[], None, alloc)
            .expect("BLZLIR02 zero-copy hash");
        bstd::test::assert_eq!(h_mem, h_wire, "in-memory BuiltLir hash and zero-copy BLZLIR02 hash MUST be bit-identical");

        // 2. End-to-end Pass 1 + Pass 2 mold-ICF dedup + self-recursion dedup:
        //    - `dup_leaf_a` and `dup_leaf_b`: identical leaves -> 1 Pass-1 fold!
        //    - `dup_caller_a` calls `dup_leaf_a`, `dup_caller_b` calls `dup_leaf_b` -> 1 Pass-2 fold!
        //    - `self_rec_a` and `self_rec_b`: identical self-recursive fns -> 1 Pass-1 self-rec fold!
        let mut walk = Walk::new_in(alloc);
        let r_la = walk.root::<()>((ItemKey(8200), b"dup_leaf_a"), 16).unwrap();
        let r_lb = walk.root::<()>((ItemKey(8201), b"dup_leaf_b"), 16).unwrap();
        let r_ca = walk.root::<()>((ItemKey(8202), b"dup_caller_a"), 16).unwrap();
        let r_cb = walk.root::<()>((ItemKey(8203), b"dup_caller_b"), 16).unwrap();
        let r_ra = walk.root::<()>((ItemKey(8204), b"self_rec_a"), 16).unwrap();
        let r_rb = walk.root::<()>((ItemKey(8205), b"self_rec_b"), 16).unwrap();
        let rows = [r_la, r_lb, r_ca, r_cb, r_ra, r_rb];
        let sym_la = walk.symbol(r_la);
        let sym_lb = walk.symbol(r_lb);
        let sym_ra = walk.symbol(r_ra);
        let sym_rb = walk.symbol(r_rb);

        let mut slab = InMemoryLirSlab::with_rows_in(6, shared);
        slab.insert(r_la, make_const_leaf(42, FnAttrs(0), None), Vec::new_in(shared));
        slab.insert(r_lb, make_const_leaf(42, FnAttrs(0), None), Vec::new_in(shared));
        let (ca_b, ca_d) = make_caller(sym_la, ItemKey(8200), b"dup_leaf_a");
        let (cb_b, cb_d) = make_caller(sym_lb, ItemKey(8201), b"dup_leaf_b");
        slab.insert(r_ca, ca_b, ca_d);
        slab.insert(r_cb, cb_b, cb_d);
        let (ra_b, ra_d) = make_caller(sym_ra, ItemKey(8204), b"self_rec_a");
        let (rb_b, rb_d) = make_caller(sym_rb, ItemKey(8205), b"self_rec_b");
        slab.insert(r_ra, ra_b, ra_d);
        slab.insert(r_rb, rb_b, rb_d);

        struct EmptyCache;
        impl ExportLtoCache for EmptyCache {}
        struct PanicBuilder;
        impl ExportLirBuilder for PanicBuilder {
            fn build_lir_batch(
                &mut self,
                _: &[usize],
                _: Machine,
                _: SharedAlloc<'static>,
                _: Alloc<'_>,
            ) -> Result<Vec<(BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>), SharedAlloc<'static>>, ExportLtoError> {
                panic!("in-memory slab must serve all bodies");
            }
            fn prepare_routines(&self) -> Result<Option<BoundRef<'_>>, CodeRecordError> { Ok(None) }
        }

        let mut opts = ExportLtoOpts::for_export_full(blaze_emit::Isa { arch: Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs });
        opts.machine = arm64_machine();
        opts.in_memory_lir = Some(&slab);
        let out_fold = optimize_export_all_par_with_calls(
            &walk,
            &rows,
            |_| true,
            |_| false,
            |_| true,
            |row, node_by_sym, out| {
                out.clear();
                let target = if row == r_ca {
                    Some(sym_la)
                } else if row == r_cb {
                    Some(sym_lb)
                } else if row == r_ra {
                    Some(sym_ra)
                } else if row == r_rb {
                    Some(sym_rb)
                } else {
                    None
                };
                if let Some(s) = target
                    && let Some(&u) = node_by_sym.get(&s.0)
                {
                    out.push(u.saturate::<u32>());
                }
            },
            &mut PanicBuilder,
            opts,
            shared,
            alloc,
            &SequentialLtoRunner,
            &EmptyCache,
        )
        .expect("pre-emit dedup run must succeed");

        bstd::test::assert_eq!(out_fold.optimized_bodies, 6, "all 6 rows must resolve cleanly in export output");
        bstd::test::assert_eq!(
            out_fold.times.pre_emit_lir_dedup_folded,
            3,
            "leaf pair (Pass 1), self-rec pair (Pass 1), and caller pair (Pass 2) must fold 3 duplicates"
        );
        bstd::test::assert_eq!(
            out_fold.times.emit_misses,
            3,
            "ONLY the 3 unique representatives must run emission (3 duplicates completely skipped emit!)"
        );
        // Verify both symbols in the leaf pair received identical valid sealed bzcode10 machine code!
        let rec_of = |target_row: usize| -> &[u8] {
            out_fold
                .rows
                .iter()
                .find_map(|r| match r {
                    LtoRowResult::Inline(b) if b.row == target_row => Some(b.record.as_slice()),
                    _ => None,
                })
                .expect("inline record present")
        };
        assert_eq!(rec_of(r_la), rec_of(r_lb), "folded leaf duplicate must share bit-identical sealed code record");
        assert!(read_bzcode10(rec_of(r_la)).is_ok(), "representative code record must decode cleanly");
        assert_eq!(rec_of(r_ca), rec_of(r_cb), "Pass-2 folded caller must share bit-identical sealed code record");
        assert_eq!(rec_of(r_ra), rec_of(r_rb), "self-recursive folded duplicate must share bit-identical sealed code record");

        // 3. Negative soundness check: differing constant, callee, static, or FnAttrs MUST NOT fold!
        let mut walk_diff = Walk::new_in(alloc);
        let d_base = walk_diff.root::<()>((ItemKey(8300), b"diff_base"), 16).unwrap();
        let d_const = walk_diff.root::<()>((ItemKey(8301), b"diff_const"), 16).unwrap();
        let d_attr = walk_diff.root::<()>((ItemKey(8302), b"diff_attr"), 16).unwrap();
        let d_static = walk_diff.root::<()>((ItemKey(8303), b"diff_static"), 16).unwrap();
        let d_call1 = walk_diff.root::<()>((ItemKey(8304), b"diff_call_1"), 16).unwrap();
        let d_call2 = walk_diff.root::<()>((ItemKey(8305), b"diff_call_2"), 16).unwrap();
        let diff_rows = [d_base, d_const, d_attr, d_static, d_call1, d_call2];
        let sym_base = walk_diff.symbol(d_base);
        let sym_const = walk_diff.symbol(d_const);

        let mut diff_slab = InMemoryLirSlab::with_rows_in(6, shared);
        diff_slab.insert(d_base, make_const_leaf(10, FnAttrs(0), None), Vec::new_in(shared));
        diff_slab.insert(d_const, make_const_leaf(20, FnAttrs(0), None), Vec::new_in(shared));
        diff_slab.insert(d_attr, make_const_leaf(10, FnAttrs(0).with_inline(Inline::Never), None), Vec::new_in(shared));
        diff_slab.insert(d_static, make_const_leaf(10, FnAttrs(0), Some(ItemKey(777))), Vec::new_in(shared));
        let (c1_b, c1_d) = make_caller(sym_base, ItemKey(8300), b"diff_base");
        let (c2_b, c2_d) = make_caller(sym_const, ItemKey(8301), b"diff_const");
        diff_slab.insert(d_call1, c1_b, c1_d);
        diff_slab.insert(d_call2, c2_b, c2_d);

        let mut diff_opts = opts;
        diff_opts.in_memory_lir = Some(&diff_slab);
        let out_diff = optimize_export_all_par_with_calls(
            &walk_diff,
            &diff_rows,
            |_| true,
            |_| false,
            |_| true,
            |row, node_by_sym, out| {
                out.clear();
                let target = if row == d_call1 {
                    Some(sym_base)
                } else if row == d_call2 {
                    Some(sym_const)
                } else {
                    None
                };
                if let Some(s) = target
                    && let Some(&u) = node_by_sym.get(&s.0)
                {
                    out.push(u.saturate::<u32>());
                }
            },
            &mut PanicBuilder,
            diff_opts,
            shared,
            alloc,
            &SequentialLtoRunner,
            &EmptyCache,
        )
        .expect("non-identical functions must succeed without folding");

        bstd::test::assert_eq!(
            out_diff.times.pre_emit_lir_dedup_folded,
            0,
            "functions differing in constant, FnAttrs, static, or callee MUST NEVER fold"
        );
        bstd::test::assert_eq!(out_diff.times.emit_misses, 6);
    }

    #[test]
    fn direct_isel_live_cold_aot_causal_hits_fallback_and_native_arm64_equivalence() {
        use blaze_lir::builder::{Param, Variadic};
        use blaze_lir::func::Conv;
        use blaze_lir::{BlockKind, Builder, Flags, Full, Op, Ty};

        let alloc = blaze_own::testing::heap().alloc();
        let shared = blaze_own::testing::heap().shared();
        let machine = arm64_machine();

        // 1. Supported cold AArch64 scalar body (must hit DirectFastIselSink).
        let build_scalar_cold = |a: SharedAlloc<'static>| -> BuiltLir<SharedAlloc<'static>> {
            let mut b = Builder::<SharedAlloc<'static>, Full>::new_in(64, a);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            let k9 = b.iconst(Ty::I64, 9);
            let prod = b.binary(Op::Mul, Flags::NONE, x, k9);
            let sum = b.binary(Op::Add, Flags::NONE, prod, y);
            let xored = b.binary(Op::Xor, Flags::NONE, sum, x);
            b.ret(&[xored]);
            BuiltLir {
                func: b.finish().expect("scalar cold func"),
                funcs: Vec::new_in(a),
                statics: Vec::new_in(a),
                c_statics: Vec::new_in(a),
                vtables: Vec::new_in(a),
                vtable_data: Vec::new_in(a),
                tls: Vec::new_in(a),
                traps: Vec::new_in(a),
                c_text: Vec::new_in(a),
            }
        };

        // The wide multiply must also hit DirectFastIselSink.
        let build_i128_cold = |a: SharedAlloc<'static>| -> BuiltLir<SharedAlloc<'static>> {
            let mut b = Builder::<SharedAlloc<'static>, Full>::new_in(64, a);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            let xw = b.convert(Op::Zext, Flags::NONE, Ty::I128, x);
            let yw = b.convert(Op::Zext, Flags::NONE, Ty::I128, y);
            let prod = b.binary(Op::Mul, Flags::NONE, xw, yw);
            let lo = b.convert(Op::Trunc, Flags::NONE, Ty::I64, prod);
            b.ret(&[lo]);
            BuiltLir {
                func: b.finish().expect("i128 cold func"),
                funcs: Vec::new_in(a),
                statics: Vec::new_in(a),
                c_statics: Vec::new_in(a),
                vtables: Vec::new_in(a),
                vtable_data: Vec::new_in(a),
                tls: Vec::new_in(a),
                traps: Vec::new_in(a),
                c_text: Vec::new_in(a),
            }
        };

        // The CRC32C intrinsic takes the general sink path by policy.
        let build_unsupported = |a: SharedAlloc<'static>| -> BuiltLir<SharedAlloc<'static>> {
            let mut b = Builder::<SharedAlloc<'static>, Full>::new_in(64, a);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I32), Param::of(Ty::I64)],
                &[Param::of(Ty::I32)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let crc = b.param(Ty::I32);
            let data = b.param(Ty::I64);
            let crc32cx = b.intrinsic("llvm.aarch64.crc32cx", sig);
            let result = b.target_intrinsic(crc32cx, &[crc, data]);
            b.ret(&[result]);
            BuiltLir {
                func: b.finish().expect("CRC32C cold func"),
                funcs: Vec::new_in(a),
                statics: Vec::new_in(a),
                c_statics: Vec::new_in(a),
                vtables: Vec::new_in(a),
                vtable_data: Vec::new_in(a),
                tls: Vec::new_in(a),
                traps: Vec::new_in(a),
                c_text: Vec::new_in(a),
            }
        };

        let mut walk = Walk::new_in(alloc);
        let r_scalar = walk.root::<&str>((ItemKey(9901), b"direct_isel_aot_scalar"), 64).expect("root scalar");
        let r_i128 = walk.root::<&str>((ItemKey(9902), b"direct_isel_aot_i128"), 64).expect("root i128");
        let r_unsupported = walk.root::<&str>((ItemKey(9903), b"direct_isel_aot_crc32c"), 64).expect("root CRC32C");
        let rows = [r_scalar, r_i128, r_unsupported];

        let mut slab = InMemoryLirSlab::with_rows_in(walk.len(), shared);
        slab.insert(r_scalar, build_scalar_cold(shared), Vec::new_in(shared));
        slab.insert(r_i128, build_i128_cold(shared), Vec::new_in(shared));
        slab.insert(r_unsupported, build_unsupported(shared), Vec::new_in(shared));

        struct PanicBuilder;
        impl ExportLirBuilder for PanicBuilder {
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
                panic!("all rows supplied via InMemoryLirSlab")
            }
            fn prepare_routines(&self) -> Result<Option<BoundRef<'_>>, CodeRecordError> {
                Ok(None)
            }
        }
        struct EmptyCache;
        impl ExportLtoCache for EmptyCache {}

        let mut opts = ExportLtoOpts::for_export(blaze_emit::Isa {
            arch: blaze_emit::Arch::Arm64,
            lse: true,
            os: blaze_emit::Os::MacOs,
        });
        opts.machine = machine;
        opts.in_memory_lir = Some(&slab);

        let out = optimize_export_all_par_with_calls(
            &walk,
            &rows,
            |_| true,
            |_| false,
            |_| true,
            |_row, _node_by_sym, out| out.clear(),
            &mut PanicBuilder,
            opts,
            shared,
            alloc,
            &SequentialLtoRunner,
            &EmptyCache,
        )
        .expect("cold AOT export must emit all three bodies");

        bstd::test::assert_eq!(out.times.cold_fast_bodies, 3, "all bodies route to EmitProfile::Fast");
        bstd::test::assert_eq!(out.times.direct_isel_hits, 2, "scalar and wide multiply must hit direct isel");
        bstd::test::assert_eq!(out.times.direct_isel_unsupported, 1, "CRC32C must select misel_fast");

        let code_record = |row| {
            let bytes = out.rows.iter().find_map(|r| match r {
                LtoRowResult::Inline(body) if body.row == row => Some(body.record.as_slice()),
                _ => None,
            }).expect("inline code record");
            read_bzcode10(bytes).expect("valid bzcode10")
        };
        assert!(!code_record(r_unsupported).code().is_empty(), "CRC32C fallback must emit code");
        let empty_names = InstanceNames { funcs: &[], statics: &[], c_statics: &[], vtables: &[], tls: &[] };
        for (row, reference) in [(r_scalar, build_scalar_cold(shared)), (r_i128, build_i128_cold(shared))] {
            let rec_view = code_record(row);
            assert!(!rec_view.code().is_empty());
            let ref_vf = blaze_lir::VerifiedFunc::new(reference.func).expect("verify reference");
            let (ref_emitted, _, _, _) = blaze_emit::emit_opt_record_for_machine_with_profile_and_abi(
                ref_vf.verified(),
                &empty_names,
                &RoutinePlaces::NONE,
                EmitProfile::Fast,
                OptRecordAbiOpts::for_machine_fast(machine),
                &[],
                alloc,
            )
            .expect("ref misel_fast emit");
            assert!(!ref_emitted.code.is_empty());

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            #[expect(unsafe_code, reason = "execute scalar and wide AOT code with their shared C ABI signature")]
            unsafe {
                let e_dir = blaze_launch_rt::exec::Executable::new(rec_view.code(), 0).expect("map direct aot");
                let e_ref = blaze_launch_rt::exec::Executable::new(&ref_emitted.code, 0).expect("map ref aot");
                let f_dir: extern "C" fn(i64, i64) -> i64 = e_dir.as_fn();
                let f_ref: extern "C" fn(i64, i64) -> i64 = e_ref.as_fn();
                for (x, y) in [(0, 0), (7, 13), (-42, 999), (0x1234_5678, -1), (i64::MAX, i64::MAX)] {
                    assert_eq!(f_dir(x, y), f_ref(x, y), "AOT row {row} mismatch for ({x}, {y})");
                    if row == r_i128 {
                        assert_eq!(f_dir(x, y), x.wrapping_mul(y), "wide multiply low half");
                    }
                }
            }
        }
    }

    /// Rule 23 + Rule 54 causal proof: two different `blaze` compiler versions / producer IDs
    /// sharing one `~/.blaze/store` derive strictly distinct `BLZLIR02` (`built_lir_cache_key`)
    /// and `BLZOLT01` (`compute_scc_lto_keys`) keys for the exact same LIR body, preventing
    /// cross-version `HomeLtoCache` `TwoValues` collisions by construction.
    #[test]
    fn cross_version_lto_producers_derive_disjoint_blzlir_and_blzolt_keys_for_same_lir_body() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let shared = heap.shared();

        let sym = Symbol::of_name("cross_version_body");
        let content_key = [0x42; 32];
        let body_key = [0x24; 32];
        let reads = [crate::body_ids::Read { fact: [0x11; 32], digest: [0x22; 32] }];
        let machine = arm64_machine();

        let prod_v1 = LtoProducerId::from_parts([0xAA; 32], b"driver-digest-v1", b"0.1.0");
        let prod_v2_builder = LtoProducerId::from_parts([0xBB; 32], b"driver-digest-v1", b"0.1.0");
        let prod_v2_driver = LtoProducerId::from_parts([0xAA; 32], b"driver-digest-v2", b"0.1.0");
        let prod_v2_version = LtoProducerId::from_parts([0xAA; 32], b"driver-digest-v1", b"0.2.0");

        assert_ne!(prod_v1, prod_v2_builder, "different CodeBuilder producer MUST move LtoProducerId");
        assert_ne!(prod_v1, prod_v2_driver, "different LTO driver source MUST move LtoProducerId");
        assert_ne!(prod_v1, prod_v2_version, "different compiler version MUST move LtoProducerId");

        // 1. Pre-LTO `BLZLIR02` keys (`HomeLtoCache::lir_key` / `built_lir_cache_key`) are disjoint.
        let lir_v1 = super::super::built_lir_cache_key(prod_v1, machine, sym, content_key, body_key, &reads);
        let lir_v2_builder = super::super::built_lir_cache_key(prod_v2_builder, machine, sym, content_key, body_key, &reads);
        let lir_v2_driver = super::super::built_lir_cache_key(prod_v2_driver, machine, sym, content_key, body_key, &reads);
        let lir_v2_version = super::super::built_lir_cache_key(prod_v2_version, machine, sym, content_key, body_key, &reads);

        assert_ne!(lir_v1, lir_v2_builder, "BLZLIR02 key must differ across CodeBuilder producers");
        assert_ne!(lir_v1, lir_v2_driver, "BLZLIR02 key must differ across LTO driver builds");
        assert_ne!(lir_v1, lir_v2_version, "BLZLIR02 key must differ across compiler versions");

        // 2. Post-LTO `BLZOLT01` SCC keys are strictly disjoint even for the exact same LIR key.
        with_brand(|brand| {
            let balloc = BrandedAlloc::new(alloc, brand);
            let mut same_lir_nodes = LinearGuard::new(
                NodeTable::with_capacity_in(&balloc, 1),
                move |t| t.free(&balloc),
            );
            let mut f = NodeFlags::EMPTY;
            f.set(NodeFlags::WORKSPACE | NodeFlags::ROOT | NodeFlags::EXTERNAL_REF);
            same_lir_nodes.push(
                &balloc,
                NodeRow {
                    symbol: sym,
                    lir_key: Some(lir_v1),
                    clobbers: CallClobbers::C_ABI_ARM64,
                    escape_mask: u64::MAX,
                    scc: 0,
                    remaining_callers: 0,
                    flags: f,
                },
            );
            let sccs = tarjan_sccs(1, &[0, 0], &[], alloc);
            let mut opts = ExportLtoOpts::for_export(blaze_emit::Isa {
                arch: blaze_emit::Arch::Arm64,
                lse: true,
                os: blaze_emit::Os::MacOs,
            });
            opts.machine = machine;

            let scc_v1 = compute_scc_lto_keys(&same_lir_nodes, &[0, 0], &[], &sccs, Some(prod_v1), &opts, None, None, 100, alloc);
            let scc_v2_builder = compute_scc_lto_keys(&same_lir_nodes, &[0, 0], &[], &sccs, Some(prod_v2_builder), &opts, None, None, 100, alloc);
            let scc_v2_driver = compute_scc_lto_keys(&same_lir_nodes, &[0, 0], &[], &sccs, Some(prod_v2_driver), &opts, None, None, 100, alloc);
            let scc_v2_version = compute_scc_lto_keys(&same_lir_nodes, &[0, 0], &[], &sccs, Some(prod_v2_version), &opts, None, None, 100, alloc);

            let k1 = scc_v1.0[0].expect("v1 BLZOLT01 key");
            let k2_b = scc_v2_builder.0[0].expect("v2 builder BLZOLT01 key");
            let k2_d = scc_v2_driver.0[0].expect("v2 driver BLZOLT01 key");
            let k2_v = scc_v2_version.0[0].expect("v2 version BLZOLT01 key");
            assert_ne!(k1, k2_b, "BLZOLT01 key must differ across CodeBuilder producers");
            assert_ne!(k1, k2_d, "BLZOLT01 key must differ across LTO driver builds");
            assert_ne!(k1, k2_v, "BLZOLT01 key must differ across compiler versions");

            // 3. Shared strict TwoValues store proof: both binary versions write different encoded
            //    payloads for the exact same LIR body into one shared store with ZERO collision.
            let mut store: Map<[u8; 32], &[u8], FixedState, SharedAlloc<'static>> =
                Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: Some(8) });
            let put_strict = |map: &mut Map<[u8; 32], &[u8], FixedState, SharedAlloc<'static>>, k: [u8; 32], val: &'static [u8]| -> bool {
                if let Some(&prev) = map.get(&k) {
                    return prev == val;
                }
                map.insert(k, val);
                true
            };
            assert!(put_strict(&mut store, k1, b"BLZOLT01-binary-v1-payload"));
            assert!(put_strict(&mut store, k2_b, b"BLZOLT01-binary-v2-builder-payload"));
            assert!(put_strict(&mut store, k2_d, b"BLZOLT01-binary-v2-driver-payload"));
            assert!(put_strict(&mut store, k2_v, b"BLZOLT01-binary-v2-version-payload"));
            // Control: colliding under the SAME key with different bytes is caught immediately.
            assert!(!put_strict(&mut store, k1, b"BLZOLT01-conflicting-bytes"));
        });
    }

    /// Rule 23 causal proof for `LtoMode::Thin` (default):
    /// Editing 1 leaf function body without changing its inline summary (`#[inline(never)]`) MUST
    /// recompile ONLY that 1 leaf (`lto_thin_recompiled == 1`, `built_rows == &[r_leaf]`) and hit
    /// cached `CodeRecord`s for all `N - 1` other functions (`lto_thin_cache_hits == N - 1`),
    /// whereas `LtoMode::Full` invalidates the entire caller chain (`rebuilt_sccs == 3`).
    #[test]
    fn thin_lto_leaf_edit_preserving_summary_recompiles_only_one_and_hits_cache_for_all_others() {
        use core::cell::RefCell;

        let shared = blaze_own::testing::heap().shared();
        let alloc = blaze_own::testing::heap().alloc();

        // 4-function graph:
        //   0: ws_main   -> calls lib_outer
        //   1: lib_outer -> calls lib_leaf (marked #[inline(never)])
        //   2: lib_leaf  -> returns x + addend (#[inline(never)])
        //   3: lib_other -> unrelated leaf
        let mut walk = Walk::new_in(alloc);
        let r_main = walk.root::<()>((ItemKey(910), b"thin_ws_main"), 16).unwrap();
        let r_outer = walk.root::<()>((ItemKey(920), b"thin_lib_outer"), 16).unwrap();
        let r_leaf = walk.root::<()>((ItemKey(930), b"thin_lib_leaf"), 16).unwrap();
        let r_other = walk.root::<()>((ItemKey(940), b"thin_lib_other"), 16).unwrap();
        let rows = [r_main, r_outer, r_leaf, r_other];
        let n = rows.len();

        let sym_outer = walk.symbol(r_outer);
        let sym_leaf = walk.symbol(r_leaf);

        let build_caller_lir = |callee_sym: Symbol, callee_item: ItemKey, callee_name: &[u8], bump: u128| -> (BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>) {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let fref = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let c = b.iconst(Ty::I64, bump);
            let x1 = b.binary(Op::Add, Flags::NONE, x, c);
            let call_res = b.call(Flags::NONE, fref, sig, &[x1]);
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
        let build_leaf_lir = |addend: u128, inline_never: bool| -> (BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>) {
            let mut b: Builder<SharedAlloc<'static>, Full> = Builder::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            if inline_never {
                b.set_attrs(FnAttrs(0).with_inline(Inline::Never));
            }
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let k = b.iconst(Ty::I64, addend);
            let y = b.binary(Op::Add, Flags::NONE, x, k);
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

        struct ThinMockBuilder<'a> {
            sym_outer: Symbol,
            sym_leaf: Symbol,
            leaf_addend: u128,
            leaf_inline_never: bool,
            built_rows: Guarded<'a, CapVec<usize>>,
            build_caller: &'a dyn Fn(Symbol, ItemKey, &[u8], u128) -> (BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>),
            build_leaf: &'a dyn Fn(u128, bool) -> (BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>),
        }
        impl ExportLirBuilder for ThinMockBuilder<'_> {
            fn build_lir_batch(
                &mut self,
                rows: &[usize],
                _machine: Machine,
                shared: SharedAlloc<'static>,
                _alloc: Alloc<'_>,
            ) -> Result<Vec<(BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>), SharedAlloc<'static>>, ExportLtoError> {
                let mut out = Vec::with_capacity_in(rows.len(), shared);
                for &r in rows {
                    with alloc = self.built_rows.1 {
                        self.built_rows.0.push(r);
                    }
                    let pair = match r {
                        0 => (self.build_caller)(self.sym_outer, ItemKey(920), b"thin_lib_outer", 1),
                        1 => (self.build_caller)(self.sym_leaf, ItemKey(930), b"thin_lib_leaf", 2),
                        2 => (self.build_leaf)(self.leaf_addend, self.leaf_inline_never),
                        _ => (self.build_leaf)(99, false),
                    };
                    out.push(pair);
                }
                Ok(out)
            }
            fn prepare_routines(&self) -> Result<Option<BoundRef<'_>>, CodeRecordError> {
                Ok(None)
            }
        }

        struct ThinMemCache {
            lir_keys: RefCell<[Option<[u8; 32]>; 4]>,
            store: RefCell<Map<[u8; 32], Vec<u8, SharedAlloc<'static>>, FixedState, SharedAlloc<'static>>>,
            shared: SharedAlloc<'static>,
        }
        impl ExportLtoCache for ThinMemCache {
            fn producer_digest(&self) -> Option<LtoProducerId> {
                Some(LtoProducerId::for_tests(b"thin-lto-causal"))
            }
            fn lir_key(&self, row: usize, _machine: Machine) -> Option<[u8; 32]> {
                self.lir_keys.borrow()[row]
            }
            fn get(&self, key: [u8; 32], alloc: SharedAlloc<'static>) -> Option<Vec<u8, SharedAlloc<'static>>> {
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
        }

        let direct_calls = |row: usize, node_by_sym: &SymIndexMap, out: &mut AVec<'_, u32>| {
            out.clear();
            let target = match row {
                0 => Some(sym_outer),
                1 => Some(sym_leaf),
                _ => None,
            };
            if let Some(sym) = target
                && let Some(&idx) = node_by_sym.get(&sym.0)
                && let Ok(u) = u32::try_from(idx)
            {
                out.push(u);
            }
        };

        let cache = ThinMemCache {
            lir_keys: RefCell::new([Some([1; 32]), Some([2; 32]), Some([3; 32]), Some([4; 32])]),
            store: RefCell::new(Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: None })),
            shared,
        };
        let mut opts_thin = ExportLtoOpts::for_export(blaze_emit::Isa {
            arch: blaze_emit::Arch::Arm64,
            lse: true,
            os: blaze_emit::Os::MacOs,
        });
        assert_eq!(opts_thin.lto_mode, ExportLtoMode::Thin, "for_export must default to LtoMode::Thin");
        opts_thin.machine = arm64_machine();
        opts_thin.tier_policy = AotTierPolicy::OptAll;

        // 1. Cold Thin run: all N functions compile.
        let mut mb1 = ThinMockBuilder {
            sym_outer,
            sym_leaf,
            leaf_addend: 7,
            leaf_inline_never: true,
            built_rows: guard(CapVec::new(), alloc),
            build_caller: &build_caller_lir,
            build_leaf: &build_leaf_lir,
        };
        let cold = optimize_export_all_par_with_calls(
            &walk,
            &rows,
            |r| r == r_main,
            |r| r == r_leaf || r == r_other,
            |_| true,
            direct_calls,
            &mut mb1,
            opts_thin,
            shared,
            alloc,
            &SequentialLtoRunner,
            &cache,
        )
        .expect("cold thin run");
        assert_eq!(cold.times.lto_thin_cache_hits, 0);
        assert_eq!(cold.times.lto_thin_recompiled, n);

        // 2. Warm Thin run: 100% cache hits, 0 recompiles, 0 LIR builds.
        let mut mb2 = ThinMockBuilder {
            sym_outer,
            sym_leaf,
            leaf_addend: 7,
            leaf_inline_never: true,
            built_rows: guard(CapVec::new(), alloc),
            build_caller: &build_caller_lir,
            build_leaf: &build_leaf_lir,
        };
        let warm = optimize_export_all_par_with_calls(
            &walk,
            &rows,
            |r| r == r_main,
            |r| r == r_leaf || r == r_other,
            |_| true,
            direct_calls,
            &mut mb2,
            opts_thin,
            shared,
            alloc,
            &SequentialLtoRunner,
            &cache,
        )
        .expect("warm thin run");
        assert_eq!(warm.times.lto_thin_cache_hits, n);
        assert_eq!(warm.times.lto_thin_recompiled, 0);
        assert!(mb2.built_rows.0.is_empty(), "warm thin run must never rebuild LIR");

        // 3. Causal proof (Rule 23): edit 1 leaf body (7 -> 13) without changing its inline summary!
        //    ONLY that 1 leaf recompiles; all N - 1 other functions hit cache directly!
        cache.lir_keys.borrow_mut()[r_leaf] = Some([0xBB; 32]);
        let mut mb3 = ThinMockBuilder {
            sym_outer,
            sym_leaf,
            leaf_addend: 13,
            leaf_inline_never: true,
            built_rows: guard(CapVec::new(), alloc),
            build_caller: &build_caller_lir,
            build_leaf: &build_leaf_lir,
        };
        let edited = optimize_export_all_par_with_calls(
            &walk,
            &rows,
            |r| r == r_main,
            |r| r == r_leaf || r == r_other,
            |_| true,
            direct_calls,
            &mut mb3,
            opts_thin,
            shared,
            alloc,
            &SequentialLtoRunner,
            &cache,
        )
        .expect("edited leaf thin run");
        assert_eq!(
            edited.times.lto_thin_recompiled, 1,
            "editing 1 leaf body without changing its inline summary must recompile ONLY 1 fn"
        );
        assert_eq!(
            edited.times.lto_thin_cache_hits,
            n - 1,
            "all N - 1 unchanged functions must hit cached CodeRecords"
        );
        assert_eq!(
            mb3.built_rows.0.as_slice(),
            &[r_leaf],
            "only the edited leaf may enter LIR building"
        );

        // 4. Summary-change control: removing #[inline(never)] changes lib_leaf's inline summary
        //    -> direct caller lib_outer invalidates & inlines lib_leaf, while 2-hop ws_main + lib_other
        //    STILL hit cache (1-hop bounded invalidation)!
        cache.lir_keys.borrow_mut()[r_leaf] = Some([0xCC; 32]);
        let mut mb4 = ThinMockBuilder {
            sym_outer,
            sym_leaf,
            leaf_addend: 13,
            leaf_inline_never: false,
            built_rows: guard(CapVec::new(), alloc),
            build_caller: &build_caller_lir,
            build_leaf: &build_leaf_lir,
        };
        let promoted = optimize_export_all_par_with_calls(
            &walk,
            &rows,
            |r| r == r_main,
            |r| r == r_leaf || r == r_other,
            |_| true,
            direct_calls,
            &mut mb4,
            opts_thin,
            shared,
            alloc,
            &SequentialLtoRunner,
            &cache,
        )
        .expect("summary promoted thin run");
        assert_eq!(
            promoted.times.lto_thin_recompiled, 2,
            "making leaf inlineable must recompile leaf + its direct caller lib_outer only"
        );
        assert_eq!(
            promoted.times.lto_thin_cache_hits,
            n - 2,
            "2-hop caller ws_main and unrelated lib_other must stay cached"
        );
        let outer_inlined = promoted.rows.iter().find_map(|r| match r {
            LtoRowResult::Cached { row, inlined_bodies, .. } if *row == r_outer => Some(*inlined_bodies),
            LtoRowResult::Inline(b) if b.row == r_outer => Some(b.inlined_bodies),
            _ => None,
        });
        assert!(
            outer_inlined.is_some_and(|c| c >= 1),
            "direct caller lib_outer must inline lib_leaf once summary becomes inlineable (got {outer_inlined:?})"
        );

        // 5. Editing an inlineable leaf again invalidates leaf + direct caller (soundness!),
        //    still stopping cleanly before 2-hop ws_main!
        cache.lir_keys.borrow_mut()[r_leaf] = Some([0xDD; 32]);
        let mut mb5 = ThinMockBuilder {
            sym_outer,
            sym_leaf,
            leaf_addend: 29,
            leaf_inline_never: false,
            built_rows: guard(CapVec::new(), alloc),
            build_caller: &build_caller_lir,
            build_leaf: &build_leaf_lir,
        };
        let edited_inlineable = optimize_export_all_par_with_calls(
            &walk,
            &rows,
            |r| r == r_main,
            |r| r == r_leaf || r == r_other,
            |_| true,
            direct_calls,
            &mut mb5,
            opts_thin,
            shared,
            alloc,
            &SequentialLtoRunner,
            &cache,
        )
        .expect("edited inlineable leaf thin run");
        assert_eq!(edited_inlineable.times.lto_thin_recompiled, 2);
        assert_eq!(edited_inlineable.times.lto_thin_cache_hits, n - 2);

        // 6. Control: LtoMode::Full on the exact same shared cache derives disjoint keys (zero
        //    TwoValues collision) and invalidates all 3 functions in the caller chain on leaf edit.
        let mut opts_full = ExportLtoOpts::for_export_full(blaze_emit::Isa {
            arch: blaze_emit::Arch::Arm64,
            lse: true,
            os: blaze_emit::Os::MacOs,
        });
        opts_full.machine = arm64_machine();
        opts_full.tier_policy = AotTierPolicy::OptAll;
        let mut mb6 = ThinMockBuilder {
            sym_outer,
            sym_leaf,
            leaf_addend: 29,
            leaf_inline_never: true,
            built_rows: guard(CapVec::new(), alloc),
            build_caller: &build_caller_lir,
            build_leaf: &build_leaf_lir,
        };
        let full_cold = optimize_export_all_par_with_calls(
            &walk,
            &rows,
            |r| r == r_main,
            |r| r == r_leaf || r == r_other,
            |_| true,
            direct_calls,
            &mut mb6,
            opts_full,
            shared,
            alloc,
            &SequentialLtoRunner,
            &cache,
        )
        .expect("full lto over same cache");
        assert_eq!(full_cold.rebuilt_sccs, n, "Full mode keys must be strictly disjoint from Thin mode keys");
        assert_eq!(full_cold.times.lto_thin_cache_hits, 0);
        assert_eq!(full_cold.times.lto_thin_recompiled, 0);

        cache.lir_keys.borrow_mut()[r_leaf] = Some([0xEE; 32]);
        let mut mb7 = ThinMockBuilder {
            sym_outer,
            sym_leaf,
            leaf_addend: 31,
            leaf_inline_never: true,
            built_rows: guard(CapVec::new(), alloc),
            build_caller: &build_caller_lir,
            build_leaf: &build_leaf_lir,
        };
        let full_edit = optimize_export_all_par_with_calls(
            &walk,
            &rows,
            |r| r == r_main,
            |r| r == r_leaf || r == r_other,
            |_| true,
            direct_calls,
            &mut mb7,
            opts_full,
            shared,
            alloc,
            &SequentialLtoRunner,
            &cache,
        )
        .expect("full lto edit leaf");
        assert_eq!(
            (full_edit.cached_sccs, full_edit.rebuilt_sccs),
            (1, 3),
            "Full mode control must transitively invalidate the full 3-fn caller chain"
        );
    }

    #[test]
    fn blztns01_thin_summary_codec_round_trips_and_rejects_corruption() {
        let sum_yes = ThinNodeSummary { is_inline_candidate: true, summary_hash: [0x5A; 32] };
        let sum_no = ThinNodeSummary { is_inline_candidate: false, summary_hash: [0xA5; 32] };

        let enc_yes = encode_thin_summary(sum_yes);
        let enc_no = encode_thin_summary(sum_no);
        assert_eq!(decode_thin_summary(&enc_yes), Some(sum_yes));
        assert_eq!(decode_thin_summary(&enc_no), Some(sum_no));

        // Truncated, bad magic, and invalid bool flag bytes are strictly refused (Rule 3).
        assert!(decode_thin_summary(&enc_yes[..40]).is_none());
        let mut bad_magic = enc_yes;
        bad_magic[0] ^= 0xFF;
        assert!(decode_thin_summary(&bad_magic).is_none());
        let mut bad_flag = enc_yes;
        bad_flag[8] = 2;
        assert!(decode_thin_summary(&bad_flag).is_none());
    }
}
