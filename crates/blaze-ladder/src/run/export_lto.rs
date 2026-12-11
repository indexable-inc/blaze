//! Shared pieces of whole-program cross-function LIR inlining and LTO for `blaze build --release`;
//! the driver is `all_crates` (`export_lto_all.rs`, [`optimize_export_all_par_cached`]), re-exported here.
//!
//! This file holds what the driver and `blaze-cli` share: the options ([`ExportLtoOpts`]), the
//! typed error ([`ExportLtoError`]), the cache and progress/clock seams ([`ExportLtoCache`],
//! [`LtoProgressSink`]) and timings ([`ExportLtoTimes`]), the `BLZLIR02` pre-LTO [`BuiltLir`]
//! codec ([`encode_built_lir`], [`decode_built_lir`]) and its key ([`built_lir_cache_key`]), the
//! IEEE-754 libm call lowering run before inlining ([`prepare_built_lir_in_place`]), static
//! loop-heat scoring for hot-body ranking, and the non-seed keep/expand filters.

use core::alloc::Allocator;
use core::fmt;

use blaze_code::record::{Subject, Symbol, Target as CodeTarget, TrapKind, TrapSource};
use blaze_emit::Isa;
use blaze_hash::{FixedState, Map};
use blaze_hex::Hex;
use blaze_lir::{
    Block, BlockKind, Field, Flags, Layout, Op, Ty, VerifyError,
    body::BodyId,
    func::{Conv, FnAttrs, Inline, ParamKind, RefId, RefKind, SigId, SigRec},
    inline::InlinePolicy,
    op::{Word, walk},
    pgo::{PgoRecordError, PgoSiteTable},
    simplify::SimplifyError,
    verify,
};
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, SharedAlloc, SpinMutex, SpinMutexOpts, Vec, Yield};
use blaze_tier::{Arch, Machine};
use blaze_typeck::ItemKey;

// `Maker`, `RecordsProgram` and `Typing` are re-imported by `all_crates` through `super::`.
use super::{BuiltCallee, BuiltForeignStatic, BuiltLir, Maker, RecordsProgram, Typing};
pub use crate::code_records::export_machine;
use crate::code_records::CodeRecordError;
use crate::guarded::{dedup_sorted, guard};
use crate::run::RunError;

#[path = "export_lto_all.rs"]
mod all_crates;
pub use all_crates::{
    CachedLtoStatus, CachedLtoView, ExportAllLtoOut, ExportLirBuilder, LtoRowResult,
    MakerLirBuilder, decode_lto_scc_header, extract_direct_calls, optimize_export_all_par_cached,
    optimize_export_all_par_with_calls,
};

pub use blaze_lir::lto::{
    DagOutputs as ExportLtoDagOutputs, DagReadyHeap as ExportLtoDagReadyHeap,
    LtoNodeWatch as ExportLtoNodeWatch, LtoRunner as ExportLtoRunner,
    run_dag_sequential as export_lto_run_dag_sequential,
};
pub use blaze_lir::simplify::SimplifyError as ExportLtoSimplifyError;
pub use blaze_tier::Machine as ExportLtoMachine;

/// Upper bound on transitive `ImportedRef` resolution hops (Rule 18).
const MAX_IMPORT_HOPS: usize = 32;
/// Exponential decay ratio (`3/4` persisted + fresh static baseline) when merging a persisted
/// cross-worktree `BPG1` PGO record into export LTO (Rule 86).
const PGO_DECAY_NUM: u64 = 3;
const PGO_DECAY_DEN: u64 = 4;
/// Baseline static weight assigned by `PgoSiteTable::estimate_static` to non-cold straight-line
/// bodies without loops. Only bodies strictly hotter than this baseline (either containing loops,
/// observed hot in a persisted `BPG1` profile, or directly calling a hot leaf kernel) enter
/// [`ExportAllLtoOut::hot_symbols`].
const STATIC_STRAIGHT_LINE_WEIGHT: u64 = 10;
/// Minimum own ranking heat (`loop_score + pgo_weight`) for a 0-call leaf body to qualify as a
/// hot leaf kernel that propagates 1-hop heat to its direct callers. A depth-1 leaf with `>= 2`
/// loop blocks (`loop_score >= 20`) or hot persisted PGO weight qualifies, while 0-loop
/// straight-line wrappers (`own_score == STATIC_STRAIGHT_LINE_WEIGHT`) stay out.
const HOT_LEAF_THRESHOLD: u64 = 20;
/// Divisor for 1-hop hot-caller heat propagation (`callee_heat / HOT_CALLER_HEAT_DIV`).
const HOT_CALLER_HEAT_DIV: u64 = 4;
/// Cap loop nesting depth exponent so `10u64.saturating_pow(depth)` stays well within `u64`.
const MAX_LOOP_DEPTH_EXP: u32 = 6;
/// Maximum distinct loop headers analyzed per function when scoring static loop heat (Rule 18).
const MAX_LOOP_HEADERS: usize = 256;
/// Hash domain for deterministic export PGO profile digests (`blaze_export::Profile::digest`).
const EXPORT_PGO_PROFILE_DOMAIN: &str = "blaze v2 export pgo profile 1";

/// Explicit policy for [`AotTierPolicy::PgoGated`] when no persisted `BPG1` PGO profile is
/// loaded (`pgo_bytes.is_none()`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NoPgoBehavior {
    /// Explicit `--opt-all` behavior without PGO: optimize every non-`#[cold]`,
    /// non-`#[noreturn]` function with full ThinLTO + Zero-ABI + `EmitProfile::Opt`.
    OptAll,
    /// Default for unprofiled export: use [`blaze_emit::EmitProfile::Opt`] for nested,
    /// multi-block, and explicitly inlined loop cores, [`blaze_emit::EmitProfile::MidOpt`]
    /// for simpler loops, and [`blaze_emit::EmitProfile::Fast`] for straight-line bodies.
    StaticLoopsOnly,
    /// Keep all unprofiled functions at `EmitProfile::Fast`.
    FastOnly,
}

/// Tiering policy for standalone `--aot-experimental` / `--release` export codegen and ThinLTO.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AotTierPolicy {
    /// Default export policy. With persisted PGO, bodies at or above the cumulative cutoff
    /// use `EmitProfile::Opt`. Executed loops below the cutoff use `Opt` for static hot cores
    /// and `MidOpt` for simpler loops. Without persisted PGO, `without_pgo` selects the policy.
    PgoGated {
        /// Ceiling on the effective persisted weight cutoff for `EmitProfile::Opt`.
        /// Defaults to 100, matching `pgo_store::JIT_EXECUTED_BODY_WEIGHT`.
        min_pgo_weight: u64,
        /// Apply static loop tiering to zero-weight bodies under a partial PGO profile.
        promote_unprofiled_loops: bool,
        /// Explicit policy when no persisted PGO profile is loaded (`pgo_bytes.is_none()`).
        without_pgo: NoPgoBehavior,
    },
    /// `--opt-all`: run full ThinLTO + Zero-ABI + `EmitProfile::Opt` on every non-`#[cold]`,
    /// non-`#[noreturn]` function regardless of PGO weights.
    OptAll,
}

impl AotTierPolicy {
    pub const fn pgo_gated_default() -> Self {
        Self::PgoGated {
            min_pgo_weight: 100,
            promote_unprofiled_loops: true,
            without_pgo: NoPgoBehavior::StaticLoopsOnly,
        }
    }

    /// `--fast-dev` policy: keeps every cold / unprofiled function on `OptTier::FastDev`
    /// (`EmitProfile::Fast`, skipping expensive GVN/LICM/inlining/peephole/coalescing passes)
    /// while still optimizing PGO-hot functions when a `BPG1` profile is present.
    pub const fn fast_dev() -> Self {
        Self::PgoGated {
            min_pgo_weight: 100,
            promote_unprofiled_loops: false,
            without_pgo: NoPgoBehavior::FastOnly,
        }
    }

    /// Resolves the effective tiering policy given whether a persisted `BPG1` PGO profile is
    /// loaded.
    ///
    /// When `!has_pgo` and `without_pgo == NoPgoBehavior::OptAll`, canonicalizes to
    /// [`Self::OptAll`] so explicit `NoPgoBehavior::OptAll` and `--opt-all` execute identically
    /// and share 100% of `BLZOLT01` SCC cache keys (Rule 21).
    pub const fn resolve(self, has_pgo: bool) -> Self {
        match self {
            Self::OptAll => Self::OptAll,
            Self::PgoGated { without_pgo: NoPgoBehavior::OptAll, .. } if !has_pgo => Self::OptAll,
            other => other,
        }
    }
}

pub const PGO_HOT_COVERAGE_NUM: u64 = 95;
pub const PGO_HOT_COVERAGE_DEN: u64 = 100;

/// Finds the lightest body needed to cover 95% of persisted execution weight,
/// capped by the configured threshold. Bodies tied at the cutoff qualify together.
pub fn pgo_cumulative_hot_cutoff(
    pgo: &PgoSiteTable<SharedAlloc<'static>>,
    min_pgo_weight: u64,
    alloc: Alloc<'_>,
) -> u64 {
    if min_pgo_weight == 0 {
        return 0;
    }
    let bodies = pgo.body_entries();
    let mut weights = with alloc = alloc {
        guard(CapVec::with_capacity(bodies.len()), alloc)
    };
    let mut total = 0u128;
    for entry in bodies.iter().filter(|entry| entry.weight > 0) {
        total += u128::from(entry.weight);
        with alloc = alloc {
            weights.0.push(entry.weight);
        }
    }
    // Both tables are sorted by BodyId. An explicit weight, including zero,
    // takes precedence over a body's call-site weights.
    let mut explicit = bodies.iter().peekable();
    let mut sites = pgo.site_entries().iter().peekable();
    while let Some(first) = sites.next() {
        let body = first.caller;
        let mut weight = first.weight;
        while let Some(site) = sites.next_if(|site| site.caller == body) {
            weight = weight.saturating_add(site.weight);
        }
        while explicit.next_if(|entry| entry.body < body).is_some() {}
        if weight > 0 && !explicit.peek().is_some_and(|entry| entry.body == body) {
            total += u128::from(weight);
            with alloc = alloc {
                weights.0.push(weight);
            }
        }
    }
    weights.0.sort_unstable_by(|a, b| b.cmp(a));
    // ceil(total * num / den), without multiplying the entire total.
    let num = u128::from(PGO_HOT_COVERAGE_NUM);
    let den = u128::from(PGO_HOT_COVERAGE_DEN);
    let target = total / den * num + (total % den * num).div_ceil(den);
    let mut accumulated = 0u128;
    for &weight in weights.0.iter() {
        accumulated += u128::from(weight);
        if accumulated >= target {
            return weight.min(min_pgo_weight).max(1);
        }
    }
    min_pgo_weight
}

/// LTO strategy for standalone native export (`LtoMode::Thin` default vs `LtoMode::Full`).
#[derive(Clone, Copy, PartialEq, Eq, Default, Hash, Debug)]
pub enum ExportLtoMode {
    /// Default item-incremental ThinLTO: keys each optimized function's store `CodeRecord`
    /// strictly by `(item_lir_hash, direct_callee_inline_summaries, opt_tier, target)` with
    /// 1-hop summary-tracked inlining and zero global whole-program state invalidation.
    #[default]
    Thin,
    /// Whole-program LTO + ICF across all reachable functions (bottom-up Tarjan SCC Merkle cache,
    /// multi-hop inlining, cross-SCC Zero-ABI / `CallClobbers` / escape propagation, deferred
    /// dead-stripping, and pre-emit ICF dedup) for explicit releases and benchmarks.
    Full,
}

/// Configuration for [`optimize_export_all_par_cached`] (Rule 83: one options struct).
#[derive(Clone, Copy, Debug)]
pub struct ExportLtoOpts<'b> {
    /// Target host machine features (typically from [`export_machine`]).
    pub machine: Machine,
    /// Standalone LTO mode: [`ExportLtoMode::Thin`] (default item-incremental) or
    /// [`ExportLtoMode::Full`] (explicit whole-program LTO + ICF).
    pub lto_mode: ExportLtoMode,
    /// Maximum LIR instruction count for keeping a non-workspace callee in the LTO module.
    pub max_callee_insts: usize,
    /// Maximum LIR instruction count for keeping a `#[inline(always)]` non-workspace callee.
    pub max_always_inline_insts: usize,
    /// Maximum LIR instruction count for keeping a reachable non-cold library caller (e.g.
    /// `serde_json::Deserializer::parse_value`, derived `Visitor::visit_map`,
    /// `core::slice::sort::drift::sort`, `hashbrown::RawTable::find`) in the LTO module so its
    /// own small callees inline bottom-up into it and it emits with host-ISA opt codegen.
    pub max_caller_insts: usize,
    /// Cross-function inlining policy handed to `blaze_lir::lto::lto_optimize_module_par`.
    pub policy: InlinePolicy,
    /// Optional persisted `BPG1` PGO binary record merged with static cold-start estimates
    /// via exponential decay before LTO inlining and hot-function layout ranking.
    pub pgo_bytes: Option<&'b [u8]>,
    /// Sorted body identities whose persisted profile weights the PGO guard admitted for Stage B.
    pub stage_b_admitted: &'b [BodyId],
    /// Tiering policy selecting `EmitProfile::Fast` vs full ThinLTO + Zero-ABI +
    /// `EmitProfile::Opt` per body (default: [`AotTierPolicy::pgo_gated_default`]).
    pub tier_policy: AotTierPolicy,
    /// Optional direct in-memory [`BuiltLir`] slab handed off from an in-process lowering pass so
    /// continuous Kahn LTO workers consume pre-lowered LIR directly with zero `BLZLIR02`
    /// serialization/decode round-trip. Transport-only: never hashed into `BLZOLT01` keys.
    pub in_memory_lir: Option<&'b InMemoryLirSlab>,
}

impl ExportLtoOpts<'static> {
    /// Release export defaults: item-incremental [`ExportLtoMode::Thin`] with non-cold library
    /// callers kept up to `32_768` pre-SROA LIR insts and summary-tracked cross-function inlining.
    pub fn for_export(isa: Isa) -> Self {
        Self {
            machine: export_machine(isa),
            lto_mode: ExportLtoMode::Thin,
            max_callee_insts: 512,
            max_always_inline_insts: 1024,
            max_caller_insts: 32_768,
            policy: InlinePolicy {
                cost_threshold: 120,
                max_callee_insts: 256,
                hot_multiplier: 4,
                hot_weight_threshold: 10,
                max_depth: 16,
                max_growth: 6144,
                allow_external_refs: true,
                allow_loops: true,
            },
            pgo_bytes: None,
            stage_b_admitted: &[],
            tier_policy: AotTierPolicy::pgo_gated_default(),
            in_memory_lir: None,
        }
    }

    /// Explicit whole-program LTO + ICF export configuration ([`ExportLtoMode::Full`]) for final
    /// milestone releases and benchmarks.
    pub fn for_export_full(isa: Isa) -> Self {
        Self { lto_mode: ExportLtoMode::Full, ..Self::for_export(isa) }
    }
}

/// Why whole-program export LTO stopped, naming the symbol and rule (Rule 19, Rule 3).
#[derive(Debug)]
pub enum ExportLtoError {
    /// A reached instance row lacked a runnable grant when rebuilding LIR.
    NotRunnable { symbol: [u8; 32], tabled: ItemKey },
    /// Building LIR for one reached instance failed.
    BuildLir { symbol: [u8; 32], error: RunError },
    /// Decoding an explicit persisted `BPG1` PGO record failed.
    PgoRecord(PgoRecordError),
    /// `blaze_lir::lto::lto_optimize_module` refused the module.
    Optimize(SimplifyError),
    /// Stage B optimization refused the pre-LTO body.
    StageB { symbol: [u8; 32], error: blaze_air::opt::StageBOptError },
    /// A post-LTO function failed LIR verification.
    Verify { symbol: [u8; 32], error: VerifyError },
    /// An `ImportedRef` pointed to a body not present in the LTO module.
    UnresolvedImport { symbol: [u8; 32], source: [u8; 32] },
    /// A transitive `ImportedRef` chain exceeded [`MAX_IMPORT_HOPS`].
    ImportCycle { symbol: [u8; 32] },
    /// An `ImportedRef` named a reference id or place outside its originating body's table.
    BadRef { symbol: [u8; 32], what: &'static str, ref_id: u32 },
    /// An `ImportedRef` kind disagreed with its originating body's `RefRec` kind.
    RefKindMismatch { symbol: [u8; 32], ref_id: u32 },
    /// Emitting or sealing the post-LTO `CodeRecord` failed.
    Record { symbol: [u8; 32], error: CodeRecordError },
    /// A content-addressed LTO cache record failed lossless decode (Rule 3: no silent fallback).
    CorruptCache { what: &'static str, key: [u8; 32] },
    /// A cached `BuiltLir` record under `key` did not decode, for the cause named.
    CorruptBuiltLir { key: [u8; 32], error: BuiltLirDecodeError },
    /// An LTO SCC record (`BLZOLT01`) read as a hit in the first pass was gone when its headers
    /// were read again under `key`: no row is absorbed from a record that is not there.
    CacheRecordGone { key: [u8; 32] },
    /// A post-LTO emitted `CodeRecord` or vtable datum failed decode during target verification.
    DecodeRecord { symbol: [u8; 32], what: &'static str },
    /// A post-LTO emitted body or vtable referenced a target neither in `Walk` nor in any LTO
    /// origin's declared tables (Rule 3: export never leaves a hole).
    MissingDeclared { from: [u8; 32], target: CodeTarget },
    /// A walked instance row lacked its pre-LTO `BLZLIR02` payload in both the store and
    /// [`ExportLtoCache::unkeyed_lir`] (Rule 3: export LTO never silently re-lowers on a miss).
    MissingBuiltLir { symbol: [u8; 32] },
}

impl fmt::Display for ExportLtoError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ExportLtoError::NotRunnable { symbol, tabled } => write!(
                f,
                "export LTO: reached fn {:#x} (symbol {}) has no runnable proof (export_lto.rs)",
                tabled.0,
                Hex(symbol)
            ),
            ExportLtoError::BuildLir { symbol, error } => {
                write!(f, "export LTO: building LIR for {}: {error} (export_lto.rs)", Hex(symbol))
            }
            ExportLtoError::PgoRecord(error) => {
                write!(f, "export LTO: persisted BPG1 PGO record refused: {error} (export_lto.rs)")
            }
            ExportLtoError::Optimize(error) => {
                write!(f, "export LTO: module inlining failed: {error} (export_lto.rs)")
            }
            ExportLtoError::StageB { symbol, error } => {
                write!(f, "export LTO: Stage B optimization failed for {}: {error}", Hex(symbol))
            }
            ExportLtoError::Verify { symbol, error } => {
                write!(f, "export LTO: post-LTO LIR failed verify for {}: {error} (export_lto.rs)", Hex(symbol))
            }
            ExportLtoError::UnresolvedImport { symbol, source } => write!(
                f,
                "export LTO: imported ref in {} names unknown source body {} (export_lto.rs)",
                Hex(symbol),
                Hex(source)
            ),
            ExportLtoError::ImportCycle { symbol } => write!(
                f,
                "export LTO: transitive imported ref chain in {} exceeded {MAX_IMPORT_HOPS} hops (export_lto.rs)",
                Hex(symbol)
            ),
            ExportLtoError::BadRef { symbol, what, ref_id } => write!(
                f,
                "export LTO: bad {what} (ref {ref_id}) while resolving imports in {} (export_lto.rs)",
                Hex(symbol)
            ),
            ExportLtoError::RefKindMismatch { symbol, ref_id } => write!(
                f,
                "export LTO: imported ref {ref_id} in {} disagreed with originating RefRec kind (export_lto.rs)",
                Hex(symbol)
            ),
            ExportLtoError::Record { symbol, error } => {
                write!(f, "export LTO: emitting code record for {}: {error} (export_lto.rs)", Hex(symbol))
            }
            ExportLtoError::CorruptCache { what, key } => {
                write!(f, "export LTO: corrupt cached {what} under key {} (export_lto.rs)", Hex(key))
            }
            ExportLtoError::CorruptBuiltLir { key, error } => {
                write!(f, "export LTO: corrupt cached BuiltLir under key {}: {error} (export_lto.rs)", Hex(key))
            }
            ExportLtoError::CacheRecordGone { key } => write!(
                f,
                "export LTO: the cached BLZOLT01 record under key {} was found, then gone on its second read (export_lto_all.rs)",
                Hex(key)
            ),
            ExportLtoError::DecodeRecord { symbol, what } => {
                write!(f, "export LTO: decoding post-LTO {what} for {} failed (export_lto.rs)", Hex(symbol))
            }
            ExportLtoError::MissingDeclared { from, target } => write!(
                f,
                "export LTO: post-LTO function {} references {:?} {} with no declaration in walk or LTO origins (export_lto.rs)",
                Hex(from),
                target.space,
                target.symbol
            ),
            ExportLtoError::MissingBuiltLir { symbol } => write!(
                f,
                "export LTO: missing pre-LTO BLZLIR02 payload for {} — export_walk did not persist it (export_lto.rs)",
                Hex(symbol)
            ),
        }
    }
}

impl core::error::Error for ExportLtoError {}

/// Fine-grained sub-phase timings, cache hit counters, tier breakdown, and pre-emit LIR dedup
/// counters for [`optimize_export_all_par_cached`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ExportLtoTimes {
    pub bfs_ns: u64,
    pub pgo_ns: u64,
    pub inline_ns: u64,
    pub prep_ns: u64,
    pub emit_ns: u64,
    pub lir_hits: usize,
    pub lir_misses: usize,
    pub emit_hits: usize,
    pub emit_misses: usize,
    /// Item-incremental ThinLTO (`LtoMode::Thin`) cached `CodeRecord` hits (0 ms re-opt).
    pub lto_thin_cache_hits: usize,
    /// Item-incremental ThinLTO (`LtoMode::Thin`) functions re-optimized & recompiled.
    pub lto_thin_recompiled: usize,
    /// Bodies emitted through full 25-pass `EmitProfile::Opt`.
    pub hot_pgo_opt_bodies: usize,
    /// Bodies emitted through lean `EmitProfile::MidOpt` (`aegraph` + LICM + BCE + `mra`).
    pub mid_opt_bodies: usize,
    /// Bodies emitted through `EmitProfile::Fast` (`mra_fast`).
    pub cold_fast_bodies: usize,
    /// Cold AArch64 (`EmitProfile::Fast`) bodies streamed through `AirToSink` to `DirectFastIselSink`
    /// (`allocate_mfunc_fast` -> `mverify(PostRa)` -> `mencode_preverified`, Unlock #3 Phase 2).
    pub direct_isel_hits: usize,
    /// Cold AArch64 (`EmitProfile::Fast`) bodies sent to the general sink by tier policy.
    pub direct_isel_unsupported: usize,
    /// Singleton SCC duplicates folded before SCC optimization & codegen via canonical BLAKE3
    /// pre-emit LIR content hashing (Unlock #1 Phase 1).
    pub pre_emit_lir_dedup_folded: usize,
}

/// Lock-free live progress sink for whole-program all-crate ThinLTO (Rule 14, Rule 30).
/// Workers stamp active walk rows with zero locks and emit throttled `Step::Activity` snapshots
/// (`verb: "lto"`) with live `(done/total)` and top-3 active function names.
pub trait LtoProgressSink: Sync {
    /// Announces the total number of eligible LTO nodes for the progress bar denominator.
    fn set_total(&self, _total: usize) {}
    /// Records `count` nodes completed directly (e.g. `BLZOLT01` cache hits or skipped rows).
    fn add_completed(&self, _count: usize) {}
    /// Marks a worker starting LTO emission on walk `row`, returning an opaque active-slot id.
    fn begin_row(&self, _row: usize) -> Option<usize> {
        None
    }
    /// Marks the worker finished with `slot`, incrementing completed count when `completed`.
    fn end_row(&self, _slot: Option<usize>, _completed: bool) {}
}

/// Pre-lowered in-memory [`BuiltLir`] + walk declarations handed directly into export LTO without
/// serializing to or decoding from `BLZLIR02` bytes.
pub struct InMemoryBuiltLir {
    pub built: BuiltLir<SharedAlloc<'static>>,
    pub declared: Vec<DeclaredRow, SharedAlloc<'static>>,
}

/// Deterministic approximate byte-weight estimate for one [`BuiltLir`] body used to rank
/// heaviest straggler SCCs first in upfront LPT critical-path scheduling.
#[inline]
pub fn built_lir_size_hint(built: &BuiltLir<SharedAlloc<'static>>) -> usize {
    let v = built.func.view();
    v.len()
        .saturating_mul(16)
        .saturating_add(v.blocks().saturating_mul(32))
        .max(1)
}

/// Zero-sized yielder for [`InMemoryLirSlab`] slots, which only ever call non-blocking `try_lock`.
struct SlabNoYield;

impl Yield for SlabNoYield {
    #[inline]
    fn yield_now(&self) {
        core::hint::spin_loop();
    }
}

/// Uncontended per-row `Sync` slab of pre-lowered [`InMemoryBuiltLir`] bodies for direct
/// zero-decode handoff into continuous Kahn LTO workers (Rule 16, Rule 100).
///
/// Each walk row owns an independent [`blaze_own::SpinMutex`] slot so parallel SCC workers consume
/// their assigned rows via non-blocking `try_lock().take()` with zero contention and zero `unsafe`,
/// while `size_hints` exposes O(1) lock-free pre-LTO body size estimates for LPT priority ordering.
pub struct InMemoryLirSlab {
    slots: Vec<SpinMutex<Option<InMemoryBuiltLir>, SlabNoYield>, SharedAlloc<'static>>,
    size_hints: Vec<u32, SharedAlloc<'static>>,
    hits: core::sync::atomic::AtomicUsize,
}

impl fmt::Debug for InMemoryLirSlab {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("InMemoryLirSlab")
            .field("rows", &self.slots.len())
            .field("hits", &self.hits.load(core::sync::atomic::Ordering::Relaxed))
            .finish()
    }
}

impl InMemoryLirSlab {
    /// Allocates an empty slab sized for `row_count` walk rows.
    pub fn with_rows_in(row_count: usize, shared: SharedAlloc<'static>) -> Self {
        let mut slots = Vec::with_capacity_in(row_count, shared);
        for _ in 0..row_count {
            slots.push(SpinMutex::new(SpinMutexOpts {
                name: "export: in-memory BuiltLir slot",
                value: None,
                yielder: SlabNoYield,
                rounds: blaze_own::spin::SPIN_ROUNDS,
            }));
        }
        let mut size_hints = Vec::with_capacity_in(row_count, shared);
        size_hints.resize(row_count, 0);
        Self {
            slots,
            size_hints,
            hits: core::sync::atomic::AtomicUsize::new(0),
        }
    }

    /// Inserts a pre-lowered [`BuiltLir`] and its declarations at walk `row`, recording its O(1)
    /// LPT size hint.
    pub fn insert(
        &mut self,
        row: usize,
        built: BuiltLir<SharedAlloc<'static>>,
        declared: Vec<DeclaredRow, SharedAlloc<'static>>,
    ) {
        if row >= self.slots.len() {
            let needed = row.saturating_add(1);
            while self.slots.len() < needed {
                self.slots.push(SpinMutex::new(SpinMutexOpts {
                    name: "export: in-memory BuiltLir slot",
                    value: None,
                    yielder: SlabNoYield,
                    rounds: blaze_own::spin::SPIN_ROUNDS,
                }));
                self.size_hints.push(0);
            }
        }
        let hint = u32::try_from(built_lir_size_hint(&built)).unwrap_or(u32::MAX).max(1);
        if let Some(h) = self.size_hints.get_mut(row) {
            *h = hint;
        }
        if let Some(slot) = self.slots.get_mut(row) {
            *slot.get_mut() = Some(InMemoryBuiltLir { built, declared });
        }
    }

    /// Returns `true` iff walk `row` was populated in this slab (O(1), lock-free).
    #[inline]
    pub fn has_row(&self, row: usize) -> bool {
        self.size_hints.get(row).copied().unwrap_or(0) > 0
    }

    /// Returns the O(1) lock-free approximate byte-size hint for walk `row`, if populated.
    #[inline]
    pub fn size_hint(&self, row: usize) -> Option<usize> {
        let h = self.size_hints.get(row).copied().unwrap_or(0);
        (h > 0).then(|| usize::try_from(h).unwrap_or(usize::MAX))
    }

    /// Borrows the in-memory [`InMemoryBuiltLir`] for walk `row` without consuming or cloning it
    /// (used by parallel pre-emit BLAKE3 LIR content-hash dedup before Kahn DAG execution).
    pub fn with_ref<R>(&self, row: usize, f: impl FnOnce(&InMemoryBuiltLir) -> R) -> Option<R> {
        if !self.has_row(row) {
            return None;
        }
        let slot = self.slots.get(row)?;
        let guard = slot.try_lock()?;
        guard.as_ref().map(f)
    }

    /// Consumes the in-memory [`InMemoryBuiltLir`] for walk `row` without cloning or decoding
    /// `BLZLIR02` bytes. Safe to call concurrently from distinct SCC workers.
    pub fn take(&self, row: usize) -> Option<InMemoryBuiltLir> {
        if !self.has_row(row) {
            return None;
        }
        let slot = self.slots.get(row)?;
        let item = slot.try_lock()?.take()?;
        self.hits.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
        Some(item)
    }

    /// Number of direct zero-decode in-memory handoffs served by this slab (Rule 23 telemetry).
    #[inline]
    pub fn hits(&self) -> usize {
        self.hits.load(core::sync::atomic::Ordering::Relaxed)
    }
}

/// Lock-free `Sync` read-only cache view for parallel LTO workers (`BLZOLT01` SCC hit probing,
/// `BLZLIR02` zero-copy parallel decode, and `InlineBody` parallel frontier reloads; Rule 16,
/// Rule 51).
///
/// Production implementations (`HomeLtoCache` backed by `blaze_cas::plain::Snapshot`) serve
/// committed and sealed-arena segments directly from memory-mapped pages with zero locks, zero
/// copies, and zero syscalls. Records written later in the same LTO run that are absent from the
/// snapshot return `false` here and fall back to the coordinator's [`ExportLtoCache`].
pub trait ExportLtoSyncReader: Sync {
    /// Monotonic nanoseconds for measuring worker phases.
    fn now_ns(&self) -> u64 {
        0
    }

    /// Probes `key` in parallel; if found, invokes `on_hit(bytes)` with the borrowed record bytes
    /// and returns `true`, else returns `false`.
    fn get_slice_with(&self, key: [u8; 32], on_hit: &mut dyn FnMut(&[u8])) -> bool;
    /// Optional `Sync` direct in-memory [`BuiltLir`] handoff for walk `row`, bypassing `BLZLIR02`
    /// decode when the caller already lowered LIR in this process.
    fn take_in_memory_lir(&self, _row: usize) -> Option<InMemoryBuiltLir> {
        None
    }
    /// Optional `Sync` O(1) pre-LTO LIR size hint (in bytes) for walk `row` used for upfront LPT
    /// critical-path priority computation before decoding `BLZLIR02`.
    fn lir_size_hint(&self, _row: usize) -> Option<usize> {
        None
    }
}

/// Content-addressed local cache and monotonic clock seam for whole-program export LTO
/// (Rule 14, Rule 21, Rule 51, Rule 75).
///
/// Read-only snapshot lookups fan out in parallel across workers via [`ExportLtoCache::sync_reader`]
/// when available, while mutations and batched persistence ([`ExportLtoCache::put_batch`]) run on
/// the coordinator seam. Entries live strictly in local host storage (`Namespace::LOCAL`).
pub trait ExportLtoCache {
    /// Returns the content-addressed key for the pre-LTO lowered `BuiltLir` of walk `row` under
    /// `machine` (covering body inputs, `content_key`, `machine`, `blaze_lir::persist::SCHEMA`,
    /// and producer identity). Returns `None` if this row cannot be keyed safely.
    fn lir_key(&self, _row: usize, _machine: Machine) -> Option<[u8; 32]> {
        None
    }
    /// Returns walk-captured `BLZLIR02` bytes for an unkeyed row (`lir_key(...) == None`),
    /// avoiding any fallback re-lowering during export LTO (Rule 3).
    fn unkeyed_lir(&self, _row: usize) -> Option<&[u8]> {
        None
    }
    /// Optional direct in-memory [`BuiltLir`] handoff for walk `row` when the caller just lowered
    /// LIR in the same run, bypassing `BLZLIR02` serialization and decoding.
    fn take_in_memory_lir(&self, _row: usize) -> Option<InMemoryBuiltLir> {
        None
    }
    /// Optional O(1) pre-LTO LIR size hint (in bytes) for walk `row` for LPT critical-path
    /// scheduling.
    fn lir_size_hint(&self, _row: usize) -> Option<usize> {
        None
    }
    /// Canonical compiler producer + ABI/format identity hashed into every `BLZOLT01` post-LTO
    /// emit cache key so different `blaze` versions or emitter/driver builds sharing
    /// `~/.blaze/store` can never collide on one key (Rule 21, Rule 54). `None` disables emit
    /// caching.
    fn producer_digest(&self) -> Option<LtoProducerId> {
        None
    }
    /// Optional lock-free `Sync` read-only snapshot view for parallel worker reads (`BLZOLT01`
    /// SCC hit probes, zero-copy `BLZLIR02` parallel decode, and `InlineBody` frontier reloads).
    fn sync_reader(&self) -> Option<&dyn ExportLtoSyncReader> {
        None
    }
    /// Fetches a previously stored LTO cache payload by its 32-byte key.
    fn get(&self, _key: [u8; 32], _alloc: SharedAlloc<'static>) -> Option<Vec<u8, SharedAlloc<'static>>> {
        None
    }
    /// Zero-copy cache probe callback: returns `Some(true)` if `key` hit and `on_hit` ran,
    /// `Some(false)` if `key` missed, or `None` if zero-copy borrows are unavailable (caller falls
    /// back to [`Self::get`]).
    fn get_slice_with(&self, _key: [u8; 32], _on_hit: &mut dyn FnMut(&[u8])) -> Option<bool> {
        None
    }
    /// Persists an LTO cache payload under its 32-byte key.
    fn put(&self, _key: [u8; 32], _bytes: &[u8]) {}
    /// Persists an LTO cache payload tagged by crate class (`is_toolchain` routes toolchain LTO
    /// artifacts into the shared toolchain GC root so all workspaces reuse them).
    fn put_with_class(&self, _is_toolchain: bool, key: [u8; 32], bytes: &[u8]) {
        self.put(key, bytes);
    }
    /// Batched persistence hook for a wavefront batch's encoded `BLZOLT01` / `BLZLIR02` payloads
    /// (`(is_toolchain, key, bytes)`), enabling parallel CRC-32C + parallel `TwoValues` probing
    /// and coarse commits without coordinator stalls. Defaults to looping [`Self::put_with_class`].
    fn put_batch(&self, items: &[(bool, [u8; 32], &[u8])]) {
        for &(is_toolchain, key, bytes) in items {
            self.put_with_class(is_toolchain, key, bytes);
        }
    }
    /// Records a cache-hit key under its crate class's GC root (`is_toolchain`).
    fn touch_with_class(&self, _is_toolchain: bool, _key: [u8; 32]) {}
    /// Monotonic timestamp in nanoseconds for sub-phase timings (`0` when timing is disabled).
    fn now_ns(&self) -> u64 {
        0
    }
    /// Optional `Sync` live progress sink for parallel LTO wavefront & worker reporting.
    fn progress_sink(&self) -> Option<&dyn LtoProgressSink> {
        None
    }
}

/// Magic + format version for cached pre-LTO [`BuiltLir`] payloads (v3 uses a 16-byte-aligned
/// 10-section table via `blaze_lir::persist::SectionTableView` so [`BuiltLirView::open`] reads
/// `blaze_lir::View` and all 9 metadata sections directly from `mmap` with zero `Vec` allocs).
pub const BUILT_LIR_CACHE_MAGIC: &[u8; 8] = b"BLZLIR03";

/// Number of 16-byte-aligned sections in a `BLZLIR03` record.
pub const BUILT_LIR_SECTIONS: usize = 10;
const SEC_FUNC: usize = 0;
const SEC_FUNCS: usize = 1;
const SEC_STATICS: usize = 2;
const SEC_C_STATICS: usize = 3;
const SEC_VTABLES: usize = 4;
const SEC_VTABLE_DATA: usize = 5;
const SEC_TLS: usize = 6;
const SEC_TRAPS: usize = 7;
const SEC_C_TEXT: usize = 8;
const SEC_DECLARED: usize = 9;
pub use all_crates::{LTO_SCC_CACHE_MAGIC, LTO_THIN_SUMMARY_MAGIC};
/// Hash domain for canonical [`LtoProducerId`] derivation (Rule 21, Rule 54).
const LTO_ID_DOMAIN: &str = "blaze v2 lto producer id 2";
/// Hash domain for cached pre-LTO [`BuiltLir`] keys (Rule 21, Rule 54; v2 binds strongly-typed
/// [`LtoProducerId`] and `blaze_tier::record::MAGIC` so cross-version `HomeLtoCache` records can
/// never collide).
const EXPORT_LTO_BUILT_LIR_KEY_DOMAIN: &str = "blaze v2 export lto built lir 2";

/// Strongly-typed compiler producer + ABI/format version identity for `HomeLtoCache` (`BLZLIR02`
/// and `BLZOLT01`) keys (Rule 21, Rule 54).
///
/// By construction, [`LtoProducerId::derive`] binds together:
/// - the `Builder`'s codegen identity (`ProducerId<CodeBuilder>`, ISA/LSE, tier,
///   overflow/debug/panic settings, toolchain id, package edition, `ENTRY_FORM`, `bzcent01`),
/// - the sealed code-record & LTO binary format identities (`blaze_tier::record::MAGIC`
///   `bzcode10`, `BUILT_LIR_CACHE_MAGIC` `BLZLIR02`, `LTO_SCC_CACHE_MAGIC` `BLZOLT01`,
///   `blaze_lir::persist::SCHEMA`), and
/// - the caller's LTO driver source closure (`driver_identity`) and compiler package version
///   (`compiler_version`).
///
/// Because [`built_lir_cache_key`] and [`ExportLtoCache::producer_digest`] require an
/// `LtoProducerId` rather than a raw `[u8; 32]`, two different `blaze` versions sharing
/// `~/.blaze/store` derive strictly disjoint `HomeLtoCache` keys by construction.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct LtoProducerId([u8; 32]);

impl LtoProducerId {
    /// Derives the canonical [`LtoProducerId`] from a codegen [`Builder`], the caller's LTO
    /// driver source digest, and the compiler's version string.
    pub fn derive(
        builder: &crate::code_records::Builder,
        driver_identity: &[u8],
        compiler_version: &[u8],
    ) -> Self {
        let builder_key = crate::code_records::code_key(
            &crate::code_records::KeyParts {
                symbol: Symbol([0u8; 32]),
                body: blaze_ids::ContentId([0u8; 32]),
                ground: blaze_ids::ContentId([0u8; 32]),
            },
            builder,
        );
        Self::from_parts(builder_key.0.0, driver_identity, compiler_version)
    }

    /// Derives an [`LtoProducerId`] from an explicit builder/codegen digest, driver identity, and
    /// compiler version, always mixing in the binary ABI/format version magics.
    pub fn from_parts(
        builder_digest: [u8; 32],
        driver_identity: &[u8],
        compiler_version: &[u8],
    ) -> Self {
        let mut h = blaze_ids::Hasher::new(LTO_ID_DOMAIN);
        h.part(&builder_digest);
        h.part(&blaze_air::tys::BZAIR_MAGIC);
        h.part(&blaze_air::tys::BZAIR_VERSION.to_le_bytes());
        h.part(&blaze_tier::record::MAGIC);
        h.part(BUILT_LIR_CACHE_MAGIC);
        h.part(LTO_SCC_CACHE_MAGIC);
        h.part(&blaze_lir::persist::SCHEMA.0.0);
        h.part(driver_identity);
        h.part(compiler_version);
        Self(h.finish().0)
    }

    /// Deterministic test constructor binding `label` with all binary ABI/format version magics.
    pub fn for_tests(label: &[u8]) -> Self {
        let seed = blaze_ids::ContentId::of("blaze v2 lto producer test seed 1", label).0;
        Self::from_parts(seed, b"test-driver", b"0.0.0-test")
    }

    /// Returns the 32-byte digest of this producer identity.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// Computes a deterministic, input-complete content-addressed cache key for one pre-LTO lowered
/// [`BuiltLir`] body (Rule 21, Rule 54), covering canonical `producer` ([`LtoProducerId`]),
/// `blaze_tier::record::MAGIC`, host `machine`, `blaze_lir::persist::SCHEMA`, `symbol`, verified
/// `content_key`, and the body's `BodyId` (`body_key` + `reads`).
pub fn built_lir_cache_key(
    producer: LtoProducerId,
    machine: Machine,
    symbol: Symbol,
    content_key: [u8; 32],
    body_key: [u8; 32],
    reads: &[crate::body_ids::Read],
) -> [u8; 32] {
    let mut h = blaze_ids::Hasher::new(EXPORT_LTO_BUILT_LIR_KEY_DOMAIN);
    h.update(BUILT_LIR_CACHE_MAGIC);
    h.update(&blaze_tier::record::MAGIC);
    h.update(&blaze_lir::persist::SCHEMA.0.0);
    h.update(producer.as_bytes());
    let arch_byte: u8 = match machine.arch {
        Arch::Arm64 => 1,
        Arch::X86_64 => 2,
        Arch::Nvptx64 => 3,
        Arch::Amdgpu => 4,
    };
    let os_byte: u8 = match machine.os {
        blaze_tier::Os::MacOs => 1,
        blaze_tier::Os::Linux => 2,
        blaze_tier::Os::Device => 3,
    };
    h.update(&[arch_byte, os_byte]);
    h.update(&machine.features.to_le_bytes());
    h.update(&symbol.0);
    h.update(&content_key);
    h.update(&body_key);
    let read_len = u64::try_from(reads.len()).unwrap_or(u64::MAX);
    h.update(&read_len.to_le_bytes());
    for r in reads {
        h.update(&r.fact);
        h.update(&r.digest);
    }
    h.finish().0
}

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

fn push_u32(out: &mut Vec<u8, SharedAlloc<'static>>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn push_u64(out: &mut Vec<u8, SharedAlloc<'static>>, v: u64) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn push_u128(out: &mut Vec<u8, SharedAlloc<'static>>, v: u128) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn push_len(out: &mut Vec<u8, SharedAlloc<'static>>, len: usize) -> Option<()> {
    let len_u32 = u32::try_from(len).ok()?;
    push_u32(out, len_u32);
    Some(())
}

struct ByteReader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> ByteReader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, at: 0 }
    }

    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let end = self.at.checked_add(n)?;
        let slice = self.bytes.get(self.at..end)?;
        self.at = end;
        Some(slice)
    }

    fn u8(&mut self) -> Option<u8> {
        Some(self.take(1)?[0])
    }

    fn u32(&mut self) -> Option<u32> {
        let b: [u8; 4] = self.take(4)?.try_into().ok()?;
        Some(u32::from_le_bytes(b))
    }

    fn u64(&mut self) -> Option<u64> {
        let b: [u8; 8] = self.take(8)?.try_into().ok()?;
        Some(u64::from_le_bytes(b))
    }

    fn u128(&mut self) -> Option<u128> {
        let b: [u8; 16] = self.take(16)?.try_into().ok()?;
        Some(u128::from_le_bytes(b))
    }

    fn sym(&mut self) -> Option<Symbol> {
        let b: [u8; 32] = self.take(32)?.try_into().ok()?;
        Some(Symbol(b))
    }

    fn len(&mut self) -> Option<usize> {
        usize::try_from(self.u32()?).ok()
    }

    fn at_end(&self) -> bool {
        self.at == self.bytes.len()
    }
}

/// `Send`-safe subset of [`ExportLtoError`] returned out of parallel worker closures (which never
/// invoke `Maker::build_lir_in` and thus never produce `RunError`).
enum ParLtoErr {
    Verify { symbol: [u8; 32], error: VerifyError },
    UnresolvedImport { symbol: [u8; 32], source: [u8; 32] },
    ImportCycle { symbol: [u8; 32] },
    BadRef { symbol: [u8; 32], what: &'static str, ref_id: u32 },
    RefKindMismatch { symbol: [u8; 32], ref_id: u32 },
    Record { symbol: [u8; 32], error: CodeRecordError },
}

impl From<ParLtoErr> for ExportLtoError {
    fn from(e: ParLtoErr) -> Self {
        match e {
            ParLtoErr::Verify { symbol, error } => ExportLtoError::Verify { symbol, error },
            ParLtoErr::UnresolvedImport { symbol, source } => ExportLtoError::UnresolvedImport { symbol, source },
            ParLtoErr::ImportCycle { symbol } => ExportLtoError::ImportCycle { symbol },
            ParLtoErr::BadRef { symbol, what, ref_id } => ExportLtoError::BadRef { symbol, what, ref_id },
            ParLtoErr::RefKindMismatch { symbol, ref_id } => ExportLtoError::RefKindMismatch { symbol, ref_id },
            ParLtoErr::Record { symbol, error } => ExportLtoError::Record { symbol, error },
        }
    }
}

type DeclaredRow = (ItemKey, Vec<u8, SharedAlloc<'static>>);

/// Lowers hardware-exact IEEE-754 libm calls in `built` in place for `machine` and verifies the
/// rewritten LIR if changed.
pub fn prepare_built_lir_in_place<A: core::alloc::Allocator>(
    built: &mut BuiltLir<A>,
    machine: Machine,
    scratch: Alloc<'_>,
) -> Result<bool, VerifyError> {
    let lowered = with alloc = scratch { lower_ieee_libm_calls(built, machine) };
    if lowered {
        verify(built.func.view())?;
    }
    Ok(lowered)
}

/// Lowers hardware-exact IEEE-754 libm calls in `built`, verifies if rewritten, and encodes
/// `BLZLIR02` bytes for `HomeLtoCache` (shared by walk-time capture and export LTO misses).
pub(crate) fn prepare_and_encode_built_lir(
    built: &mut BuiltLir<SharedAlloc<'static>>,
    declared: &[DeclaredRow],
    machine: Machine,
    scratch: Alloc<'_>,
    shared: SharedAlloc<'static>,
) -> Option<Vec<u8, SharedAlloc<'static>>> {
    if prepare_built_lir_in_place(built, machine, scratch).is_err() {
        return None;
    }
    encode_built_lir(built, declared, shared)
}

/// Zero-copy verified view over a 16-byte-aligned `BLZLIR03` mapped record (zero `Vec` allocs).
#[derive(Clone, Copy, Debug)]
pub struct BuiltLirView<'m> {
    table: blaze_lir::persist::SectionTableView<'m, BUILT_LIR_SECTIONS>,
}

impl<'m> BuiltLirView<'m> {
    /// Opens and strictly verifies the `BLZLIR03` 16-byte-aligned section table header in O(1)
    /// with zero heap allocations.
    pub fn open(bytes: &'m [u8]) -> Result<Self, BuiltLirDecodeError> {
        let table = blaze_lir::persist::SectionTableView::<BUILT_LIR_SECTIONS>::open(
            bytes,
            BUILT_LIR_CACHE_MAGIC,
        )
        .map_err(|err| match err {
            blaze_lir::persist::SectionTableError::BadMagic => BuiltLirDecodeError::BadMagic,
            blaze_lir::persist::SectionTableError::Short { at, len } => BuiltLirDecodeError::Framing { at, len },
            blaze_lir::persist::SectionTableError::BadHeader { .. } => BuiltLirDecodeError::Framing { at: 8, len: bytes.len() },
            blaze_lir::persist::SectionTableError::Misaligned { offset, .. } => {
                BuiltLirDecodeError::Framing { at: usize::try_from(offset).unwrap_or(bytes.len()).min(bytes.len()), len: bytes.len() }
            }
            blaze_lir::persist::SectionTableError::OutOfBounds { end, len, .. } => {
                BuiltLirDecodeError::Framing { at: usize::try_from(end).unwrap_or(len).min(len), len }
            }
            blaze_lir::persist::SectionTableError::Trailing { end, len } => {
                BuiltLirDecodeError::Framing { at: usize::try_from(end).unwrap_or(len).min(len), len }
            }
        })?;
        Ok(Self { table })
    }

    #[inline]
    pub fn func_bytes(&self) -> &'m [u8] {
        self.table.section(SEC_FUNC)
    }

    /// Opens the persisted `blaze_lir::View<'m>` directly in place over 16-byte-aligned `mmap`
    /// bytes (zero copy, zero `Vec` allocations).
    #[inline]
    pub fn func_view(&self) -> Result<blaze_lir::View<'m>, BuiltLirDecodeError> {
        blaze_lir::persist::read(self.func_bytes()).map_err(BuiltLirDecodeError::Func)
    }

    #[inline]
    pub fn funcs_bytes(&self) -> &'m [u8] {
        self.table.section(SEC_FUNCS)
    }

    #[inline]
    pub fn statics_bytes(&self) -> &'m [u8] {
        self.table.section(SEC_STATICS)
    }

    #[inline]
    pub fn c_statics_bytes(&self) -> &'m [u8] {
        self.table.section(SEC_C_STATICS)
    }

    #[inline]
    pub fn vtables_bytes(&self) -> &'m [u8] {
        self.table.section(SEC_VTABLES)
    }

    #[inline]
    pub fn vtable_data_bytes(&self) -> &'m [u8] {
        self.table.section(SEC_VTABLE_DATA)
    }

    #[inline]
    pub fn tls_bytes(&self) -> &'m [u8] {
        self.table.section(SEC_TLS)
    }

    #[inline]
    pub fn traps_bytes(&self) -> &'m [u8] {
        self.table.section(SEC_TRAPS)
    }

    #[inline]
    pub fn c_text_bytes(&self) -> &'m [u8] {
        self.table.section(SEC_C_TEXT)
    }

    #[inline]
    pub fn declared_bytes(&self) -> &'m [u8] {
        self.table.section(SEC_DECLARED)
    }

    /// Zero-copy scan of direct `BuiltCallee::Symbol` targets in `SEC_FUNCS` without touching
    /// `func_bytes` or allocating any intermediate `Vec`.
    pub fn scan_direct_callees(&self, limit: usize, mut push: impl FnMut(Symbol)) {
        if limit == 0 {
            return;
        }
        let mut r = ByteReader::new(self.funcs_bytes());
        let Some(funcs_len) = r.len() else { return };
        let mut count = 0usize;
        for _ in 0..funcs_len {
            let Some(tag) = r.u8() else { return };
            match tag {
                0 => {
                    let Some(sym) = r.sym() else { return };
                    push(sym);
                    count += 1;
                    if count >= limit {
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
}

/// Canonical `BLZLIR03` encoder writing all 10 sections 16-byte-aligned into `out` (Rule 30:
/// the single home shared by `export_lto`, `code_pool`, and `run_parent`).
pub fn encode_built_lir_with_declared_into<'d, A: Allocator, B: Allocator>(
    built: &BuiltLir<A>,
    declared_len: usize,
    mut declared_row: impl FnMut(usize) -> (ItemKey, &'d [u8]),
    scratch: Alloc<'_>,
    out: &mut Vec<u8, B>,
) -> Option<()> {
    #[inline]
    fn put_u32<B: Allocator>(buf: &mut Vec<u8, B>, v: u32) {
        buf.extend_from_slice(&v.to_le_bytes());
    }
    #[inline]
    fn put_u64<B: Allocator>(buf: &mut Vec<u8, B>, v: u64) {
        buf.extend_from_slice(&v.to_le_bytes());
    }
    #[inline]
    fn put_u128<B: Allocator>(buf: &mut Vec<u8, B>, v: u128) {
        buf.extend_from_slice(&v.to_le_bytes());
    }
    #[inline]
    fn put_len<B: Allocator>(buf: &mut Vec<u8, B>, len: usize) -> Option<()> {
        let len_u32 = u32::try_from(len).ok()?;
        buf.extend_from_slice(&len_u32.to_le_bytes());
        Some(())
    }

    out.clear();
    let func_bytes = blaze_lir::persist::to_bytes_in(&built.func.view(), scratch);
    let est = blaze_lir::persist::section_header_len(BUILT_LIR_SECTIONS)
        .saturating_add(160)
        .saturating_add(func_bytes.len())
        .saturating_add(built.funcs.len().saturating_mul(33))
        .saturating_add(built.statics.len().saturating_mul(16))
        .saturating_add(built.c_statics.len().saturating_mul(25))
        .saturating_add(built.vtables.len().saturating_mul(32))
        .saturating_add(built.tls.len().saturating_mul(16))
        .saturating_add(built.traps.len().saturating_mul(112))
        .saturating_add(built.c_text.len())
        .saturating_add(declared_len.saturating_mul(48));
    out.reserve(est);

    let mut w = blaze_lir::persist::SectionTableWriter::<BUILT_LIR_SECTIONS>::begin(
        out,
        BUILT_LIR_CACHE_MAGIC,
    )?;

    // Section 0: persisted LIR function (`blaze_lir::persist` — 16B aligned).
    w.start_section(out, SEC_FUNC)?;
    out.extend_from_slice(func_bytes.as_slice());
    w.end_section(out, SEC_FUNC)?;

    // Section 1: funcs table.
    w.start_section(out, SEC_FUNCS)?;
    put_len(out, built.funcs.len())?;
    for f in built.funcs.iter() {
        match *f {
            BuiltCallee::Symbol(sym) => {
                out.push(0);
                out.extend_from_slice(&sym.0);
            }
            BuiltCallee::C { start, len } => {
                out.push(1);
                put_u32(out, start);
                put_u32(out, len);
            }
        }
    }
    w.end_section(out, SEC_FUNCS)?;

    // Section 2: statics table.
    w.start_section(out, SEC_STATICS)?;
    put_len(out, built.statics.len())?;
    for &item in built.statics.iter() {
        put_u128(out, item.0);
    }
    w.end_section(out, SEC_STATICS)?;

    // Section 3: c_statics table.
    w.start_section(out, SEC_C_STATICS)?;
    put_len(out, built.c_statics.len())?;
    for cs in built.c_statics.iter() {
        put_u128(out, cs.item.0);
        put_u32(out, cs.start);
        put_u32(out, cs.len);
        out.push(u8::from(cs.weak));
    }
    w.end_section(out, SEC_C_STATICS)?;

    // Section 4: vtables table.
    w.start_section(out, SEC_VTABLES)?;
    put_len(out, built.vtables.len())?;
    for &vsym in built.vtables.iter() {
        out.extend_from_slice(&vsym.0);
    }
    w.end_section(out, SEC_VTABLES)?;

    // Section 5: vtable_data table.
    w.start_section(out, SEC_VTABLE_DATA)?;
    put_len(out, built.vtable_data.len())?;
    for (vsym, bytes) in built.vtable_data.iter() {
        out.extend_from_slice(&vsym.0);
        put_len(out, bytes.len())?;
        out.extend_from_slice(bytes.as_slice());
    }
    w.end_section(out, SEC_VTABLE_DATA)?;

    // Section 6: tls table.
    w.start_section(out, SEC_TLS)?;
    put_len(out, built.tls.len())?;
    for &item in built.tls.iter() {
        put_u128(out, item.0);
    }
    w.end_section(out, SEC_TLS)?;

    // Section 7: traps table.
    w.start_section(out, SEC_TRAPS)?;
    put_len(out, built.traps.len())?;
    for t in built.traps.iter() {
        put_u32(out, t.ordinal);
        out.push(trap_kind_to_byte(t.kind));
        match t.site {
            Some((item, at)) => {
                out.push(1);
                put_u128(out, item);
                put_u32(out, at);
            }
            None => out.push(0),
        }
        match t.subject {
            Some(subj) => {
                out.push(1);
                put_u128(out, subj.item);
                put_u32(out, subj.count);
                for &d in subj.discriminants.iter() {
                    put_u64(out, d);
                }
            }
            None => out.push(0),
        }
    }
    w.end_section(out, SEC_TRAPS)?;

    // Section 8: c_text raw bytes (no extra length prefix; section descriptor carries exact len).
    w.start_section(out, SEC_C_TEXT)?;
    out.extend_from_slice(built.c_text.as_slice());
    w.end_section(out, SEC_C_TEXT)?;

    // Section 9: declared rows.
    w.start_section(out, SEC_DECLARED)?;
    put_len(out, declared_len)?;
    for i in 0..declared_len {
        let (item, name) = declared_row(i);
        put_u128(out, item.0);
        put_len(out, name.len())?;
        out.extend_from_slice(name);
    }
    w.end_section(out, SEC_DECLARED)?;

    w.finish(out);
    Some(())
}

pub fn encode_built_lir(
    built: &BuiltLir<SharedAlloc<'static>>,
    declared: &[DeclaredRow],
    alloc: SharedAlloc<'static>,
) -> Option<Vec<u8, SharedAlloc<'static>>> {
    let mut out: Vec<u8, SharedAlloc<'static>> = Vec::new_in(alloc);
    encode_built_lir_with_declared_into(
        built,
        declared.len(),
        |i| (declared[i].0, declared[i].1.as_slice()),
        alloc.local(),
        &mut out,
    )?;
    Some(out)
}

/// Why a cached `BuiltLir` record is not one: its cause kept, never `None` (rule 3).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BuiltLirDecodeError {
    /// The first 8 bytes are not [`BUILT_LIR_CACHE_MAGIC`].
    BadMagic,
    /// The kept LIR function refused to read (`blaze_lir::persist::read_to_func_in`).
    Func(blaze_lir::persist::ReadError),
    /// The framing after the function ended early, held an unknown tag, or left bytes over:
    /// the reader stopped at byte `at` of `len`.
    Framing { at: usize, len: usize },
}

impl fmt::Display for BuiltLirDecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BuiltLirDecodeError::BadMagic => write!(f, "not a cached BuiltLir record (its magic differs)"),
            BuiltLirDecodeError::Func(error) => write!(f, "its function: {error}"),
            BuiltLirDecodeError::Framing { at, len } => write!(f, "its framing stops at byte {at} of {len}"),
        }
    }
}

fn decode_built_lir_sections_in<A: Allocator + Copy>(
    view: BuiltLirView<'_>,
    alloc: A,
    decode_declared: bool,
) -> Option<(BuiltLir<A>, Vec<(ItemKey, Vec<u8, A>), A>)> {
    let func = blaze_lir::persist::read_to_func_in(view.func_bytes(), alloc).ok()?;

    let mut r = ByteReader::new(view.funcs_bytes());
    let funcs_len = r.len()?;
    let mut funcs: Vec<BuiltCallee, A> = if funcs_len > 0 { Vec::with_capacity_in(funcs_len, alloc) } else { Vec::new_in(alloc) };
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
    if !r.at_end() {
        return None;
    }

    let mut r = ByteReader::new(view.statics_bytes());
    let statics_len = r.len()?;
    let mut statics: Vec<ItemKey, A> = if statics_len > 0 { Vec::with_capacity_in(statics_len, alloc) } else { Vec::new_in(alloc) };
    for _ in 0..statics_len {
        statics.push(ItemKey(r.u128()?));
    }
    if !r.at_end() {
        return None;
    }

    let mut r = ByteReader::new(view.c_statics_bytes());
    let c_statics_len = r.len()?;
    let mut c_statics: Vec<BuiltForeignStatic, A> =
        if c_statics_len > 0 { Vec::with_capacity_in(c_statics_len, alloc) } else { Vec::new_in(alloc) };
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
    if !r.at_end() {
        return None;
    }

    let mut r = ByteReader::new(view.vtables_bytes());
    let vtables_len = r.len()?;
    let mut vtables: Vec<Symbol, A> = if vtables_len > 0 { Vec::with_capacity_in(vtables_len, alloc) } else { Vec::new_in(alloc) };
    for _ in 0..vtables_len {
        vtables.push(r.sym()?);
    }
    if !r.at_end() {
        return None;
    }

    let mut r = ByteReader::new(view.vtable_data_bytes());
    let vtable_data_len = r.len()?;
    let mut vtable_data: Vec<(Symbol, Vec<u8, A>), A> =
        if vtable_data_len > 0 { Vec::with_capacity_in(vtable_data_len, alloc) } else { Vec::new_in(alloc) };
    for _ in 0..vtable_data_len {
        let vsym = r.sym()?;
        let dlen = r.len()?;
        let dbytes = r.take(dlen)?;
        let mut copy: Vec<u8, A> = if dlen > 0 { Vec::with_capacity_in(dlen, alloc) } else { Vec::new_in(alloc) };
        copy.extend_from_slice(dbytes);
        vtable_data.push((vsym, copy));
    }
    if !r.at_end() {
        return None;
    }

    let mut r = ByteReader::new(view.tls_bytes());
    let tls_len = r.len()?;
    let mut tls: Vec<ItemKey, A> = if tls_len > 0 { Vec::with_capacity_in(tls_len, alloc) } else { Vec::new_in(alloc) };
    for _ in 0..tls_len {
        tls.push(ItemKey(r.u128()?));
    }
    if !r.at_end() {
        return None;
    }

    let mut r = ByteReader::new(view.traps_bytes());
    let traps_len = r.len()?;
    let mut traps: Vec<TrapSource, A> = if traps_len > 0 { Vec::with_capacity_in(traps_len, alloc) } else { Vec::new_in(alloc) };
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
    if !r.at_end() {
        return None;
    }

    let c_text_slice = view.c_text_bytes();
    let mut c_text: Vec<u8, A> = if !c_text_slice.is_empty() { Vec::with_capacity_in(c_text_slice.len(), alloc) } else { Vec::new_in(alloc) };
    c_text.extend_from_slice(c_text_slice);

    let mut r = ByteReader::new(view.declared_bytes());
    let declared_len = r.len()?;
    let mut declared: Vec<(ItemKey, Vec<u8, A>), A> =
        if decode_declared && declared_len > 0 { Vec::with_capacity_in(declared_len, alloc) } else { Vec::new_in(alloc) };
    for _ in 0..declared_len {
        let item = ItemKey(r.u128()?);
        let nlen = r.len()?;
        let nslice = r.take(nlen)?;
        if decode_declared {
            let mut name: Vec<u8, A> = if nlen > 0 { Vec::with_capacity_in(nlen, alloc) } else { Vec::new_in(alloc) };
            name.extend_from_slice(nslice);
            declared.push((item, name));
        }
    }
    if !r.at_end() {
        return None;
    }

    Some((BuiltLir { func, funcs, statics, c_statics, vtables, vtable_data, tls, traps, c_text }, declared))
}

/// Decodes a `BLZLIR03` cached LIR payload (skipping `declared` allocations) into any allocator `A`.
pub fn decode_built_lir_body_in<A: Allocator + Copy>(
    bytes: &[u8],
    alloc: A,
) -> Option<BuiltLir<A>> {
    let view = BuiltLirView::open(bytes).ok()?;
    decode_built_lir_sections_in(view, alloc, false).map(|(built, _)| built)
}

pub fn decode_built_lir(
    bytes: &[u8],
    alloc: SharedAlloc<'static>,
) -> Result<(BuiltLir<SharedAlloc<'static>>, Vec<DeclaredRow, SharedAlloc<'static>>), BuiltLirDecodeError> {
    let view = BuiltLirView::open(bytes)?;
    // Verify `func` first so malformed LIR reports `BuiltLirDecodeError::Func` explicitly.
    let _ = blaze_lir::persist::read_to_func_in(view.func_bytes(), alloc).map_err(BuiltLirDecodeError::Func)?;
    decode_built_lir_sections_in(view, alloc, true)
        .ok_or(BuiltLirDecodeError::Framing { at: bytes.len(), len: bytes.len() })
}

/// Hash domain for canonical pre-emit LIR content-hash dedup (Unlock #1 Phase 1).
const PRE_EMIT_LIR_DEDUP_DOMAIN: &str = "blaze v2 pre-emit lir dedup 1";

/// Result of canonical pre-emit LIR content hashing for one singleton missed SCC.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct PreEmitLirHash {
    pub(super) digest: [u8; 32],
    /// `true` iff `built.funcs` contains at least one self-recursive reference to `self_sym`.
    pub(super) is_self_recursive: bool,
    /// `true` iff at least one callee/edge was rewritten through the Pass-1 alias map.
    pub(super) used_alias: bool,
}

fn hash_adj_callees_into(
    h: &mut blaze_ids::Hasher,
    self_sym: Symbol,
    adj_callee_syms: &[Symbol],
    alias_map: Option<&Map<[u8; 32], Symbol, FixedState, SharedAlloc<'static>>>,
) -> bool using alloc: Alloc<'_> {
    let mut mapped = guard(CapVec::with_capacity(adj_callee_syms.len()), alloc);
    let mut used_alias = false;
    for &csym in adj_callee_syms {
        if csym == self_sym {
            continue;
        }
        let eff = if let Some(map) = alias_map
            && let Some(&rep) = map.get(&csym.0)
        {
            if rep != csym {
                used_alias = true;
            }
            rep
        } else {
            csym
        };
        mapped.0.push(eff.0);
    }
    mapped.0.sort_unstable();
    dedup_sorted(&mut mapped.0);
    h.update(&u32::try_from(mapped.0.len()).unwrap_or(u32::MAX).to_le_bytes());
    for sym in mapped.0.iter() {
        h.update(sym);
    }
    used_alias
}

/// Computes the canonical BLAKE3 pre-emit dedup hash of an in-memory [`BuiltLir`] (bit-identical
/// to [`hash_blzlir02_bytes_for_dedup`] on its `BLZLIR02` wire encoding).
///
/// Covers `(is_workspace, is_lir_only, func_bytes [including FnAttrs/Conv/sigs/ops/data],
/// funcs [self-recursion -> sentinel tag 2, optional alias_map rewrite], statics, c_statics,
/// vtables, vtable_data, tls, traps, and sorted non-self adj callee symbols)`.
#[expect(clippy::too_many_arguments, reason = "canonical pre-emit LIR content hash over in-memory BuiltLir, flags, self symbol, adj callees, optional Pass-2 alias map, and bump scratch")]
pub(super) fn hash_built_lir_for_dedup(
    built: &BuiltLir<SharedAlloc<'static>>,
    self_sym: Symbol,
    is_workspace: bool,
    is_lir_only: bool,
    adj_callee_syms: &[Symbol],
    alias_map: Option<&Map<[u8; 32], Symbol, FixedState, SharedAlloc<'static>>>,
    scratch: Alloc<'_>,
) -> Option<PreEmitLirHash> {
    let func_bytes = blaze_lir::persist::to_bytes_in(&built.func.view(), scratch);
    let mut h = blaze_ids::Hasher::new(PRE_EMIT_LIR_DEDUP_DOMAIN);
    h.update(&[u8::from(is_workspace), u8::from(is_lir_only)]);
    h.update(&u64::try_from(func_bytes.len()).ok()?.to_le_bytes());
    h.update(func_bytes.as_slice());

    let mut is_self_recursive = false;
    let mut used_alias = false;

    h.update(&u32::try_from(built.funcs.len()).ok()?.to_le_bytes());
    for f in built.funcs.iter() {
        match *f {
            BuiltCallee::Symbol(sym) => {
                if sym == self_sym {
                    h.update(&[2u8]);
                    is_self_recursive = true;
                } else {
                    h.update(&[0u8]);
                    if let Some(map) = alias_map
                        && let Some(&rep) = map.get(&sym.0)
                    {
                        if rep != sym {
                            used_alias = true;
                        }
                        h.update(&rep.0);
                    } else {
                        h.update(&sym.0);
                    }
                }
            }
            BuiltCallee::C { start, len } => {
                let s = usize::try_from(start).ok()?;
                let l = usize::try_from(len).ok()?;
                let text = built.c_text.get(s..s.checked_add(l)?)?;
                h.update(&[1u8]);
                h.update(&len.to_le_bytes());
                h.update(text);
            }
        }
    }

    h.update(&u32::try_from(built.statics.len()).ok()?.to_le_bytes());
    for &item in built.statics.iter() {
        h.update(&item.0.to_le_bytes());
    }

    h.update(&u32::try_from(built.c_statics.len()).ok()?.to_le_bytes());
    for cs in built.c_statics.iter() {
        let s = usize::try_from(cs.start).ok()?;
        let l = usize::try_from(cs.len).ok()?;
        let text = built.c_text.get(s..s.checked_add(l)?)?;
        h.update(&cs.item.0.to_le_bytes());
        h.update(&cs.len.to_le_bytes());
        h.update(text);
        h.update(&[u8::from(cs.weak)]);
    }

    h.update(&u32::try_from(built.vtables.len()).ok()?.to_le_bytes());
    for &vsym in built.vtables.iter() {
        h.update(&vsym.0);
    }

    h.update(&u32::try_from(built.vtable_data.len()).ok()?.to_le_bytes());
    for (vsym, bytes) in built.vtable_data.iter() {
        h.update(&vsym.0);
        h.update(&u32::try_from(bytes.len()).ok()?.to_le_bytes());
        h.update(bytes.as_slice());
    }

    h.update(&u32::try_from(built.tls.len()).ok()?.to_le_bytes());
    for &item in built.tls.iter() {
        h.update(&item.0.to_le_bytes());
    }

    h.update(&u32::try_from(built.traps.len()).ok()?.to_le_bytes());
    for t in built.traps.iter() {
        h.update(&t.ordinal.to_le_bytes());
        h.update(&[trap_kind_to_byte(t.kind)]);
        match t.site {
            Some((item, at)) => {
                h.update(&[1u8]);
                h.update(&item.to_le_bytes());
                h.update(&at.to_le_bytes());
            }
            None => {
                h.update(&[0u8]);
            }
        }
        match t.subject {
            Some(subj) => {
                h.update(&[1u8]);
                h.update(&subj.item.to_le_bytes());
                h.update(&subj.count.to_le_bytes());
                for &d in subj.discriminants.iter() {
                    h.update(&d.to_le_bytes());
                }
            }
            None => {
                h.update(&[0u8]);
            }
        }
    }

    let adj_used_alias = with alloc = scratch {
        hash_adj_callees_into(&mut h, self_sym, adj_callee_syms, alias_map)
    };
    if adj_used_alias {
        used_alias = true;
    }

    Some(PreEmitLirHash {
        digest: h.finish().0,
        is_self_recursive,
        used_alias,
    })
}

/// Zero-copy, zero-`BuiltLir`-decode canonical BLAKE3 pre-emit dedup hash directly over raw
/// `BLZLIR03` 16-byte-aligned mmap section slices (bit-identical to [`hash_built_lir_for_dedup`]).
#[expect(clippy::too_many_arguments, reason = "zero-copy BLZLIR03 pre-emit content hash over raw mmap slice, flags, self symbol, adj callees, optional Pass-2 alias map, and bump scratch")]
pub(super) fn hash_blzlir02_bytes_for_dedup(
    bytes: &[u8],
    self_sym: Symbol,
    is_workspace: bool,
    is_lir_only: bool,
    adj_callee_syms: &[Symbol],
    alias_map: Option<&Map<[u8; 32], Symbol, FixedState, SharedAlloc<'static>>>,
    scratch: Alloc<'_>,
) -> Option<PreEmitLirHash> {
    let view = BuiltLirView::open(bytes).ok()?;
    let func_bytes = view.func_bytes();
    let func_len_u64 = u64::try_from(func_bytes.len()).ok()?;
    let c_text = view.c_text_bytes();

    let mut h = blaze_ids::Hasher::new(PRE_EMIT_LIR_DEDUP_DOMAIN);
    h.update(&[u8::from(is_workspace), u8::from(is_lir_only)]);
    h.update(&func_len_u64.to_le_bytes());
    h.update(func_bytes);

    let mut is_self_recursive = false;
    let mut used_alias = false;

    let mut fr = ByteReader::new(view.funcs_bytes());
    let flen_u32 = fr.u32()?;
    let funcs_len = usize::try_from(flen_u32).ok()?;
    h.update(&flen_u32.to_le_bytes());
    for _ in 0..funcs_len {
        match fr.u8()? {
            0 => {
                let sym = fr.sym()?;
                if sym == self_sym {
                    h.update(&[2u8]);
                    is_self_recursive = true;
                } else {
                    h.update(&[0u8]);
                    if let Some(map) = alias_map
                        && let Some(&rep) = map.get(&sym.0)
                    {
                        if rep != sym {
                            used_alias = true;
                        }
                        h.update(&rep.0);
                    } else {
                        h.update(&sym.0);
                    }
                }
            }
            1 => {
                let start = usize::try_from(fr.u32()?).ok()?;
                let len_u32 = fr.u32()?;
                let len = usize::try_from(len_u32).ok()?;
                let text = c_text.get(start..start.checked_add(len)?)?;
                h.update(&[1u8]);
                h.update(&len_u32.to_le_bytes());
                h.update(text);
            }
            _ => return None,
        }
    }
    if !fr.at_end() {
        return None;
    }

    h.update(view.statics_bytes());

    let mut csr = ByteReader::new(view.c_statics_bytes());
    let cslen_u32 = csr.u32()?;
    let c_statics_len = usize::try_from(cslen_u32).ok()?;
    h.update(&cslen_u32.to_le_bytes());
    for _ in 0..c_statics_len {
        let item_bytes = csr.take(16)?;
        let start = usize::try_from(csr.u32()?).ok()?;
        let len_u32 = csr.u32()?;
        let len = usize::try_from(len_u32).ok()?;
        let weak = csr.u8()?;
        let text = c_text.get(start..start.checked_add(len)?)?;
        h.update(item_bytes);
        h.update(&len_u32.to_le_bytes());
        h.update(text);
        h.update(&[weak]);
    }
    if !csr.at_end() {
        return None;
    }

    // `vtables`, `vtable_data`, `tls`, and `traps` are already in exact canonical wire order!
    h.update(view.vtables_bytes());
    h.update(view.vtable_data_bytes());
    h.update(view.tls_bytes());
    h.update(view.traps_bytes());

    let adj_used_alias = with alloc = scratch {
        hash_adj_callees_into(&mut h, self_sym, adj_callee_syms, alias_map)
    };
    if adj_used_alias {
        used_alias = true;
    }

    Some(PreEmitLirHash {
        digest: h.finish().0,
        is_self_recursive,
        used_alias,
    })
}

/// One LTO-optimized and re-emitted function record for `blaze export`.
pub struct LtoBodyOut {
    /// Row index in `Walk`.
    pub row: usize,
    /// Instance symbol.
    pub symbol: Symbol,
    /// Encoded sealed canonical `CodeRecord` bytes (ready for `CodeView::read` and
    /// `materialize_positionless`).
    pub record: Vec<u8, SharedAlloc<'static>>,
    /// Encoded vtable datums referenced by this body or any of its inlined callees.
    pub vtable_data: Vec<(Symbol, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>>,
    /// Any `SoftFloat` routines that legalization called during emission, as `(tabled, name_bytes)`.
    pub extra_declared: Vec<(ItemKey, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>>,
    /// Count of callee bodies spliced into this function.
    pub inlined_bodies: usize,
}

type SymIndexMap = Map<[u8; 32], usize, FixedState, SharedAlloc<'static>>;

#[inline]
fn find_body_idx(by_sym: &SymIndexMap, sym: [u8; 32]) -> Option<usize> {
    by_sym.get(&sym).copied()
}

/// Writes `val` at `place` in `table` (overwriting an unused slot `< len` or appending at `len`).
fn put_at<T, A: core::alloc::Allocator>(
    table: &mut Vec<T, A>,
    place: usize,
    val: T,
    symbol: [u8; 32],
    what: &'static str,
    ref_id: u32,
) -> Result<(), ParLtoErr> {
    if let Some(slot) = table.get_mut(place) {
        *slot = val;
        return Ok(());
    }
    if place == table.len() {
        table.push(val);
        return Ok(());
    }
    Err(ParLtoErr::BadRef { symbol, what, ref_id })
}

/// Appends `(symbol, bytes)` to `out` if `symbol` is not already present.
fn push_vtable_datum(
    out: &mut Vec<(Symbol, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>>,
    symbol: Symbol,
    bytes: &[u8],
    alloc: SharedAlloc<'static>,
) {
    if out.iter().any(|(s, _)| *s == symbol) {
        return;
    }
    let mut copied: Vec<u8, SharedAlloc<'static>> = Vec::with_capacity_in(bytes.len(), alloc);
    copied.extend_from_slice(bytes);
    out.push((symbol, copied));
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct LibmOp {
    op: Op,
    ty: Ty,
    arity: u8,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct LoweredLibmCall {
    op: Op,
    ty: Ty,
    arity: u8,
    args: [u32; 3],
    /// `Some(normal_blk)` when lowering an `Op::Invoke` terminator (emits `Op::Jump(normal_blk)`
    /// right after the native float op); `None` when lowering an `Op::Call`.
    invoke_normal: Option<u32>,
}

fn op_byte(op: Op) -> Option<u8> {
    let idx = Op::ALL.iter().position(|&o| o == op)?;
    u8::try_from(idx).ok()
}

/// Maps an IEEE-754 C libm symbol name (with or without a leading `_`) to its exact hardware LIR
/// op, gated strictly to ops supported by `blaze-emit`'s `opt` backend for `machine`.
///
/// (`Op::Fcopysign` is intentionally omitted because neither `opt/isel.rs` nor `opt/x86_64.rs`
/// supports it yet.)
fn match_ieee_libm(raw_name: &str, machine: Machine) -> Option<LibmOp> {
    let name = raw_name.strip_prefix('_').unwrap_or(raw_name);
    let candidate = match name {
        "fmaf" => LibmOp { op: Op::Fma, ty: Ty::F32, arity: 3 },
        "fma" => LibmOp { op: Op::Fma, ty: Ty::F64, arity: 3 },
        "sqrtf" => LibmOp { op: Op::Sqrt, ty: Ty::F32, arity: 1 },
        "sqrt" => LibmOp { op: Op::Sqrt, ty: Ty::F64, arity: 1 },
        "fabsf" => LibmOp { op: Op::Fabs, ty: Ty::F32, arity: 1 },
        "fabs" => LibmOp { op: Op::Fabs, ty: Ty::F64, arity: 1 },
        "floorf" => LibmOp { op: Op::Floor, ty: Ty::F32, arity: 1 },
        "floor" => LibmOp { op: Op::Floor, ty: Ty::F64, arity: 1 },
        "ceilf" => LibmOp { op: Op::Ceil, ty: Ty::F32, arity: 1 },
        "ceil" => LibmOp { op: Op::Ceil, ty: Ty::F64, arity: 1 },
        "truncf" => LibmOp { op: Op::Ftrunc, ty: Ty::F32, arity: 1 },
        "trunc" => LibmOp { op: Op::Ftrunc, ty: Ty::F64, arity: 1 },
        "rintf" | "nearbyintf" | "roundevenf" => LibmOp { op: Op::Nearest, ty: Ty::F32, arity: 1 },
        "rint" | "nearbyint" | "roundeven" => LibmOp { op: Op::Nearest, ty: Ty::F64, arity: 1 },
        "roundf" => LibmOp { op: Op::Fround, ty: Ty::F32, arity: 1 },
        "round" => LibmOp { op: Op::Fround, ty: Ty::F64, arity: 1 },
        _ => return None,
    };
    let supported = match machine.arch {
        Arch::Arm64 => true,
        // blaze-emit's x86-64 opt emits every one on baseline SSE2 (`sqrts`, sign-mask
        // `pand`/`pxor`, the exact `cvt`-and-back rounding sequences; SSE4.1 `rounds` where the
        // machine has it) but `Fma`, which needs the FMA unit.
        Arch::X86_64 => candidate.op != Op::Fma || (machine.features & Machine::FMA) != 0,
        Arch::Nvptx64 | Arch::Amdgpu => false,
    };
    if supported { Some(candidate) } else { None }
}

/// Checks whether instruction `inst` is a non-variadic `Conv::C` `Op::Call` or `Op::Invoke` to an
/// exact IEEE-754 libm function supported by `opt` on `machine` with matching signature and types.
fn detect_libm_call<A: core::alloc::Allocator>(built: &BuiltLir<A>, inst: usize, machine: Machine) -> Option<LoweredLibmCall> {
    let view = built.func.view();
    let op = Op::from_byte(*view.ops.get(inst)?)?;
    let is_invoke = match op {
        Op::Call => false,
        Op::Invoke => true,
        _ => return None,
    };
    let extra_start = usize::try_from(*view.data.get(inst)?).ok()?;
    let ref_word = *view.extra.get(extra_start)?;
    let sig_word = *view.extra.get(extra_start.checked_add(1)?)?;
    let (invoke_normal, args_len_pos) = if is_invoke {
        let normal_blk = *view.extra.get(extra_start.checked_add(2)?)?;
        let normal_idx = usize::try_from(normal_blk).ok()?;
        if normal_blk == 0 || normal_idx >= view.blocks() || normal_idx >= view.block_kinds.len() {
            return None;
        }
        let normal_block = Block(normal_blk);
        if view.block_kind(normal_block).is_landing() || !view.params(normal_block).is_empty() {
            return None;
        }
        (Some(normal_blk), extra_start.checked_add(4)?)
    } else {
        (None, extra_start.checked_add(2)?)
    };

    let ref_rec = view.refs.get(RefId(ref_word).index())?;
    if RefKind::from_word(ref_rec.kind) != Some(RefKind::Func) {
        return None;
    }
    let place_idx = usize::try_from(ref_rec.place).ok()?;
    let BuiltCallee::C { start, len } = *built.funcs.get(place_idx)? else {
        return None;
    };
    let c_name = built.c_str(start, len)?;
    let libm = match_ieee_libm(c_name, machine)?;
    let arity = usize::from(libm.arity);

    let sig_rec = view.sigs.get(SigId(sig_word).index())?;
    if Conv::from_byte(sig_rec.conv) != Some(Conv::C)
        || (sig_rec.bits & SigRec::VARIADIC) != 0
        || usize::from(sig_rec.params) != arity
        || sig_rec.rets != 1
    {
        return None;
    }
    let sig_first = usize::try_from(sig_rec.first).ok()?;
    let sig_ret_pos = sig_first.checked_add(arity)?;
    let sig_params = view.sig_params.get(sig_first..sig_ret_pos)?;
    let sig_ret = view.sig_params.get(sig_ret_pos)?;
    for p in sig_params {
        if Ty(p.ty) != libm.ty || ParamKind::from_byte(p.kind) != Some(ParamKind::Value) {
            return None;
        }
    }
    if Ty(sig_ret.ty) != libm.ty || ParamKind::from_byte(sig_ret.kind) != Some(ParamKind::Value) {
        return None;
    }

    if Ty(*view.tys.get(inst)?) != libm.ty {
        return None;
    }
    let argc = usize::try_from(*view.extra.get(args_len_pos)?).ok()?;
    if argc != arity {
        return None;
    }
    let args_start = args_len_pos.checked_add(1)?;
    let arg_words = view.extra.get(args_start..args_start.checked_add(arity)?)?;
    let mut args = [0u32; 3];
    for (k, &v) in arg_words.iter().enumerate() {
        let v_idx = usize::try_from(v).ok()?;
        if Ty(*view.tys.get(v_idx)?) != libm.ty {
            return None;
        }
        if let Some(slot) = args.get_mut(k) {
            *slot = v;
        }
    }

    Some(LoweredLibmCall {
        op: libm.op,
        ty: libm.ty,
        arity: libm.arity,
        args,
        invoke_normal,
    })
}

fn remap_val(val_map: &[u32], old: u32) -> Option<u32> {
    let idx = usize::try_from(old).ok()?;
    val_map.get(idx).copied()
}

fn copy_remapped_target(
    old_extra: &[u32],
    at: &mut usize,
    val_map: &[u32],
    out_extra: &mut CapVec<u32>,
) -> Option<()> using alloc: Alloc<'_> {
    let block = *old_extra.get(*at)?;
    *at = at.checked_add(1)?;
    out_extra.push(block);
    let n_word = *old_extra.get(*at)?;
    *at = at.checked_add(1)?;
    out_extra.push(n_word);
    let n = usize::try_from(n_word).ok()?;
    for _ in 0..n {
        let v = *old_extra.get(*at)?;
        *at = at.checked_add(1)?;
        out_extra.push(remap_val(val_map, v)?);
    }
    Some(())
}

fn copy_remapped_extra(
    old_extra: &[u32],
    start: usize,
    fields: &[Field],
    ty: Ty,
    old_tys: &[u16],
    val_map: &[u32],
    out_extra: &mut CapVec<u32>,
) -> Option<()> using alloc: Alloc<'_> {
    let mut at = start;
    let mut last_value: Option<u32> = None;
    for &field in fields {
        match field {
            Field::Value => {
                let v = *old_extra.get(at)?;
                at = at.checked_add(1)?;
                last_value = Some(v);
                out_extra.push(remap_val(val_map, v)?);
            }
            Field::Block
            | Field::Imm
            | Field::Offset
            | Field::IntCond
            | Field::FloatCond
            | Field::Rmw
            | Field::Ref
            | Field::Sig
            | Field::Slot
            | Field::Intrinsic
            | Field::Asm => {
                let w = *old_extra.get(at)?;
                at = at.checked_add(1)?;
                out_extra.push(w);
            }
            Field::Target => {
                copy_remapped_target(old_extra, &mut at, val_map, out_extra)?;
            }
            Field::Values => {
                let n_word = *old_extra.get(at)?;
                at = at.checked_add(1)?;
                out_extra.push(n_word);
                let n = usize::try_from(n_word).ok()?;
                for _ in 0..n {
                    let v = *old_extra.get(at)?;
                    at = at.checked_add(1)?;
                    out_extra.push(remap_val(val_map, v)?);
                }
            }
            Field::Blocks | Field::Mask => {
                let n_word = *old_extra.get(at)?;
                at = at.checked_add(1)?;
                out_extra.push(n_word);
                let n = usize::try_from(n_word).ok()?;
                for _ in 0..n {
                    let w = *old_extra.get(at)?;
                    at = at.checked_add(1)?;
                    out_extra.push(w);
                }
            }
            Field::Const => {
                let words = usize::try_from(ty.const_words()).ok()?;
                for _ in 0..words {
                    let w = *old_extra.get(at)?;
                    at = at.checked_add(1)?;
                    out_extra.push(w);
                }
            }
            Field::Cases => {
                let scrutinee = last_value?;
                let scrut_idx = usize::try_from(scrutinee).ok()?;
                let scrut_ty = Ty(*old_tys.get(scrut_idx)?);
                let width = usize::try_from(scrut_ty.const_words()).ok()?;
                let n_word = *old_extra.get(at)?;
                at = at.checked_add(1)?;
                out_extra.push(n_word);
                let n = usize::try_from(n_word).ok()?;
                for _ in 0..n {
                    for _ in 0..width {
                        let w = *old_extra.get(at)?;
                        at = at.checked_add(1)?;
                        out_extra.push(w);
                    }
                    copy_remapped_target(old_extra, &mut at, val_map, out_extra)?;
                }
            }
        }
    }
    Some(())
}

/// Lowers hardware-exact IEEE-754 libm `Op::Call` / `Op::Invoke` instructions in `built` to native
/// LIR float ops supported by `opt` on `machine`, rebuilding `extra` contiguously and preserving
/// SSA numbering across `Op::Invoke -> [Op::Fma/Sqrt/..., Op::Jump(normal)]` expansions.
///
/// Running this immediately after `maker.build_lir` turns `std::f32::mul_add` / `std::f64::mul_add`
/// / `sqrt` wrappers into tiny unwind-free pure leaves that `lto_optimize_module` inlines directly
/// into caller loops (exposing `Op::Fma` to `gemm.rs` SME2 `FMOPA.S`/`FMOPA.D`).
/// Returns `true` iff at least one call/invoke was lowered.
fn lower_ieee_libm_calls<A: core::alloc::Allocator>(built: &mut BuiltLir<A>, machine: Machine) -> bool using alloc: Alloc<'_> {
    let n = built.func.ops.len();
    if n == 0 || built.funcs.is_empty() || built.c_text.is_empty() {
        return false;
    }

    // Fast path: scan before allocating any rewrite buffers.
    let mut first_match: Option<(usize, LoweredLibmCall)> = None;
    for i in 0..n {
        if let Some(hit) = detect_libm_call(built, i, machine) {
            first_match = Some((i, hit));
            break;
        }
    }
    let Some((first_idx, first_hit)) = first_match else {
        return false;
    };

    let mut rewrites = guard(CapVec::from_elem(None, n), alloc);
    if let Some(slot) = rewrites.0.get_mut(first_idx) {
        *slot = Some(first_hit);
    }
    let mut extra_insts = usize::from(first_hit.invoke_normal.is_some());
    for i in (first_idx + 1)..n {
        if let Some(hit) = detect_libm_call(built, i, machine) {
            if hit.invoke_normal.is_some() {
                extra_insts = extra_insts.saturating_add(1);
            }
            if let Some(slot) = rewrites.0.get_mut(i) {
                *slot = Some(hit);
            }
        }
    }

    let mut val_map = guard(CapVec::with_capacity(n), alloc);
    let mut next_inst = 0u32;
    for i in 0..n {
        val_map.0.push(next_inst);
        let Some(step1) = next_inst.checked_add(1) else {
            return false;
        };
        next_inst = step1;
        if matches!(rewrites.0.get(i), Some(Some(r)) if r.invoke_normal.is_some()) {
            let Some(step2) = next_inst.checked_add(1) else {
                return false;
            };
            next_inst = step2;
        }
    }

    let Some(jump_byte) = op_byte(Op::Jump) else {
        return false;
    };
    let new_cap = n.saturating_add(extra_insts);
    let mut new_ops = guard(CapVec::with_capacity(new_cap), alloc);
    let mut new_flags = guard(CapVec::with_capacity(new_cap), alloc);
    let mut new_tys = guard(CapVec::with_capacity(new_cap), alloc);
    let mut new_data = guard(CapVec::with_capacity(new_cap), alloc);
    let mut new_extra = guard(CapVec::with_capacity(built.func.extra.len()), alloc);
    let mut new_attrs = guard(CapVec::with_capacity(new_cap), alloc);
    let mut new_locs = guard(CapVec::with_capacity(new_cap), alloc);

    {
        let view = built.func.view();
        for i in 0..n {
            let Some(&old_loc) = view.locs.get(i) else {
                return false;
            };
            if let Some(Some(hit)) = rewrites.0.get(i).copied() {
                let Some(byte) = op_byte(hit.op) else {
                    return false;
                };
                let data_word = if hit.arity == 1 {
                    let [a0_old, ..] = hit.args;
                    let Some(a0) = remap_val(val_map.0.as_slice(), a0_old) else {
                        return false;
                    };
                    a0
                } else {
                    let Ok(pos) = u32::try_from(new_extra.0.len()) else {
                        return false;
                    };
                    for k in 0..usize::from(hit.arity) {
                        let Some(&arg) = hit.args.get(k) else {
                            return false;
                        };
                        let Some(mapped) = remap_val(val_map.0.as_slice(), arg) else {
                            return false;
                        };
                        new_extra.0.push(mapped);
                    }
                    pos
                };
                new_ops.0.push(byte);
                new_flags.0.push(Flags::NONE.0);
                new_tys.0.push(hit.ty.0);
                new_data.0.push(data_word);
                new_attrs.0.push(0);
                new_locs.0.push(old_loc);

                if let Some(normal_blk) = hit.invoke_normal {
                    let Ok(jump_pos) = u32::try_from(new_extra.0.len()) else {
                        return false;
                    };
                    new_ops.0.push(jump_byte);
                    new_flags.0.push(Flags::NONE.0);
                    new_tys.0.push(Ty::NONE.0);
                    new_data.0.push(jump_pos);
                    new_attrs.0.push(0);
                    new_locs.0.push(old_loc);
                    new_extra.0.push(normal_blk);
                    new_extra.0.push(0);
                }
                continue;
            }

            let Some(&old_op_byte) = view.ops.get(i) else {
                return false;
            };
            let Some(old_op) = Op::from_byte(old_op_byte) else {
                return false;
            };
            let Some(&old_flag) = view.flags.get(i) else {
                return false;
            };
            let Some(&old_ty_raw) = view.tys.get(i) else {
                return false;
            };
            let Some(&old_data) = view.data.get(i) else {
                return false;
            };
            let Some(&old_attr) = view.attrs.get(i) else {
                return false;
            };

            let new_data_word = match old_op.info().layout {
                Layout::None => 0,
                Layout::Data(Field::Value) => {
                    let Some(mapped) = remap_val(val_map.0.as_slice(), old_data) else {
                        return false;
                    };
                    mapped
                }
                Layout::Data(_) => old_data,
                Layout::Extra(fields) => {
                    let Ok(pos) = u32::try_from(new_extra.0.len()) else {
                        return false;
                    };
                    let Ok(old_start) = usize::try_from(old_data) else {
                        return false;
                    };
                    if copy_remapped_extra(
                        view.extra,
                        old_start,
                        fields,
                        Ty(old_ty_raw),
                        view.tys,
                        val_map.0.as_slice(),
                        &mut new_extra.0,
                    )
                    .is_none()
                    {
                        return false;
                    }
                    pos
                }
            };

            new_ops.0.push(old_op_byte);
            new_flags.0.push(old_flag);
            new_tys.0.push(old_ty_raw);
            new_data.0.push(new_data_word);
            new_attrs.0.push(old_attr);
            new_locs.0.push(old_loc);
        }
    }

    let mut new_block_starts = guard(CapVec::with_capacity(built.func.block_starts.len()), alloc);
    for &old_start in built.func.block_starts.iter() {
        let Some(mapped) = remap_val(val_map.0.as_slice(), old_start) else {
            return false;
        };
        new_block_starts.0.push(mapped);
    }

    built.func.ops.clear();
    built.func.ops.extend_from_slice(new_ops.0.as_slice());
    built.func.flags.clear();
    built.func.flags.extend_from_slice(new_flags.0.as_slice());
    built.func.tys.clear();
    built.func.tys.extend_from_slice(new_tys.0.as_slice());
    built.func.data.clear();
    built.func.data.extend_from_slice(new_data.0.as_slice());
    built.func.extra.clear();
    built.func.extra.extend_from_slice(new_extra.0.as_slice());
    built.func.attrs.clear();
    built.func.attrs.extend_from_slice(new_attrs.0.as_slice());
    built.func.locs.clear();
    built.func.locs.extend_from_slice(new_locs.0.as_slice());
    built.func.block_starts.clear();
    built.func.block_starts.extend_from_slice(new_block_starts.0.as_slice());
    true
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct LoopHeat {
    max_depth: u32,
    loop_blocks: u64,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum HotTier {
    /// Other hot functions (loops or persisted PGO weight above baseline).
    Other = 0,
    /// Non-cold normal-returning direct callers of at least one hot 0-call leaf kernel.
    HotLeafCaller = 1,
    /// Hot 0-call leaf kernels (packed first into pages 0..2).
    HotLeaf = 2,
}

#[derive(Clone, Copy)]
struct BodyHeat {
    symbol: Symbol,
    is_seed: bool,
    eligible: bool,
    can_receive_caller_bonus: bool,
    is_hot_leaf: bool,
    has_own_heat: bool,
    own_score: u64,
}

#[derive(Clone, Copy)]
struct HotCandidate {
    symbol: Symbol,
    tier: HotTier,
    score: u64,
    is_seed: bool,
}

fn for_each_normal_succ(view: blaze_lir::View<'_>, b: usize, mut visit: impl FnMut(usize)) {
    let Ok(b_u32) = u32::try_from(b) else {
        return;
    };
    let block = Block(b_u32);
    if view.block_kind(block) != BlockKind::Normal {
        return;
    }
    let range = view.block(block);
    let Some(at) = range.end.checked_sub(1) else {
        return;
    };
    if at < range.start {
        return;
    }
    let op = view.op(at);
    let Layout::Extra(fields) = op.info().layout else {
        return;
    };
    let Some(&data_at) = view.data.get(at) else {
        return;
    };
    let Ok(extra_start) = usize::try_from(data_at) else {
        return;
    };
    let Some(words) = view.extra.get(extra_start..) else {
        return;
    };
    let Some(&ty_raw) = view.tys.get(at) else {
        return;
    };
    let mut on_word = |word: Word| -> Result<(), core::convert::Infallible> {
        if let Word::Block(to) = word
            && let Ok(to_idx) = usize::try_from(to)
            && to_idx < view.blocks()
            && view.block_kind(Block(to)) == BlockKind::Normal
        {
            visit(to_idx);
        }
        Ok(())
    };
    let _ = walk(words, fields, Ty(ty_raw), view.tys, &mut on_word);
}

#[inline]
fn is_dfs_descendant(dfs_in: &[u32], dfs_out: &[u32], ancestor: usize, node: usize) -> bool {
    let (Some(&a_in), Some(&a_out), Some(&n_in), Some(&n_out)) = (
        dfs_in.get(ancestor),
        dfs_out.get(ancestor),
        dfs_in.get(node),
        dfs_out.get(node),
    ) else {
        return false;
    };
    a_in != u32::MAX && n_in != u32::MAX && a_in <= n_in && n_out <= a_out
}

/// Computes static loop nesting depth and loop block count over reachable `BlockKind::Normal`
/// blocks of `view` using iterative DFS back-edge detection and bounded natural-loop reverse BFS.
fn compute_loop_heat(view: blaze_lir::View<'_>) -> LoopHeat using alloc: Alloc<'_> {
    let blocks = view.blocks();
    if blocks == 0 || view.block_kind(Block(0)) != BlockKind::Normal {
        return LoopHeat { max_depth: 0, loop_blocks: 0 };
    }

    // 1. Build deduplicated forward CSR adjacency over normal blocks.
    let mut succ_head = guard(CapVec::with_capacity(blocks.saturating_add(1)), alloc);
    let mut succ_edges = guard(CapVec::with_capacity(blocks.saturating_mul(2)), alloc);
    succ_head.0.push(0);
    for b in 0..blocks {
        let edge_start = succ_edges.0.len();
        for_each_normal_succ(view, b, |to| succ_edges.0.push(to));
        if let Some(slice) = succ_edges.0.get_mut(edge_start..) {
            slice.sort_unstable();
        }
        let mut write = edge_start;
        for read in edge_start..succ_edges.0.len() {
            let Some(&edge) = succ_edges.0.get(read) else {
                break;
            };
            let is_dup = write > edge_start
                && write.checked_sub(1).and_then(|prev| succ_edges.0.get(prev)).copied() == Some(edge);
            if !is_dup {
                if let Some(slot) = succ_edges.0.get_mut(write) {
                    *slot = edge;
                }
                write = write.saturating_add(1);
            }
        }
        succ_edges.0.truncate(write);
        succ_head.0.push(succ_edges.0.len());
    }

    // 2. Iterative DFS from entry block `0` to compute `(dfs_in, dfs_out)` intervals.
    let mut dfs_in = guard(CapVec::with_capacity(blocks), alloc);
    dfs_in.0.resize(blocks, u32::MAX);
    let mut dfs_out = guard(CapVec::with_capacity(blocks), alloc);
    dfs_out.0.resize(blocks, 0);
    let mut stack = guard(CapVec::with_capacity(blocks), alloc);
    let mut time = 0u32;
    if let Some(slot) = dfs_in.0.get_mut(0) {
        *slot = time;
        time = time.saturating_add(1);
    }
    stack.0.push((0usize, succ_head.0.first().copied().unwrap_or(0)));
    while let Some((u, edge_idx)) = stack.0.last().copied() {
        let end = succ_head.0.get(u.saturating_add(1)).copied().unwrap_or(0);
        if edge_idx < end {
            if let Some(top) = stack.0.last_mut() {
                top.1 = edge_idx.saturating_add(1);
            }
            if let Some(&v) = succ_edges.0.get(edge_idx)
                && dfs_in.0.get(v).copied() == Some(u32::MAX)
            {
                if let Some(slot) = dfs_in.0.get_mut(v) {
                    *slot = time;
                    time = time.saturating_add(1);
                }
                let v_start = succ_head.0.get(v).copied().unwrap_or(0);
                stack.0.push((v, v_start));
            }
        } else {
            if let Some(slot) = dfs_out.0.get_mut(u) {
                *slot = time;
                time = time.saturating_add(1);
            }
            stack.0.pop();
        }
    }

    // 3. Gather DFS back-edges `(header, latch)` sorted by header for deterministic merging.
    let mut back_edges = guard(CapVec::new(), alloc);
    for u in 0..blocks {
        if dfs_in.0.get(u).copied().unwrap_or(u32::MAX) == u32::MAX {
            continue;
        }
        let start = succ_head.0.get(u).copied().unwrap_or(0);
        let end = succ_head.0.get(u.saturating_add(1)).copied().unwrap_or(start);
        if let Some(slice) = succ_edges.0.get(start..end) {
            for &h in slice {
                if is_dfs_descendant(dfs_in.0.as_slice(), dfs_out.0.as_slice(), h, u) {
                    back_edges.0.push((h, u));
                }
            }
        }
    }
    if back_edges.0.is_empty() {
        return LoopHeat { max_depth: 0, loop_blocks: 0 };
    }
    back_edges.0.sort_unstable();

    // 4. Build reverse CSR predecessor table for bounded natural-loop discovery.
    let mut pred_count = guard(CapVec::with_capacity(blocks), alloc);
    pred_count.0.resize(blocks, 0);
    for &v in succ_edges.0.iter() {
        if let Some(c) = pred_count.0.get_mut(v) {
            *c = usize::saturating_add(*c, 1);
        }
    }
    let mut pred_head = guard(CapVec::with_capacity(blocks.saturating_add(1)), alloc);
    let mut running = 0usize;
    pred_head.0.push(0);
    for &c in pred_count.0.iter() {
        running = running.saturating_add(c);
        pred_head.0.push(running);
    }
    let mut pred_cursor = guard(CapVec::with_capacity(blocks), alloc);
    if let Some(starts) = pred_head.0.get(..blocks) {
        pred_cursor.0.extend_from_slice(starts);
    }
    let mut pred_edges = guard(CapVec::with_capacity(succ_edges.0.len()), alloc);
    pred_edges.0.resize(succ_edges.0.len(), 0);
    for u in 0..blocks {
        let start = succ_head.0.get(u).copied().unwrap_or(0);
        let end = succ_head.0.get(u.saturating_add(1)).copied().unwrap_or(start);
        if let Some(slice) = succ_edges.0.get(start..end) {
            for &v in slice {
                if let Some(cur) = pred_cursor.0.get_mut(v) {
                    let pos = *cur;
                    *cur = pos.saturating_add(1);
                    if let Some(slot) = pred_edges.0.get_mut(pos) {
                        *slot = u;
                    }
                }
            }
        }
    }

    // 5. Accumulate per-block natural loop nesting depth across distinct loop headers.
    let mut depth = guard(CapVec::with_capacity(blocks), alloc);
    depth.0.resize(blocks, 0);
    let mut seen_stamp = guard(CapVec::with_capacity(blocks), alloc);
    seen_stamp.0.resize(blocks, 0);
    let mut worklist = guard(CapVec::with_capacity(blocks), alloc);

    let mut stamp = 0u32;
    let mut idx = 0usize;
    let mut headers_done = 0usize;
    while idx < back_edges.0.len() && headers_done < MAX_LOOP_HEADERS {
        let Some((h, _)) = back_edges.0.get(idx).copied() else {
            break;
        };
        stamp = stamp.saturating_add(1);
        headers_done = headers_done.saturating_add(1);
        worklist.0.clear();

        if let Some(s) = seen_stamp.0.get_mut(h) {
            *s = stamp;
        }
        if let Some(d) = depth.0.get_mut(h) {
            *d = u32::saturating_add(*d, 1);
        }

        while let Some((bh, latch)) = back_edges.0.get(idx).copied() {
            if bh != h {
                break;
            }
            idx = idx.saturating_add(1);
            if seen_stamp.0.get(latch).copied() != Some(stamp) {
                if let Some(s) = seen_stamp.0.get_mut(latch) {
                    *s = stamp;
                }
                if let Some(d) = depth.0.get_mut(latch) {
                    *d = u32::saturating_add(*d, 1);
                }
                worklist.0.push(latch);
            }
        }

        let mut wl_head = 0usize;
        while let Some(cur) = worklist.0.get(wl_head).copied() {
            wl_head = wl_head.saturating_add(1);
            let p_start = pred_head.0.get(cur).copied().unwrap_or(0);
            let p_end = pred_head.0.get(cur.saturating_add(1)).copied().unwrap_or(p_start);
            if let Some(preds) = pred_edges.0.get(p_start..p_end) {
                for &p in preds {
                    if seen_stamp.0.get(p).copied() != Some(stamp)
                        && is_dfs_descendant(dfs_in.0.as_slice(), dfs_out.0.as_slice(), h, p)
                    {
                        if let Some(s) = seen_stamp.0.get_mut(p) {
                            *s = stamp;
                        }
                        if let Some(d) = depth.0.get_mut(p) {
                            *d = u32::saturating_add(*d, 1);
                        }
                        worklist.0.push(p);
                    }
                }
            }
        }
    }

    let mut max_depth = 0u32;
    let mut loop_blocks = 0u64;
    for &d in depth.0.iter() {
        if d > 0 {
            loop_blocks = loop_blocks.saturating_add(1);
            if d > max_depth {
                max_depth = d;
            }
        }
    }
    LoopHeat { max_depth, loop_blocks }
}

/// Returns `true` iff `view` has at least one `BlockKind::Normal` block that returns normally
/// (or tail-calls), excluding panic/abort-only wrappers whose normal blocks only terminate in
/// `Op::Trap`, `Op::Unreachable`, or `Op::Resume`.
fn has_normal_return(view: blaze_lir::View<'_>) -> bool {
    for b in 0..view.blocks() {
        let Ok(b_u32) = u32::try_from(b) else {
            break;
        };
        let block = Block(b_u32);
        if view.block_kind(block) != BlockKind::Normal {
            continue;
        }
        let range = view.block(block);
        if let Some(term) = range.end.checked_sub(1)
            && term >= range.start
            && matches!(
                view.op(term),
                Op::Return | Op::TailCall | Op::TailCallIndirect
            )
        {
            return true;
        }
    }
    false
}

/// Returns `true` iff `view` has no non-cold calls/invokes/tail-calls in normal non-panic blocks.
fn is_zero_call_leaf(view: blaze_lir::View<'_>) -> bool {
    for b in 0..view.blocks() {
        let Ok(b_u32) = u32::try_from(b) else {
            break;
        };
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
            if matches!(
                view.op(at),
                Op::Call
                    | Op::CallIndirect
                    | Op::Invoke
                    | Op::InvokeIndirect
                    | Op::TailCall
                    | Op::TailCallIndirect
            ) && !view.flags(at).contains(Flags::COLD)
            {
                return false;
            }
        }
    }
    true
}

/// Decides whether a non-workspace callee reached during demand-driven export LTO BFS should have
/// its normal-block callees expanded. Cold (unless `#[inline(always)]`) and `#[noreturn]` bodies
/// are never expanded so panic/format/backtrace subgraphs stay out of LTO, while large non-cold
/// callers (even past `opts.max_caller_insts`) ARE still expanded so their downstream hot call
/// subgraph (`SliceRead::*`, `Vec::push`, etc.) is never severed!
fn should_expand_non_seed(attrs: u32) -> bool {
    let is_cold = (attrs & FnAttrs::COLD) != 0;
    let is_noreturn = (attrs & FnAttrs::NORETURN) != 0;
    let is_naked = (attrs & FnAttrs::NAKED) != 0;
    let inline_attr = FnAttrs(attrs).inline();
    !is_noreturn && !is_naked && (!is_cold || inline_attr == Inline::Always)
}

/// Decides whether a non-workspace callee reached during demand-driven export LTO BFS enters
/// the LTO module. Non-cold, non-noreturn library callers up to `opts.max_caller_insts` (including
/// `#[inline(never)]` hot algorithms such as `core::slice::sort::drift::sort` and derived
/// `serde::de::Visitor::visit_map`) are kept so their own small callees inline bottom-up into them
/// and they emit with host-ISA opt codegen, while `lto_optimize_module_par` continues enforcing
/// `Inline::Never` and `opts.policy.max_callee_insts` when deciding whether to inline them into
/// their own callers. Cold and noreturn bodies stay out unless explicitly `#[inline(always)]`.
fn should_keep_non_seed(
    attrs: u32,
    insts: usize,
    in_tiny_reserve: bool,
    tiny_leaf_insts: usize,
    opts: &ExportLtoOpts<'_>,
) -> bool {
    if !should_expand_non_seed(attrs) {
        return false;
    }
    let inline_attr = FnAttrs(attrs).inline();
    if in_tiny_reserve {
        return matches!(inline_attr, Inline::Always | Inline::Hint) && insts <= tiny_leaf_insts;
    }
    let keep_limit = opts
        .max_caller_insts
        .max(if inline_attr == Inline::Always || inline_attr == Inline::Hint {
            opts.max_always_inline_insts
        } else {
            opts.max_callee_insts
        });
    insts <= keep_limit
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_emit::{ScratchOrder, OptRecordAbiOpts};
    use blaze_lir::{
        Builder, Full,
        builder::{Param, Variadic},
    };
    use blaze_own::AVec;
    use blaze_tier::{CallClobbers, Os as TierOs};
    use crate::code_records::{InstanceNames, emit_code_record_for_machine_with_abi};

    fn arm64_machine() -> Machine {
        Machine {
            arch: Arch::Arm64,
            os: TierOs::MacOs,
            features: Machine::LSE | Machine::DOTPROD | Machine::CRC32 | Machine::SME | Machine::SME2,
        }
    }

    fn x64_machine(features: u64) -> Machine {
        Machine {
            arch: Arch::X86_64,
            os: TierOs::Linux,
            features,
        }
    }

    fn make_built_with_c_callees(
        func: blaze_lir::Func<Alloc<'static>>,
        c_names: &[&str],
        alloc: Alloc<'static>,
    ) -> BuiltLir<Alloc<'static>> {
        let mut funcs: AVec<'static, BuiltCallee> = Vec::with_capacity_in(c_names.len(), alloc);
        let mut c_text: AVec<'static, u8> = Vec::new_in(alloc);
        for &name in c_names {
            let start = u32::try_from(c_text.len()).expect("c_text fits u32");
            let len = u32::try_from(name.len()).expect("c_name fits u32");
            c_text.extend_from_slice(name.as_bytes());
            funcs.push(BuiltCallee::C { start, len });
        }
        BuiltLir {
            func,
            funcs,
            statics: Vec::new_in(alloc),
            c_statics: Vec::new_in(alloc),
            vtables: Vec::new_in(alloc),
            vtable_data: Vec::new_in(alloc),
            tls: Vec::new_in(alloc),
            traps: Vec::new_in(alloc),
            c_text,
        }
    }

    fn build_c_call_fn(
        c_name: &str,
        param_tys: &[Ty],
        ret_ty: Ty,
        variadic: Variadic,
        alloc: Alloc<'static>,
    ) -> BuiltLir<Alloc<'static>> {
        let mut b: Builder<Alloc<'static>, Full> = Builder::new_in(64, alloc);
        let sig_params: std::vec::Vec<Param> = param_tys.iter().copied().map(Param::of).collect();
        let ret_params = [Param::of(ret_ty)];
        let own_sig = b.sig(Conv::C, Variadic::No, &sig_params, &ret_params);
        let callee_sig = b.sig(Conv::C, variadic, &sig_params, &ret_params);
        b.set_signature(own_sig);
        let callee_ref = b.reference(RefKind::Func, 0);

        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let args: std::vec::Vec<_> = param_tys.iter().copied().map(|ty| b.param(ty)).collect();
        let res = b.call(Flags::NONE, callee_ref, callee_sig, &args);
        b.ret(&[res]);

        let func = b.finish_checked().expect("valid initial LIR");
        make_built_with_c_callees(func, &[c_name], alloc)
    }

    #[test]
    fn lowers_call_fmaf_and_underscored_fma() {
        let alloc = blaze_own::testing::heap().alloc();
        for (name, ty) in [("fmaf", Ty::F32), ("_fmaf", Ty::F32), ("fma", Ty::F64), ("_fma", Ty::F64)] {
            let mut built = build_c_call_fn(name, &[ty, ty, ty], ty, Variadic::No, alloc);
            let lowered = with alloc = alloc { lower_ieee_libm_calls(&mut built, arm64_machine()) };
            assert!(lowered, "{name} should lower");
            verify(built.func.view()).expect("lowered LIR must verify");

            let view = built.func.view();
            let call_count = (0..view.len()).filter(|&i| matches!(view.op(i), Op::Call | Op::Invoke)).count();
            assert_eq!(call_count, 0, "{name} should have no calls left");

            let fma_inst = (0..view.len()).find(|&i| view.op(i) == Op::Fma).expect("expected Op::Fma");
            assert_eq!(Ty(view.tys[fma_inst]), ty);
            assert_eq!(view.flags(fma_inst), Flags::NONE);
            let mut ops = view.operands(fma_inst);
            assert_eq!(ops.value().0, 0);
            assert_eq!(ops.value().0, 1);
            assert_eq!(ops.value().0, 2);
        }
    }

    #[test]
    fn lowers_call_unary_ieee_libm_ops_on_arm64_and_baseline_x86_64() {
        let alloc = blaze_own::testing::heap().alloc();
        let cases = [
            ("sqrtf", Ty::F32, Op::Sqrt),
            ("sqrt", Ty::F64, Op::Sqrt),
            ("_sqrtf", Ty::F32, Op::Sqrt),
            ("fabsf", Ty::F32, Op::Fabs),
            ("fabs", Ty::F64, Op::Fabs),
            ("floorf", Ty::F32, Op::Floor),
            ("floor", Ty::F64, Op::Floor),
            ("ceilf", Ty::F32, Op::Ceil),
            ("ceil", Ty::F64, Op::Ceil),
            ("truncf", Ty::F32, Op::Ftrunc),
            ("trunc", Ty::F64, Op::Ftrunc),
            ("rintf", Ty::F32, Op::Nearest),
            ("rint", Ty::F64, Op::Nearest),
            ("roundf", Ty::F32, Op::Fround),
            ("round", Ty::F64, Op::Fround),
        ];
        for (machine, (name, ty, expected_op)) in [arm64_machine(), x64_machine(0)].into_iter().flat_map(|m| cases.map(|c| (m, c))) {
            let mut built = build_c_call_fn(name, &[ty], ty, Variadic::No, alloc);
            let lowered = with alloc = alloc { lower_ieee_libm_calls(&mut built, machine) };
            assert!(lowered, "{name} should lower on {:?}", machine.arch);
            verify(built.func.view()).expect("lowered unary libm LIR must verify");

            let view = built.func.view();
            assert_eq!(
                (0..view.len()).filter(|&i| matches!(view.op(i), Op::Call | Op::Invoke)).count(),
                0
            );
            let inst = (0..view.len()).find(|&i| view.op(i) == expected_op).expect("expected lowered unary op");
            assert_eq!(Ty(view.tys[inst]), ty);
            assert_eq!(view.flags(inst), Flags::NONE);
            assert_eq!(view.operands(inst).value().0, 0);
        }
    }

    #[test]
    fn lowers_chained_invoke_fmaf_and_sqrtf_and_verifies() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b: Builder<Alloc<'static>, Full> = Builder::new_in(64, alloc);
        let own_sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::F32), Param::of(Ty::F32), Param::of(Ty::F32), Param::of(Ty::F32)],
            &[Param::of(Ty::F32)],
        );
        let fma_sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::F32), Param::of(Ty::F32), Param::of(Ty::F32)],
            &[Param::of(Ty::F32)],
        );
        let sqrt_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::F32)], &[Param::of(Ty::F32)]);
        b.set_signature(own_sig);

        let fmaf_ref = b.reference(RefKind::Func, 0);
        let sqrtf_ref = b.reference(RefKind::Func, 1);

        let entry = b.create_block(BlockKind::Normal);
        let after_fma = b.create_block(BlockKind::Normal);
        let after_sqrt = b.create_block(BlockKind::Normal);
        let cleanup = b.create_block(BlockKind::Cleanup);

        b.begin(entry);
        let a = b.param(Ty::F32);
        let x = b.param(Ty::F32);
        let c = b.param(Ty::F32);
        let bias = b.param(Ty::F32);
        let fma_val = b.invoke(Flags::NONE, fmaf_ref, fma_sig, &[a, x, c], after_fma, cleanup);

        b.begin(after_fma);
        let shifted = b.binary(Op::Fadd, Flags::NONE, fma_val, bias);
        let sqrt_val = b.invoke(Flags::NONE, sqrtf_ref, sqrt_sig, &[shifted], after_sqrt, cleanup);

        b.begin(after_sqrt);
        let final_val = b.binary(Op::Fadd, Flags::NONE, sqrt_val, fma_val);
        b.ret(&[final_val]);

        b.begin(cleanup);
        let exc = b.param(Ty::PTR);
        b.resume(exc);

        let func = b.finish_checked().expect("valid initial invoke LIR");
        let mut built = make_built_with_c_callees(func, &["fmaf", "sqrtf"], alloc);

        let lowered = with alloc = alloc { lower_ieee_libm_calls(&mut built, arm64_machine()) };
        assert!(lowered);
        verify(built.func.view()).expect("lowered invoke LIR must verify");

        let view = built.func.view();
        assert_eq!(
            (0..view.len()).filter(|&i| matches!(view.op(i), Op::Call | Op::Invoke)).count(),
            0,
            "all libm invokes should be lowered"
        );
        let fma_inst = (0..view.len()).find(|&i| view.op(i) == Op::Fma).expect("expected Op::Fma");
        let sqrt_inst = (0..view.len()).find(|&i| view.op(i) == Op::Sqrt).expect("expected Op::Sqrt");
        assert_eq!(view.op(fma_inst + 1), Op::Jump);
        assert_eq!(view.op(sqrt_inst + 1), Op::Jump);

        let ret_inst = (0..view.len()).find(|&i| view.op(i) == Op::Return).expect("expected Op::Return");
        let ret_val = view.operands(ret_inst).values().get(0);
        assert_eq!(view.op(ret_val.index()), Op::Fadd);
        let mut final_ops = view.operands(ret_val.index());
        assert_eq!(final_ops.value().index(), sqrt_inst);
        assert_eq!(final_ops.value().index(), fma_inst);
    }

    #[test]
    fn leaves_unknown_mismatched_variadic_and_unsupported_targets_untouched() {
        let alloc = blaze_own::testing::heap().alloc();

        // Unknown C functions and ops unsupported by `opt` (`copysignf`/`copysign`) stay untouched.
        for (name, params, ret, variadic) in [
            ("sinf", &[Ty::F32][..], Ty::F32, Variadic::No),
            ("printf", &[Ty::PTR][..], Ty::I32, Variadic::Yes),
            ("copysignf", &[Ty::F32, Ty::F32][..], Ty::F32, Variadic::No),
            ("copysign", &[Ty::F64, Ty::F64][..], Ty::F64, Variadic::No),
            // Mismatched signatures for known names: wrong precision, wrong arity, or variadic.
            ("fmaf", &[Ty::F64, Ty::F64, Ty::F64][..], Ty::F64, Variadic::No),
            ("fma", &[Ty::F32, Ty::F32, Ty::F32][..], Ty::F32, Variadic::No),
            ("fmaf", &[Ty::F32, Ty::F32][..], Ty::F32, Variadic::No),
            ("sqrtf", &[Ty::F64][..], Ty::F64, Variadic::No),
            ("sqrt", &[Ty::F32][..], Ty::F32, Variadic::No),
            ("fmaf", &[Ty::F32, Ty::F32, Ty::F32][..], Ty::F32, Variadic::Yes),
        ] {
            let mut built = build_c_call_fn(name, params, ret, variadic, alloc);
            let lowered = with alloc = alloc { lower_ieee_libm_calls(&mut built, arm64_machine()) };
            assert!(
                !lowered,
                "{name} ({params:?} -> {ret:?}, {variadic:?}) must not lower"
            );
            verify(built.func.view()).expect("untouched LIR must verify");
            assert_eq!(
                (0..built.func.view().len()).filter(|&i| built.func.view().op(i) == Op::Call).count(),
                1
            );
        }

        // x86-64 gating: `Op::Fma` requires `Machine::FMA` (the unary ops lower on baseline x86-64).
        let mut fma_no_feat = build_c_call_fn("fmaf", &[Ty::F32, Ty::F32, Ty::F32], Ty::F32, Variadic::No, alloc);
        let lowered = with alloc = alloc { lower_ieee_libm_calls(&mut fma_no_feat, x64_machine(0)) };
        assert!(!lowered);

        let mut fma_with_feat = build_c_call_fn("fmaf", &[Ty::F32, Ty::F32, Ty::F32], Ty::F32, Variadic::No, alloc);
        let lowered = with alloc = alloc { lower_ieee_libm_calls(&mut fma_with_feat, x64_machine(Machine::FMA)) };
        assert!(lowered);
        verify(fma_with_feat.func.view()).expect("x86-64 FMA lowered LIR must verify");
    }

    fn build_straight_line_fn(is_cold: bool, alloc: Alloc<'static>) -> blaze_lir::Func<Alloc<'static>> {
        let mut b: Builder<Alloc<'static>, Full> = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        if is_cold {
            b.set_attrs(FnAttrs(FnAttrs::COLD));
        }
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let one = b.iconst(Ty::I64, 1);
        let sum = b.binary(Op::Add, Flags::NONE, x, one);
        b.ret(&[sum]);
        b.finish_checked().expect("valid straight-line LIR")
    }

    fn build_single_loop_leaf(alloc: Alloc<'static>) -> blaze_lir::Func<Alloc<'static>> {
        let mut b: Builder<Alloc<'static>, Full> = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);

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
        let one = b.iconst(Ty::I64, 1);
        let next_i = b.binary(Op::Add, Flags::NONE, i, one);
        let next_acc = b.binary(Op::Add, Flags::NONE, acc, i);
        b.jump((header, &[next_i, next_acc]));

        b.begin(exit);
        let res = b.param(Ty::I64);
        b.ret(&[res]);

        b.finish_checked().expect("valid single-loop leaf LIR")
    }

    fn build_nested_loop_leaf(alloc: Alloc<'static>) -> blaze_lir::Func<Alloc<'static>> {
        let mut b: Builder<Alloc<'static>, Full> = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);

        let entry = b.create_block(BlockKind::Normal);
        let outer_h = b.create_block(BlockKind::Normal);
        let inner_h = b.create_block(BlockKind::Normal);
        let inner_b = b.create_block(BlockKind::Normal);
        let outer_latch = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let n = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        b.jump((outer_h, &[zero, zero]));

        b.begin(outer_h);
        let i = b.param(Ty::I64);
        let outer_acc = b.param(Ty::I64);
        let outer_cond = b.icmp(blaze_lir::IntCond::Ult, i, n);
        b.br(Flags::NONE, outer_cond, (inner_h, &[zero, outer_acc]), (exit, &[outer_acc]));

        b.begin(inner_h);
        let j = b.param(Ty::I64);
        let inner_acc = b.param(Ty::I64);
        let inner_cond = b.icmp(blaze_lir::IntCond::Ult, j, n);
        b.br(Flags::NONE, inner_cond, (inner_b, &[]), (outer_latch, &[inner_acc]));

        b.begin(inner_b);
        let one = b.iconst(Ty::I64, 1);
        let next_j = b.binary(Op::Add, Flags::NONE, j, one);
        let next_acc = b.binary(Op::Add, Flags::NONE, inner_acc, j);
        b.jump((inner_h, &[next_j, next_acc]));

        b.begin(outer_latch);
        let after_inner = b.param(Ty::I64);
        let one2 = b.iconst(Ty::I64, 1);
        let next_i = b.binary(Op::Add, Flags::NONE, i, one2);
        b.jump((outer_h, &[next_i, after_inner]));

        b.begin(exit);
        let res = b.param(Ty::I64);
        b.ret(&[res]);

        b.finish_checked().expect("valid nested-loop leaf LIR")
    }

    #[test]
    fn compute_loop_heat_distinguishes_straight_line_single_and_nested_loops() {
        let alloc = blaze_own::testing::heap().alloc();

        let fn_init = build_straight_line_fn(false, alloc);
        let fn_shallow = build_single_loop_leaf(alloc);
        let fn_nested = build_nested_loop_leaf(alloc);

        let heat = with alloc = alloc { compute_loop_heat(fn_init.view()) };
        assert_eq!(heat, LoopHeat { max_depth: 0, loop_blocks: 0 });
        let heat = with alloc = alloc { compute_loop_heat(fn_shallow.view()) };
        assert_eq!(heat, LoopHeat { max_depth: 1, loop_blocks: 2 });
        let heat = with alloc = alloc { compute_loop_heat(fn_nested.view()) };
        assert_eq!(heat, LoopHeat { max_depth: 2, loop_blocks: 4 });
    }
    #[test]
    fn emit_code_record_with_abi_narrows_leaf_clobbers_and_supports_hot_and_cold_tiers() {
        let alloc = blaze_own::testing::heap().alloc();
        let leaf = build_straight_line_fn(false, alloc);
        let cold_leaf = build_straight_line_fn(true, alloc);
        let verified_leaf = verify(leaf.view()).expect("leaf LIR must verify");
        let verified_cold = verify(cold_leaf.view()).expect("cold leaf LIR must verify");
        let names = InstanceNames { funcs: &[], statics: &[], c_statics: &[], vtables: &[], tls: &[] };
        let machine = arm64_machine();

        // 1. 2-tier hot (`is_hot: true`) vs cold-fast (`is_hot: false`) both emit valid sealed
        //    `CodeRecord`s and produce strictly narrower `CallClobbers` than conservative C ABI.
        let (cold_bytes, cold_decl, cold_clobbers) = emit_code_record_for_machine_with_abi(
            verified_leaf,
            &names,
            crate::front2::builtins_shim::Routines::NONE,
            &[],
            OptRecordAbiOpts {
                machine,
                is_hot: false,
                scratch_order: Some(ScratchOrder::DEFAULT),
                preserve_all_cold: false,
                callee_clobbers: &[],
                internal_fast: false,
                internal_fast_callees: &[],
            },
            alloc,
        )
        .expect("cold-fast leaf emission must succeed");
        let (hot_bytes, hot_decl, hot_clobbers) = emit_code_record_for_machine_with_abi(
            verified_leaf,
            &names,
            crate::front2::builtins_shim::Routines::NONE,
            &[],
            OptRecordAbiOpts {
                machine,
                is_hot: true,
                scratch_order: None,
                preserve_all_cold: false,
                callee_clobbers: &[],
                internal_fast: false,
                internal_fast_callees: &[],
            },
            alloc,
        )
        .expect("hot leaf emission must succeed");

        assert!(cold_decl.is_empty());
        assert!(hot_decl.is_empty());
        let cold_view = blaze_tier::record::read(cold_bytes.as_slice())
            .expect("cold-fast record must decode as valid sealed bzcode10 record");
        let hot_view = blaze_tier::record::read(hot_bytes.as_slice())
            .expect("hot record must decode as valid sealed bzcode10 record");
        assert!(!cold_view.code().is_empty());
        assert!(!hot_view.code().is_empty());

        let saved_cold_regs = CallClobbers::C_ABI_ARM64.clobbered.0 & !cold_clobbers.clobbered.0;
        let saved_hot_regs = CallClobbers::C_ABI_ARM64.clobbered.0 & !hot_clobbers.clobbered.0;
        assert_ne!(saved_cold_regs, 0, "leaf helper must have strictly narrower clobbers than C ABI (cold tier)");
        assert_ne!(saved_hot_regs, 0, "leaf helper must have strictly narrower clobbers than C ABI (hot tier)");

        // 2. `ColdPreserveAll` emission succeeds on a cold zero-call leaf.
        let (preserve_bytes, _preserve_decl, preserve_clobbers) = emit_code_record_for_machine_with_abi(
            verified_cold,
            &names,
            crate::front2::builtins_shim::Routines::NONE,
            &[],
            OptRecordAbiOpts {
                machine,
                is_hot: false,
                scratch_order: Some(ScratchOrder::DEFAULT),
                preserve_all_cold: true,
                callee_clobbers: &[],
                internal_fast: false,
                internal_fast_callees: &[],
            },
            alloc,
        )
        .expect("ColdPreserveAll cold leaf emission must succeed");
        let preserve_view = blaze_tier::record::read(preserve_bytes.as_slice())
            .expect("ColdPreserveAll record must decode as valid sealed bzcode10 record");
        assert!(!preserve_view.code().is_empty());
        assert_ne!(
            CallClobbers::C_ABI_ARM64.clobbered.0 & !preserve_clobbers.clobbered.0,
            0,
            "ColdPreserveAll leaf must expose narrowed clobbers"
        );
    }

    #[test]
    fn non_seed_filter_keeps_non_cold_library_callers_and_excludes_cold_and_noreturn() {
        let opts = ExportLtoOpts::for_export(Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: blaze_emit::Os::Linux });
        let no_inline = FnAttrs(0).with_inline(Inline::Never).0;
        let always_inline = FnAttrs(0).with_inline(Inline::Always).0;
        let hint_inline = FnAttrs(0).with_inline(Inline::Hint).0;

        // Non-cold library callers (even `#[inline(never)]` sorting/hashing kernels) up to
        // `max_caller_insts` enter the module so their own small callees inline into them.
        assert!(should_keep_non_seed(0, 900, false, 24, &opts));
        assert!(should_keep_non_seed(no_inline, 1500, false, 24, &opts));
        assert!(!should_keep_non_seed(0, opts.max_caller_insts + 1, false, 24, &opts));

        // Cold and noreturn bodies stay excluded (except explicitly `#[inline(always)]` cold).
        assert!(!should_keep_non_seed(FnAttrs::COLD, 16, false, 24, &opts));
        assert!(!should_keep_non_seed(FnAttrs::COLD | no_inline, 16, false, 24, &opts));
        assert!(!should_keep_non_seed(FnAttrs::NORETURN, 16, false, 24, &opts));
        assert!(!should_keep_non_seed(FnAttrs::NORETURN | always_inline, 16, false, 24, &opts));
        assert!(should_keep_non_seed(FnAttrs::COLD | always_inline, 16, false, 24, &opts));

        // Tiny-reserve tail admits only `<= 24`-inst `#[inline]` / `#[inline(always)]` leaves.
        assert!(should_keep_non_seed(hint_inline, 24, true, 24, &opts));
        assert!(should_keep_non_seed(always_inline, 12, true, 24, &opts));
        assert!(!should_keep_non_seed(0, 12, true, 24, &opts));
        assert!(!should_keep_non_seed(hint_inline, 25, true, 24, &opts));

        // Oversized non-cold callers are still expanded so their downstream call subgraph is never
        // severed, while cold/noreturn bodies stay unexpanded.
        assert!(should_expand_non_seed(0));
        assert!(should_expand_non_seed(no_inline));
        assert!(should_expand_non_seed(FnAttrs::COLD | always_inline));
        assert!(!should_expand_non_seed(FnAttrs::COLD));
        assert!(!should_expand_non_seed(FnAttrs::NORETURN));
        assert!(!should_expand_non_seed(FnAttrs::NORETURN | always_inline));
    }

    #[test]
    fn built_lir_cache_codec_round_trip_and_corrupt_rejection() {
        let shared = blaze_own::testing::heap().shared();
        let alloc = blaze_own::testing::heap().alloc();
        let func = build_single_loop_leaf(alloc).view().to_func_in(shared);

        let mut c_text: Vec<u8, SharedAlloc<'static>> = Vec::new_in(shared);
        c_text.extend_from_slice(b"malloc_fnextern_stat");
        let mut funcs: Vec<BuiltCallee, SharedAlloc<'static>> = Vec::new_in(shared);
        funcs.push(BuiltCallee::Symbol(Symbol::of_name("callee_a")));
        funcs.push(BuiltCallee::C { start: 0, len: 9 });
        let mut statics: Vec<ItemKey, SharedAlloc<'static>> = Vec::new_in(shared);
        statics.push(ItemKey(0x1122_3344_5566_7788));
        let mut c_statics: Vec<BuiltForeignStatic, SharedAlloc<'static>> = Vec::new_in(shared);
        c_statics.push(BuiltForeignStatic { item: ItemKey(0x1122_3344_5566_7788), start: 9, len: 11, weak: true });
        let mut vtables: Vec<Symbol, SharedAlloc<'static>> = Vec::new_in(shared);
        vtables.push(Symbol::of_name("vt_0"));
        let mut vtable_data: Vec<(Symbol, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>> = Vec::new_in(shared);
        let mut vt_payload: Vec<u8, SharedAlloc<'static>> = Vec::new_in(shared);
        vt_payload.extend_from_slice(&[1, 2, 3, 4, 5]);
        vtable_data.push((Symbol::of_name("vt_0"), vt_payload));
        let mut tls: Vec<ItemKey, SharedAlloc<'static>> = Vec::new_in(shared);
        tls.push(ItemKey(0x99aa_bbcc));
        let mut traps: Vec<TrapSource, SharedAlloc<'static>> = Vec::new_in(shared);
        traps.push(TrapSource {
            ordinal: 0,
            kind: TrapKind::Discriminant,
            site: Some((0xDEAD_BEEF, 42)),
            subject: Some(Subject { item: 0xCAFE_BABE, count: 3, discriminants: [0, 1, 2, 0, 0, 0, 0, 0] }),
        });
        traps.push(TrapSource { ordinal: 1, kind: TrapKind::BodyEnd, site: None, subject: None });

        let built = BuiltLir { func, funcs, statics, c_statics, vtables, vtable_data, tls, traps, c_text };
        let mut decl_name: Vec<u8, SharedAlloc<'static>> = Vec::new_in(shared);
        decl_name.extend_from_slice(&0x5566_7788u128.to_le_bytes());
        decl_name.extend_from_slice(&0u32.to_le_bytes());
        let mut declared: Vec<DeclaredRow, SharedAlloc<'static>> = Vec::new_in(shared);
        declared.push((ItemKey(0x5566_7788), decl_name));
        let encoded = encode_built_lir(&built, declared.as_slice(), shared).expect("encode_built_lir succeeds");
        let (decoded, dec_declared) = decode_built_lir(encoded.as_slice(), shared).expect("decode_built_lir succeeds");
        assert_eq!(
            blaze_lir::persist::to_bytes_in(&built.func.view(), shared).as_slice(),
            blaze_lir::persist::to_bytes_in(&decoded.func.view(), shared).as_slice(),
        );
        assert_eq!(built.funcs.as_slice(), decoded.funcs.as_slice());
        assert_eq!(built.statics.as_slice(), decoded.statics.as_slice());
        assert_eq!(built.c_statics.as_slice(), decoded.c_statics.as_slice());
        assert_eq!(built.vtables.as_slice(), decoded.vtables.as_slice());
        assert_eq!(built.vtable_data.len(), decoded.vtable_data.len());
        assert_eq!(built.vtable_data[0].0, decoded.vtable_data[0].0);
        assert_eq!(built.vtable_data[0].1.as_slice(), decoded.vtable_data[0].1.as_slice());
        assert_eq!(built.tls.as_slice(), decoded.tls.as_slice());
        assert_eq!(built.traps.as_slice(), decoded.traps.as_slice());
        assert_eq!(built.c_text.as_slice(), decoded.c_text.as_slice());
        assert_eq!(dec_declared.len(), 1);
        assert_eq!(dec_declared[0].0, declared[0].0);
        assert_eq!(dec_declared[0].1.as_slice(), declared[0].1.as_slice());

        // Verify zero-copy `BuiltLirView::open` directly over the 16-byte-aligned sections.
        let view = BuiltLirView::open(encoded.as_slice()).expect("BuiltLirView::open succeeds");
        assert_eq!(view.c_text_bytes(), built.c_text.as_slice());

        // Rule 3: truncated or corrupted payloads are refused with their cause named.
        let short = encoded.len() - 1;
        assert!(matches!(
            decode_built_lir(&encoded[..short], shared),
            Err(BuiltLirDecodeError::Framing { at, len }) if len == short && at <= short
        ));
        let mut bad_magic = encoded.as_slice().to_vec();
        bad_magic[0] ^= 0xFF;
        assert!(matches!(decode_built_lir(&bad_magic, shared), Err(BuiltLirDecodeError::BadMagic)));
        // The function's own refusal is kept: its record's first header byte flipped reads as
        // `Func` (blaze-format's `open_as` refuses it), not as framing.
        let mut bad_func = encoded.as_slice().to_vec();
        bad_func[blaze_lir::persist::section_header_len(BUILT_LIR_SECTIONS)] ^= 0xFF;
        assert!(matches!(decode_built_lir(&bad_func, shared), Err(BuiltLirDecodeError::Func(_))));
    }
}
