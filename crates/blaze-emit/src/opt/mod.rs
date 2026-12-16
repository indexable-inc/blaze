//! Experimental Non-LLVM Optimizing Tier (`TierName::Optimizer`,
//! `docs/plan/design/opt-a64-architecture.md`).
//!
//! Default optimizing tier on AArch64:
//! 1. **Single-pass LIR mid-end (`blaze_lir::simplify::aegraph::aegraph_optimize`)**: SROA +
//!    dominator-scoped Acyclic E-Graph (GVN + local store-to-load forwarding + algebraic
//!    identities + constant folding + associative constant reassociation + strength reduction +
//!    integrated DCE) + materialized LICM + BCE + optional bounded AArch64 e-graph superoptimization
//!    (`blaze_lir::superopt::superopt_a64`) for PGO-hot loops / `--opt-all` export.
//! 2. **AArch64 machine SSA (`misel`) and register allocation (`mra`)**. Both optimizing
//!    profiles use chordal allocation for GPR and FP/SIMD values at every function size.
//!    The mid-end work budget is independent of this choice.
//! 3. **Pattern-fusing AArch64 emission**:
//!    - Fused `madd`/`msub`/`fmadd`/`fmsub`, `add/sub lsl/lsr`, `bic`/`orn`/`eon`, `csneg`/`csinc`/`csinv`
//!    - Native 32-bit `W` ALU ops (zero redundant `zext`), general 13-bit logical immediates
//!    - `tbz`/`tbnz` & `tst` branch fusion, scaled register-index `[base, idx, lsl #size]` loads/stores,
//!      adjacent `ldp`/`stp` load/store pair fusion
//!    - Granlund–Montgomery magic-multiply constant division/modulo (`umulh` + shift)
//!    - Dense `Op::Switch` O(1) PC-relative jump tables, Tail-Call Optimization (`b` / `br`),
//!      direct `Branch26` (`bl`) export mode (zero call-site NOPs), cold-block sinking & 16B loop alignment
//!    - Full scalar coverage: bitops (`clz`/`ctz`/`popcnt`/`bswap`/`bitrev`/`rotl`/`rotr`),
//!      `umulhi`/`smulhi`, `umin`/`umax`/`smin`/`smax`, saturating arithmetic, overflow pairs,
//!      LSE atomics (`swp`/`ldadd`/`ldset`/`ldeor`/`ldclr`/`ldsmax`/`ldsmin`/`ldumax`/`ldumin`) & fences,
//!      and 16-byte `ldp`/`stp` inline `memcpy`/`memset`.
//! 4. Fast AArch64 and x86-64 first try their streaming sinks. Unsupported input and encoding limits
//!    leave the full selector its original verified input. Every mid-end pass either changes the function, leaves
//!    it unchanged (its own stats say so), or fails; a failure, and an output that does not
//!    verify, stop the emit with [`crate::EmitError::Pass`] / [`crate::EmitError::PassBrokeVerify`]
//!    naming the pass. Which selector makes the machine code ([`Selector`]) is chosen once, before
//!    selection, from what the function contains ([`a64_covers`], a total predicate: [`Covers`]);
//!    a function neither selector covers goes to the Reference record form as a stated route
//!    ([`ReferenceRoute::NotCovered`], reported in [`RecordTier`]), decided before any selector
//!    runs. The chosen selector's refusal is [`crate::EmitError::Selector`] (a bug of its subset
//!    check), never a second selector or the Reference tier.

pub mod abi;
pub mod direct_isel;
pub mod edge_csel;
pub(crate) mod enc_x64;
pub mod facile;
mod frame;
mod plans;
mod layout;
mod lir_helpers;
pub mod mfmt;
pub mod mfunc;
pub mod misel;
pub mod mopt;
pub mod mra;
mod mra_chordal;
pub mod msched;
mod pair_accesses;
pub mod pgo;
mod release_opts;
#[cfg(feature = "sfi")]
mod sfi_meter;
pub mod shrink_wrap;
pub mod sme2;
pub mod soft_fp_abi;
pub mod stack_protect;
pub(crate) mod x86_64;

pub use lir_helpers::ScratchOrder;
pub use pgo::{
    PgoTierClass, automatic_emit_profile, automatic_opt_tier, classify_pareto_tier,
    classify_pareto_tier_for_mode, select_emit_profile_for_view, select_tier_for_view, view_has_loops,
};

#[cfg(test)]
mod fallback_tests;
#[cfg(test)]
mod tests;
#[cfg(all(test, target_arch = "x86_64", target_os = "linux"))]
mod x64_run_tests;

use core::sync::atomic::{AtomicUsize, Ordering};
use blaze_bpg2::{Bpg2BodyKey, Bpg2View};
use blaze_code::record::{TrapRow, TrapSource};
use blaze_lir::{
    Block, BlockKind, Op, Verified,
    amac::{AmacOpts, interleave_amac_loops},
    bce::eliminate_redundant_checks,
    bce_hoist::{BceHoistOpts, hoist_loop_bounds_checks},
    coldsplit::{partition_cold_blocks, reorder_blocks_rpo},
    defunc::{ClosedDefault, DEFAULT_MAX_AUTO_TARGETS, defunctionalize_auto},
    escape::{AllocRole, promote_heap_to_stack},
    func::{FnAttrs, RefId, RefKind},
    gemm::{GemmOpts, optimize_gemm_loops},
    ifconv::{BranchProfile, IfConvOpts, IfConvTarget, if_convert, if_convert_with_opts},
    loopnest::{fuse_adjacent_loops, interchange_and_tile_loops},
    lto::HeapSymbol,
    mach_egraph::{MachEGraphOpts, optimize_mach_egraph_hot},
    modulo_sched::{ModuloSchedOpts, swing_modulo_schedule},
    pre::{PreOpts, eliminate_partial_redundancies_with_opts},
    prefetch::insert_software_prefetch,
    rvsdg::{PortCostModel, co_optimize_regions},
    sched::schedule_dag,
    semproof::apply_semantic_proofs_auto,
    simplify::{
        HeapFwdCallRole, SimplifyError, TrapOrigin, bind_traps, forward_readonly_heap_clones,
        reduce_mod_ivs, restore_traps,
        aegraph::{AegraphOpts, aegraph_optimize},
        coalesce_cfg, dead, dead_strip_assumes,
        licm::hoist_loop_invariants,
        memssa::{optimize_memssa, scalarize_small_memops},
        propagate,
        reg_budget::RegBudget,
        scalar_replace,
        simd_idioms::{SimdIdiomOpts, lower_crc_unrolled, lower_simd_idioms},
    },
    slp::{slp_vectorize, vectorize_memchr_loops},
    soa::rewrite_local_aos_to_soa,
    stream_fusion::fuse_streams,
    superopt::{SuperoptOpts, superopt_a64},
    taildup::tail_duplicate_dispatch,
    thread_jumps,
    unroll::{rotate_loops, unroll_scalar_loops},
    unswitch::unswitch_loops,
    vectorize::{auto_vectorize_loops_with_width, vectorize_iv_div_loops},
    Func, Ty, VerifiedFunc, VerifyError, View,
    legalize::{LegalizeError, VectorTarget},
};
use blaze_own::Alloc;
use blaze_tier::{Arch, CallClobbers, Emitted, Machine, Names, Tier, TierError, TierName};

use crate::{BULK_INLINE_MOST, Called, EmitError, Isa, RecordEmitError, RoutinePlaces, record::emit_record_sourced};

/// How AArch64 encodes `base ± off` for a frame offset `off` (any `u32`): the one home of that
/// split, taken by misel's pre-RA `SP + off` addresses, its prologue/epilogue `SP` adjustments,
/// far saves and incoming-argument loads, and mra's far spill slots. A frame of any size is
/// addressed; nothing refuses a function for its frame.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum FrameOffForm {
    /// `add dst, base, #lo` (`off < 4096`).
    Low(u16),
    /// `add dst, base, #hi, lsl #12` (`off` a multiple of 4096 below 16 MiB).
    High(u16),
    /// `add mid, base, #hi, lsl #12; add dst, mid, #lo` (below 16 MiB).
    HighLow(u16, u16),
    /// `mov wMid, #off; add dst, base, wMid, uxtw` (16 MiB and up). The extended-register form
    /// is the one register-operand `add`/`sub` whose `Rd` and `Rn` read register 31 as `SP`; the
    /// shifted-register form reads it as `XZR`, so `add xD, sp, xM` cannot be written with it.
    Reg(u32),
}

impl FrameOffForm {
    fn of(off: u32) -> Self {
        match (u16::try_from(off >> 12), u16::try_from(off & 0xfff)) {
            (Ok(0), Ok(lo)) => Self::Low(lo),
            (Ok(hi), Ok(0)) if hi <= 0xfff => Self::High(hi),
            (Ok(hi), Ok(lo)) if hi <= 0xfff => Self::HighLow(hi, lo),
            // A page count past `imm12` (16 MiB and up): the offset goes in a register.
            (Ok(_), Ok(_)) | (Err(_), Ok(_)) | (Ok(_), Err(_)) | (Err(_), Err(_)) => Self::Reg(off),
        }
    }

    /// Whether the form writes a register besides `dst` (`HighLow`'s page sum, `Reg`'s offset).
    const fn needs_mid(self) -> bool {
        matches!(self, Self::HighLow(..) | Self::Reg(_))
    }
}

/// The one or two instructions putting `base ± off` in `dst` ([`FrameOffForm`]), as an array
/// and the count of it to emit. `base` and `dst` may be `SP`. `mid` is read only by the forms
/// that [`FrameOffForm::needs_mid`]: for `HighLow` any register an immediate `add` writes (`SP`,
/// `dst` itself, or a fresh vreg in SSA); for `Reg` a general register other than `base`.
fn frame_off_ops(dst: mfunc::MReg, base: mfunc::MReg, off: u32, mid: mfunc::MReg, is_sub: bool) -> ([mfunc::MOp; 2], usize) {
    use mfunc::{MExt, MOp};
    let imm = |dst, rn, imm12, shift12| {
        if is_sub {
            MOp::SubImm { dst, rn, imm12, shift12, wide: true, sets_flags: false }
        } else {
            MOp::AddImm { dst, rn, imm12, shift12, wide: true, sets_flags: false }
        }
    };
    match FrameOffForm::of(off) {
        FrameOffForm::Low(lo) => {
            let op = imm(dst, base, lo, false);
            ([op, op], 1)
        }
        FrameOffForm::High(hi) => {
            let op = imm(dst, base, hi, true);
            ([op, op], 1)
        }
        FrameOffForm::HighLow(hi, lo) => ([imm(mid, base, hi, true), imm(dst, mid, lo, false)], 2),
        FrameOffForm::Reg(off) => {
            let ext = if is_sub {
                MOp::SubExt { dst, rn: base, rm: mid, ext: MExt::Uxtw, wide: true, sets_flags: false }
            } else {
                MOp::AddExt { dst, rn: base, rm: mid, ext: MExt::Uxtw, wide: true, sets_flags: false }
            };
            ([MOp::MovImm { dst: mid, imm: u64::from(off), wide: false }, ext], 2)
        }
    }
}

/// Explicit compilation effort profile for AArch64 / x86-64 `Optimizer` / `misel` emission
/// (Rule 3: never a silent fallback; callers and PGO select the tier explicitly).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EmitProfile {
    /// **Fast-tier (default for cold / unprofiled loop-free functions, `docs/plan/design/bottom.md`):**
    /// Skips all expensive LIR mid-end optimization passes (SROA/jump-threading, `aegraph`
    /// GVN/LICM/strength-reduction, auto-vectorization, GEMM/AMAC/SLP, unrolling, modulo
    /// scheduling, mach-egraph, superopt, DAG scheduling, cold splitting), uses `O(V + E)` RPO
    /// block layout (skipping Ext-TSP on both AArch64 and x86-64), skips pre-RA & post-RA `mopt`
    /// and `msched` (AArch64) and multi-instruction ISLE pattern fusion (x86-64).
    /// AArch64 and x86-64 stream eligible bodies directly to machine code. Other AArch64
    /// functions use single-pass bitmask linear-scan `mra_fast`.
    ///
    /// Preserves **100% identical runtime semantics**, AAPCS64 / SysV64 / Win64 / `InternalFast` /
    /// `ColdPreserveAll` ABI, IPRA `CallClobbers`, unwind frames, call/import sites, trap rows,
    /// and source positions.
    Fast,
    /// **Lean mid-end optimizing tier (for unprofiled static loop-bearing functions):**
    /// Runs ONLY lean linear mid-end passes (`aegraph` + LICM + BCE, plus minimal pre-`aegraph`
    /// SROA only when local slots or bulk memops exist) and full coalescing `mra` — skipping heavy
    /// PGO-only loop/vector/superopt passes (`optimize_gemm_loops`, `rewrite_local_aos_to_soa`,
    /// `interleave_amac_loops`, `swing_modulo_schedule`, 1024-enode `optimize_mach_egraph_hot`,
    /// multi-round `superopt_a64`, 8-round `auto_vectorize`/`unroll`/`rotate`, `lower_simd_idioms`,
    /// `slp_vectorize`, `unswitch_loops`, `fuse_adjacent_loops`, `interchange_and_tile_loops`,
    /// `tail_duplicate_dispatch`, `schedule_dag`, `partition_cold_blocks`, and redundant
    /// pre-`aegraph` SROA when already clean).
    MidOpt,
    /// **Full optimizing tier for Pareto-hot functions and explicit release optimization.**
    /// Runs the full 25-pass LIR mid-end (`aegraph` + LICM + BCE + loop-versioning BCE hoisting +
    /// GEMM/SME2 + unswitch + if-convert + memory LICM/DSE + AoS->SoA + loop fusion/interchange +
    /// SIMD idioms + AMAC + auto-vectorize + SLP + unroll + rotate + prefetch + SMS + tail-dup +
    /// 1024-enode `mach_egraph` + `superopt_a64` + DAG-sched + cold-split), Ext-TSP block layout,
    /// pre-RA & post-RA `mopt` + `msched`, and full coalescing/remat/cold-exit-splitting `mra`.
    Opt,
}

/// High-level optimization tier mapping CLI build modes (`--fast-dev`, cold `--bundle` /
/// `--bundle=hot`, PGO-hot functions, and `--release`) cleanly onto [`EmitProfile`]:
///
/// - [`OptTier::FastDev`]: `-O0`-equivalent fast dev codegen (`EmitProfile::Fast`). Skips all
///   expensive multi-pass optimizations (SROA, `aegraph` GVN, LICM, BCE, inlining, peephole
///   `mopt`, `msched`, Ext-TSP layout, and coalescing regalloc). Eligible AArch64 and x86-64 bodies stream
///   directly into a record. Other AArch64 bodies use the fast machine-IR pipeline.
/// - [`OptTier::Balanced`]: lean PGO-hot optimization (`EmitProfile::MidOpt`). Runs single-pass
///   `aegraph` + LICM + BCE + coalescing `mra` while skipping heavy release-only passes
///   (GEMM, AoS->SoA, AMAC, SMS, 1024-enode `mach_egraph`, `superopt_a64`, auto-vectorize).
/// - [`OptTier::Release`]: full optimizing pipeline (`EmitProfile::Opt`). Runs the complete
///   25-pass mid-end, Ext-TSP layout, pre/post-RA `mopt` + `msched`, and full coalescing `mra`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum OptTier {
    FastDev = 0,
    Balanced = 1,
    Release = 2,
}

impl OptTier {
    /// Human-readable name for telemetry, `--stats`, and `.blaze/profile.txt`.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::FastDev => "fast-dev",
            Self::Balanced => "balanced",
            Self::Release => "release",
        }
    }

    /// Maps this high-level tier to the backend [`EmitProfile`].
    #[inline]
    pub const fn emit_profile(self) -> EmitProfile {
        match self {
            Self::FastDev => EmitProfile::Fast,
            Self::Balanced => EmitProfile::MidOpt,
            Self::Release => EmitProfile::Opt,
        }
    }

    /// Maps a backend [`EmitProfile`] back to its canonical [`OptTier`].
    #[inline]
    pub const fn from_emit_profile(profile: EmitProfile) -> Self {
        match profile {
            EmitProfile::Fast => Self::FastDev,
            EmitProfile::MidOpt => Self::Balanced,
            EmitProfile::Opt => Self::Release,
        }
    }

    /// Selects the canonical [`OptTier`] for one function given build flags and PGO heat:
    /// - `--release` (without `--fast-dev`): [`OptTier::Release`]
    /// - PGO-hot functions in dev / `--bundle=all` / `--bundle=hot` / `--fast-dev`: [`OptTier::Balanced`]
    /// - Cold / non-hot functions in dev / `--bundle=all` / `--bundle=hot` / `--fast-dev`: [`OptTier::FastDev`]
    #[inline]
    pub const fn for_function(fast_dev: bool, is_release: bool, is_pgo_hot: bool) -> Self {
        if is_release && !fast_dev {
            Self::Release
        } else if is_pgo_hot {
            Self::Balanced
        } else {
            Self::FastDev
        }
    }

    /// Returns `true` iff this tier skips expensive multi-pass optimization (`OptTier::FastDev`).
    #[inline]
    pub const fn skips_heavy_opt_passes(self) -> bool {
        matches!(self, Self::FastDev)
    }

    /// Constructs the matching [`Optimizer`] configuration for `call_mode`.
    #[inline]
    pub const fn optimizer(self, call_mode: CallMode) -> Optimizer {
        match self {
            Self::FastDev => Optimizer { call_mode, ..Optimizer::fast() },
            Self::Balanced => Optimizer { call_mode, ..Optimizer::mid_opt() },
            Self::Release => Optimizer {
                profile: EmitProfile::Opt,
                max_rounds: 3,
                call_mode,
                superopt: Some(SuperoptOpts::apple_silicon()),
                auto_vectorize: true,
            },
        }
    }
}

/// Causal pass-execution telemetry returned by [`emit_with_opt_tier`] (Rule 23).
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct OptTierEmissionStats {
    pub tier: Option<OptTier>,
    pub midend_passes_run: u32,
    pub pre_sroa_runs: u32,
    pub aegraph_runs: u32,
    pub licm_runs: u32,
    pub bce_runs: u32,
    pub heavy_opt_runs: u32,
    /// Number of LIR instructions covered by Lean-verified AArch64 ISel rules (`verified_isel.rs`).
    pub verified_isel_ops: u32,
    pub fast_mode: bool,
    /// This invocation used the target's streaming selector.
    pub tpde_stream: bool,
}

static TPDE_HITS: AtomicUsize = AtomicUsize::new(0);
static TPDE_REFUSED: AtomicUsize = AtomicUsize::new(0);
static TPDE_LIMIT: AtomicUsize = AtomicUsize::new(0);
static TPDE_OPTIONS: AtomicUsize = AtomicUsize::new(0);

/// Process-wide Fast AArch64 and x86-64 sink attempts. A body retried through another entry
/// point may have multiple attempts. Use `OptTierEmissionStats::tpde_stream` for
/// the outcome of a specific tier emission.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct TpdeStreamStats {
    pub hits: usize,
    pub fallbacks: usize,
    pub refused: usize,
    pub encoding_limit: usize,
    pub incompatible_options: usize,
}

/// Snapshot for profiling. Read after joining emit workers for a complete interval.
pub fn tpde_stream_stats() -> TpdeStreamStats {
    let refused = TPDE_REFUSED.load(Ordering::Relaxed);
    let encoding_limit = TPDE_LIMIT.load(Ordering::Relaxed);
    let incompatible_options = TPDE_OPTIONS.load(Ordering::Relaxed);
    TpdeStreamStats {
        hits: TPDE_HITS.load(Ordering::Relaxed),
        fallbacks: refused.saturating_add(encoding_limit).saturating_add(incompatible_options),
        refused,
        encoding_limit,
        incompatible_options,
    }
}

/// How `Optimizer` lowers direct `Op::Call` sites.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CallMode {
    /// JIT / in-process slot calls (`adrp x16; ldr x16; blr x16` via `GotPage21`/`GotPageOff12`)
    /// or x86-64 RIP-relative indirect calls via `GotPc32`, supporting atomic live patching.
    GotSlot,
    /// Release AOT export calls (`bl #0` via `RelocKind::Branch26`): 1 instruction, zero dead NOPs,
    /// plus direct tail-call optimization (`b #0`). On x86-64, direct calls use `Pc32`.
    DirectBl,
}

/// Opt-in configuration for Lean-4-verified AArch64 Software Fault Isolation (SFI) + Spectre +
/// fuel emission in `crates/blaze-emit/src/opt/` (`None` by default so normal non-SFI emission
/// is 100% untouched).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct SfiEmitConfig {
    /// Hardware Spectre hardening policy (`Off`, `Slh`, `Strict`).
    pub policy: blaze_lir::tenant_cert::SpectrePolicy,
    /// Memory-access sandboxing & Spectre v1 mitigation lowering mode (`CselSlh`, `AndMaskPht`,
    /// or `Uxtw4GiB`).
    pub spectre_mode: crate::aarch64_spectre::SpectreMitigationMode,
    /// Pinned read-only hostcall jump-table base register (default: `x23`).
    pub hostcall_reg: u8,
    /// Pinned tenant slice base address register aligned to `2^k` (default: `x26`).
    pub slice_base_reg: u8,
    /// Pinned tenant slice mask register `2^k - 1` (default: `x25`).
    pub slice_mask_reg: u8,
    /// Pinned tenant slice byte length register for SLH bounds checks (default: `x24`).
    pub slice_len_reg: u8,
    /// Pinned deterministic fuel counter register (default: `x27`).
    pub fuel_reg: u8,
    instruction_metering: bool,
}

impl Default for SfiEmitConfig {
    fn default() -> Self {
        Self::slh()
    }
}

impl SfiEmitConfig {
    /// Standard Lean-4-verified AArch64 SFI register ABI (`x23` hostcall table, `x24` slice len,
    /// `x25` slice mask, `x26` slice base, `x27` fuel counter).
    pub const fn new(policy: blaze_lir::tenant_cert::SpectrePolicy) -> Self {
        let spectre_mode = if policy.requires_slh() {
            crate::aarch64_spectre::SpectreMitigationMode::CselSlh
        } else {
            crate::aarch64_spectre::SpectreMitigationMode::AndMaskPht
        };
        Self {
            policy,
            spectre_mode,
            hostcall_reg: 23,
            slice_base_reg: 26,
            slice_mask_reg: 25,
            slice_len_reg: 24,
            fuel_reg: 27,
            instruction_metering: false,
        }
    }

    /// Standard SLH SFI configuration (`BTI c` + `SB` entry + `CSEL`/`CSDB` hardening).
    pub const fn slh() -> Self {
        Self::new(blaze_lir::tenant_cert::SpectrePolicy::Slh)
    }

    /// Standard Strict SFI configuration (`BTI c` + `MSR SSBS, #0` + `SB` entry, `CSEL`/`CSDB`
    /// hardening, `MSR SSBS, #1` + `SB` exit).
    pub const fn strict() -> Self {
        Self::new(blaze_lir::tenant_cert::SpectrePolicy::Strict)
    }

    /// LFI-style 4 GiB hardware zero-extension SFI configuration (`[x26, wN, uxtw]` with zero
    /// preceding `and` mask and zero 4-word SLH sequence; verified under
    /// `blaze_sfi_verify::SfiVerifyPolicy::Uxtw4GiB`).
    pub const fn uxtw_4gib() -> Self {
        Self {
            policy: blaze_lir::tenant_cert::SpectrePolicy::Off,
            spectre_mode: crate::aarch64_spectre::SpectreMitigationMode::Uxtw4GiB,
            hostcall_reg: 23,
            slice_base_reg: 26,
            slice_mask_reg: 25,
            slice_len_reg: 24,
            fuel_reg: 27,
            instruction_metering: false,
        }
    }

    /// Monocle-style dataflow `AND`-mask SFI configuration (`and rm, rn, x25; ldr/str [x26, rm]`
    /// without the 4-word `cmp/b.hs/csel/csdb` SLH sequence; verified under
    /// `blaze_sfi_verify::SfiVerifyPolicy::AndMaskPht`).
    pub const fn and_mask_pht() -> Self {
        Self {
            policy: blaze_lir::tenant_cert::SpectrePolicy::Off,
            spectre_mode: crate::aarch64_spectre::SpectreMitigationMode::AndMaskPht,
            hostcall_reg: 23,
            slice_base_reg: 26,
            slice_mask_reg: 25,
            slice_len_reg: 24,
            fuel_reg: 27,
            instruction_metering: false,
        }
    }

    /// Precharge each hardened machine-code basic block using the shared unsigned `x27` budget.
    /// The caller sets `x27` before entering tenant code. Trusted AAPCS64 hostcalls preserve it.
    /// Emission with this configuration requires the `sfi` feature.
    pub const fn with_instruction_metering(mut self) -> Self {
        self.instruction_metering = true;
        self
    }

    /// Returns `true` when tenant memory accesses require the 4-word `cmp/b.hs/csel/csdb` SLH
    /// guard sequence (`SpectreMitigationMode::CselSlh`).
    #[inline]
    pub const fn uses_slh_mem_guard(self) -> bool {
        matches!(self.spectre_mode, crate::aarch64_spectre::SpectreMitigationMode::CselSlh)
    }

    /// Bitmask of pinned GPRs (`x23..=x27` under default ABI) excluded from general allocation.
    #[inline]
    pub const fn reserved_gpr_mask(self) -> u32 {
        (1u32 << (self.hostcall_reg & 31))
            | (1u32 << (self.slice_base_reg & 31))
            | (1u32 << (self.slice_mask_reg & 31))
            | (1u32 << (self.slice_len_reg & 31))
            | (1u32 << (self.fuel_reg & 31))
    }
}

/// Emits one verified LIR function through `opt::misel` in Lean-4-verified AArch64 SFI mode:
/// reserves `sfi.hostcall_reg..sfi.fuel_reg`, emits entry/exit Spectre barriers, SFI-masked
/// (and SLH `CSEL`/`CSDB`-hardened) memory accesses, verified `x23` hostcall trampolines, and
/// `x27` fuel metering. Use [`SfiEmitConfig::with_instruction_metering`] to precharge emitted
/// instruction counts at entry and on both paths of conditional branches.
pub fn emit_sota_sfi_a64<'a>(
    func: Verified<'_>,
    names: &dyn Names,
    machine: Machine,
    sfi: SfiEmitConfig,
    alloc: Alloc<'a>,
) -> Result<(Emitted<'a>, CallClobbers, misel::MIseStats), TierError> {
    if machine.arch != Arch::Arm64 {
        return Err(TierError::Machine { tier: TierName::Optimizer, machine });
    }
    misel::emit_mfunc_ssa_a64(
        func,
        names,
        misel::MIseOpts {
            machine,
            call_mode: CallMode::GotSlot,
            scratch_gpr_order: None,
            preserve_all_cold: false,
            call_clobbers: &[],
            internal_fast: false,
            internal_fast_calls: &[],
            fast_mode: true,
            sfi: Some(sfi),
        },
        alloc,
    )
}

/// The AArch64 and x86-64 optimizing tier (`TierName::Optimizer`). A function outside its
/// selector's subset is refused by name ([`TierError`]); no other tier is tried.
pub struct Optimizer {
    /// Compilation effort profile ([`EmitProfile::Fast`], [`EmitProfile::MidOpt`], or [`EmitProfile::Opt`]).
    pub profile: EmitProfile,
    /// Maximum rounds parameter (retained for module-level options; `aegraph` is single-pass).
    pub max_rounds: u32,
    /// Direct call lowering mode (`GotSlot` for JIT, `DirectBl` for AOT release export).
    pub call_mode: CallMode,
    /// Optional bounded e-graph superoptimizer (enabled for release/export & hot PGO JIT functions).
    pub superopt: Option<SuperoptOpts>,
    /// Whether to run 2x-unrolled 128-bit SIMD loop auto-vectorization (`NEON`/`SSE2`).
    pub auto_vectorize: bool,
}

impl Optimizer {
    /// Fast cold-tier standalone configuration. Skips mid-end optimization and
    /// streams eligible AArch64 and x86-64 bodies directly to machine code.
    pub const fn fast() -> Self {
        Self {
            profile: EmitProfile::Fast,
            max_rounds: 0,
            call_mode: CallMode::GotSlot,
            superopt: None,
            auto_vectorize: false,
        }
    }

    /// Lean mid-end optimizing configuration (`EmitProfile::MidOpt`): runs `aegraph` + LICM + BCE
    /// + full coalescing `mra` while skipping heavy PGO-only loop/vector/GEMM/AMAC/SMS/superopt
    /// passes.
    pub const fn mid_opt() -> Self {
        Self {
            profile: EmitProfile::MidOpt,
            max_rounds: 1,
            call_mode: CallMode::GotSlot,
            superopt: None,
            auto_vectorize: false,
        }
    }

    /// Standalone optimizing tier (JIT `GotSlot` mode): compiles directly to fused AArch64/x86-64
    /// machine code with Memory LICM/DSE + 128-bit SIMD auto-vectorization.
    pub const fn standalone() -> Self {
        Self {
            profile: EmitProfile::Opt,
            max_rounds: 4,
            call_mode: CallMode::GotSlot,
            superopt: None,
            auto_vectorize: true,
        }
    }

    /// Hot PGO JIT tier: enables bounded e-graph superoptimization + 2x-unrolled 128-bit SIMD
    /// auto-vectorization + Memory LICM/DSE while keeping `GotSlot` live-patchable calls.
    pub const fn for_jit_hot() -> Self {
        Self {
            profile: EmitProfile::Opt,
            max_rounds: 3,
            call_mode: CallMode::GotSlot,
            superopt: Some(SuperoptOpts::apple_silicon()),
            auto_vectorize: true,
        }
    }

    /// Release AOT export optimizing tier: enables bounded e-graph superoptimization + 2x-unrolled
    /// 128-bit SIMD auto-vectorization + direct `Branch26`/`Pc32` calls + Tail-Call Optimization.
    pub const fn for_export() -> Self {
        Self {
            profile: EmitProfile::Opt,
            max_rounds: 3,
            call_mode: CallMode::DirectBl,
            superopt: Some(SuperoptOpts::apple_silicon()),
            auto_vectorize: true,
        }
    }

    /// IPRA-enabled AArch64 direct emission returning `(Emitted, CallClobbers)` so bottom-up
    /// module compilation preserves caller-saved registers across internal calls with zero spills.
    pub fn emit_a64_with_ipra<'a>(
        &self,
        func: Verified<'_>,
        names: &dyn Names,
        machine: Machine,
        call_clobbers: impl Fn(usize) -> CallClobbers,
        alloc: Alloc<'a>,
    ) -> Result<(Emitted<'a>, CallClobbers), TierError> {
        let view = func.view();
        let mut misel_call_clobs: blaze_own::Vec<(u32, CallClobbers), Alloc<'a>> =
            blaze_own::Vec::new_in(alloc);
        for inst in 0..view.len() {
            if matches!(
                view.op(inst),
                Op::Call | Op::CallIndirect | Op::Invoke | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect
            ) {
                if let Ok(inst_u32) = u32::try_from(inst) {
                    misel_call_clobs.push((inst_u32, call_clobbers(inst)));
                }
            }
        }
        let opts = misel::MIseOpts {
            machine,
            call_mode: self.call_mode,
            scratch_gpr_order: None,
            preserve_all_cold: false,
            call_clobbers: misel_call_clobs.as_slice(),
            internal_fast: false,
            internal_fast_calls: &[],
            fast_mode: false,
            sfi: None,
        };
        misel::emit_mfunc_ssa_a64(func, names, opts, alloc).map(|(em, clob, _)| (em, clob))
    }
}

/// Mega-function mid-end bound (rule 18, matching `value_info::MAX_BLOCKS` and
/// `layout::EXACT_LOOP_MAX_BLOCKS`): above this size (e.g. generated `cranelift-isle` decision
/// trees or functions expanded past the threshold by inlining/threading), skip expensive
/// mid-end / late loop passes. AArch64 register allocation still follows the requested profile.
const OPT_MIDEND_MAX_BLOCKS: usize = 4096;
const OPT_MIDEND_MAX_INSTS: usize = 65_536;

/// Structural fast-path ceiling for tiny, loop-free functions (`<= 2` basic blocks, `<= 16` LIR
/// instructions, zero CFG cycles — covering `~67%` of functions in real crates such as getters,
/// `ret` stubs, small wrappers, and enum tag checks).
const TINY_FAST_MAX_BLOCKS: usize = 2;
const TINY_FAST_MAX_INSTS: usize = 16;

#[inline]
pub(crate) fn is_mega_fn(view: blaze_lir::View<'_>) -> bool {
    view.blocks() > OPT_MIDEND_MAX_BLOCKS || view.len() > OPT_MIDEND_MAX_INSTS
}

/// Returns `true` iff `view` is a tiny, loop-free function (`<= 2` basic blocks, `<= 16` LIR
/// instructions, zero CFG cycles). `O(1)` time, zero allocations.
#[inline]
pub(crate) fn is_tiny_loop_free_fn(view: blaze_lir::View<'_>) -> bool {
    let blocks = view.blocks();
    if blocks == 0 || blocks > TINY_FAST_MAX_BLOCKS || view.len() > TINY_FAST_MAX_INSTS {
        return false;
    }
    !has_backward_edge(view)
}

/// Forward-only layouts are acyclic by construction. Reordered blocks can have
/// backward edges even when the CFG is acyclic.
fn has_backward_edge(view: View<'_>) -> bool {
    for b in 0..view.blocks() {
        let Ok(b_u32) = u32::try_from(b) else {
            return true;
        };
        let mut has_backedge = false;
        blaze_lir::cfg::for_each_succ(&view, b_u32, |s| {
            if s <= b_u32 {
                has_backedge = true;
            }
        });
        if has_backedge {
            return true;
        }
    }
    false
}

#[inline]
fn has_vector_ty(view: blaze_lir::View<'_>) -> bool {
    let is_vec = |bits: u16| {
        matches!(
            blaze_lir::Ty(bits).form(),
            blaze_lir::ty::Form::Vector | blaze_lir::ty::Form::Scalable
        )
    };
    view.tys.iter().any(|&b| is_vec(b)) || view.sig_params.iter().any(|p| is_vec(p.ty))
}

#[inline]
fn has_bulk_memop(view: blaze_lir::View<'_>) -> bool {
    (0..view.len()).any(|i| matches!(view.op(i), Op::Memcpy | Op::Memmove))
}

#[inline]
fn has_assume_or_pure_call(view: blaze_lir::View<'_>) -> bool {
    for i in 0..view.len() {
        let op = view.op(i);
        if op == Op::Assume {
            return true;
        }
        if op == Op::Call
            && view
                .flags
                .get(i)
                .is_some_and(|&f| blaze_lir::Flags(f).contains(blaze_lir::Flags::PURE))
        {
            return true;
        }
    }
    false
}

#[inline]
fn store_count(view: blaze_lir::View<'_>) -> usize {
    (0..view.len()).filter(|&i| view.op(i) == Op::Store).count()
}

#[inline]
fn block0_has_cfg_branch(view: blaze_lir::View<'_>) -> bool {
    if view.blocks() == 0 {
        return false;
    }
    let term = view.terminator(Block(0));
    matches!(view.op(term), Op::Br | Op::Switch | Op::Jump)
}

#[inline]
fn views_equal(a: blaze_lir::View<'_>, b: blaze_lir::View<'_>) -> bool {
    a.ops == b.ops
        && a.flags == b.flags
        && a.tys == b.tys
        && a.data == b.data
        && a.extra == b.extra
        && a.block_starts == b.block_starts
        && a.block_kinds == b.block_kinds
}

/// Tiny loop-free scalar bodies qualify for abbreviated mid-end processing.
/// The optimizing profiles still run coalescing allocation on these bodies.
#[inline]
pub(crate) fn is_tiny_backend_fast_fn(view: blaze_lir::View<'_>) -> bool {
    is_tiny_loop_free_fn(view) && !has_vector_ty(view)
}

#[inline]
fn has_slot_addr(view: blaze_lir::View<'_>) -> bool {
    (0..view.len()).any(|i| view.op(i) == Op::SlotAddr)
}

/// One mid-end pass of the optimizing pipeline, by its blaze-lir function: what
/// [`EmitError::Pass`], [`EmitError::PassBrokeVerify`] and their [`TierError`] twins name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MidendPass {
    DefunctionalizeAuto,
    ForwardReadonlyHeapClones,
    PromoteHeapToStack,
    ScalarizeSmallMemops,
    ScalarReplace,
    Propagate,
    ThreadJumps,
    Dead,
    CoalesceCfg,
    ReorderBlocksRpo,
    StreamFusion,
    ApplySemanticProofs,
    OptOptimizeFixpoint,
    EliminatePartialRedundancies,
    EliminateRedundantChecks,
    HoistLoopBoundsChecks,
    OptimizeGemmLoops,
    UnswitchLoops,
    IfConvert,
    OptimizeMemory,
    RewriteLocalAosToSoa,
    FuseAdjacentLoops,
    InterchangeAndTileLoops,
    LowerSimdIdioms,
    InterleaveAmacLoops,
    AutoVectorizeLoops,
    VectorizeMemchrLoops,
    SlpVectorize,
    VectorizeIvDivLoops,
    ReduceModIvs,
    UnrollScalarLoops,
    RotateLoops,
    InsertSoftwarePrefetch,
    SwingModuloSchedule,
    TailDuplicateDispatch,
    CoOptimizeRegions,
    OptimizeMachEGraph,
    SuperoptA64,
    ScheduleDag,
    PartitionColdBlocks,
    DeadStripAssumes,
    /// The whole-module inliner in front of the per-function passes.
    LtoOptimizeModule,
}

impl MidendPass {
    /// The pass's blaze-lir function name.
    pub const fn as_str(self) -> &'static str {
        match self {
            MidendPass::DefunctionalizeAuto => "defunctionalize_auto",
            MidendPass::ForwardReadonlyHeapClones => "forward_readonly_heap_clones",
            MidendPass::PromoteHeapToStack => "promote_heap_to_stack",
            MidendPass::ScalarizeSmallMemops => "scalarize_small_memops",
            MidendPass::ScalarReplace => "scalar_replace",
            MidendPass::Propagate => "propagate",
            MidendPass::ThreadJumps => "thread_jumps",
            MidendPass::Dead => "dead",
            MidendPass::CoalesceCfg => "coalesce_cfg",
            MidendPass::ReorderBlocksRpo => "reorder_blocks_rpo",
            MidendPass::StreamFusion => "fuse_streams",
            MidendPass::ApplySemanticProofs => "apply_semantic_proofs",
            MidendPass::OptOptimizeFixpoint => "opt_optimize_fixpoint",
            MidendPass::EliminatePartialRedundancies => "eliminate_partial_redundancies",
            MidendPass::EliminateRedundantChecks => "eliminate_redundant_checks",
            MidendPass::HoistLoopBoundsChecks => "hoist_loop_bounds_checks",
            MidendPass::OptimizeGemmLoops => "optimize_gemm_loops",
            MidendPass::UnswitchLoops => "unswitch_loops",
            MidendPass::IfConvert => "if_convert",
            MidendPass::OptimizeMemory => "optimize_memory",
            MidendPass::RewriteLocalAosToSoa => "rewrite_local_aos_to_soa",
            MidendPass::FuseAdjacentLoops => "fuse_adjacent_loops",
            MidendPass::InterchangeAndTileLoops => "interchange_and_tile_loops",
            MidendPass::LowerSimdIdioms => "lower_simd_idioms",
            MidendPass::InterleaveAmacLoops => "interleave_amac_loops",
            MidendPass::AutoVectorizeLoops => "auto_vectorize_loops_with_width",
            MidendPass::VectorizeMemchrLoops => "vectorize_memchr_loops",
            MidendPass::SlpVectorize => "slp_vectorize",
            MidendPass::VectorizeIvDivLoops => "vectorize_iv_div_loops",
            MidendPass::ReduceModIvs => "reduce_mod_ivs",
            MidendPass::UnrollScalarLoops => "unroll_scalar_loops",
            MidendPass::RotateLoops => "rotate_loops",
            MidendPass::InsertSoftwarePrefetch => "insert_software_prefetch",
            MidendPass::SwingModuloSchedule => "swing_modulo_schedule",
            MidendPass::TailDuplicateDispatch => "tail_duplicate_dispatch",
            MidendPass::CoOptimizeRegions => "co_optimize_regions",
            MidendPass::OptimizeMachEGraph => "optimize_mach_egraph",
            MidendPass::SuperoptA64 => "superopt_a64",
            MidendPass::ScheduleDag => "schedule_dag",
            MidendPass::PartitionColdBlocks => "partition_cold_blocks",
            MidendPass::DeadStripAssumes => "dead_strip_assumes",
            MidendPass::LtoOptimizeModule => "lto_optimize_module",
        }
    }
}

/// Which instruction selector made (or was to make) a function's machine code: what
/// [`EmitError::Selector`] names.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Selector {
    /// The pure-SSA `MFunc` AArch64 selector (`misel`).
    Misel,
    /// The ISLE-style fused AArch64 emitter (`isel`).
    Isel,
    /// The System V x86-64 emitter (`opt/x86_64.rs`).
    X64,
}

impl Selector {
    pub const fn as_str(self) -> &'static str {
        match self {
            Selector::Misel => "misel",
            Selector::Isel => "isel",
            Selector::X64 => "x86_64",
        }
    }
}

/// A failure a test plants in the optimizing pipeline, handed in explicitly as blaze-lir's
/// `propagate_planted` takes its `Plant` (simplify/prop.rs): [`Plant::None`] on every path
/// outside this crate's tests. Not a flag: nothing reads it but [`Staged`] and the selector run.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Plant {
    None,
    /// `pass` answers [`PLANTED`] in place of its own answer.
    PassFails(MidendPass),
    /// `pass`'s output is given a signature row past the table before it is verified.
    PassBreaksVerify(MidendPass),
    /// The chosen selector answers a refusal in place of running.
    SelectorFails(Selector),
}

/// The refusal a [`Plant::PassFails`] answers.
pub(crate) const PLANTED: SimplifyError = SimplifyError::Refused { inst: 0, what: "a failure a test planted" };

/// Why the mid-end made no function: a pass failed, or its output is not LIR. Neither is ever
/// skipped or replaced by the function before the pass.
///
/// What is NOT here, on purpose: "this pass does not apply". Every pass the pipeline runs
/// answers that with `Ok` and its own stats at zero (or `Ok(None)` for `scalarize_small_memops`
/// and `reorder_blocks_rpo`), which [`run_opt_loop_and_late_passes_with_loops`] reads to leave the
/// function unchanged. No [`SimplifyError`] kind these passes return means "not applicable":
/// read 2026-11-27, every `SimplifyError::Refused` they raise is either a bug of the pass (an
/// unmapped operand, an edge to a removed block, edges a walk did not see, a reduction op the
/// planner accepted and the rewrite has no form for, a latched type AMAC planned and cannot
/// make) or a capacity limit of LIR (more values than LIR numbers, an output past its columns),
/// and `Build`/`Verify` are bugs by their own docs. So there is no not-applicable class to match
/// out of `Err`: every `Err` propagates.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum MidendError {
    Pass { pass: MidendPass, error: SimplifyError },
    BrokeVerify { pass: MidendPass, why: VerifyError },
}

impl MidendError {
    pub(crate) fn into_emit(self) -> EmitError {
        match self {
            MidendError::Pass { pass, error } => EmitError::Pass { pass, error },
            MidendError::BrokeVerify { pass, why } => EmitError::PassBrokeVerify { pass, why },
        }
    }

    pub(crate) fn into_record(self) -> RecordEmitError {
        RecordEmitError::Emit(self.into_emit())
    }

    pub(crate) fn into_tier(self) -> TierError {
        match self {
            MidendError::Pass { pass, error } => TierError::Pass { tier: TierName::Optimizer, pass: pass.as_str(), error },
            MidendError::BrokeVerify { pass, why } => {
                TierError::PassBrokeVerify { tier: TierName::Optimizer, pass: pass.as_str(), why }
            }
        }
    }
}

/// Backing state for [`Staged`]: holds either the already-verified input, a verified pass output,
/// or (in release mode with `verify_each_pass == false`) an intermediate pass output deferred
/// until [`Staged::finalize`] verifies it once right before backend emission.
enum StagedCur<'a> {
    AtInput,
    Verified(VerifiedFunc<Alloc<'a>>),
    Pending { pass: MidendPass, func: Func<Alloc<'a>> },
}

/// Per-pass invocation counters recorded on [`Staged`] for Rule 23 causal tests proving which
/// mid-end passes ran under [`EmitProfile::MidOpt`] vs [`EmitProfile::Opt`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub(crate) struct MidendCounters {
    pub pre_sroa_runs: u32,
    pub aegraph_runs: u32,
    pub licm_runs: u32,
    pub bce_runs: u32,
    pub bce_hoist_runs: u32,
    pub gemm_runs: u32,
    pub aos_to_soa_runs: u32,
    pub amac_runs: u32,
    pub auto_vectorize_runs: u32,
    pub unroll_runs: u32,
    pub rotate_runs: u32,
    pub sms_runs: u32,
    pub mach_egraph_runs: u32,
    pub superopt_runs: u32,
}

/// The function a pass chain stands at: the verified input until a pass's output is taken, then
/// that output. In debug/test builds (or when `plant != Plant::None`), every [`Staged::take`]
/// verifies immediately so a miscompiling pass is pinpointed on the spot. In release builds,
/// intermediate `take` calls defer verification until [`Staged::finalize`] verifies the final
/// mid-end IR once before emitting — eliminating 10–30 redundant full IR walks per function with
/// zero soundness loss (Rule 74: every emitted function still carries a genuine [`Verified`]
/// proof constructed by [`VerifiedFunc::new`]).
pub(crate) struct Staged<'i, 'a> {
    input: Verified<'i>,
    cur: StagedCur<'a>,
    plant: Plant,
    verify_each_pass: bool,
    #[cfg(test)]
    verify_runs: u32,
    #[cfg(test)]
    fast_path_hit: bool,
    counters: MidendCounters,
}

impl<'i, 'a> Staged<'i, 'a> {
    pub(crate) fn new(input: Verified<'i>, plant: Plant) -> Self {
        Self::new_with_verify_each(input, plant, cfg!(debug_assertions))
    }

    pub(crate) fn new_with_verify_each(
        input: Verified<'i>,
        plant: Plant,
        verify_each_pass: bool,
    ) -> Self {
        Self {
            input,
            cur: StagedCur::AtInput,
            plant,
            verify_each_pass: verify_each_pass || plant != Plant::None,
            #[cfg(test)]
            verify_runs: 0,
            #[cfg(test)]
            fast_path_hit: false,
            counters: MidendCounters::default(),
        }
    }

    /// Number of [`VerifiedFunc::new`] verifications executed on this pass chain.
    #[cfg(test)]
    pub(crate) fn verify_runs(&self) -> u32 {
        self.verify_runs
    }

    /// Whether the tiny loop-free structural fast path short-circuited heavy mid-end passes.
    #[cfg(test)]
    pub(crate) fn fast_path_hit(&self) -> bool {
        self.fast_path_hit
    }

    /// Per-pass execution counters for Rule 23 causal verification.
    #[cfg(test)]
    pub(crate) fn counters(&self) -> MidendCounters {
        self.counters
    }

    /// Finalizes any deferred release-mode pass output by running [`VerifiedFunc::new`] once.
    /// Zero work if no pass modified `input` (`AtInput`) or the current state is already verified.
    pub(crate) fn finalize(&mut self) -> Result<(), MidendError> {
        let prev = core::mem::replace(&mut self.cur, StagedCur::AtInput);
        match prev {
            StagedCur::AtInput => Ok(()),
            StagedCur::Verified(v) => {
                self.cur = StagedCur::Verified(v);
                Ok(())
            }
            StagedCur::Pending { pass, func } => {
                #[cfg(test)]
                {
                    self.verify_runs = self.verify_runs.saturating_add(1);
                }
                let verified =
                    VerifiedFunc::new(func).map_err(|why| MidendError::BrokeVerify { pass, why })?;
                self.cur = StagedCur::Verified(verified);
                Ok(())
            }
        }
    }

    /// Finalizes any deferred verification and returns the genuine [`Verified`] proof.
    pub(crate) fn finalize_verified(&mut self) -> Result<Verified<'_>, MidendError> {
        self.finalize()?;
        Ok(self.verified())
    }

    /// The function as it stands, with its proof. Caller must have finalized (guaranteed by
    /// [`optimize_opt_midend`] and [`Staged::finalize_verified`]).
    pub(crate) fn verified(&self) -> Verified<'_> {
        match &self.cur {
            StagedCur::AtInput => self.input,
            StagedCur::Verified(f) => f.verified(),
            StagedCur::Pending { .. } => {
                unreachable!("Staged::verified called before Staged::finalize")
            }
        }
    }

    pub(crate) fn view(&self) -> View<'_> {
        match &self.cur {
            StagedCur::AtInput => self.input.view(),
            StagedCur::Verified(f) => f.view(),
            StagedCur::Pending { func, .. } => func.view(),
        }
    }

    #[inline]
    fn plants(&self, pass: MidendPass) -> bool {
        self.plant == Plant::PassFails(pass) || self.plant == Plant::PassBreaksVerify(pass)
    }

    /// Pass `pass`'s answer: its output, or its failure named by the pass.
    fn ran<T>(&self, pass: MidendPass, answer: Result<T, SimplifyError>) -> Result<T, MidendError> {
        if self.plant == Plant::PassFails(pass) {
            return Err(MidendError::Pass { pass, error: PLANTED });
        }
        answer.map_err(|error| MidendError::Pass { pass, error })
    }

    /// Takes `func`, `pass`'s output, as the function the chain stands at. One that does not
    /// verify is a miscompile of `pass`: an error, never replaced by the function before it.
    fn take(&mut self, pass: MidendPass, mut func: Func<Alloc<'a>>) -> Result<(), MidendError> {
        if self.plant == Plant::PassBreaksVerify(pass) {
            func.head.sig = u32::MAX;
        }
        if self.verify_each_pass {
            #[cfg(test)]
            {
                self.verify_runs = self.verify_runs.saturating_add(1);
            }
            let verified =
                VerifiedFunc::new(func).map_err(|why| MidendError::BrokeVerify { pass, why })?;
            self.cur = StagedCur::Verified(verified);
        } else {
            self.cur = StagedCur::Pending { pass, func };
        }
        Ok(())
    }
}

/// Runs `scalar_replace -> propagate -> thread_jumps -> propagate -> dead -> coalesce_cfg ->
/// reorder_blocks_rpo` on `st`, skipping provably no-op sub-passes (`scalar_replace` on slot-free
/// bodies, `thread_jumps`/`coalesce_cfg` on single-block bodies, redundant 2nd `propagate` when
/// `thread_jumps` left the IR unchanged, and `reorder_blocks_rpo` on `<= 2`-block bodies).
fn run_sroa_thread_cleanup<'a>(st: &mut Staged<'_, 'a>, alloc: Alloc<'a>) -> Result<(), MidendError> {
    if !st.view().slots.is_empty() || st.plants(MidendPass::ScalarReplace) {
        let f = st.ran(MidendPass::ScalarReplace, scalar_replace(st.view(), alloc))?;
        st.take(MidendPass::ScalarReplace, f)?;
    }
    let f = st.ran(MidendPass::Propagate, propagate(st.view(), alloc))?;
    if !views_equal(f.view(), st.view()) || st.plants(MidendPass::Propagate) {
        st.take(MidendPass::Propagate, f)?;
    }
    let mut threaded = false;
    if st.view().blocks() > 1 || block0_has_cfg_branch(st.view()) || st.plants(MidendPass::ThreadJumps) {
        let f = st.ran(MidendPass::ThreadJumps, thread_jumps(st.view(), alloc))?;
        if !views_equal(f.view(), st.view()) || st.plants(MidendPass::ThreadJumps) {
            threaded = true;
            st.take(MidendPass::ThreadJumps, f)?;
        }
    }
    if threaded || st.plants(MidendPass::Propagate) {
        let f = st.ran(MidendPass::Propagate, propagate(st.view(), alloc))?;
        if !views_equal(f.view(), st.view()) || st.plants(MidendPass::Propagate) {
            st.take(MidendPass::Propagate, f)?;
        }
    }
    let f = st.ran(MidendPass::Dead, dead(st.view(), alloc))?;
    if !views_equal(f.view(), st.view()) || st.plants(MidendPass::Dead) {
        st.take(MidendPass::Dead, f)?;
    }
    if st.view().blocks() > 1 || st.plants(MidendPass::CoalesceCfg) {
        let f = st.ran(MidendPass::CoalesceCfg, coalesce_cfg(st.view(), alloc))?;
        if !views_equal(f.view(), st.view()) || st.plants(MidendPass::CoalesceCfg) {
            st.take(MidendPass::CoalesceCfg, f)?;
        }
    }
    // `None`: the blocks are already in reverse post-order (always true for <= 2 reached blocks).
    if st.view().blocks() > 2 || st.plants(MidendPass::ReorderBlocksRpo) {
        if let Some(rpo) = st.ran(MidendPass::ReorderBlocksRpo, reorder_blocks_rpo(st.view(), alloc))? {
            st.take(MidendPass::ReorderBlocksRpo, rpo.func)?;
        }
    }
    Ok(())
}

/// Lightweight post-fixpoint CFG cleanup used when `scalarize_small_memops` made no edits and
/// `st` contains no `Op::SlotAddr`: skips redundant `scalar_replace` and pre-threading
/// `propagate`, running `thread_jumps` and only invoking follow-up `propagate` + `dead` when
/// jump threading actually modified the IR.
fn run_post_fixpoint_thread_cleanup<'a>(
    st: &mut Staged<'_, 'a>,
    alloc: Alloc<'a>,
) -> Result<(), MidendError> {
    let mut threaded = false;
    if st.view().blocks() > 1 || block0_has_cfg_branch(st.view()) || st.plants(MidendPass::ThreadJumps) {
        let f = st.ran(MidendPass::ThreadJumps, thread_jumps(st.view(), alloc))?;
        if !views_equal(f.view(), st.view()) || st.plants(MidendPass::ThreadJumps) {
            threaded = true;
            st.take(MidendPass::ThreadJumps, f)?;
        }
    }
    if threaded {
        let f = st.ran(MidendPass::Propagate, propagate(st.view(), alloc))?;
        st.take(MidendPass::Propagate, f)?;
        let f = st.ran(MidendPass::Dead, dead(st.view(), alloc))?;
        st.take(MidendPass::Dead, f)?;
    }
    if st.view().blocks() > 1 || st.plants(MidendPass::CoalesceCfg) {
        let f = st.ran(MidendPass::CoalesceCfg, coalesce_cfg(st.view(), alloc))?;
        if !views_equal(f.view(), st.view()) || st.plants(MidendPass::CoalesceCfg) {
            st.take(MidendPass::CoalesceCfg, f)?;
        }
    }
    if st.view().blocks() > 2 || st.plants(MidendPass::ReorderBlocksRpo) {
        if let Some(rpo) = st.ran(MidendPass::ReorderBlocksRpo, reorder_blocks_rpo(st.view(), alloc))? {
            st.take(MidendPass::ReorderBlocksRpo, rpo.func)?;
        }
    }
    Ok(())
}

/// Inner Stage 1a–1g pipeline with explicit `has_loops` (threaded from
/// `AegraphStats::natural_loops > 0`). When `!has_loops`, short-circuits
/// all 15 loop-only passes, the redundant post-loop BCE pass, and both 1024-enode e-graph /
/// superopt passes while keeping all straight-line passes intact.
#[expect(clippy::too_many_arguments, reason = "internal mid-end stage helper threading explicit loop and BPG2 state")]
fn run_opt_loop_and_late_passes_with_loops<'a>(
    st: &mut Staged<'_, 'a>,
    machine: Machine,
    reg_budget: RegBudget,
    auto_vectorize: bool,
    superopt: Option<SuperoptOpts>,
    has_loops: bool,
    bpg2: Option<(Bpg2View<'_>, Bpg2BodyKey)>,
    alloc: Alloc<'a>,
) -> Result<(), MidendError> {
    let default_super_arch = match machine.arch {
        Arch::Arm64 => blaze_lir::superopt::AArch64MicroArch::AppleSilicon,
        Arch::X86_64 | Arch::Nvptx64 | Arch::Amdgpu => blaze_lir::superopt::AArch64MicroArch::X86_64Zen5,
    };

    // Stage 1a: Small-constant `Memcpy`/`Memmove` scalarization (`1, 2, 4, 8` bytes ->
    // `Load` + `Store`) + post-fixpoint SROA + copy/const propagation + phi-discriminant jump
    // threading + DCE + CFG coalescing so swap temporaries and `Option`/iterator `Switch`/`Br`
    // discriminants exposed by `opt_optimize_fixpoint_core` collapse into canonical SSA loops
    // before BCE hoisting, GEMM, SIMD idioms, vectorization, and AMAC inspect the CFG.
    // `None`: no small constant bulk operation.
    let mut scalarized = false;
    if has_bulk_memop(st.view()) || st.plants(MidendPass::ScalarizeSmallMemops) {
        if let Some(f) = st.ran(MidendPass::ScalarizeSmallMemops, scalarize_small_memops(st.view(), alloc))? {
            scalarized = true;
            st.take(MidendPass::ScalarizeSmallMemops, f)?;
        }
    }
    if scalarized || has_slot_addr(st.view()) {
        run_sroa_thread_cleanup(st, alloc)?;
    } else {
        run_post_fixpoint_thread_cleanup(st, alloc)?;
    }

    // Stage 1a-ii: Post-SROA/threading algebraic stream canonicalization (`fuse_streams`) +
    // semantic proofs (`apply_semantic_proofs_auto`) so `Option`-tagged iterator loops and pure
    // filter diamonds collapse into canonical `HeaderBody`/`SingleBlock` loops BEFORE BCE
    // hoisting, loop fusion, and auto-vectorization inspect the CFG.
    // When `BPG2` carries branch-entropy measurements for this body, defer pure-diamond
    // flattening to entropy-gated `if_convert_with_opts` below so predictable branches stay intact.
    let has_bpg2_branches = bpg2.is_some_and(|(prof, key)| !prof.body_branches(key).is_empty());
    if (!has_bpg2_branches && (has_loops || st.view().blocks() >= 3)) || st.plants(MidendPass::StreamFusion) {
        let sf = st.ran(MidendPass::StreamFusion, fuse_streams(st.view(), alloc))?;
        if sf.stats.tag_checks_folded > 0
            || sf.stats.branches_canonicalized > 0
            || sf.stats.filter_diamonds_folded > 0
            || st.plants(MidendPass::StreamFusion)
        {
            st.take(MidendPass::StreamFusion, sf.func)?;
        }
    }
    if st.view().blocks() > 1 || has_assume_or_pure_call(st.view()) || st.plants(MidendPass::ApplySemanticProofs) {
        let sp = st.ran(MidendPass::ApplySemanticProofs, apply_semantic_proofs_auto(st.view(), alloc))?;
        if sp.stats.nonzero_guards_elided > 0
            || sp.stats.range_checks_elided > 0
            || sp.stats.switch_defaults_elided > 0
            || sp.stats.pure_calls_deduped > 0
            || sp.stats.pure_calls_hoisted > 0
            || st.plants(MidendPass::ApplySemanticProofs)
        {
            st.take(MidendPass::ApplySemanticProofs, sp.func)?;
        }
    }

    // Stage 1b-0: Dominating BCE + Safe-Rust Loop-Versioning Bounds-Check Hoisting + Triple-Nested
    // GEMM recognition (Auto-SME2 FMOPA / 4x16 NEON register blocking) run BEFORE `unswitch_loops`
    // so safe Rust slice loops hoist their panic checks and expose clean 1D/3D fast-path loops!
    // Each pass below whose output is taken only when its stats are non-zero leaves the function
    // unchanged otherwise: that is the pass not applying, never an `Err`.
    if st.view().blocks() > 1 || st.plants(MidendPass::EliminateRedundantChecks) {
        st.counters.bce_runs = st.counters.bce_runs.saturating_add(1);
        let o = st.ran(MidendPass::EliminateRedundantChecks, eliminate_redundant_checks(st.view(), alloc))?;
        if o.stats.checks_eliminated > 0 || st.plants(MidendPass::EliminateRedundantChecks) {
            st.take(MidendPass::EliminateRedundantChecks, o.func)?;
        }
    }
    let mut did_hoist = false;
    if has_loops && auto_vectorize {
        st.counters.bce_hoist_runs = st.counters.bce_hoist_runs.saturating_add(1);
        let o = st.ran(
            MidendPass::HoistLoopBoundsChecks,
            hoist_loop_bounds_checks(st.view(), BceHoistOpts::default_opt(), alloc),
        )?;
        if o.stats.checks_hoisted > 0 {
            did_hoist = true;
            st.take(MidendPass::HoistLoopBoundsChecks, o.func)?;
        }
    }
    let mut did_gemm = false;
    if has_loops && auto_vectorize && machine.arch == Arch::Arm64 {
        st.counters.gemm_runs = st.counters.gemm_runs.saturating_add(1);
        let gemm_opts = if (machine.features & Machine::SME2) != 0 {
            GemmOpts::sme2()
        } else {
            GemmOpts::neon()
        };
        let o = st.ran(MidendPass::OptimizeGemmLoops, optimize_gemm_loops(st.view(), gemm_opts, alloc))?;
        if o.stats.sme2_lowered > 0 || o.stats.neon_blocked > 0 {
            did_gemm = true;
            st.take(MidendPass::OptimizeGemmLoops, o.func)?;
        }
    }

    // Stage 1b: Post-hoist/post-GEMM Dominating Bounds-Check Elimination (skipped when neither
    // hoisting nor GEMM modified the IR) + Loop Unswitching + If-Conversion.
    let mut gemm_ir_changed = false;
    let bce_changed = if has_loops && (did_hoist || did_gemm) {
        st.counters.bce_runs = st.counters.bce_runs.saturating_add(1);
        let o = st.ran(MidendPass::EliminateRedundantChecks, eliminate_redundant_checks(st.view(), alloc))?;
        let changed = o.stats.checks_eliminated > 0;
        if changed || st.plants(MidendPass::EliminateRedundantChecks) {
            st.take(MidendPass::EliminateRedundantChecks, o.func)?;
        }
        changed
    } else {
        false
    };
    let unsw_changed = if has_loops {
        let o = st.ran(MidendPass::UnswitchLoops, unswitch_loops(st.view(), 2, alloc))?;
        let changed = o.stats.loops_unswitched > 0;
        if changed || st.plants(MidendPass::UnswitchLoops) {
            st.take(MidendPass::UnswitchLoops, o.func)?;
        }
        changed
    } else {
        false
    };
    let ifc_changed = if st.view().blocks() >= 3 || st.plants(MidendPass::IfConvert) {
        let cur_view = st.view();
        let o = if let Some((prof, body_key)) = bpg2.filter(|(prof, key)| !prof.body_branches(*key).is_empty()) {
            let mut taken_permille: blaze_own::Vec<u16, Alloc<'a>> =
                blaze_own::Vec::with_capacity_in(cur_view.blocks(), alloc);
            for b in 0..cur_view.blocks() {
                let permille = if let Some(entry) = prof.block_branch_policy(&cur_view, body_key, b)
                    .filter(|entry| entry.total() > 0)
                {
                    if prof.should_if_convert_block(
                        &cur_view,
                        body_key,
                        b,
                        blaze_bpg2::DEFAULT_IF_CONVERT_PERMILLE,
                    ) {
                        let tp = u16::try_from(entry.taken_permille()).unwrap_or(500);
                        if (101..=899).contains(&tp) { tp } else { 500 }
                    } else if entry.taken >= entry.not_taken {
                        u16::try_from(entry.taken_permille().max(950)).unwrap_or(1000)
                    } else {
                        u16::try_from(entry.taken_permille().min(50)).unwrap_or(0)
                    }
                } else {
                    u16::MAX
                };
                taken_permille.push(permille);
            }
            let opts = IfConvOpts {
                max_rounds: 32,
                target: IfConvTarget::APPLE_M5,
                profile: BranchProfile { taken_permille_by_block: taken_permille.as_slice() },
            };
            st.ran(MidendPass::IfConvert, if_convert_with_opts(cur_view, opts, alloc))?
        } else {
            st.ran(MidendPass::IfConvert, if_convert(cur_view, 32, alloc))?
        };
        let changed = o.stats.branches_converted > 0;
        if changed || st.plants(MidendPass::IfConvert) {
            st.take(MidendPass::IfConvert, o.func)?;
        }
        changed
    } else {
        false
    };
    if bce_changed || unsw_changed || ifc_changed {
        gemm_ir_changed = true;
        st.counters.aegraph_runs = st.counters.aegraph_runs.saturating_add(1);
        let out = st.ran(
            MidendPass::OptOptimizeFixpoint,
            aegraph_optimize(st.view(), AegraphOpts::new(reg_budget.hardware_fma), alloc),
        )?;
        if out.stats.any_change() || st.plants(MidendPass::OptOptimizeFixpoint) {
            st.take(MidendPass::OptOptimizeFixpoint, out.func)?;
        }
    }

    // Stage 1c: Alias-aware Memory LICM + Dead Store Elimination + post-MemorySSA SROA/jump-thread
    // cleanup + Loop Fusion & 2D Interchange.
    if has_loops || store_count(st.view()) >= 2 || st.plants(MidendPass::OptimizeMemory) {
        let o = st.ran(MidendPass::OptimizeMemory, optimize_memssa(st.view(), alloc))?;
        let mem_changed = o.stats.loads_hoisted > 0 || o.stats.dead_stores_eliminated > 0;
        if mem_changed || st.plants(MidendPass::OptimizeMemory) {
            st.take(MidendPass::OptimizeMemory, o.func)?;
        }
        if mem_changed {
            gemm_ir_changed = true;
            run_sroa_thread_cleanup(st, alloc)?;
        }
    }
    // ABI-preserving local-slot AoS -> SoA splitting BEFORE loop fusion / interchange / SIMD
    // auto-vectorization so local (or heap-promoted) struct arrays stream at unit stride!
    if has_loops && auto_vectorize && !st.view().slots.is_empty() {
        st.counters.aos_to_soa_runs = st.counters.aos_to_soa_runs.saturating_add(1);
        let o = st.ran(MidendPass::RewriteLocalAosToSoa, rewrite_local_aos_to_soa(st.view(), alloc))?;
        if o.stats.columns_created > 0 {
            gemm_ir_changed = true;
            st.take(MidendPass::RewriteLocalAosToSoa, o.func)?;
        }
    }
    if has_loops && auto_vectorize {
        let o = st.ran(MidendPass::FuseAdjacentLoops, fuse_adjacent_loops(st.view(), alloc))?;
        if o.stats.loops_fused > 0 {
            gemm_ir_changed = true;
            st.take(MidendPass::FuseAdjacentLoops, o.func)?;
        }
        let o = st.ran(MidendPass::InterchangeAndTileLoops, interchange_and_tile_loops(st.view(), 0, alloc))?;
        if o.stats.loops_interchanged > 0 {
            gemm_ir_changed = true;
            st.take(MidendPass::InterchangeAndTileLoops, o.func)?;
        }
    }

    // Stage 1d: High-performance GEMM (Auto-SME2 FMOPA / 4x16 NEON register blocking), SIMD Idioms
    // (NEON TBL 16B/64B byte-LUTs, SDOT/UDOT, branchless sorting networks), AMAC 4-way
    // interleaved pointer-chasing coroutine prefetching, 4x-unrolled SIMD Auto-Vectorization,
    // SIMD `memchr`, SLP, IV-div NEON, 4x Scalar Unrolling, Loop Rotation, Indirect Prefetch,
    // and Swing Modulo Scheduling.
    let vec_bytes = if machine.arch == Arch::X86_64 && (machine.features & Machine::AVX512 != 0) {
        64
    } else if machine.arch == Arch::X86_64 && (machine.features & Machine::AVX2 != 0) {
        32
    } else {
        16
    };
    let mut did_simd_idiom = false;
    let mut did_amac = false;
    let mut did_vectorize = false;
    let mut did_unroll = false;
    let mut did_modulo = false;
    // Each repeating pass below runs again while it still changes the function, at most 8 times
    // (rule 18); a round that changes nothing is the pass no longer applying.
    const PASS_ROUNDS: usize = 8;
    if auto_vectorize {
        if has_loops {
            if machine.arch == Arch::Arm64 {
                // Retry GEMM recognition only when intervening passes (`unswitch_loops`,
                // `if_convert`, `optimize_memssa`, `fuse_adjacent_loops`, or
                // `interchange_and_tile_loops`) actually modified the IR after Stage 1b-0's
                // initial `optimize_gemm_loops` scan.
                if !did_gemm && gemm_ir_changed {
                    st.counters.gemm_runs = st.counters.gemm_runs.saturating_add(1);
                    let gemm_opts = if (machine.features & Machine::SME2) != 0 {
                        GemmOpts::sme2()
                    } else {
                        GemmOpts::neon()
                    };
                    let o = st.ran(MidendPass::OptimizeGemmLoops, optimize_gemm_loops(st.view(), gemm_opts, alloc))?;
                    if o.stats.sme2_lowered > 0 || o.stats.neon_blocked > 0 {
                        did_gemm = true;
                        st.take(MidendPass::OptimizeGemmLoops, o.func)?;
                    }
                }
            }
            let tbl = enable_tbl(machine, st.view());
            if machine.arch == Arch::Arm64 || tbl {
                let idiom_opts = SimdIdiomOpts {
                    enable_tbl: tbl,
                    enable_dotprod: machine.arch == Arch::Arm64 && machine.features & Machine::DOTPROD != 0,
                    enable_sort_net: machine.arch == Arch::Arm64,
                    enable_crc32: machine.arch == Arch::Arm64 && machine.features & Machine::CRC32 != 0,
                };
                let o = st.ran(MidendPass::LowerSimdIdioms, lower_simd_idioms(st.view(), idiom_opts, alloc))?;
                let changed = o.stats.tbl_loops > 0
                    || o.stats.dotprod_loops > 0
                    || o.stats.crc32_loops > 0
                    || o.stats.sort_swaps_canonicalized > 0;
                // LUT reductions can also introduce vector accumulators and dot products.
                if changed && (st.plants(MidendPass::LowerSimdIdioms)
                    || x64_accepts_vector_pass(&o.func.view(), machine))
                {
                    did_simd_idiom = o.stats.tbl_loops > 0 || o.stats.dotprod_loops > 0 || o.stats.crc32_loops > 0;
                    st.take(MidendPass::LowerSimdIdioms, o.func)?;
                }
            }
            if machine.arch == Arch::Arm64 {
                st.counters.amac_runs = st.counters.amac_runs.saturating_add(1);
                let o = st.ran(MidendPass::InterleaveAmacLoops, interleave_amac_loops(st.view(), AmacOpts::apple_silicon(), alloc))?;
                if o.stats.nests_interleaved > 0 {
                    did_amac = true;
                    st.take(MidendPass::InterleaveAmacLoops, o.func)?;
                }
            }
            if !did_gemm {
                for _ in 0..PASS_ROUNDS {
                    st.counters.auto_vectorize_runs = st.counters.auto_vectorize_runs.saturating_add(1);
                    let o = st.ran(MidendPass::AutoVectorizeLoops, auto_vectorize_loops_with_width(st.view(), vec_bytes, alloc))?;
                    // This pass proposes one loop at a time. The same input proposes the same loop.
                    if o.stats.loops_vectorized == 0
                        || (!st.plants(MidendPass::AutoVectorizeLoops)
                            && !x64_accepts_vector_pass(&o.func.view(), machine))
                    {
                        break;
                    }
                    did_vectorize = true;
                    st.take(MidendPass::AutoVectorizeLoops, o.func)?;
                }
            }
            if did_vectorize || did_gemm || did_simd_idiom {
                st.counters.aegraph_runs = st.counters.aegraph_runs.saturating_add(1);
                let out = st.ran(
                    MidendPass::OptOptimizeFixpoint,
                    aegraph_optimize(st.view(), AegraphOpts::new(reg_budget.hardware_fma), alloc),
                )?;
                if out.stats.any_change() || st.plants(MidendPass::OptOptimizeFixpoint) {
                    st.take(MidendPass::OptOptimizeFixpoint, out.func)?;
                }
            }
            for _ in 0..PASS_ROUNDS {
                let o = st.ran(MidendPass::VectorizeMemchrLoops, vectorize_memchr_loops(st.view(), alloc))?;
                if o.stats.loops_vectorized == 0
                    || (!st.plants(MidendPass::VectorizeMemchrLoops)
                        && !x64_accepts_vector_pass(&o.func.view(), machine))
                {
                    break;
                }
                st.take(MidendPass::VectorizeMemchrLoops, o.func)?;
            }
        } else if machine.arch == Arch::Arm64 && machine.features & Machine::CRC32 != 0 {
            // The loop pipeline already folds unrolled CRCs. Here only the final
            // definition changes, so remove bit steps with no remaining users.
            let mut crc_func = st.view().to_func_in(alloc);
            if lower_crc_unrolled(&mut crc_func) {
                did_simd_idiom = true;
                st.take(MidendPass::LowerSimdIdioms, crc_func)?;
                let cleaned = st.ran(MidendPass::Dead, dead(st.view(), alloc))?;
                st.take(MidendPass::Dead, cleaned)?;
            }
        }
        // Straight-line SLP vectorization applies to both loop-free and loop-bearing functions,
        // but requires at least two stores (or existing vectors) to form a packed tree.
        if store_count(st.view()) >= 2 || has_vector_ty(st.view()) || st.plants(MidendPass::SlpVectorize) {
            let o = st.ran(MidendPass::SlpVectorize, slp_vectorize(st.view(), alloc))?;
            if st.plants(MidendPass::SlpVectorize)
                || (o.stats.trees_vectorized > 0 && x64_accepts_vector_pass(&o.func.view(), machine))
            {
                st.take(MidendPass::SlpVectorize, o.func)?;
            }
        }
        if has_loops {
            if machine.arch == Arch::Arm64 {
                for _ in 0..PASS_ROUNDS {
                    let o = st.ran(MidendPass::VectorizeIvDivLoops, vectorize_iv_div_loops(st.view(), alloc))?;
                    if o.stats.loops_vectorized == 0 {
                        break;
                    }
                    did_vectorize = true;
                    st.take(MidendPass::VectorizeIvDivLoops, o.func)?;
                }
            }
            if st.view().ops.contains(&Op::Urem.to_byte()) || st.plants(MidendPass::ReduceModIvs) {
                let o = st.ran(MidendPass::ReduceModIvs, reduce_mod_ivs(st.view(), alloc))?;
                if o.stats.rem_reduced > 0 || st.plants(MidendPass::ReduceModIvs) {
                    st.take(MidendPass::ReduceModIvs, o.func)?;
                }
            }
            if !did_amac && !did_gemm {
                for _ in 0..PASS_ROUNDS {
                    st.counters.unroll_runs = st.counters.unroll_runs.saturating_add(1);
                    let o = st.ran(MidendPass::UnrollScalarLoops, unroll_scalar_loops(st.view(), alloc))?;
                    if o.stats.loops_unrolled == 0 {
                        break;
                    }
                    did_unroll = true;
                    st.take(MidendPass::UnrollScalarLoops, o.func)?;
                }
            }
            for _ in 0..PASS_ROUNDS {
                st.counters.rotate_runs = st.counters.rotate_runs.saturating_add(1);
                let o = st.ran(MidendPass::RotateLoops, rotate_loops(st.view(), alloc))?;
                if o.stats.loops_rotated == 0 {
                    break;
                }
                st.take(MidendPass::RotateLoops, o.func)?;
            }
            if machine.arch == Arch::Arm64 && !did_amac {
                let o = st.ran(MidendPass::InsertSoftwarePrefetch, insert_software_prefetch(st.view(), 8, alloc))?;
                if o.stats.prefetches_inserted > 0 {
                    st.take(MidendPass::InsertSoftwarePrefetch, o.func)?;
                }
            }
            if machine.arch == Arch::Arm64
                && !did_gemm
                && !did_simd_idiom
                && !did_amac
                && !did_vectorize
                && !did_unroll
            {
                st.counters.sms_runs = st.counters.sms_runs.saturating_add(1);
                let o = st.ran(MidendPass::SwingModuloSchedule, swing_modulo_schedule(st.view(), ModuloSchedOpts::apple_m5(), alloc))?;
                if o.stats.loops_pipelined > 0 {
                    did_modulo = true;
                    st.take(MidendPass::SwingModuloSchedule, o.func)?;
                }
            }
        }
    }

    // Stage 1d-ii: Interpreter / State-Machine `Switch` Tail Duplication (both 1-block direct and
    // 2-block bounded `dispatch -> decode(Switch)` loops).
    let mut did_taildup = false;
    if has_loops && auto_vectorize {
        let o = st.ran(MidendPass::TailDuplicateDispatch, tail_duplicate_dispatch(st.view(), alloc))?;
        if o.stats.arms_duplicated > 0 {
            did_taildup = true;
            st.take(MidendPass::TailDuplicateDispatch, o.func)?;
        }
    }

    // Stage 1e: Hot-loop RVSDG multi-trajectory region co-optimizer + Joint Apple-M5 Machine-Op
    // E-Graph + Bounded Multi-Round Superoptimization.
    // Gated to loop blocks (`loop_depth > 0`) on loop-bearing functions; loop-free functions with
    // no PGO-hot blocks skip these passes completely.
    if has_loops && (machine.arch == Arch::Arm64 || superopt.is_some()) {
        let loop_info = blaze_lir::cfg::CfgAnalysis::build(&st.view(), alloc).loops(alloc);
        let any_loop_block = loop_info.depth.iter().any(|&d| d > 0);
        if any_loop_block {
            let mut rvsdg_changed = false;
            if superopt.is_some()
                && !did_gemm
                && !did_simd_idiom
                && !did_amac
                && !did_modulo
                && !did_taildup
                && st.view().blocks() <= 64
                && st.view().len() <= 512
            {
                let port_model = match machine.arch {
                    Arch::Arm64 => PortCostModel::apple_silicon(),
                    Arch::X86_64 | Arch::Nvptx64 | Arch::Amdgpu => PortCostModel {
                        vec_width_bytes: vec_bytes,
                        has_fma: (machine.features & Machine::FMA) != 0,
                        ..PortCostModel::x86_64_zen5()
                    },
                };
                let o = st.ran(
                    MidendPass::CoOptimizeRegions,
                    co_optimize_regions(st.view(), port_model, alloc),
                )?;
                if st.plants(MidendPass::CoOptimizeRegions)
                    || (o.stats.final_cost < o.stats.initial_cost
                        && x64_accepts_vector_pass(&o.func.view(), machine))
                {
                    rvsdg_changed = true;
                    st.take(MidendPass::CoOptimizeRegions, o.func)?;
                }
            }
            let loop_info = if rvsdg_changed {
                blaze_lir::cfg::CfgAnalysis::build(&st.view(), alloc).loops(alloc)
            } else {
                loop_info
            };
            let mut mach_changed = false;
            if machine.arch == Arch::Arm64 {
                st.counters.mach_egraph_runs = st.counters.mach_egraph_runs.saturating_add(1);
                let mut mopts = MachEGraphOpts::apple_m5();
                mopts.enable_synth = false; // Fast deterministic saturation in hot path; synth available via explicit cache.
                mopts.hot_only = true;
                let o = st.ran(
                    MidendPass::OptimizeMachEGraph,
                    optimize_mach_egraph_hot(st.view(), mopts, None, |b| loop_info.depth(b) > 0, alloc),
                )?;
                if o.stats.cost_after < o.stats.cost_before {
                    mach_changed = true;
                    st.take(MidendPass::OptimizeMachEGraph, o.func)?;
                }
            }
            if let Some(mut sopts) = superopt {
                st.counters.superopt_runs = st.counters.superopt_runs.saturating_add(1);
                if machine.arch == Arch::X86_64 {
                    sopts.microarch = default_super_arch;
                }
                sopts.hot_only = true;
                let o = if mach_changed {
                    let post_mach_loops = blaze_lir::cfg::CfgAnalysis::build(&st.view(), alloc).loops(alloc);
                    st.ran(
                        MidendPass::SuperoptA64,
                        superopt_a64(st.view(), sopts, |b| post_mach_loops.depth(b) > 0, alloc),
                    )?
                } else {
                    st.ran(
                        MidendPass::SuperoptA64,
                        superopt_a64(st.view(), sopts, |b| loop_info.depth(b) > 0, alloc),
                    )?
                };
                if o.stats.cost_after < o.stats.cost_before {
                    st.take(MidendPass::SuperoptA64, o.func)?;
                }
            }
        }
    }

    // Stage 1f: Pre-RA intra-block critical-path latency-aware DAG list scheduler.
    // Provides register-pressure-bounded SSA ILP overlap before RA (while `mach_a64::mach_sched_m5`
    // performs post-RA Apple-M5 microarchitectural scheduling on AArch64). Runs even when a cold
    // inner loop was unrolled; skipped only after GEMM, AMAC, SIMD idioms, modulo pipelining, or
    // dispatch tail-dup.
    if !did_taildup && !did_gemm && !did_amac && !did_simd_idiom && !did_modulo {
        let o = st.ran(MidendPass::ScheduleDag, schedule_dag(st.view(), alloc))?;
        if o.stats.insts_reordered > 0 {
            st.take(MidendPass::ScheduleDag, o.func)?;
        }
    }

    // Stage 1g: Hot/Cold block partitioning (sinks trap/panic/cleanup blocks to tail for L1i density).
    if st.view().blocks() > 2 || st.plants(MidendPass::PartitionColdBlocks) {
        let o = st.ran(MidendPass::PartitionColdBlocks, partition_cold_blocks(st.view(), |_| false, alloc))?;
        if o.stats.blocks_sunk > 0 || st.plants(MidendPass::PartitionColdBlocks) {
            st.take(MidendPass::PartitionColdBlocks, o.func)?;
        }
    }
    Ok(())
}

/// Classifies a LIR function `RefId` for sound heap-to-stack escape promotion using external
/// symbol names (`__rust_alloc`/`malloc` -> `Alloc`, `__rust_dealloc`/`free` -> `Dealloc`;
/// zeroing allocators like `__rust_alloc_zeroed`/`calloc` are intentionally excluded because
/// `SlotAddr` memory is uninitialized).
fn heap_symbol(view: View<'_>, names: &dyn Names, ref_id: u32) -> Option<HeapSymbol> {
    let row = view.refs.get(RefId(ref_id).index())?;
    if RefKind::from_word(row.kind) != Some(RefKind::Func) {
        return None;
    }
    let blaze_tier::Named::C(sym) = names.name(blaze_tier::Outside::Func(row.place))? else {
        return None;
    };
    HeapSymbol::resolve(sym)
}

fn classify_alloc_ref(view: View<'_>, names: &dyn Names, ref_id: u32) -> AllocRole {
    heap_symbol(view, names, ref_id).and_then(HeapSymbol::allocation).unwrap_or(AllocRole::EscapingCall)
}

fn classify_heapfwd_ref(view: View<'_>, names: &dyn Names, ref_id: u32, arity: usize) -> HeapFwdCallRole {
    heap_symbol(view, names, ref_id).map_or(HeapFwdCallRole::ClobberingCall, |s| s.forwarding(arity))
}

/// Lean mid-end optimization stack for [`EmitProfile::MidOpt`] (unprofiled static loop-bearing
/// functions): runs ONLY single-pass `aegraph` + LICM + BCE (plus minimal pre-`aegraph` SROA
/// strictly when local stack slots or bulk memops exist), skipping all heavy PGO-only passes
/// (`optimize_gemm_loops`, `rewrite_local_aos_to_soa`, `interleave_amac_loops`,
/// `swing_modulo_schedule`, 1024-enode `optimize_mach_egraph_hot`, multi-round `superopt_a64`,
/// 8-round `auto_vectorize`/`unroll`/`rotate`, `lower_simd_idioms`, `slp_vectorize`,
/// `unswitch_loops`, `fuse_adjacent_loops`, `interchange_and_tile_loops`, `tail_duplicate_dispatch`,
/// `schedule_dag`, `partition_cold_blocks`, and redundant pre-`aegraph` SROA when already clean).
pub(crate) fn optimize_midopt_midend<'i, 'a>(
    input: Verified<'i>,
    machine: Machine,
    plant: Plant,
    alloc: Alloc<'a>,
) -> Result<Staged<'i, 'a>, MidendError> {
    optimize_midopt_midend_with_verify(input, machine, plant, cfg!(debug_assertions), alloc)
}

/// Inner [`EmitProfile::MidOpt`] mid-end with explicit `verify_each_pass` control.
pub(crate) fn optimize_midopt_midend_with_verify<'i, 'a>(
    input: Verified<'i>,
    machine: Machine,
    plant: Plant,
    verify_each_pass: bool,
    alloc: Alloc<'a>,
) -> Result<Staged<'i, 'a>, MidendError> {
    let reg_budget = match machine.arch {
        Arch::Arm64 => RegBudget::AARCH64,
        Arch::X86_64 => RegBudget { hardware_fma: (machine.features & Machine::FMA) != 0, ..RegBudget::X86_64 },
        Arch::Nvptx64 | Arch::Amdgpu => RegBudget::AARCH64,
    };
    let mut st = Staged::new_with_verify_each(input, plant, verify_each_pass);

    // Structural fast-path for tiny, loop-free scalar functions (skip all mid-end passes when clean).
    if plant == Plant::None
        && is_tiny_backend_fast_fn(st.view())
        && !has_assume_or_pure_call(st.view())
        && store_count(st.view()) < 2
    {
        #[cfg(test)]
        {
            st.fast_path_hit = true;
        }
        let has_bulk = has_bulk_memop(st.view());
        if has_bulk {
            if let Some(f) = st.ran(MidendPass::ScalarizeSmallMemops, scalarize_small_memops(st.view(), alloc))? {
                st.take(MidendPass::ScalarizeSmallMemops, f)?;
            }
        }
        if has_bulk || !st.view().slots.is_empty() {
            st.counters.pre_sroa_runs = st.counters.pre_sroa_runs.saturating_add(1);
            let f = st.ran(MidendPass::ScalarReplace, scalar_replace(st.view(), alloc))?;
            if !views_equal(f.view(), st.view()) {
                st.take(MidendPass::ScalarReplace, f)?;
            }
        }
        st.finalize()?;
        return Ok(st);
    }

    // Pre-`aegraph` SROA ONLY when local stack slots or small bulk memops exist (skip redundant
    // pre-`aegraph` SROA + multi-pass CFG cleanup when already clean).
    if has_bulk_memop(st.view()) || st.plants(MidendPass::ScalarizeSmallMemops) {
        if let Some(f) = st.ran(MidendPass::ScalarizeSmallMemops, scalarize_small_memops(st.view(), alloc))? {
            st.take(MidendPass::ScalarizeSmallMemops, f)?;
        }
    }
    if !st.view().slots.is_empty() || st.plants(MidendPass::ScalarReplace) {
        st.counters.pre_sroa_runs = st.counters.pre_sroa_runs.saturating_add(1);
        let f = st.ran(MidendPass::ScalarReplace, scalar_replace(st.view(), alloc))?;
        if !views_equal(f.view(), st.view()) || st.plants(MidendPass::ScalarReplace) {
            st.take(MidendPass::ScalarReplace, f)?;
        }
    }

    if is_mega_fn(st.view()) {
        st.finalize()?;
        return Ok(st);
    }

    // Stage 1: Single-pass `aegraph` (GVN + algebraic rewrites + const fold + strength reduction +
    // FMA contraction + store-to-load forwarding + integrated DCE).
    st.counters.aegraph_runs = st.counters.aegraph_runs.saturating_add(1);
    let aegraph_out = st.ran(
        MidendPass::OptOptimizeFixpoint,
        aegraph_optimize(st.view(), AegraphOpts::new(reg_budget.hardware_fma), alloc),
    )?;
    let has_loops = aegraph_out.stats.natural_loops > 0;
    if !views_equal(aegraph_out.func.view(), st.view()) || st.plants(MidendPass::OptOptimizeFixpoint) {
        st.take(MidendPass::OptOptimizeFixpoint, aegraph_out.func)?;
    }

    // Stage 2: LICM (only when natural loops exist).
    if has_loops {
        st.counters.licm_runs = st.counters.licm_runs.saturating_add(1);
        let (hoisted, hoisted_count) = st.ran(
            MidendPass::OptOptimizeFixpoint,
            hoist_loop_invariants(st.view(), alloc),
        )?;
        if hoisted_count > 0 {
            st.take(MidendPass::OptOptimizeFixpoint, hoisted)?;
        }
    }

    // Stage 3: Single linear dominator-tree BCE pass.
    if st.view().blocks() > 1 || st.plants(MidendPass::EliminateRedundantChecks) {
        st.counters.bce_runs = st.counters.bce_runs.saturating_add(1);
        let o = st.ran(MidendPass::EliminateRedundantChecks, eliminate_redundant_checks(st.view(), alloc))?;
        if o.stats.checks_eliminated > 0 || st.plants(MidendPass::EliminateRedundantChecks) {
            st.take(MidendPass::EliminateRedundantChecks, o.func)?;
        }
    }

    st.finalize()?;
    Ok(st)
}

/// Canonical opt mid-end optimization stack shared by single-function `Optimizer::emit` and
/// `emit_opt_record_measured`.
#[expect(clippy::too_many_arguments, reason = "canonical mid-end entry point threading machine, passes, plant, and allocator")]
pub(crate) fn optimize_opt_midend<'i, 'a>(
    input: Verified<'i>,
    names: Option<&dyn Names>,
    machine: Machine,
    max_rounds: u32,
    auto_vectorize: bool,
    superopt: Option<SuperoptOpts>,
    plant: Plant,
    alloc: Alloc<'a>,
) -> Result<Staged<'i, 'a>, MidendError> {
    optimize_opt_midend_inner(
        input,
        names,
        machine,
        max_rounds,
        auto_vectorize,
        superopt,
        plant,
        cfg!(debug_assertions),
        None,
        alloc,
    )
}

/// [`optimize_opt_midend`] with optional `BPG2` branch-entropy profile driving entropy-gated
/// `if_convert_with_opts` (`Bpg2View::should_if_convert_block`).
#[expect(clippy::too_many_arguments, reason = "canonical BPG2-guided mid-end entry point")]
pub(crate) fn optimize_opt_midend_with_bpg2<'i, 'a>(
    input: Verified<'i>,
    names: Option<&dyn Names>,
    machine: Machine,
    max_rounds: u32,
    auto_vectorize: bool,
    superopt: Option<SuperoptOpts>,
    plant: Plant,
    bpg2: Option<(Bpg2View<'_>, Bpg2BodyKey)>,
    alloc: Alloc<'a>,
) -> Result<Staged<'i, 'a>, MidendError> {
    optimize_opt_midend_inner(
        input,
        names,
        machine,
        max_rounds,
        auto_vectorize,
        superopt,
        plant,
        cfg!(debug_assertions),
        bpg2,
        alloc,
    )
}

/// Inner opt mid-end with explicit `verify_each_pass` control (default: `cfg!(debug_assertions)`).
/// In release builds (`verify_each_pass == false`), intermediate passes defer IR verification and
/// [`Staged::finalize`] runs [`VerifiedFunc::new`] once at mid-end exit (zero soundness loss).
#[cfg(test)]
#[expect(clippy::too_many_arguments, reason = "mid-end verification test entry point")]
pub(crate) fn optimize_opt_midend_with_verify<'i, 'a>(
    input: Verified<'i>,
    names: Option<&dyn Names>,
    machine: Machine,
    max_rounds: u32,
    auto_vectorize: bool,
    superopt: Option<SuperoptOpts>,
    plant: Plant,
    verify_each_pass: bool,
    alloc: Alloc<'a>,
) -> Result<Staged<'i, 'a>, MidendError> {
    optimize_opt_midend_inner(
        input,
        names,
        machine,
        max_rounds,
        auto_vectorize,
        superopt,
        plant,
        verify_each_pass,
        None,
        alloc,
    )
}

#[expect(clippy::too_many_arguments, reason = "shared mid-end pipeline implementation threading verification and BPG2")]
fn optimize_opt_midend_inner<'i, 'a>(
    input: Verified<'i>,
    names: Option<&dyn Names>,
    machine: Machine,
    max_rounds: u32,
    auto_vectorize: bool,
    superopt: Option<SuperoptOpts>,
    plant: Plant,
    verify_each_pass: bool,
    bpg2: Option<(Bpg2View<'_>, Bpg2BodyKey)>,
    alloc: Alloc<'a>,
) -> Result<Staged<'i, 'a>, MidendError> {
    let reg_budget = match machine.arch {
        Arch::Arm64 => RegBudget::AARCH64,
        Arch::X86_64 => RegBudget { hardware_fma: (machine.features & Machine::FMA) != 0, ..RegBudget::X86_64 },
        Arch::Nvptx64 | Arch::Amdgpu => RegBudget::AARCH64,
    };
    let mut st = Staged::new_with_verify_each(input, plant, verify_each_pass);

    // Stage 0a: Automatic closed-world defunctionalization (`defunctionalize_auto`) collapses
    // provably closed `Op::CallIndirect` sites into direct calls / dense switches (leaving open
    // indirect calls untouched).
    if (0..st.view().len()).any(|i| st.view().op(i) == Op::CallIndirect) {
        let (f, stats) = st.ran(
            MidendPass::DefunctionalizeAuto,
            defunctionalize_auto(
                st.view(),
                DEFAULT_MAX_AUTO_TARGETS,
                ClosedDefault::LastCandidate,
                alloc,
            ),
        )?;
        if stats.indirect_calls_eliminated > 0 {
            st.take(MidendPass::DefunctionalizeAuto, f)?;
        }
    }

    // Stage 0b. Forward read-only clones before promoting remaining fixed-size
    // allocations to stack slots for SROA.
    if let Some(names) = names.filter(|_| (0..st.view().len()).any(|i| st.view().op(i) == Op::Call)) {
        if st.view().ops.contains(&Op::Memcpy.to_byte()) {
            let view = st.view();
            let o = st.ran(
                MidendPass::ForwardReadonlyHeapClones,
                forward_readonly_heap_clones(view, |r, n| classify_heapfwd_ref(view, names, r, n), alloc),
            )?;
            if o.stats.clones_forwarded > 0 || st.plants(MidendPass::ForwardReadonlyHeapClones) {
                st.take(MidendPass::ForwardReadonlyHeapClones, o.func)?;
            }
        }
        let view = st.view();
        let o = st.ran(
            MidendPass::PromoteHeapToStack,
            promote_heap_to_stack(view, |r| classify_alloc_ref(view, names, r), alloc),
        )?;
        if o.stats.promoted_to_stack > 0 {
            st.take(MidendPass::PromoteHeapToStack, o.func)?;
        }
    }

    // Stage 0c: Structural fast-path for tiny, loop-free scalar functions (`<= 2` blocks, `<= 16`
    // insts, zero CFG cycles, no vectors/assumes/pure-calls/multi-stores — covering ~67% of all
    // functions such as getters, `ret` stubs, small wrappers, and enum tag checks):
    // - If already slot-free and bulk-memop-free (e.g. post-LTO Phase 1 bodies), skip ALL mid-end
    //   passes and intermediate verifications completely (`AtInput` straight to selection).
    // - If it holds a local stack slot or bulk memop, run only minimal SROA/cleanup and return,
    //   skipping all 28+ heavy loop/vector/GEMM/AoS->SoA/e-graph/superopt/SMS/DAG passes.
    if plant == Plant::None
        && is_tiny_backend_fast_fn(st.view())
        && !has_assume_or_pure_call(st.view())
        && store_count(st.view()) < 2
    {
        #[cfg(test)]
        {
            st.fast_path_hit = true;
        }
        let has_bulk = has_bulk_memop(st.view());
        if has_bulk {
            if let Some(f) = st.ran(MidendPass::ScalarizeSmallMemops, scalarize_small_memops(st.view(), alloc))? {
                st.take(MidendPass::ScalarizeSmallMemops, f)?;
            }
        }
        if has_bulk || !st.view().slots.is_empty() {
            st.counters.pre_sroa_runs = st.counters.pre_sroa_runs.saturating_add(1);
            run_sroa_thread_cleanup(&mut st, alloc)?;
        }
        st.finalize()?;
        return Ok(st);
    }

    // Stage 0c (full path): Small-constant `Memcpy`/`Memmove` scalarization + SROA + copy/const
    // propagation + phi-discriminant jump threading + DCE + CFG coalescing.
    if has_bulk_memop(st.view()) || st.plants(MidendPass::ScalarizeSmallMemops) {
        if let Some(f) = st.ran(MidendPass::ScalarizeSmallMemops, scalarize_small_memops(st.view(), alloc))? {
            st.take(MidendPass::ScalarizeSmallMemops, f)?;
        }
    }
    st.counters.pre_sroa_runs = st.counters.pre_sroa_runs.saturating_add(1);
    run_sroa_thread_cleanup(&mut st, alloc)?;

    if is_mega_fn(st.view()) {
        st.finalize()?;
        return Ok(st);
    }

    let has_bpg2_branches = bpg2.is_some_and(|(prof, key)| !prof.body_branches(key).is_empty());
    if (!has_bpg2_branches && st.view().blocks() >= 3) || st.plants(MidendPass::StreamFusion) {
        let sf = st.ran(MidendPass::StreamFusion, fuse_streams(st.view(), alloc))?;
        if sf.stats.tag_checks_folded > 0
            || sf.stats.branches_canonicalized > 0
            || sf.stats.filter_diamonds_folded > 0
            || st.plants(MidendPass::StreamFusion)
        {
            st.take(MidendPass::StreamFusion, sf.func)?;
        }
    }

    if st.view().blocks() > 1 || has_assume_or_pure_call(st.view()) || st.plants(MidendPass::ApplySemanticProofs) {
        let sp = st.ran(MidendPass::ApplySemanticProofs, apply_semantic_proofs_auto(st.view(), alloc))?;
        if sp.stats.nonzero_guards_elided > 0
            || sp.stats.range_checks_elided > 0
            || sp.stats.switch_defaults_elided > 0
            || sp.stats.pure_calls_deduped > 0
            || sp.stats.pure_calls_hoisted > 0
            || st.plants(MidendPass::ApplySemanticProofs)
        {
            st.take(MidendPass::ApplySemanticProofs, sp.func)?;
        }
    }

    // Stage 1: Single-pass Cranelift-style Acyclic E-Graph (`aegraph`: dominator-scoped GVN +
    // inline algebraic rewrites + constant folding + associative reassociation + strength
    // reduction + FMA contraction + store-to-load forwarding + integrated DCE), followed by one
    // LICM hoist pass only when natural loops exist (zero redundant multi-round fixpoint loops!).
    let _ = max_rounds;
    st.counters.aegraph_runs = st.counters.aegraph_runs.saturating_add(1);
    let aegraph_out = st.ran(
        MidendPass::OptOptimizeFixpoint,
        aegraph_optimize(st.view(), AegraphOpts::new(reg_budget.hardware_fma), alloc),
    )?;
    let has_loops = aegraph_out.stats.natural_loops > 0;
    if !views_equal(aegraph_out.func.view(), st.view()) || st.plants(MidendPass::OptOptimizeFixpoint) {
        st.take(MidendPass::OptOptimizeFixpoint, aegraph_out.func)?;
    }
    if has_loops {
        st.counters.licm_runs = st.counters.licm_runs.saturating_add(1);
        let (hoisted, hoisted_count) = st.ran(
            MidendPass::OptOptimizeFixpoint,
            hoist_loop_invariants(st.view(), alloc),
        )?;
        if hoisted_count > 0 {
            st.take(MidendPass::OptOptimizeFixpoint, hoisted)?;
        }
    }

    if is_mega_fn(st.view()) {
        st.finalize()?;
        return Ok(st);
    }

    // Stage 1-pre: GVN-PRE / Knoop-Rüthing-Steffen Lazy Code Motion over pure non-trapping
    // expressions on multi-block functions (`3..=256` blocks). Bounded to `<= 256` blocks to keep
    // compile time linear; defers output verification in release to `Staged::finalize`.
    const PRE_MAX_BLOCKS: usize = 256;
    let pre_blocks = st.view().blocks();
    if (3..=PRE_MAX_BLOCKS).contains(&pre_blocks) {
        let pre_opts = PreOpts {
            max_blocks: 256,
            verify_output: cfg!(debug_assertions),
            ..PreOpts::default()
        };
        let (pre_func, pre_stats) = st.ran(
            MidendPass::EliminatePartialRedundancies,
            eliminate_partial_redundancies_with_opts(st.view(), pre_opts, alloc),
        )?;
        if pre_stats.redundancies_eliminated > 0
            || st.plants(MidendPass::EliminatePartialRedundancies)
        {
            st.take(MidendPass::EliminatePartialRedundancies, pre_func)?;
            if pre_stats.redundancies_eliminated > 0 {
                let d = st.ran(MidendPass::Dead, dead(st.view(), alloc))?;
                if !views_equal(d.view(), st.view()) || st.plants(MidendPass::Dead) {
                    st.take(MidendPass::Dead, d)?;
                }
                let c = st.ran(MidendPass::CoalesceCfg, coalesce_cfg(st.view(), alloc))?;
                if !views_equal(c.view(), st.view()) || st.plants(MidendPass::CoalesceCfg) {
                    st.take(MidendPass::CoalesceCfg, c)?;
                }
            }
        }
    }
    run_opt_loop_and_late_passes_with_loops(
        &mut st,
        machine,
        reg_budget,
        auto_vectorize,
        superopt,
        has_loops,
        bpg2,
        alloc,
    )?;
    st.finalize()?;
    Ok(st)
}

/// The selector's feature set for both candidate screening and local legalization.
struct X64Vectors(Machine);

impl X64Vectors {
    fn avx2(&self) -> bool {
        self.0.features & Machine::AVX2 != 0
    }

    fn avx512(&self) -> bool {
        self.0.features & Machine::AVX512 != 0
    }
}

impl VectorTarget for X64Vectors {
    fn native(&self, ty: Ty) -> bool {
        self.packable(ty) || lir_helpers::is_vec_mask_ty(ty).is_some()
    }

    fn packable(&self, ty: Ty) -> bool {
        x86_64::x64_packable(ty, self.avx2(), self.avx512())
    }

    fn supports(&self, view: &View<'_>, inst: usize) -> bool {
        x86_64::x64_inst_vec_supported(
            view, inst, self.0.features & Machine::FMA != 0, self.avx2(), self.avx512(),
        )
    }
}

/// Check each operation independently, including those next to a native target intrinsic.
fn x64_lanes_needed(view: &View<'_>, machine: Machine) -> bool {
    let target = X64Vectors(machine);
    let unsupported = |ty: Ty| match ty.form() {
        blaze_lir::ty::Form::Scalar | blaze_lir::ty::Form::Compound => false,
        blaze_lir::ty::Form::Scalable => true,
        blaze_lir::ty::Form::Vector => !target.native(ty),
    };
    view.sig_params.iter().any(|p| unsupported(Ty(p.ty)))
        || view.compound_tys.iter().any(|&bits| unsupported(Ty(bits)))
        || view.tys.iter().enumerate().any(|(inst, &bits)| {
            let ty = Ty(bits);
            unsupported(ty) || !target.supports(view, inst)
        })
}

/// The LIR pass has one switch for both widths. Its only tbl64 index is
/// an AND with constant 63. Exclude such functions before asking for LUTs.
/// Machine has no separate SSSE3 bit and the x64 selector uses VPSHUFB.
fn enable_tbl(machine: Machine, view: View<'_>) -> bool {
    match machine.arch {
        Arch::Arm64 => true,
        Arch::Nvptx64 | Arch::Amdgpu => false,
        Arch::X86_64 => machine.features & Machine::AVX2 != 0 && !(0..view.len()).any(|i| {
            if view.op(i) != Op::And {
                return false;
            }
            let at = crate::scalar::to_idx(view.data[i]);
            view.extra[at..at + 2].iter().any(|&v| {
                x86_64::extract_const_u64(&view, crate::scalar::to_idx(v)) == Some(63)
            })
        }),
    }
}

/// A vector-producing pass may publish only forms the selector can take directly.
fn x64_accepts_vector_pass(view: &View<'_>, machine: Machine) -> bool {
    machine.arch != Arch::X86_64 || !x64_lanes_needed(view, machine)
}

fn x64_needs_legalization(view: &View<'_>, machine: Machine) -> bool {
    x64_lanes_needed(view, machine) || soft_fp_abi::has_scalar_soft_fp(view)
}

fn x64_legalize_error(error: LegalizeError) -> TierError {
    let tier = TierName::Optimizer;
    match error {
        LegalizeError::NoRoutine(r) => TierError::Refused { tier, inst: None, what: r.symbol() },
        LegalizeError::Scalable => TierError::Refused { tier, inst: None, what: "scalable vector" },
        LegalizeError::Refused { inst, what, .. } => match u32::try_from(inst) {
            Ok(inst) => TierError::Refused { tier, inst: Some(inst), what },
            Err(_) => TierError::TooLarge { tier, what: "LIR instruction index" },
        },
        LegalizeError::Full { table } => TierError::TooLarge { tier, what: table },
        LegalizeError::Verify(why) => TierError::PassBrokeVerify { tier, pass: "legalize_for", why },
    }
}

/// Both x64 entry points use the same representation and routine bindings. A routine's
/// place is external to the function, while legalize needs its local reference index.
fn x64_legalized<'a>(
    view: View<'_>,
    routines: &RoutinePlaces,
    machine: Machine,
    alloc: Alloc<'a>,
) -> Result<(VerifiedFunc<Alloc<'a>>, Called), LegalizeError> {
    let (owned, called) = crate::routines::bind_and_legalize(view, routines, Some(&X64Vectors(machine)), alloc)?;
    Ok((VerifiedFunc::new(owned).map_err(LegalizeError::Verify)?, called))
}

/// Try only for an explicitly cold profile. Mid-end size heuristics must never opt
/// an optimizing request into streaming. SFI has a separate entry point. The caller owns
/// trap sources, declarations and sealing, just as for the MFunc sink.
pub(crate) fn try_tpde_stream_a64<'a>(
    func: Verified<'_>,
    names: &dyn Names,
    abi: OptRecordAbiOpts<'_>,
    call_mode: CallMode,
    alloc: Alloc<'a>,
) -> Result<Option<Emitted<'a>>, TierError> {
    if abi.machine.arch != Arch::Arm64 || abi.is_hot {
        return Ok(None);
    }
    if abi.machine.os == blaze_tier::Os::Device
        || func.view().head.attrs & FnAttrs::NAKED != 0
        || abi.internal_fast
        || !abi.internal_fast_callees.is_empty()
        || abi.preserve_all_cold
        || abi.scratch_order.is_some()
        || !abi.callee_clobbers.is_empty()
        // Fast JIT loops need misel's OSR poll sites and loop-entry maps.
        || (call_mode == CallMode::GotSlot && has_backward_edge(func.view()) && view_has_loops(func.view(), &alloc))
    {
        TPDE_OPTIONS.fetch_add(1, Ordering::Relaxed);
        return Ok(None);
    }
    // The stream performs its own subset check. Only a capability refusal or an
    // unencodable range can retry. Missing symbols and broken records remain errors.
    match misel::emit_tpde_stream_a64(func, names, abi.machine, call_mode, alloc) {
        Ok((emitted, _)) => {
            TPDE_HITS.fetch_add(1, Ordering::Relaxed);
            Ok(Some(emitted))
        }
        Err(TierError::Refused { .. }) => {
            TPDE_REFUSED.fetch_add(1, Ordering::Relaxed);
            Ok(None)
        }
        Err(TierError::TooLarge { .. }) => {
            TPDE_LIMIT.fetch_add(1, Ordering::Relaxed);
            Ok(None)
        }
        Err(error) => Err(error),
    }
}

fn try_tpde_stream_x64<'a>(
    func: Verified<'_>, names: &dyn Names, abi: OptRecordAbiOpts<'_>,
    mode: CallMode, alloc: Alloc<'a>,
) -> Result<Option<Emitted<'a>>, TierError> {
    use crate::tpde_x64::TpdeX64Bail;
    if abi.machine.arch != Arch::X86_64 || abi.is_hot {
        return Ok(None);
    }
    if abi.machine.os == blaze_tier::Os::Device || abi.internal_fast
        || !abi.internal_fast_callees.is_empty() || abi.preserve_all_cold
        || abi.scratch_order.is_some() || !abi.callee_clobbers.is_empty()
    {
        TPDE_OPTIONS.fetch_add(1, Ordering::Relaxed);
        return Ok(None);
    }
    match crate::tpde_x64::emit(func, names, abi.machine, mode, alloc) {
        Ok(body) => {
            TPDE_HITS.fetch_add(1, Ordering::Relaxed);
            Ok(Some(body))
        }
        Err(TpdeX64Bail::Error(error)) => Err(error),
        Err(TpdeX64Bail::Limit) => {
            TPDE_LIMIT.fetch_add(1, Ordering::Relaxed);
            Ok(None)
        }
        Err(TpdeX64Bail::Abi | TpdeX64Bail::Unsupported(_)) => {
            TPDE_REFUSED.fetch_add(1, Ordering::Relaxed);
            Ok(None)
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BackendMode {
    Stream,
    Fast,
    Optimizing,
}

impl Optimizer {
    fn emit_with_counters<'a>(
        &self,
        func: Verified<'_>,
        names: &dyn Names,
        machine: Machine,
        alloc: Alloc<'a>,
    ) -> Result<(Emitted<'a>, MidendCounters, BackendMode), TierError> {
        if self.profile == EmitProfile::Fast {
            let abi = OptRecordAbiOpts::for_machine_fast(machine);
            let streamed = match machine.arch {
                Arch::X86_64 => try_tpde_stream_x64(func, names, abi, self.call_mode, alloc)?,
                Arch::Arm64 => try_tpde_stream_a64(func, names, abi, self.call_mode, alloc)?,
                Arch::Nvptx64 | Arch::Amdgpu => None,
            };
            if let Some(mut emitted) = streamed {
                // Standalone x64 emission has no source table. Keep intrinsic
                // arithmetic traps and discard unresolved Unreachable ordinals.
                if machine.arch == Arch::X86_64 {
                    apply_trap_sources(&mut emitted, &[], alloc);
                }
                return Ok((emitted, MidendCounters::default(), BackendMode::Stream));
            }
        }
        let x64_legal = if machine.arch == Arch::X86_64 && x64_needs_legalization(&func.view(), machine) {
            let (legal, _) = x64_legalized(func.view(), &names.routines(), machine, alloc)
                .map_err(x64_legalize_error)?;
            Some(legal)
        } else {
            None
        };
        let input = x64_legal.as_ref().map_or(func, VerifiedFunc::verified);
        let is_naked = (input.view().head.attrs & FnAttrs::NAKED) != 0;
        let midend_profile = if is_naked || is_mega_fn(input.view()) { EmitProfile::Fast } else { self.profile };
        let staged = match midend_profile {
            EmitProfile::Fast => Staged::new(input, Plant::None),
            EmitProfile::MidOpt => optimize_midopt_midend(input, machine, Plant::None, alloc)
                .map_err(MidendError::into_tier)?,
            EmitProfile::Opt => optimize_opt_midend(
                input,
                Some(names),
                machine,
                self.max_rounds,
                self.auto_vectorize,
                self.superopt,
                Plant::None,
                alloc,
            )
            .map_err(MidendError::into_tier)?,
        };
        let counters = staged.counters;
        let opt_verified = staged.verified();

        // Stage 2 + 3: Register allocation + AArch64 or x86-64 emission using all enabled
        // target-CPU hardware intrinsics (`LSE`/`CSSC` on AArch64; `BMI2`/`FMA`/`AVX2` on x86-64).
        // The selector is the target's one; its refusal is the tier's answer, no other tier runs.
        match machine.arch {
            Arch::Arm64 => {
                let fast_mode = is_naked || self.profile == EmitProfile::Fast;
                let opts = misel::MIseOpts {
                    machine,
                    call_mode: self.call_mode,
                    scratch_gpr_order: None,
                    preserve_all_cold: false,
                    call_clobbers: &[],
                    internal_fast: false,
                    internal_fast_calls: &[],
                    fast_mode,
                    sfi: None,
                };
                let (emitted, _, _) = misel::emit_mfunc_ssa_a64(opt_verified, names, opts, alloc)?;
                Ok((emitted, counters, if fast_mode { BackendMode::Fast } else { BackendMode::Optimizing }))
            }
            Arch::X86_64 => {
                let x64_fast_mode = midend_profile == EmitProfile::Fast || is_mega_fn(opt_verified.view());
                let emitted = x86_64::emit_opt_x64(
                    opt_verified.view(),
                    names,
                    self.call_mode,
                    machine.features,
                    x64_fast_mode,
                    alloc,
                )?;
                Ok((emitted, counters, if x64_fast_mode { BackendMode::Fast } else { BackendMode::Optimizing }))
            }
            Arch::Nvptx64 | Arch::Amdgpu => Err(TierError::Machine { tier: Self::NAME, machine }),
        }
    }
}

/// Emits one verified LIR function at the explicit [`OptTier`], returning both the emitted
/// machine code and causal [`OptTierEmissionStats`] proving which mid-end passes ran (Rule 23).
pub fn emit_with_opt_tier<'a>(
    func: Verified<'_>,
    names: &dyn Names,
    machine: Machine,
    tier: OptTier,
    call_mode: CallMode,
    alloc: Alloc<'a>,
) -> Result<(Emitted<'a>, OptTierEmissionStats), TierError> {
    let opt = tier.optimizer(call_mode);
    let verified_isel_ops = if machine.arch == Arch::Arm64 {
        crate::verified_isel::count_verified_isel_ops(func.view())
    } else {
        0
    };
    let (emitted, c, backend) = opt.emit_with_counters(func, names, machine, alloc)?;
    let heavy_opt_runs = c
        .bce_hoist_runs
        .saturating_add(c.gemm_runs)
        .saturating_add(c.aos_to_soa_runs)
        .saturating_add(c.amac_runs)
        .saturating_add(c.auto_vectorize_runs)
        .saturating_add(c.unroll_runs)
        .saturating_add(c.rotate_runs)
        .saturating_add(c.sms_runs)
        .saturating_add(c.mach_egraph_runs)
        .saturating_add(c.superopt_runs);
    let midend_passes_run = c
        .pre_sroa_runs
        .saturating_add(c.aegraph_runs)
        .saturating_add(c.licm_runs)
        .saturating_add(c.bce_runs)
        .saturating_add(heavy_opt_runs);
    Ok((
        emitted,
        OptTierEmissionStats {
            tier: Some(tier),
            midend_passes_run,
            pre_sroa_runs: c.pre_sroa_runs,
            aegraph_runs: c.aegraph_runs,
            licm_runs: c.licm_runs,
            bce_runs: c.bce_runs,
            heavy_opt_runs,
            verified_isel_ops,
            fast_mode: backend != BackendMode::Optimizing,
            tpde_stream: backend == BackendMode::Stream,
        },
    ))
}

impl Tier for Optimizer {
    const NAME: TierName = TierName::Optimizer;

    fn emit<'a>(
        &self,
        func: Verified<'_>,
        names: &dyn Names,
        machine: Machine,
        alloc: Alloc<'a>,
    ) -> Result<Emitted<'a>, TierError> {
        let (emitted, _, _) = self.emit_with_counters(func, names, machine, alloc)?;
        Ok(emitted)
    }
}

/// Temporary columns for binding source identities through MidOpt and
/// restoring selector-visible opcodes and explicit codes before selection.
struct TrapColumns<'a> {
    ops: blaze_own::Vec<u8, Alloc<'a>>,
    data: blaze_own::Vec<u32, Alloc<'a>>,
}

impl<'a> TrapColumns<'a> {
    fn new(alloc: Alloc<'a>) -> Self {
        Self { ops: blaze_own::Vec::new_in(alloc), data: blaze_own::Vec::new_in(alloc) }
    }

    fn verified<'v>(&'v self, view: View<'v>, alloc: Alloc<'a>) -> Result<Verified<'v>, RecordEmitError> {
        blaze_lir::verify_in(View { ops: &self.ops, data: &self.data, ..view }, alloc)
            .map_err(|why| RecordEmitError::Legalize(LegalizeError::Verify(why)))
    }

    fn bind<'v>(
        &'v mut self,
        input: Verified<'v>,
        traps: &[TrapSource],
        origins: &mut blaze_own::Vec<TrapOrigin, Alloc<'a>>,
        alloc: Alloc<'a>,
    ) -> Result<Verified<'v>, RecordEmitError> {
        if traps.is_empty() {
            return Ok(input);
        }
        let view = input.view();
        self.ops.extend_from_slice(view.ops);
        self.data.extend_from_slice(view.data);
        let too_many = RecordEmitError::Emit(EmitError::TooLarge { what: "trap identities" });
        let unreachables = bind_traps(&mut self.ops, &mut self.data, |origin| {
            let id = u32::try_from(origins.len()).ok()?;
            origins.push(origin);
            Some(id)
        }).ok_or(too_many)?;
        Self::validate_sources(traps, unreachables)?;
        self.verified(view, alloc)
    }

    fn validate_sources(traps: &[TrapSource], unreachables: u32) -> Result<(), RecordEmitError> {
        for source in traps {
            if source.ordinal >= unreachables {
                return Err(RecordEmitError::TrapOrdinal { ordinal: source.ordinal, unreachables });
            }
        }
        Ok(())
    }

    fn restore<'v>(
        &'v mut self,
        input: Verified<'v>,
        origins: &[TrapOrigin],
        ordinals: &mut blaze_own::Vec<u32, Alloc<'a>>,
        arch: Arch,
        alloc: Alloc<'a>,
    ) -> Result<Verified<'v>, RecordEmitError> {
        if origins.is_empty() {
            return Ok(input);
        }
        let view = input.view();
        self.ops.extend_from_slice(view.ops);
        self.data.extend_from_slice(view.data);
        // x64 maps instructions back through RPO. Misel numbers Unreachable
        // in input order. Newly synthesized sinks have no original source.
        if arch == Arch::X86_64 {
            ordinals.resize(view.len(), u32::MAX);
        }
        restore_traps(&mut self.ops, &mut self.data, origins, |i, _, source| {
            // bind_traps checks the local count, so MAX is never a source ordinal.
            let ordinal = source.unwrap_or(u32::MAX);
            if arch == Arch::X86_64 {
                ordinals[i] = ordinal;
            } else {
                ordinals.push(ordinal);
            }
        }).ok_or(RecordEmitError::Emit(EmitError::Record { why: "unknown LIR trap identity or ordinal overflow" }))?;
        self.verified(view, alloc)
    }
}

fn resolve_trap_layout<'a>(
    emitted: &mut Emitted<'a>,
    traps: &[TrapSource],
    ordinals: &[u32],
    alloc: Alloc<'a>,
) -> Result<(), RecordEmitError> {
    if !traps.is_empty() {
        for row in emitted.traps.iter_mut() {
            if let Some((0, ordinal)) = row.site {
                let original = ordinals.get(crate::scalar::to_idx(ordinal)).ok_or(RecordEmitError::Emit(
                    EmitError::Record { why: "selector trap ordinal outside restored LIR" },
                ))?;
                row.site = Some((0, *original));
            }
        }
    }
    apply_trap_sources(emitted, traps, alloc);
    Ok(())
}

/// Wires `TrapSource` metadata onto placeholder `TrapRow`s (`site == Some((0, ordinal))`) emitted
/// by `misel`, preserving any already-resolved trap rows (such as x86-64 div-zero/overflow `ud2`s).
#[blaze::max_complexity(O(N log N))]
pub fn apply_trap_sources<'a>(emitted: &mut Emitted<'a>, traps: &[TrapSource], alloc: Alloc<'a>) {
    if emitted.traps.is_empty() {
        return;
    }
    let traps_sorted = traps.is_sorted_by_key(|s| s.ordinal);
    let sorted_idx: blaze_own::Vec<(u32, usize), Alloc<'a>> = if traps_sorted {
        blaze_own::Vec::new_in(alloc)
    } else {
        let mut v = blaze_own::Vec::with_capacity_in(traps.len(), alloc);
        for (idx, s) in traps.iter().enumerate() {
            v.push((s.ordinal, idx));
        }
        v.sort_unstable();
        v
    };
    let sorted_slice = sorted_idx.as_slice();
    let mut kept = 0;
    for index in 0..emitted.traps.len() {
        let row = emitted.traps[index];
        if let Some((0, ordinal)) = row.site {
            let source = if traps_sorted {
                let direct_idx = usize::try_from(ordinal).unwrap_or(usize::MAX);
                traps.get(direct_idx).filter(|s| {
                    s.ordinal == ordinal && (direct_idx == 0 || traps[direct_idx - 1].ordinal < ordinal)
                }).or_else(|| {
                    let pos = traps.partition_point(|s| s.ordinal < ordinal);
                    traps.get(pos).filter(|s| s.ordinal == ordinal)
                })
            } else {
                let pos = sorted_slice.partition_point(|&(ord, _)| ord < ordinal);
                sorted_slice
                    .get(pos)
                    .filter(|&&(ord, _)| ord == ordinal)
                    .and_then(|&(_, orig_idx)| traps.get(orig_idx))
            };
            if let Some(source) = source {
                emitted.traps[kept] = TrapRow {
                    at: row.at,
                    kind: source.kind,
                    site: source.site,
                    held: row.held,
                    subject: source.subject,
                };
                kept += 1;
            }
        } else {
            emitted.traps[kept] = row;
            kept += 1;
        }
    }
    emitted.traps.truncate(kept);
}

/// Configuration for [`emit_opt_record_for_machine_with_abi`] (Rule 83: one options struct).
#[derive(Clone, Copy, Debug)]
pub struct OptRecordAbiOpts<'a> {
    /// Target host machine architecture, OS, and ISA feature flags.
    pub machine: Machine,
    /// 2-tier hot/cold classification:
    /// - `true` ([`EmitProfile::Opt`]): runs the full LIR mid-end (`opt_optimize_fixpoint` +
    ///   loop/vector/GEMM/AMAC/SLP/mach-egraph/superopt/DAG-sched/cold-split), Ext-TSP block
    ///   layout, pre/post-RA `mopt` + `msched`, and full coalescing `mra`.
    /// - `false` ([`EmitProfile::Fast`]): skips mid-end optimization, `mopt` and `msched`.
    ///   Eligible AArch64 and x86-64 bodies stream directly to a record with
    ///   conservative ABI clobbers. Other bodies use the target's full selector.
    pub is_hot: bool,
    /// Optional interprocedural caller-avoidance register allocation order.
    pub scratch_order: Option<ScratchOrder>,
    /// When `true`, saves and restores modified caller-saved GPR/FP registers outside return
    /// slots (`CallConvKind::ColdPreserveAll`) so hot callers keep loop values live across cold
    /// calls with zero spills. Automatically suppressed if the body can unwind or tail-call.
    pub preserve_all_cold: bool,
    /// Sorted `(Outside::Func(place), CallClobbers)` table of already-emitted direct internal
    /// callees for bottom-up Interprocedural Register Allocation (IPRA). Keyed by `RefRec::place`,
    /// which stays invariant across intra-function LIR optimization passes.
    pub callee_clobbers: &'a [(u32, CallClobbers)],
    /// When `true`, this function's own signature uses `CallConvKind::InternalFast`
    /// (`X0..X7, X9..X15` GPR args and `V0..V7, V16..V23` FP args, keeping `X8` for `Sret`).
    pub internal_fast: bool,
    /// Sorted slice of `RefRec::place` indices (`RefKind::Func`) whose callee uses
    /// `CallConvKind::InternalFast`.
    pub internal_fast_callees: &'a [u32],
}

impl OptRecordAbiOpts<'static> {
    /// Full optimizing defaults matching [`emit_opt_record_for_machine`]: C ABI clobbers,
    /// default scratch order, no `ColdPreserveAll`, full hot opt tier (`EmitProfile::Opt`).
    pub const fn for_machine(machine: Machine) -> Self {
        Self {
            machine,
            is_hot: true,
            scratch_order: None,
            preserve_all_cold: false,
            callee_clobbers: &[],
            internal_fast: false,
            internal_fast_callees: &[],
        }
    }

    /// Fast cold/unprofiled defaults (`EmitProfile::Fast`): C ABI clobbers, default scratch order,
    /// no `ColdPreserveAll`, skipping mid-end opt passes + `mopt`/`msched` + Ext-TSP.
    pub const fn for_machine_fast(machine: Machine) -> Self {
        Self {
            machine,
            is_hot: false,
            scratch_order: None,
            preserve_all_cold: false,
            callee_clobbers: &[],
            internal_fast: false,
            internal_fast_callees: &[],
        }
    }
}

impl OptRecordAbiOpts<'_> {
    /// Returns the explicit [`EmitProfile`] selected by `self.is_hot`.
    #[inline]
    pub const fn emit_profile(&self) -> EmitProfile {
        if self.is_hot { EmitProfile::Opt } else { EmitProfile::Fast }
    }
}

/// Role a function plays in `CallConvKind::InternalFast` eligibility checking (Rule 85).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum InternalFastRole {
    /// Function may call `InternalFast` callees via `Op::Call` / `Op::Invoke` / `Op::TailCall`.
    Caller,
    /// Function's own entry signature uses `InternalFast` (`X0..X7, X9..X15`, `V0..V7, V16..V23`).
    Callee,
}

/// Returns `true` iff `view` targets AArch64 and passes `misel`'s strict supported-subset check
/// for `role` so it can soundly participate in `CallConvKind::InternalFast` without ever falling
/// back to C-ABI emission.
pub fn can_use_internal_fast_a64(
    view: blaze_lir::View<'_>,
    names: &dyn Names,
    machine: Machine,
    role: InternalFastRole,
) -> bool {
    if machine.arch != Arch::Arm64 || (view.head.attrs & FnAttrs::NAKED) != 0 {
        return false;
    }
    misel::check_misel_subset(
        &view,
        names,
        misel::MIseOpts {
            machine,
            call_mode: CallMode::GotSlot,
            scratch_gpr_order: None,
            preserve_all_cold: false,
            call_clobbers: &[],
            internal_fast: role == InternalFastRole::Callee,
            internal_fast_calls: &[],
            fast_mode: false,
            sfi: None,
        },
    )
    .is_ok()
}

/// Returns `true` iff `view` can soundly use `CallConvKind::ColdPreserveAll` without breaking
/// compact/DWARF unwinding or tail-call lowering:
/// - no `Op::Invoke` / `Op::InvokeIndirect` / `Op::Resume` / non-normal landing-pad blocks,
/// - no `Op::TailCall` / `Op::TailCallIndirect` (refused by `isel` under `preserve_all_cold`),
/// - no inline `Op::Asm` / `Op::AsmBr`, and
/// - either explicitly `FnAttrs::NOUNWIND` or a strict zero-call leaf that cannot unwind.
fn is_safe_for_cold_preserve_all(view: blaze_lir::View<'_>) -> bool {
    if (view.head.attrs & FnAttrs::NAKED) != 0 {
        return false;
    }
    for b in 0..view.blocks() {
        let Ok(b_u32) = u32::try_from(b) else {
            return false;
        };
        if view.block_kind(Block(b_u32)) != BlockKind::Normal {
            return false;
        }
    }
    let nounwind = (view.head.attrs & FnAttrs::NOUNWIND) != 0;
    for inst in 0..view.len() {
        let op = view.op(inst);
        if matches!(op, Op::Invoke | Op::InvokeIndirect | Op::Resume | Op::TailCall | Op::TailCallIndirect | Op::Asm | Op::AsmBr)
            || (!nounwind && matches!(op, Op::Call | Op::CallIndirect))
        {
            return false;
        }
    }
    true
}

/// The clobber set of a direct call whose callee has no IPRA summary in the caller's table
/// ([`OptRecordAbiOpts::callee_clobbers`], misel's `MIseOpts::call_clobbers`): the C ABI's.
///
/// Not a guess that such a callee speaks the C ABI. A summary exists only for a callee already
/// emitted (bottom-up, lower SCCs first: blaze-ladder `run/export_lto_all.rs`), so a
/// callee in the caller's own SCC (recursion) has none whatever its convention, `InternalFast`
/// included; refusing those would refuse every recursive `InternalFast` function. The C set is
/// instead an upper bound on what a callee of ANY convention blaze assigns ([`abi::CallConvKind`])
/// may clobber: `abi.rs` `compute_preserved_regs` gives `CAbi`, `InternalFast` and `PinnedScc`
/// the C ABI's preserved set (`x19..x28`, `v8..v15`) less their return registers (all within
/// `x0..x7` / `v0..v7`, which the C set clobbers) and `ColdPreserveAll` a larger one, and the
/// selectors' prologues (misel.rs `insert_prologue_epilogue`) save each used `x19..x28` /
/// `v8..v15` whatever the convention. A new convention that preserves less breaks
/// `fallback_tests::every_planned_convention_clobbers_within_the_unsummarised_bound`.
pub(crate) const UNSUMMARISED_CALLEE_CLOBBERS: CallClobbers = CallClobbers::C_ABI_ARM64;

/// Looks up a direct `Op::Call` / `Op::Invoke` / `Op::TailCall` instruction's IPRA callee
/// [`CallClobbers`] by its invariant `Outside::Func(place)` index in `callee_clobbers`. `None`:
/// the callee has no summary ([`UNSUMMARISED_CALLEE_CLOBBERS`] is its bound).
fn lookup_direct_callee_clobbers(
    view: blaze_lir::View<'_>,
    inst: usize,
    callee_clobbers: &[(u32, CallClobbers)],
) -> Option<CallClobbers> {
    if callee_clobbers.is_empty() {
        return None;
    }
    if !matches!(view.op(inst), Op::Call | Op::Invoke | Op::TailCall) {
        return None;
    }
    let &data_at = view.data.get(inst)?;
    let &ref_word = usize::try_from(data_at).ok().and_then(|at| view.extra.get(at))?;
    let r = view.refs.get(RefId(ref_word).index())?;
    if RefKind::from_word(r.kind) != Some(RefKind::Func) {
        return None;
    }
    let pos = callee_clobbers.binary_search_by_key(&r.place, |&(p, _)| p).ok()?;
    callee_clobbers.get(pos).map(|&(_, clob)| clob)
}

/// Collects sorted LIR instruction indices of direct `Op::Call` / `Op::Invoke` / `Op::TailCall`
/// sites targeting any `RefKind::Func` whose invariant `RefRec::place` appears in sorted
/// `internal_fast_callees`.
fn collect_misel_fast_calls<'a>(
    view: blaze_lir::View<'_>,
    internal_fast_callees: &[u32],
    alloc: Alloc<'a>,
) -> blaze_own::Vec<u32, Alloc<'a>> {
    let mut out: blaze_own::Vec<u32, Alloc<'a>> = blaze_own::Vec::new_in(alloc);
    if internal_fast_callees.is_empty() {
        return out;
    }
    for inst in 0..view.len() {
        if !matches!(view.op(inst), Op::Call | Op::Invoke | Op::TailCall) {
            continue;
        }
        let Some(&data_at) = view.data.get(inst) else {
            continue;
        };
        let Some(&ref_word) = usize::try_from(data_at).ok().and_then(|at| view.extra.get(at)) else {
            continue;
        };
        let Some(r) = view.refs.get(RefId(ref_word).index()) else {
            continue;
        };
        if RefKind::from_word(r.kind) == Some(RefKind::Func)
            && internal_fast_callees.binary_search(&r.place).is_ok()
        {
            if let Ok(inst_u32) = u32::try_from(inst) {
                out.push(inst_u32);
            }
        }
    }
    out
}

/// Why the record path hands a function to the Reference record form instead of the opt
/// pipeline: a stated fact of the function, decided before any selector runs ([`choose_a64_route`]
/// from the function as handed in, [`a64_covers`] from the function the selector would be
/// given), never after a selector failed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReferenceRoute {
    /// The function is `#[naked]`: the Reference record form emits its body as written.
    Naked,
    /// Instruction `inst` is inline `asm` (`asm`/`asm_br`), which neither `misel` nor `isel`
    /// selects: the Reference record form assembles it, unoptimized. Never chosen when the
    /// function's ABI is `InternalFast` or it calls an `InternalFast` callee (only `misel` speaks
    /// that convention): there `misel`'s refusal is the error.
    Asm { inst: u32 },
    /// Neither selector's subset covers the function ([`Covers::No`]): the Reference record form
    /// makes it, with the reason. Never chosen under `InternalFast` (as for [`ReferenceRoute::Asm`]).
    NotCovered(NotCovered),
}

impl ReferenceRoute {
    /// The reason as a short stable name, for a count per reason (`--stats`, the profile):
    /// `naked`, `asm`, or the refusal's own name (`isel`'s `what`, e.g. `fcopysign`).
    pub const fn reason(self) -> &'static str {
        match self {
            ReferenceRoute::Naked => "naked",
            ReferenceRoute::Asm { .. } => "asm",
            ReferenceRoute::NotCovered(not) => not.what,
        }
    }
}

/// Why neither opt selector covers a function: `isel`'s subset refusal (the wider subset), at
/// instruction `inst` of the function checked (`op` there) when the refusal names one, and
/// `misel`'s, which came first.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NotCovered {
    pub inst: Option<u32>,
    pub op: Option<Op>,
    pub what: &'static str,
    pub misel_refused: TierError,
}

/// The opt tier's coverage of one function: the one predicate the record path's tier choice
/// asks before any selector runs ([`a64_covers`]). Total: every function gets one of the two.
/// After `Yes`, the chosen selector's refusal is a bug of its subset check
/// ([`EmitError::Selector`]), never a reason to try anything else.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Covers {
    /// This selector covers it, for the stated reason.
    Yes(SelectorChoice),
    /// Neither covers it, for this reason: the Reference record form makes it.
    No(NotCovered),
}

/// Which tier made a function's AArch64 record, and the stated fact that chose it: what a build
/// counts per function (`--stats`, the profile) from [`OptRecordMade::tier`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RecordTier {
    /// The opt pipeline, through this selector.
    Opt(SelectorChoice),
    /// The Reference record form, for this reason.
    Reference(ReferenceRoute),
}

/// One function's `bzcode10` record from [`emit_opt_record_routed`]: the record, its instruction
/// byte count, the soft-float routines it calls, its clobbers, and which tier made it and why.
pub struct OptRecordMade<'a> {
    pub record: Emitted<'a>,
    pub insts: u32,
    pub called: Called,
    pub clobbers: CallClobbers,
    pub tier: RecordTier,
}

/// The route from the function as handed in, before the mid-end: `Some` for the Reference
/// record form ([`ReferenceRoute`]), `None` for the opt pipeline.
pub fn choose_a64_route(view: View<'_>, must_use_misel: bool) -> Option<ReferenceRoute> {
    if (view.head.attrs & FnAttrs::NAKED) != 0 {
        return Some(ReferenceRoute::Naked);
    }
    if must_use_misel {
        return None;
    }
    (0..view.len())
        .find(|&i| matches!(view.op(i), Op::Asm | Op::AsmBr))
        .and_then(|i| u32::try_from(i).ok())
        .map(|inst| ReferenceRoute::Asm { inst })
}

/// Which opt selector makes a function's AArch64 code: decided once, after the mid-end and before
/// selection runs, by [`a64_covers`]; never switched after (rule 78). The selector's refusal is
/// [`EmitError::Selector`] naming `misel`: never the Reference tier.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SelectorChoice {
    /// `misel`'s subset check (`misel::check_misel_subset`, the one AArch64 opt selector)
    /// accepted the function.
    Misel,
    /// The machine is x86-64: its one selector.
    X64,
}

impl SelectorChoice {
    pub const fn selector(self) -> Selector {
        match self {
            SelectorChoice::Misel => Selector::Misel,
            SelectorChoice::X64 => Selector::X64,
        }
    }
}

/// The opt tier's coverage of `view` (the function the mid-end made, exactly what `misel`
/// would be given), from `misel::check_misel_subset` under the exact options it will run with:
/// `Covers::Yes(SelectorChoice::Misel)` when covered, else [`Covers::No`] with `misel`'s refusal
/// and the op it names. Asked once per function, before selection runs; the record path hands a
/// `No` to the Reference record form as a stated route ([`ReferenceRoute::NotCovered`]), never
/// after a selector failed.
///
/// `Err`, not `No`, when no tier can make the function: `must_use_misel` (`InternalFast` is the
/// function's ABI or a callee's; only `misel` speaks it) and `misel` refuses; a name the caller
/// lacks; or a check failure other than a subset refusal.
pub(crate) fn a64_covers(
    view: View<'_>,
    names: &dyn Names,
    opts: misel::MIseOpts<'_>,
    must_use_misel: bool,
) -> Result<Covers, RecordEmitError> {
    match misel::check_misel_subset(&view, names, opts) {
        Ok(()) => Ok(Covers::Yes(SelectorChoice::Misel)),
        Err(TierError::NoName { of, .. }) => Err(RecordEmitError::NoSymbol { of }),
        Err(refused) if must_use_misel => Err(selector_refused(Selector::Misel, Some(view), refused)),
        Err(misel_refused @ TierError::Refused { inst, what, .. }) => {
            let op = inst.and_then(|inst| usize::try_from(inst).ok().filter(|&i| i < view.len()).map(|i| view.op(i)));
            Ok(Covers::No(NotCovered { inst, op, what, misel_refused }))
        }
        Err(misel_failed) => Err(selector_refused(Selector::Misel, Some(view), misel_failed)),
    }
}

/// `selector`'s refusal `error` as the record path's. `checked` is the view the refusal's
/// instruction number indexes, when that is known (the subset check runs on the view it is
/// given); a selector that reorders blocks before refusing gives no such view, and the op is
/// then not named rather than named wrong.
fn selector_refused(selector: Selector, checked: Option<View<'_>>, error: TierError) -> RecordEmitError {
    match error {
        TierError::NoName { of, .. } => RecordEmitError::NoSymbol { of },
        TierError::Refused { inst, .. } => {
            let op = checked
                .zip(inst)
                .and_then(|(view, inst)| usize::try_from(inst).ok().filter(|&i| i < view.len()).map(|i| view.op(i)));
            RecordEmitError::Emit(EmitError::Selector { selector, inst, op, error })
        }
        TierError::Machine { .. }
        | TierError::TooLarge { .. }
        | TierError::Record { .. }
        | TierError::Pass { .. }
        | TierError::PassBrokeVerify { .. } => {
            RecordEmitError::Emit(EmitError::Selector { selector, inst: None, op: None, error })
        }
    }
}

/// The refusal a [`Plant::SelectorFails`] answers in place of the selector.
const PLANTED_SELECTOR: TierError =
    TierError::Refused { tier: TierName::Optimizer, inst: None, what: "a failure a test planted" };

/// Returns `true` iff `view` contains any scalar (`f16`/`f128`) or non-128-bit vector type
/// that neither AArch64 `misel` nor `isel` lowers natively, so it is legalized BEFORE the opt
/// mid-end (decided once, from this fact) and SROA + GVN + `misel` optimize the scalarized form.
///
/// Preserves native 128-bit NEON vector types (`<16 x i8>`, `<8 x i16>`, `<4 x i32>`, `<2 x i64>`,
/// `<4 x f32>`, `<2 x f64>`) and their 128-bit lane masks (`<2|4|8|16 x i1>`) untouched so native
/// NEON SIMD and auto-vectorization keep full hardware throughput.
fn needs_pre_opt_legalize(view: &blaze_lir::View<'_>) -> bool {
    let is_non_native = |bits: u16| -> bool {
        let ty = blaze_lir::Ty(bits);
        match ty.form() {
            blaze_lir::ty::Form::Scalar => soft_fp_abi::scalar_soft_width(ty).is_some(),
            blaze_lir::ty::Form::Vector => {
                let is_native_128 = ty.bits(64) == 128
                    && !matches!(
                        ty.elem(),
                        blaze_lir::Scalar::F16 | blaze_lir::Scalar::F128 | blaze_lir::Scalar::Ptr
                    );
                let is_native_mask =
                    matches!(ty.elem(), blaze_lir::Scalar::I1) && matches!(ty.lanes(), 2 | 4 | 8 | 16);
                !is_native_128 && !is_native_mask
            }
            blaze_lir::ty::Form::Compound | blaze_lir::ty::Form::Scalable => false,
        }
    };
    view.tys.iter().any(|&b| is_non_native(b))
        || view.compound_tys.iter().any(|&b| is_non_native(b))
        || view.sig_params.iter().any(|p| is_non_native(p.ty))
}

/// What [`try_emit_opt_a64_core`] made: the record by the selector [`a64_covers`] chose, or,
/// when neither selector covers the function, that answer (no selector ran).
enum CoreOut<'a> {
    Made { record: Emitted<'a>, insts: u32, clobbers: CallClobbers, choice: SelectorChoice },
    NotCovered(NotCovered),
}

/// Runs the AArch64 opt mid-end, asks [`a64_covers`] once, and runs the one selector it picks
/// over `func`. A pass's failure, an output that does not verify and the chosen selector's
/// refusal are each the error, naming the pass or the selector; a function neither covers is
/// [`CoreOut::NotCovered`], decided before either selector runs.
fn try_emit_opt_a64_core<'a>(
    func: Verified<'_>,
    names: &dyn Names,
    opts: OptRecordAbiOpts<'_>,
    profile: EmitProfile,
    sources: (&[TrapSource], &[TrapOrigin]),
    plant: Plant,
    bpg2: Option<(Bpg2View<'_>, Bpg2BodyKey)>,
    alloc: Alloc<'a>,
) -> Result<CoreOut<'a>, RecordEmitError> {
    let (traps, origins) = sources;
    let machine = opts.machine;

    let midend_profile = if is_mega_fn(func.view()) { EmitProfile::Fast } else { profile };

    // Mid-end: off in `EmitProfile::Fast`, lean (`aegraph` + LICM + BCE) in `EmitProfile::MidOpt`,
    // and full 25-pass stack (`optimize_opt_midend_with_bpg2`) in `EmitProfile::Opt`. Vectorized code
    // `misel` cannot select under `InternalFast` is that selector's refusal below, never a second
    // mid-end run without vectorization.
    let mut st = match midend_profile {
        EmitProfile::Fast => Staged::new(func, plant),
        EmitProfile::MidOpt => optimize_midopt_midend(func, machine, plant, alloc)
            .map_err(MidendError::into_record)?,
        EmitProfile::Opt => optimize_opt_midend_with_bpg2(
            func,
            Some(names),
            machine,
            3,
            true,
            Some(SuperoptOpts::apple_silicon()),
            plant,
            bpg2,
            alloc,
        )
        .map_err(MidendError::into_record)?,
    };

    // After all mid-end LIR analyses have consumed `Op::Assume` facts, strip `Op::Assume` and
    // run DCE before machine lowering so pure proof trees (e.g. `core::simd::Mask::from_simd`
    // and `assert_unchecked` checks) do not compile into dead machine instructions.
    if (0..st.view().len()).any(|i| st.view().op(i) == Op::Assume) {
        let f = st
            .ran(MidendPass::DeadStripAssumes, dead_strip_assumes(st.view(), alloc))
            .map_err(MidendError::into_record)?;
        st.take(MidendPass::DeadStripAssumes, f).map_err(MidendError::into_record)?;
    }

    let emit_v = st.finalize_verified().map_err(MidendError::into_record)?;
    let mut restored = TrapColumns::new(alloc);
    let mut ordinals = blaze_own::Vec::new_in(alloc);
    let emit_v = restored.restore(emit_v, origins, &mut ordinals, machine.arch, alloc)?;
    let full_view = emit_v.view();
    let effective_preserve_all_cold =
        opts.preserve_all_cold && !opts.internal_fast && is_safe_for_cold_preserve_all(full_view);
    let lookup_clobbers = |inst: usize| -> Option<CallClobbers> {
        lookup_direct_callee_clobbers(full_view, inst, opts.callee_clobbers)
    };
    // Bind IPRA summaries to the final LIR instruction numbering before selection.
    let mut misel_call_clobs: blaze_own::Vec<(u32, CallClobbers), Alloc<'a>> =
        blaze_own::Vec::new_in(alloc);
    if !opts.callee_clobbers.is_empty() {
        for inst in 0..full_view.len() {
            if let (Some(clob), Ok(inst_u32)) = (lookup_clobbers(inst), u32::try_from(inst)) {
                misel_call_clobs.push((inst_u32, clob));
            }
        }
    }
    let misel_fast_calls = collect_misel_fast_calls(full_view, opts.internal_fast_callees, alloc);
    let must_use_misel = opts.internal_fast || !misel_fast_calls.is_empty();
    let misel_opts = misel::MIseOpts {
        machine,
        call_mode: CallMode::GotSlot,
        scratch_gpr_order: opts.scratch_order.map(|o| o.gpr),
        preserve_all_cold: effective_preserve_all_cold,
        call_clobbers: misel_call_clobs.as_slice(),
        internal_fast: opts.internal_fast,
        internal_fast_calls: misel_fast_calls.as_slice(),
        fast_mode: profile == EmitProfile::Fast,
        sfi: None,
    };
    // The one selector, chosen before any runs (rule 78); none covering the function is the
    // record path's stated route to the Reference record form, not a failure caught.
    let choice = match a64_covers(full_view, names, misel_opts, must_use_misel)? {
        Covers::Yes(choice) => choice,
        Covers::No(not) => return Ok(CoreOut::NotCovered(not)),
    };
    let selector = choice.selector();
    if plant == Plant::SelectorFails(selector) {
        return Err(selector_refused(selector, None, PLANTED_SELECTOR));
    }
    let (mut emitted, mut clobbers) = match choice {
        SelectorChoice::Misel => {
            misel::emit_mfunc_ssa_a64_with_bpg2(emit_v, names, misel_opts, bpg2, alloc)
                .map(|(emitted, clobbers, _stats)| (emitted, clobbers))
                .map_err(|error| selector_refused(Selector::Misel, Some(full_view), error))?
        }
        // `a64_covers` chooses between the AArch64 selectors only.
        SelectorChoice::X64 => {
            return Err(selector_refused(Selector::X64, None, TierError::Machine { tier: TierName::Optimizer, machine }));
        }
    };
    resolve_trap_layout(&mut emitted, traps, &ordinals, alloc)?;
    let insts = u32::try_from(emitted.code.len())
        .map_err(|_| RecordEmitError::Emit(EmitError::TooLarge { what: "code" }))?;
    // Soundly union callee clobbers for tail-called `Op::Call`/`Op::CallIndirect` sites
    // (which `regalloc` excludes from `call_positions` since they do not clobber locals).
    // `effective_preserve_all_cold` disables TCO and saves/restores modified scratch regs.
    if !effective_preserve_all_cold {
        for inst in 0..full_view.len() {
            let op = full_view.op(inst);
            let callee = if matches!(op, Op::Call | Op::Invoke | Op::TailCall) {
                lookup_clobbers(inst).unwrap_or(UNSUMMARISED_CALLEE_CLOBBERS)
            } else if matches!(op, Op::CallIndirect | Op::InvokeIndirect | Op::TailCallIndirect) {
                CallClobbers::C_ABI_ARM64
            } else {
                continue;
            };
            clobbers.clobbered = clobbers.clobbered.union(callee.clobbered);
        }
    }
    Ok(CoreOut::Made { record: emitted, insts, clobbers, choice })
}

/// Emits a record using the ABI options and the profile selected by `opts.is_hot`.
/// On AArch64 hot bodies retain coalescing allocation even above the mid-end bound.
///
/// Both profiles preserve 100% identical runtime semantics, AAPCS64 / SysV64 / `InternalFast` /
/// `ColdPreserveAll` ABI, IPRA `CallClobbers`, unwind frames, import sites, and trap rows.
pub fn emit_opt_record_for_machine_with_abi<'a>(
    func: Verified<'_>,
    names: &dyn Names,
    routines: &RoutinePlaces,
    opts: OptRecordAbiOpts<'_>,
    traps: &[TrapSource],
    alloc: Alloc<'a>,
) -> Result<(Emitted<'a>, u32, Called, CallClobbers), RecordEmitError> {
    let made = emit_opt_record_routed(func, names, routines, opts, traps, alloc)?;
    Ok((made.record, made.insts, made.called, made.clobbers))
}

/// [`emit_opt_record_for_machine_with_abi`] with an optional `BPG2` branch-entropy profile
/// threaded straight into both mid-end `if_convert_with_opts` (`should_if_convert_block`) and
/// `misel::emit_mfunc_ssa_a64_with_bpg2` (Ext-TSP hot-block layout).
pub fn emit_opt_record_for_machine_with_abi_and_bpg2<'a>(
    func: Verified<'_>,
    names: &dyn Names,
    routines: &RoutinePlaces,
    opts: OptRecordAbiOpts<'_>,
    traps: &[TrapSource],
    bpg2: Option<(Bpg2View<'_>, Bpg2BodyKey)>,
    alloc: Alloc<'a>,
) -> Result<(Emitted<'a>, u32, Called, CallClobbers), RecordEmitError> {
    let made = emit_opt_record_routed_with_bpg2(func, names, routines, opts, traps, bpg2, alloc)?;
    Ok((made.record, made.insts, made.called, made.clobbers))
}

/// [`emit_opt_record_routed`] with an optional `BPG2` branch-entropy profile.
pub fn emit_opt_record_routed_with_bpg2<'a>(
    func: Verified<'_>,
    names: &dyn Names,
    routines: &RoutinePlaces,
    opts: OptRecordAbiOpts<'_>,
    traps: &[TrapSource],
    bpg2: Option<(Bpg2View<'_>, Bpg2BodyKey)>,
    alloc: Alloc<'a>,
) -> Result<OptRecordMade<'a>, RecordEmitError> {
    emit_opt_record_planted_with_bpg2(
        func,
        names,
        routines,
        opts,
        opts.emit_profile(),
        traps,
        Plant::None,
        bpg2,
        stack_protect::StackProtectorMode::None,
        alloc,
    )
}

/// Explicit-`Machine` + explicit-[`EmitProfile`] + Zero-ABI / IPRA `bzcode10` record emitter.
pub fn emit_opt_record_for_machine_with_profile_and_abi<'a>(
    func: Verified<'_>,
    names: &dyn Names,
    routines: &RoutinePlaces,
    profile: EmitProfile,
    opts: OptRecordAbiOpts<'_>,
    traps: &[TrapSource],
    alloc: Alloc<'a>,
) -> Result<(Emitted<'a>, u32, Called, CallClobbers), RecordEmitError> {
    let made = emit_opt_record_planted(func, names, routines, opts, profile, traps, Plant::None, alloc)?;
    Ok((made.record, made.insts, made.called, made.clobbers))
}

/// [`emit_opt_record_for_machine_with_abi`] with which tier made the record and why
/// ([`OptRecordMade::tier`]): the form a build that counts its tiers per reason calls.
pub fn emit_opt_record_routed<'a>(
    func: Verified<'_>,
    names: &dyn Names,
    routines: &RoutinePlaces,
    opts: OptRecordAbiOpts<'_>,
    traps: &[TrapSource],
    alloc: Alloc<'a>,
) -> Result<OptRecordMade<'a>, RecordEmitError> {
    emit_opt_record_planted(func, names, routines, opts, opts.emit_profile(), traps, Plant::None, alloc)
}

/// Emit with stack protection using the Linux x86-64 C runtime's guard and
/// failure handler.
pub fn emit_opt_record_with_stack_protector<'a>(
    func: Verified<'_>,
    names: &dyn Names,
    routines: &RoutinePlaces,
    opts: OptRecordAbiOpts<'_>,
    traps: &[TrapSource],
    mode: stack_protect::StackProtectorMode,
    alloc: Alloc<'a>,
) -> Result<OptRecordMade<'a>, RecordEmitError> {
    if mode != stack_protect::StackProtectorMode::None
        && (opts.machine.arch != Arch::X86_64 || opts.machine.os != blaze_tier::Os::Linux
            || func.view().head.attrs & FnAttrs::NAKED != 0)
    {
        return Err(selector_refused(
            if opts.machine.arch == Arch::Arm64 { Selector::Misel } else { Selector::X64 },
            None,
            blaze_tier::TierError::Refused {
                tier: blaze_tier::TierName::Optimizer,
                inst: None,
                what: "stack protection requires Linux x86-64 and a compiler-managed frame",
            },
        ));
    }
    emit_opt_record_planted_with_bpg2(func, names, routines, opts, opts.emit_profile(), traps, Plant::None, None, mode, alloc)
}

/// [`emit_opt_record_routed`] with a test's `plant` ([`Plant`]).
#[expect(clippy::too_many_arguments, reason = "internal routed record emitter with explicit profile and test plant")]
pub(crate) fn emit_opt_record_planted<'a>(
    func: Verified<'_>,
    names: &dyn Names,
    routines: &RoutinePlaces,
    opts: OptRecordAbiOpts<'_>,
    profile: EmitProfile,
    traps: &[TrapSource],
    plant: Plant,
    alloc: Alloc<'a>,
) -> Result<OptRecordMade<'a>, RecordEmitError> {
    emit_opt_record_planted_with_bpg2(func, names, routines, opts, profile, traps, plant, None, stack_protect::StackProtectorMode::None, alloc)
}

/// Validate and attach source traps for selectors that number unreachable
/// terminators in original LIR order, including blocks omitted from emitted
/// code. Returns the checked byte length of the resulting code.
pub fn finish_stream<'a>(
    view: View<'_>, record: &mut Emitted<'a>, traps: &[TrapSource], alloc: Alloc<'a>,
) -> Result<u32, RecordEmitError> {
    if !traps.is_empty() {
        let count = (0..view.blocks()).filter(|&b| {
            view.op(view.terminator(Block(crate::scalar::u32_or_max(b)))) == Op::Unreachable
        }).count();
        let count = u32::try_from(count)
            .map_err(|_| RecordEmitError::Emit(EmitError::TooLarge { what: "trap identities" }))?;
        TrapColumns::validate_sources(traps, count)?;
    }
    apply_trap_sources(record, traps, alloc);
    u32::try_from(record.code.len())
        .map_err(|_| RecordEmitError::Emit(EmitError::TooLarge { what: "code" }))
}

#[expect(clippy::too_many_arguments, reason = "internal record emitter threading profile, plant, and optional BPG2 view")]
fn emit_opt_record_planted_with_bpg2<'a>(
    func: Verified<'_>,
    names: &dyn Names,
    routines: &RoutinePlaces,
    opts: OptRecordAbiOpts<'_>,
    profile: EmitProfile,
    traps: &[TrapSource],
    plant: Plant,
    bpg2: Option<(Bpg2View<'_>, Bpg2BodyKey)>,
    stack_protector: stack_protect::StackProtectorMode,
    alloc: Alloc<'a>,
) -> Result<OptRecordMade<'a>, RecordEmitError> {
    let machine = opts.machine;
    if machine.arch.is_gpu() {
        return Err(RecordEmitError::Emit(EmitError::Record {
            why: "GPU code (expected an AArch64 or x86-64 target)",
        }));
    }
    let mut bound = TrapColumns::new(alloc);
    let mut origins = blaze_own::Vec::new_in(alloc);
    if machine.arch == Arch::X86_64 {
        if profile == EmitProfile::Fast && plant == Plant::None && bpg2.is_none()
            && stack_protector == stack_protect::StackProtectorMode::None
        {
            if let Some(mut record) = try_tpde_stream_x64(func, names, opts, CallMode::GotSlot, alloc)
                .map_err(|error| selector_refused(Selector::X64, Some(func.view()), error))?
            {
                let insts = finish_stream(func.view(), &mut record, traps, alloc)?;
                return Ok(OptRecordMade {
                    insts,
                    record,
                    called: Called::NONE,
                    clobbers: CallClobbers::C_ABI_X64,
                    tier: RecordTier::Opt(SelectorChoice::X64),
                });
            }
        }
        let func = bound.bind(func, traps, &mut origins, alloc)?;
        let is_naked = (func.view().head.attrs & FnAttrs::NAKED) != 0;
        let effective_profile = if is_naked || is_mega_fn(func.view()) { EmitProfile::Fast } else { profile };
        let fast_mode = effective_profile == EmitProfile::Fast;
        let (legal_v, called) = if !is_naked && x64_needs_legalization(&func.view(), machine) {
            let (legal, called) = x64_legalized(func.view(), routines, machine, alloc)
                .map_err(RecordEmitError::Legalize)?;
            (Some(legal), called)
        } else {
            (None, Called::NONE)
        };
        let input = legal_v.as_ref().map_or(func, VerifiedFunc::verified);
        let mut st = match effective_profile {
            EmitProfile::Fast => Staged::new(input, plant),
            EmitProfile::MidOpt => optimize_midopt_midend(input, machine, plant, alloc)
                .map_err(MidendError::into_record)?,
            EmitProfile::Opt => optimize_opt_midend_with_bpg2(input, Some(names), machine, 3, true, None, plant, bpg2, alloc)
                .map_err(MidendError::into_record)?,
        };
        if (0..st.view().len()).any(|i| st.view().op(i) == Op::Assume) {
            let f = st
                .ran(MidendPass::DeadStripAssumes, dead_strip_assumes(st.view(), alloc))
                .map_err(MidendError::into_record)?;
            st.take(MidendPass::DeadStripAssumes, f).map_err(MidendError::into_record)?;
        }
        let emit_v = st.finalize_verified().map_err(MidendError::into_record)?;
        if plant == Plant::SelectorFails(Selector::X64) {
            return Err(selector_refused(Selector::X64, None, PLANTED_SELECTOR));
        }
        let mut restored = TrapColumns::new(alloc);
        let mut ordinals = blaze_own::Vec::new_in(alloc);
        let emit_v = restored.restore(emit_v, &origins, &mut ordinals, machine.arch, alloc)?;
        let x64_fast_mode = fast_mode || is_mega_fn(emit_v.view());
        let mut emitted = x86_64::emit_opt_x64_with_stack_protector(
            &emit_v.view(), names, machine.features, x64_fast_mode, stack_protector, &ordinals, alloc,
        ).map_err(|error| selector_refused(Selector::X64, Some(emit_v.view()), error))?;
        apply_trap_sources(&mut emitted, traps, alloc);
        let insts = u32::try_from(emitted.code.len())
            .map_err(|_| RecordEmitError::Emit(EmitError::TooLarge { what: "code" }))?;
        return Ok(OptRecordMade {
            record: emitted,
            insts,
            called,
            clobbers: CallClobbers::C_ABI_X64,
            tier: RecordTier::Opt(SelectorChoice::X64),
        });
    }
    let isa = Isa {
        arch: crate::Arch::Arm64,
        lse: (machine.features & Machine::LSE) != 0,
        os: match machine.os {
            blaze_tier::Os::MacOs => crate::Os::MacOs,
            blaze_tier::Os::Linux | blaze_tier::Os::Device => crate::Os::Linux,
        },
    };
    let has_fast_abi_req = opts.internal_fast
        || !collect_misel_fast_calls(func.view(), opts.internal_fast_callees, alloc).is_empty();

    // 0. The route, from the function as handed in (rule 78): a `#[naked]` function, or one
    //    holding inline `asm` that need not speak `InternalFast`, is the Reference record
    //    form's from the start; everything else is the opt pipeline's, start to end.
    // The Reference record form for `route`, from the function as handed in (it legalizes on its
    // own copy: record.rs `emit_record_sourced`).
    let reference = |route: ReferenceRoute| -> Result<OptRecordMade<'a>, RecordEmitError> {
        let (record, insts, called) = emit_record_sourced(func, names, routines, isa, BULK_INLINE_MOST, traps, alloc)?;
        Ok(OptRecordMade { record, insts, called, clobbers: CallClobbers::C_ABI_ARM64, tier: RecordTier::Reference(route) })
    };
    if let Some(route) = choose_a64_route(func.view(), has_fast_abi_req) {
        return reference(route);
    }
    if profile == EmitProfile::Fast && plant == Plant::None && bpg2.is_none() {
        if let Some(mut record) = try_tpde_stream_a64(func, names, opts, CallMode::GotSlot, alloc)
            .map_err(|error| selector_refused(Selector::Misel, Some(func.view()), error))?
        {
            let insts = finish_stream(func.view(), &mut record, traps, alloc)?;
            return Ok(OptRecordMade {
                record,
                insts,
                called: Called::NONE,
                clobbers: CallClobbers::C_ABI_ARM64,
                tier: RecordTier::Opt(SelectorChoice::Misel),
            });
        }
    }

    // 1. If `func` contains non-native vector widths (e.g. `<64 x i8>`, `<32 x i8>`, `<8 x i8>`
    //    from `core::str::pattern::simd_contains` / `core::simd`) or `f16`/`f128`, first prune
    //    dead const-generic arms (e.g. `match N { 2 => ..., 4 => ..., 8 => ..., 16 => ... }` in
    //    `blaze_blake3::lanes::rotate_bytes`) via `propagate -> dead` so dead non-native arms do
    //    not force scalarization of live 128-bit NEON code. If non-native types remain, legalize
    //    BEFORE opt mid-end so SROA + GVN + `misel` optimize the scalarized IR. Both decided
    //    here, once, from what the function holds: no legalize-and-retry after a selector refuses
    //    a vector op (that refusal is the error, naming the selector and the op).
    let func = bound.bind(func, traps, &mut origins, alloc)?;
    let mut pruned = Staged::new(func, plant);
    if !has_fast_abi_req && profile != EmitProfile::Fast && needs_pre_opt_legalize(&func.view()) {
        let p = pruned.ran(MidendPass::Propagate, propagate(pruned.view(), alloc)).map_err(MidendError::into_record)?;
        pruned.take(MidendPass::Propagate, p).map_err(MidendError::into_record)?;
        let d = pruned.ran(MidendPass::Dead, dead(pruned.view(), alloc)).map_err(MidendError::into_record)?;
        pruned.take(MidendPass::Dead, d).map_err(MidendError::into_record)?;
    }
    let (legal_owned, called) = if !has_fast_abi_req && needs_pre_opt_legalize(&pruned.view()) {
        crate::routines::legalized(pruned.view(), routines, alloc).map_err(RecordEmitError::Legalize)?
    } else {
        (None, Called::NONE)
    };
    // `None` from `legalized`: no type of the function's instructions needs it (the non-native
    // type is only in a signature), and the function goes on as it is.
    let legal = match legal_owned {
        Some(owned) => Some(
            VerifiedFunc::new(owned).map_err(|why| RecordEmitError::Legalize(LegalizeError::Verify(why)))?,
        ),
        None => None,
    };
    let work_v = match legal.as_ref() {
        Some(vf) => vf.verified(),
        None => pruned.finalize_verified().map_err(MidendError::into_record)?,
    };
    match try_emit_opt_a64_core(work_v, names, opts, profile, (traps, &origins), plant, bpg2, alloc)? {
        CoreOut::Made { record, insts, clobbers, choice } => {
            Ok(OptRecordMade { record, insts, called, clobbers, tier: RecordTier::Opt(choice) })
        }
        // Neither selector covers it (`a64_covers`, asked once before either ran): the stated
        // route. The legalized copy and its `called` are the opt pipeline's and are not used;
        // the Reference record form reports its own.
        CoreOut::NotCovered(not) => reference(ReferenceRoute::NotCovered(not)),
    }
}

/// Explicit-`Machine` + explicit-[`EmitProfile`] `bzcode10` code record emitter.
pub fn emit_opt_record_with_profile<'a>(
    func: Verified<'_>,
    names: &dyn Names,
    routines: &RoutinePlaces,
    machine: Machine,
    profile: EmitProfile,
    traps: &[TrapSource],
    alloc: Alloc<'a>,
) -> Result<(Emitted<'a>, u32, Called), RecordEmitError> {
    let opts = match profile {
        EmitProfile::Fast => OptRecordAbiOpts::for_machine_fast(machine),
        EmitProfile::MidOpt | EmitProfile::Opt => OptRecordAbiOpts::for_machine(machine),
    };
    let (rec, insts, called, _clobbers) = emit_opt_record_for_machine_with_profile_and_abi(
        func,
        names,
        routines,
        profile,
        opts,
        traps,
        alloc,
    )?;
    Ok((rec, insts, called))
}

/// Explicit-`Machine` optimizing `bzcode10` record emitter for `blaze export`: delegates to
/// [`emit_opt_record_with_profile`] with [`EmitProfile::Opt`].
pub fn emit_opt_record_for_machine<'a>(
    func: Verified<'_>,
    names: &dyn Names,
    routines: &RoutinePlaces,
    machine: Machine,
    traps: &[TrapSource],
    alloc: Alloc<'a>,
) -> Result<(Emitted<'a>, u32, Called), RecordEmitError> {
    emit_opt_record_with_profile(func, names, routines, machine, EmitProfile::Opt, traps, alloc)
}

/// Default cold/unprofiled `bzcode10` record emitter for `blaze-ladder` (`blaze build` / `blaze run` /
/// `blaze test`): derives the target [`Machine`] from `isa` and emits via [`EmitProfile::Fast`]
/// (per `docs/plan/design/bottom.md`, "Tiers": first code is fast-tier; PGO-hot and release
/// export functions explicitly opt into [`EmitProfile::Opt`]).
pub fn emit_opt_record_measured<'a>(
    func: Verified<'_>,
    names: &dyn Names,
    routines: &RoutinePlaces,
    isa: Isa,
    traps: &[TrapSource],
    alloc: Alloc<'a>,
) -> Result<(Emitted<'a>, u32, Called), RecordEmitError> {
    let made = emit_opt_record_measured_routed(func, names, routines, isa, traps, alloc)?;
    Ok((made.record, made.insts, made.called))
}

/// [`emit_opt_record_measured`] with which tier made the record and why
/// ([`OptRecordMade::tier`]): what `blaze run` / `build` / `test` count per reason.
pub fn emit_opt_record_measured_routed<'a>(
    func: Verified<'_>,
    names: &dyn Names,
    routines: &RoutinePlaces,
    isa: Isa,
    traps: &[TrapSource],
    alloc: Alloc<'a>,
) -> Result<OptRecordMade<'a>, RecordEmitError> {
    let machine = portable_machine(isa);
    emit_opt_record_routed(func, names, routines, OptRecordAbiOpts::for_machine_fast(machine), traps, alloc)
}

/// Baseline for cached records, independent of extensions available only on the build host.
pub fn portable_machine(isa: Isa) -> Machine {
    let features = match isa.arch {
        Arch::Arm64 => (if isa.lse { Machine::LSE } else { 0 })
            | (if isa.os == crate::Os::MacOs { Machine::DOTPROD | Machine::CRC32 | Machine::SHA2 } else { 0 }),
        Arch::X86_64 => Machine::X64_LEVEL,
        Arch::Nvptx64 | Arch::Amdgpu => 0,
    };
    let os = match isa.os {
        crate::Os::MacOs => blaze_tier::Os::MacOs,
        crate::Os::Linux => blaze_tier::Os::Linux,
    };
    Machine { arch: isa.arch, os, features }
}

#[test]
fn loop_free_crc_byte_requires_arm64_crc32() {
    use blaze_lir::{
        Flags,
        builder::{Builder, Full, Param, Variadic},
        func::Conv,
        simd_idioms::{A64_CRC32B_INTRINSIC, A64_CRC32CB_INTRINSIC},
    };

    let alloc = Alloc::global();
    for (poly, name) in [(0xEDB8_8320, A64_CRC32B_INTRINSIC), (0x82F6_3B78, A64_CRC32CB_INTRINSIC)] {
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let mut state = b.param(Ty::I32);
        let one = b.iconst(Ty::I32, 1);
        let poly = b.iconst(Ty::I32, poly);
        for _ in 0..8 {
            let bit = b.binary(Op::And, Flags::NONE, state, one);
            let mask = b.unary(Op::Neg, Flags::NONE, bit);
            let feedback = b.binary(Op::And, Flags::NONE, mask, poly);
            let shifted = b.binary(Op::Lshr, Flags::NONE, state, one);
            state = b.binary(Op::Xor, Flags::NONE, shifted, feedback);
        }
        b.ret(&[state]);
        let input = b.finish_verified().unwrap();
        for features in [0, Machine::CRC32] {
            let machine = Machine { arch: Arch::Arm64, os: blaze_tier::Os::MacOs, features };
            let staged = optimize_opt_midend(input.verified(), None, machine, 3, true, None, Plant::None, alloc).unwrap();
            let view = staged.verified().view();
            let mut calls = (0..view.len()).filter(|&i| view.op(i) == Op::TargetIntrinsic);
            if features != 0 {
                let call = calls.next().expect("reflected CRC byte");
                assert_eq!(view.intrinsic_name(view.operands(call).intrinsic()), name.as_bytes());
                assert!(!(0..view.len()).any(|i| matches!(view.op(i), Op::Lshr | Op::And | Op::Neg | Op::Xor)));
            }
            assert_eq!(calls.next(), None);
        }
    }
}
