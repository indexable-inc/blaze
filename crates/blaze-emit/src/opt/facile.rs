#![forbid(unsafe_code)]
//! `Facile` Analytical Microarchitectural Cost Model (IISWC '23) + `staticdeps` Memory-Carried
//! Store-to-Load Forwarding Dependence Analysis over typed [`super::mfunc::MFunc`].
//!
//! Estimates the steady-state loop throughput bound
//! `T_loop = max(FE, Issue, Ports, RecMII)` using `#![no_std]` integer arithmetic.
//! Only oversized parallel-copy operand lists require scratch allocation.
//! 1. **Macro-Op Fusion (`FE` & `Issue`)**: accounts for target-specific adjacent fusion pairs
//!    (`adds`/`subs`/`ands`/`cmp`/`tst` + `b.cc`, `and`/`ubfm` + `cbz`/`cbnz`, and Apple M5
//!    `adrp` + `addlo12`/`ldr [base, #off]`).
//! 2. **Hall Subset Port Pressure (`Ports`)**: exact `max_{S != ∅} uops(S) / |S|` over the 7
//!    disjoint hardware port groups via 7-bit Sum-over-Subsets DP (`2^7 = 128` states, zero LP
//!    solver needed, captures shared ALU/MUL/BR and shared Load/Store AGU contention exactly).
//! 3. **Bounded `RecMII` + `staticdeps` Memory-Carried Forwarding**: condenses intra-iteration
//!    (`d = 0`) DAG paths and loop-carried (`d = 1`) register + stride-aware store-to-load
//!    forwarding edges, then uses Karp's theorem for up to 32 targets.
//!    Larger graphs use a conservative critical-path bound. Comparing
//!    `RecMII` with vs. without memory-carried edges causally distinguishes
//!    [`FacileBottleneck::MemoryCarried`] from [`FacileBottleneck::RecMii`].
//! 4. **5-Metric Pareto Dominance ([`pareto_strictly_better`])**: requires a strict win on
//!    `t_loop_millicycles` (loops) or `l_crit_millicycles` (straight-line) with zero regression on
//!    `fused_uops`, `peak_regs`, and `code_bytes`.
//!
//! The model owns the machine-IR dependency and fusion facts consumed by the
//! scheduler. It depends on mfunc, blaze_tier target descriptors and blaze_own.

use blaze_own::{Alloc, BrandedAlloc, LinearGuard, blaze_int::idx as to_idx_u32, cap::BrandedVec};
use blaze_tier::{Machine, Os};

use super::mfunc::{
    AddrMode, FpAluOp, LogicalKind, MBlock, MCond, MFunc, MInstFlags, MOp, MReg, NO_VFLAG,
    PReg, VecAluOp,
};

/// Maximum instructions in a model slice or scheduling window.
pub const FACILE_MAX_INSTS: usize = 128;

/// Maximum distinct loop-carried recurrence target instructions tracked in the condensed Karp graph.
const MAX_REC_NODES: usize = 32;

/// Number of disjoint hardware execution port groups tracked by the Hall subset bound.
const NUM_PORT_GROUPS: usize = 7;

/// Number of subsets over [`NUM_PORT_GROUPS`] (`1 << 7 = 128`).
const NUM_PORT_SUBSETS: usize = 1 << NUM_PORT_GROUPS;

/// Port-group bit 0: pure integer ALU ports (no MUL/DIV, no branch).
const PORT_INT_PURE: u8 = 1 << 0;
/// Port-group bit 1: integer ALU + multiply/divide ports.
const PORT_INT_MUL: u8 = 1 << 1;
/// Port-group bit 2: integer ALU + branch execution ports.
const PORT_INT_BR: u8 = 1 << 2;
/// Port-group bit 3: dedicated load AGU/pipes.
const PORT_LOAD_ONLY: u8 = 1 << 3;
/// Port-group bit 4: dedicated store AGU/pipes.
const PORT_STORE_ONLY: u8 = 1 << 4;
/// Port-group bit 5: unified shared load/store pipes (e.g. Apple M1 4 ld/st, Zen 5 shared AGUs).
const PORT_LDST_SHARED: u8 = 1 << 5;
/// Port-group bit 6: scalar FP / NEON / AVX SIMD execution pipes.
const PORT_FP_SIMD: u8 = 1 << 6;

/// Combined mask of all integer ALU-capable port groups.
const PORT_MASK_INT_ALU: u8 = PORT_INT_PURE | PORT_INT_MUL | PORT_INT_BR;
/// Combined mask of all load-capable port groups.
const PORT_MASK_LOAD: u8 = PORT_LOAD_ONLY | PORT_LDST_SHARED;
/// Combined mask of all store-capable port groups.
const PORT_MASK_STORE: u8 = PORT_STORE_ONLY | PORT_LDST_SHARED;
/// Combined mask of all memory port groups.
const PORT_MASK_MEM: u8 = PORT_LOAD_ONLY | PORT_STORE_ONLY | PORT_LDST_SHARED;

// -----------------------------------------------------------------------------
// Zero-`as` numeric helpers
// -----------------------------------------------------------------------------

#[inline]
fn u16_of(v: u32) -> u16 {
    u16::try_from(v).unwrap_or(u16::MAX)
}

#[inline]
fn div_ceil_mc(num_uops: u32, width: u32) -> u32 {
    if num_uops == 0 {
        return 0;
    }
    let w = u64::from(width.max(1));
    let scaled = u64::from(num_uops).saturating_mul(1000);
    let q = 1 + (scaled - 1) / w;
    u32::try_from(q).unwrap_or(u32::MAX)
}

// -----------------------------------------------------------------------------
// 1. Calibrated `FacileTarget` Microarchitecture Presets
// -----------------------------------------------------------------------------

/// Measured microarchitectural parameters for [`TargetModel::calibrated`] (Rule 83).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CalibratedTargetOpts {
    /// Baseline ISA & microarchitecture model supplying ISA flags, page size, and fusion defaults.
    pub base: TargetModel,
    /// Measured front-end decode/dispatch width (instructions/cycle; clamped to `>= 1`).
    pub decode_width: u8,
    /// Measured integer ALU execution pipes per cycle (clamped to `>= 1`).
    pub alu_pipes: u8,
    /// Measured load/store execution pipes per cycle (clamped to `>= 1`).
    pub ldst_pipes: u8,
    /// Measured FP/NEON SIMD execution pipes per cycle (clamped to `>= 1`).
    pub fp_pipes: u8,
    /// Measured integer multiply execution pipes per cycle (clamped to `>= 1`).
    pub mul_pipes: u8,
    /// Measured L1 load-to-use latency in cycles (clamped to `>= 1`).
    pub load_latency: u8,
    /// Measured 64-bit integer multiply latency in cycles (clamped to `>= 1`).
    pub mul_latency: u8,
    /// Measured scalar FP / NEON ALU latency in cycles (clamped to `>= 1`).
    pub fp_latency: u8,
    /// Measured branch misprediction penalty in cycles (clamped to `>= 1`).
    pub branch_mispredict_cycles: u8,
}

impl CalibratedTargetOpts {
    /// Initializes calibration options from `base` so callers may override measured fields via
    /// struct update syntax (`CalibratedTargetOpts { load_latency: 5, ..CalibratedTargetOpts::from_base(base) }`).
    #[inline]
    pub const fn from_base(base: TargetModel) -> Self {
        Self {
            base,
            decode_width: base.decode_width,
            alu_pipes: base.alu_pipes,
            ldst_pipes: base.ldst_pipes,
            fp_pipes: base.fp_pipes,
            mul_pipes: base.mul_pipes,
            load_latency: base.load_latency,
            mul_latency: base.mul_latency,
            fp_latency: base.fp_latency,
            branch_mispredict_cycles: base.branch_mispredict_cycles,
        }
    }
}

/// Microarchitectural and ISA model driving AArch64 machine scheduling across Apple Silicon Macs
/// and Linux Arm64 servers (Graviton 5 / Neoverse V3) through one shared code path.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TargetModel {
    pub decode_width: u8,
    pub alu_pipes: u8,
    pub ldst_pipes: u8,
    pub fp_pipes: u8,
    pub mul_pipes: u8,
    pub load_latency: u8,
    pub mul_latency: u8,
    pub fp_latency: u8,
    pub branch_mispredict_cycles: u8,
    pub macro_fuse_cmp_br: bool,
    pub macro_fuse_adrp_add: bool,
    pub page_size: u32,
    pub has_cssc: bool,
    pub has_lse: bool,
    pub has_sve2: bool,
}

impl TargetModel {
    /// Apple Silicon M5 (macOS arm64): 10-wide decode, 8 ALU / 3 LD / 2 ST (`ldst_pipes = 3` load
    /// cap; exact 3-ld / 2-st split modeled in [`FacileTarget::APPLE_M5`]) / 4 FP / 2 MUL, 16 KiB pages.
    pub const APPLE_M5: Self = Self {
        decode_width: 10,
        alu_pipes: 8,
        ldst_pipes: 3,
        fp_pipes: 4,
        mul_pipes: 2,
        load_latency: 4,
        mul_latency: 3,
        fp_latency: 3,
        branch_mispredict_cycles: 14,
        macro_fuse_cmp_br: true,
        macro_fuse_adrp_add: true,
        page_size: 16384,
        has_cssc: true,
        has_lse: true,
        has_sve2: false,
    };

    /// AWS Graviton 5 / Arm Neoverse V3 (Linux arm64): 8-wide decode, 6 ALU / 3 LDST / 4 FP / 2 MUL,
    /// 4 KiB pages, SVE2 enabled.
    pub const GRAVITON5_NEOVERSE_V3: Self = Self {
        decode_width: 8,
        alu_pipes: 6,
        ldst_pipes: 3,
        fp_pipes: 4,
        mul_pipes: 2,
        load_latency: 4,
        mul_latency: 3,
        fp_latency: 3,
        branch_mispredict_cycles: 12,
        macro_fuse_cmp_br: true,
        macro_fuse_adrp_add: true,
        page_size: 4096,
        has_cssc: true,
        has_lse: true,
        has_sve2: true,
    };

    /// Derives a [`TargetModel`] from a [`blaze_tier::Machine`] target descriptor.
    #[inline]
    pub const fn from_machine(machine: Machine) -> Self {
        let mut model = match machine.os {
            Os::MacOs => Self::APPLE_M5,
            // Use the 4 KiB page model without assuming SVE2 on Windows.
            Os::Windows => Self { has_sve2: false, ..Self::GRAVITON5_NEOVERSE_V3 },
            Os::Linux | Os::Device => Self::GRAVITON5_NEOVERSE_V3,
        };
        model.has_lse = (machine.features & Machine::LSE) != 0;
        model.has_cssc = (machine.features & Machine::CSSC) != 0;
        model
    }

    /// Constructs a [`TargetModel`] with widths and latencies supplied by an on-device µbench
    /// calibrator while preserving ISA feature flags, page size, and fusion defaults from
    /// `opts.base` (Rule 83). Zero values are clamped to `1`.
    #[inline]
    pub const fn calibrated(opts: CalibratedTargetOpts) -> Self {
        let mut model = opts.base;
        model.decode_width = if opts.decode_width == 0 { 1 } else { opts.decode_width };
        model.alu_pipes = if opts.alu_pipes == 0 { 1 } else { opts.alu_pipes };
        model.ldst_pipes = if opts.ldst_pipes == 0 { 1 } else { opts.ldst_pipes };
        model.fp_pipes = if opts.fp_pipes == 0 { 1 } else { opts.fp_pipes };
        model.mul_pipes = if opts.mul_pipes == 0 { 1 } else { opts.mul_pipes };
        model.load_latency = if opts.load_latency == 0 { 1 } else { opts.load_latency };
        model.mul_latency = if opts.mul_latency == 0 { 1 } else { opts.mul_latency };
        model.fp_latency = if opts.fp_latency == 0 { 1 } else { opts.fp_latency };
        model.branch_mispredict_cycles =
            if opts.branch_mispredict_cycles == 0 { 1 } else { opts.branch_mispredict_cycles };
        model
    }

    /// Converts this [`TargetModel`] to its calibrated [`FacileTarget`] microarchitecture profile.
    #[inline]
    pub const fn to_facile(self) -> FacileTarget {
        FacileTarget::from_target_model(self)
    }
}

/// Calibrated microarchitectural parameters for the analytical `Facile` cost model.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FacileTarget {
    /// Front-end decode/rename throughput in fused µOps per cycle.
    pub decode_width: u8,
    /// Back-end dispatch/issue throughput in µOps per cycle.
    pub issue_width: u8,
    /// Capacities of the 7 disjoint hardware port groups:
    /// `[INT_PURE, INT_MUL, INT_BR, LOAD_ONLY, STORE_ONLY, LDST_SHARED, FP_SIMD]`.
    pub port_caps: [u8; NUM_PORT_GROUPS],
    /// L1D load-to-use latency in cycles.
    pub l1d_load_latency: u8,
    /// Store-to-load forwarding latency in cycles (`staticdeps` memory-carried edges).
    pub store_to_load_fwd_latency: u8,
    /// 64-bit integer multiply latency in cycles.
    pub mul_latency: u8,
    /// Scalar FP / SIMD ALU latency in cycles.
    pub fp_latency: u8,
    /// Whether `adds`/`subs`/`ands`/`cmp`/`tst` + `b.cc` (and `and`/`ubfm` + `cbz`/`cbnz`) fuse.
    pub fuses_cmp_br: bool,
    /// Whether `adrp` + `addlo12` / `ldr [base, #off]` macro-op fuse.
    pub fuses_adrp_add: bool,
    /// Default encoded byte width per machine instruction (4 for AArch64).
    pub inst_bytes_default: u8,
}

impl FacileTarget {
    /// Apple Silicon M5 (arm64): 10-wide decode/issue, 8 int ALUs (`4 pure + 2 mul + 2 br`),
    /// 3 loads / 2 stores, 4 FP/SIMD, 2 taken branches/cycle, 3c L1D, 4c store-to-load fwd,
    /// fuses `adds`/`subs`/`ands`/`cmp` + `b.cc` AND `adrp` + `add`/`ldr`.
    pub const APPLE_M5: Self = Self {
        decode_width: 10,
        issue_width: 10,
        port_caps: [4, 2, 2, 3, 2, 0, 4],
        l1d_load_latency: 3,
        store_to_load_fwd_latency: 4,
        mul_latency: 3,
        fp_latency: 3,
        fuses_cmp_br: true,
        fuses_adrp_add: true,
        inst_bytes_default: 4,
    };

    /// Apple Silicon M1 (Firestorm, arm64): 8-wide decode/issue, 6 int ALUs (`2 pure + 2 mul + 2 br`),
    /// 4 shared ld/st pipes, 4 FP/SIMD, 2 taken branches/cycle, 4c L1D, fuses `adds` + `b.cc`
    /// without `adrp` + `add` fusion.
    pub const APPLE_M1: Self = Self {
        decode_width: 8,
        issue_width: 8,
        port_caps: [2, 2, 2, 0, 0, 4, 4],
        l1d_load_latency: 4,
        store_to_load_fwd_latency: 5,
        mul_latency: 3,
        fp_latency: 3,
        fuses_cmp_br: true,
        fuses_adrp_add: false,
        inst_bytes_default: 4,
    };

    /// AMD Zen 5 (x86-64): 8-wide decode/dispatch, 6 int ALUs (`2 pure + 2 mul + 2 br`),
    /// 4 load / 2 store AGUs (2 dedicated load + 2 shared ld/st), 4 FP/SIMD, 4c L1D,
    /// macro-op fuses compare/ALU + conditional jump.
    pub const X86_64_ZEN5: Self = Self {
        decode_width: 8,
        issue_width: 8,
        port_caps: [2, 2, 2, 2, 0, 2, 4],
        l1d_load_latency: 4,
        store_to_load_fwd_latency: 4,
        mul_latency: 3,
        fp_latency: 3,
        fuses_cmp_br: true,
        fuses_adrp_add: false,
        inst_bytes_default: 4,
    };

    /// Intel Ice Lake (Sunny Cove, x86-64): 5-wide decode/rename, 4 int ALUs (`1 pure + 1 mul + 2 br`),
    /// 2 load + 2 store AGUs, 3 FP/SIMD pipes, 5c L1D, macro-op fuses compare/ALU + conditional jump.
    pub const X86_64_ICL: Self = Self {
        decode_width: 5,
        issue_width: 5,
        port_caps: [1, 1, 2, 2, 2, 0, 3],
        l1d_load_latency: 5,
        store_to_load_fwd_latency: 5,
        mul_latency: 3,
        fp_latency: 4,
        fuses_cmp_br: true,
        fuses_adrp_add: false,
        inst_bytes_default: 4,
    };

    /// Total integer ALU ports (`INT_PURE + INT_MUL + INT_BR`).
    #[inline]
    pub const fn int_alu_ports(self) -> u8 {
        let [alu, mul, branch, ..] = self.port_caps;
        alu.saturating_add(mul).saturating_add(branch)
    }

    /// Total load-capable ports (`LOAD_ONLY + LDST_SHARED`).
    #[inline]
    pub const fn load_ports(self) -> u8 {
        let [_, _, _, load, _, shared, _] = self.port_caps;
        load.saturating_add(shared)
    }

    /// Total store-capable ports (`STORE_ONLY + LDST_SHARED`).
    #[inline]
    pub const fn store_ports(self) -> u8 {
        let [_, _, _, _, store, shared, _] = self.port_caps;
        store.saturating_add(shared)
    }

    /// Total FP/SIMD ports (`FP_SIMD`).
    #[inline]
    pub const fn fp_simd_ports(self) -> u8 {
        let [.., fp] = self.port_caps;
        fp
    }

    /// Total branch execution ports (`INT_BR`).
    #[inline]
    pub const fn branch_ports(self) -> u8 {
        let [_, _, branch, ..] = self.port_caps;
        branch
    }

    /// Bitmask of port groups whose capacity is strictly positive.
    #[inline]
    fn active_port_mask(self) -> u8 {
        self.port_caps.iter().enumerate().fold(0, |mask, (g, &cap)| {
            mask | (u8::from(cap != 0) << g)
        })
    }

    /// Maps a [`TargetModel`] to its calibrated [`FacileTarget`].
    #[inline]
    pub const fn from_target_model(model: TargetModel) -> Self {
        if model.decode_width == TargetModel::APPLE_M5.decode_width
            && model.alu_pipes == TargetModel::APPLE_M5.alu_pipes
            && model.ldst_pipes == TargetModel::APPLE_M5.ldst_pipes
            && model.fp_pipes == TargetModel::APPLE_M5.fp_pipes
            && model.page_size == TargetModel::APPLE_M5.page_size
            && !model.has_sve2
        {
            return Self::APPLE_M5;
        }
        let dec = if model.decode_width == 0 { 1 } else { model.decode_width };
        let alu = if model.alu_pipes == 0 { 1 } else { model.alu_pipes };
        let mul = if model.mul_pipes == 0 {
            1
        } else if model.mul_pipes > alu {
            alu
        } else {
            model.mul_pipes
        };
        let rem_after_mul = alu.saturating_sub(mul);
        let br = if rem_after_mul >= 2 { 2 } else { 1 };
        let pure_alu = alu.saturating_sub(mul).saturating_sub(br);
        let ldst = if model.ldst_pipes == 0 { 1 } else { model.ldst_pipes };
        let fp = if model.fp_pipes == 0 { 1 } else { model.fp_pipes };
        let load_lat = if model.load_latency == 0 { 1 } else { model.load_latency };
        let mul_lat = if model.mul_latency == 0 { 1 } else { model.mul_latency };
        let fp_lat = if model.fp_latency == 0 { 1 } else { model.fp_latency };
        Self {
            decode_width: dec,
            issue_width: dec,
            port_caps: [pure_alu, mul, br, 0, 0, ldst, fp],
            l1d_load_latency: load_lat,
            store_to_load_fwd_latency: load_lat.saturating_add(1),
            mul_latency: mul_lat,
            fp_latency: fp_lat,
            fuses_cmp_br: model.macro_fuse_cmp_br,
            fuses_adrp_add: model.macro_fuse_adrp_add,
            inst_bytes_default: 4,
        }
    }
}

// -----------------------------------------------------------------------------
// 2. Cost Vector, Bottleneck Classification, and 5-Metric Pareto Dominance
// -----------------------------------------------------------------------------

/// Binding microarchitectural throughput bottleneck in `T_loop = max(FE, Issue, Ports, RecMII)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FacileBottleneck {
    /// Front-end decode/rename width bound (`fused_uops / decode_width`).
    Frontend,
    /// Back-end dispatch/issue bandwidth bound (`issued_uops / issue_width`).
    Issue,
    /// Execution port subset pressure bound (`max_{S} uops(S) / |S|`).
    Ports,
    /// Register/flag loop-carried recurrence latency bound (`RecMII`).
    RecMii,
    /// `staticdeps` memory-carried store-to-load forwarding loop recurrence bound.
    MemoryCarried,
}

/// 5-metric analytical microarchitectural cost vector emitted by `Facile`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FacileCostVector {
    /// Steady-state loop throughput bound `T_loop = max(FE, Issue, Ports, RecMII)` in millicycles.
    pub t_loop_millicycles: u32,
    /// Intra-iteration critical-path latency `L_crit` in millicycles.
    pub l_crit_millicycles: u32,
    /// Macro-op fused µOp count.
    pub fused_uops: u32,
    /// Peak simultaneously live registers (physical GPR/FP + SSA VRegs).
    pub peak_regs: u16,
    /// Encoded machine code footprint in bytes.
    pub code_bytes: u32,
    /// Binding bottleneck determining `t_loop_millicycles`.
    pub binding_bottleneck: FacileBottleneck,
}

/// Reason a candidate transformation failed the 5-metric Pareto dominance gate.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ParetoRejectReason {
    /// Candidate increased fused µOp count.
    FusedUopsRegressed { before: u32, after: u32 },
    /// Candidate increased peak register pressure.
    PeakRegsRegressed { before: u16, after: u16 },
    /// Candidate increased encoded code size in bytes.
    CodeBytesRegressed { before: u32, after: u32 },
    /// Candidate regressed loop throughput or critical-path latency.
    TimingRegressed { before_mc: u32, after_mc: u32 },
    /// Candidate neither regressed nor strictly improved `t_loop` / `l_crit`.
    NoStrictTimingWin,
}

/// Verdict of [`pareto_strictly_better`] enforcing the 5-metric Pareto cost dominance rule.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ParetoVerdict {
    /// Strict win on `t_loop` (loops) or `l_crit` (straight-line) with zero regression on
    /// `fused_uops`, `peak_regs`, and `code_bytes`.
    StrictlyBetter,
    /// All 5 metrics are identical.
    Equal,
    /// Rejected due to a regression or lack of strict timing improvement.
    Rejected(ParetoRejectReason),
}

/// Enforces the 5-metric Pareto dominance rule:
/// - Non-regression on `fused_uops`, `peak_regs`, and `code_bytes`.
/// - Non-regression on timing (`t_loop` and `l_crit` for straight-line; `t_loop`, and `l_crit` when
///   `t_loop` ties, for loops).
/// - Strict improvement on `t_loop_millicycles` (when `is_loop`) or `l_crit_millicycles` /
///   `t_loop_millicycles` (when `!is_loop`).
#[inline]
pub const fn pareto_strictly_better(
    before: FacileCostVector,
    after: FacileCostVector,
    is_loop: bool,
) -> ParetoVerdict {
    // A failed graph bound cannot establish a strict scheduling improvement.
    if before.fused_uops == u32::MAX || after.fused_uops == u32::MAX {
        return ParetoVerdict::Rejected(ParetoRejectReason::NoStrictTimingWin);
    }
    if after.fused_uops > before.fused_uops {
        return ParetoVerdict::Rejected(ParetoRejectReason::FusedUopsRegressed {
            before: before.fused_uops,
            after: after.fused_uops,
        });
    }
    if after.peak_regs > before.peak_regs {
        return ParetoVerdict::Rejected(ParetoRejectReason::PeakRegsRegressed {
            before: before.peak_regs,
            after: after.peak_regs,
        });
    }
    if after.code_bytes > before.code_bytes {
        return ParetoVerdict::Rejected(ParetoRejectReason::CodeBytesRegressed {
            before: before.code_bytes,
            after: after.code_bytes,
        });
    }

    if is_loop {
        if after.t_loop_millicycles > before.t_loop_millicycles {
            return ParetoVerdict::Rejected(ParetoRejectReason::TimingRegressed {
                before_mc: before.t_loop_millicycles,
                after_mc: after.t_loop_millicycles,
            });
        }
        if after.t_loop_millicycles < before.t_loop_millicycles {
            return ParetoVerdict::StrictlyBetter;
        }
        if after.l_crit_millicycles > before.l_crit_millicycles {
            return ParetoVerdict::Rejected(ParetoRejectReason::TimingRegressed {
                before_mc: before.l_crit_millicycles,
                after_mc: after.l_crit_millicycles,
            });
        }
        if after.l_crit_millicycles < before.l_crit_millicycles {
            return ParetoVerdict::StrictlyBetter;
        }
    } else {
        if after.l_crit_millicycles > before.l_crit_millicycles {
            return ParetoVerdict::Rejected(ParetoRejectReason::TimingRegressed {
                before_mc: before.l_crit_millicycles,
                after_mc: after.l_crit_millicycles,
            });
        }
        if after.t_loop_millicycles > before.t_loop_millicycles {
            return ParetoVerdict::Rejected(ParetoRejectReason::TimingRegressed {
                before_mc: before.t_loop_millicycles,
                after_mc: after.t_loop_millicycles,
            });
        }
        if after.l_crit_millicycles < before.l_crit_millicycles
            || after.t_loop_millicycles < before.t_loop_millicycles
        {
            return ParetoVerdict::StrictlyBetter;
        }
    }

    if before.t_loop_millicycles == after.t_loop_millicycles
        && before.l_crit_millicycles == after.l_crit_millicycles
        && before.fused_uops == after.fused_uops
        && before.peak_regs == after.peak_regs
        && before.code_bytes == after.code_bytes
    {
        ParetoVerdict::Equal
    } else {
        ParetoVerdict::Rejected(ParetoRejectReason::NoStrictTimingWin)
    }
}

// -----------------------------------------------------------------------------
// 3. Per-Instruction Classification, Fusion, and `staticdeps` Memory Metadata
// -----------------------------------------------------------------------------

/// Operand dependencies shared by the list scheduler and the Facile cost model.
#[derive(Clone, Copy, Debug)]
pub(super) struct RegEffects {
    /// Physical GPR mask: bits `0..=30` = `X0..=X30`, bit `31` = `SP` (`XZR` sets 0).
    pub(super) phys_gpr_defs: u32,
    pub(super) phys_gpr_uses: u32,
    /// Physical SIMD/FP mask: bits `0..=31` = `V0..=V31`.
    pub(super) phys_fp_defs: u32,
    pub(super) phys_fp_uses: u32,
    /// Virtual register defs (`VReg.0`), max 3 (e.g. `Ldp` with writeback).
    vreg_defs: [u32; 3],
    vreg_def_len: u8,
    /// Virtual register uses (`VReg.0`), max 4.
    vreg_uses: [u32; 4],
    vreg_use_len: u8,
    pub(super) writes_flags: bool,
    pub(super) reads_flags: bool,
}

impl RegEffects {
    pub(super) const EMPTY: Self = Self {
        phys_gpr_defs: 0,
        phys_gpr_uses: 0,
        phys_fp_defs: 0,
        phys_fp_uses: 0,
        vreg_defs: [0; 3],
        vreg_def_len: 0,
        vreg_uses: [0; 4],
        vreg_use_len: 0,
        writes_flags: false,
        reads_flags: false,
    };

    #[inline]
    fn add_reg(reg: MReg, gpr: &mut u32, fp: &mut u32, flags: &mut bool, ids: &mut [u32], len: &mut u8) {
        match reg {
            MReg::P(PReg::Gpr(r)) if r <= 30 => *gpr |= 1u32 << r,
            MReg::P(PReg::Sp) => *gpr |= 1u32 << 31,
            MReg::P(PReg::V(r)) if r <= 31 => *fp |= 1u32 << r,
            MReg::P(PReg::Nzcv) => *flags = true,
            MReg::P(PReg::Gpr(_) | PReg::V(_) | PReg::Xzr) => {}
            MReg::V(v) => {
                let n = usize::from(*len);
                if ids.get(..n).unwrap_or(&[]).contains(&v.0) {
                    return;
                }
                if let Some(slot) = ids.get_mut(n) {
                    *slot = v.0;
                    *len = (*len).saturating_add(1);
                }
            }
        }
    }

    #[inline]
    fn add_def(&mut self, reg: MReg) {
        Self::add_reg(
            reg, &mut self.phys_gpr_defs, &mut self.phys_fp_defs, &mut self.writes_flags,
            &mut self.vreg_defs, &mut self.vreg_def_len,
        );
    }

    #[inline]
    pub(super) fn add_use(&mut self, reg: MReg) {
        Self::add_reg(
            reg, &mut self.phys_gpr_uses, &mut self.phys_fp_uses, &mut self.reads_flags,
            &mut self.vreg_uses, &mut self.vreg_use_len,
        );
    }

    #[inline]
    pub(super) fn vreg_defs_slice(&self) -> &[u32] {
        self.vreg_defs.get(..usize::from(self.vreg_def_len)).unwrap_or(&[])
    }

    #[inline]
    pub(super) fn vreg_uses_slice(&self) -> &[u32] {
        self.vreg_uses.get(..usize::from(self.vreg_use_len)).unwrap_or(&[])
    }

    #[inline]
    fn add_addr(&mut self, addr: AddrMode) {
        match addr {
            AddrMode::BaseOff { base, .. } => {
                self.add_use(base);
            }
            AddrMode::ScaledIdx { base, idx, .. } | AddrMode::UxtwIdx { base, idx, .. } => {
                self.add_use(base);
                self.add_use(idx);
            }
            AddrMode::PostIdx { base, .. } | AddrMode::PreIdx { base, .. } => {
                self.add_use(base);
                self.add_def(base);
            }
        }
    }
}

/// Decoded operation and address facts. Each consumer assigns its own costs and resources.
#[derive(Clone, Copy)]
pub(super) enum OpClass {
    Alu,
    MovImm { imm: u64, wide: bool },
    Step { reg: MReg, delta: i32 },
    Mul,
    Div,
    Branch,
    Load { addr: AddrMode, bytes: u32 },
    Store { addr: AddrMode, bytes: u32 },
    LoadPair { base: MReg, off: i16, post_idx: bool, pre_idx: bool, bytes: u32 },
    StorePair { base: MReg, off: i16, post_idx: bool, pre_idx: bool, bytes: u32 },
    Fp,
    FpExtended,
    FpDivSqrt,
    Prefetch,
    Crc,
    AtomicLoad { base: MReg, bytes: u32 },
    ReleaseStore { base: MReg, bytes: u32 },
    ExclusiveStore { base: MReg, bytes: u32 },
    AtomicRmw { base: MReg, bytes: u32 },
    RawBarrier,
    Nop,
    ParallelCopy,
}

pub(super) fn classify_op(op: MOp, vflag_def: u32, vflag_use: u32, info: &mut RegEffects) -> OpClass {
    info.writes_flags = op.writes_flags() || vflag_def != NO_VFLAG;
    info.reads_flags = op.reads_flags() || vflag_use != NO_VFLAG;
    match op {
        MOp::MovImm { dst, imm, wide } => {
            info.add_def(dst);
            OpClass::MovImm { imm, wide }
        }
        MOp::Adrp { dst } | MOp::AdrTable { dst, .. } => {
            info.add_def(dst);
            OpClass::Alu
        }
        MOp::AddImm { dst, rn, imm12, shift12, .. }
        | MOp::SubImm { dst, rn, imm12, shift12, .. } => {
            info.add_def(dst);
            info.add_use(rn);
            if dst == rn {
                let delta = if shift12 { i32::from(imm12) << 12 } else { i32::from(imm12) };
                let delta = if matches!(op, MOp::SubImm { .. }) { delta.saturating_neg() } else { delta };
                OpClass::Step { reg: dst, delta }
            } else {
                OpClass::Alu
            }
        }
        MOp::Mov { dst, src: rn, .. }
        | MOp::MovSp { dst, src: rn }
        | MOp::LogicalImm { dst, rn, .. }
        | MOp::Ubfm { dst, rn, .. }
        | MOp::Sbfm { dst, rn, .. }
        | MOp::Rbit { dst, rn, .. }
        | MOp::Clz { dst, rn, .. }
        | MOp::Rev { dst, rn, .. }
        | MOp::AddLo12 { dst, rn }
        | MOp::Mvn { dst, rm: rn, .. } => {
            info.add_def(dst);
            info.add_use(rn);
            OpClass::Alu
        }
        MOp::Bfxil { dst, rn, .. } => {
            // `bfxil` preserves unmodified bits of `dst`, so it both reads and writes `dst`.
            info.add_use(dst);
            info.add_use(rn);
            info.add_def(dst);
            OpClass::Alu
        }
        MOp::AddReg { dst, rn, rm, .. }
        | MOp::SubReg { dst, rn, rm, .. }
        | MOp::AddExt { dst, rn, rm, .. }
        | MOp::SubExt { dst, rn, rm, .. }
        | MOp::LogicalReg { dst, rn, rm, .. }
        | MOp::ShiftVar { dst, rn, rm, .. }
        | MOp::Extr { dst, rn, rm, .. }
        | MOp::Umin { dst, rn, rm, .. }
        | MOp::Umax { dst, rn, rm, .. }
        | MOp::Smin { dst, rn, rm, .. }
        | MOp::Smax { dst, rn, rm, .. }
        | MOp::Csel { dst, rn, rm, .. }
        | MOp::Csinc { dst, rn, rm, .. }
        | MOp::Csinv { dst, rn, rm, .. }
        | MOp::Csneg { dst, rn, rm, .. }
        | MOp::CarryAddSub { dst, rn, rm, .. } => {
            info.add_def(dst);
            info.add_use(rn);
            info.add_use(rm);
            OpClass::Alu
        }
        MOp::Mul { dst, rn, rm, .. }
        | MOp::Umulh { dst, rn, rm }
        | MOp::Smulh { dst, rn, rm } => {
            info.add_def(dst);
            info.add_use(rn);
            info.add_use(rm);
            OpClass::Mul
        }
        MOp::Madd { dst, rn, rm, ra, .. } | MOp::Msub { dst, rn, rm, ra, .. } => {
            info.add_def(dst);
            info.add_use(rn);
            info.add_use(rm);
            info.add_use(ra);
            OpClass::Mul
        }
        MOp::Udiv { dst, rn, rm, .. } | MOp::Sdiv { dst, rn, rm, .. } => {
            info.add_def(dst);
            info.add_use(rn);
            info.add_use(rm);
            OpClass::Div
        }
        MOp::CmpImm { rn: reg, .. }
        | MOp::TstImm { rn: reg, .. }
        | MOp::CcmpImm { rn: reg, .. } => {
            info.add_use(reg);
            OpClass::Alu
        }
        MOp::Blr { target: reg }
        | MOp::Br { target: reg }
        | MOp::Cbz { rt: reg, .. }
        | MOp::Cbnz { rt: reg, .. }
        | MOp::Tbz { rt: reg, .. }
        | MOp::Tbnz { rt: reg, .. } => {
            info.add_use(reg);
            OpClass::Branch
        }
        MOp::CmpReg { rn, rm, .. } | MOp::TstReg { rn, rm, .. } | MOp::CcmpReg { rn, rm, .. } => {
            info.add_use(rn);
            info.add_use(rm);
            OpClass::Alu
        }
        MOp::Ldr { dst, addr, size, .. } => {
            info.add_addr(addr);
            info.add_def(dst);
            OpClass::Load { addr, bytes: size.byte_size() }
        }
        MOp::Str { src, addr, size } => {
            info.add_use(src);
            info.add_addr(addr);
            OpClass::Store { addr, bytes: size.byte_size() }
        }
        MOp::Ldp { dst0, dst1, base, off, size, post_idx, pre_idx } => {
            info.add_use(base);
            info.add_def(dst0);
            info.add_def(dst1);
            if post_idx || pre_idx {
                info.add_def(base);
            }
            OpClass::LoadPair {
                base, off, post_idx, pre_idx, bytes: size.byte_size().saturating_mul(2),
            }
        }
        MOp::Stp { src0, src1, base, off, size, post_idx, pre_idx } => {
            info.add_use(src0);
            info.add_use(src1);
            info.add_use(base);
            if post_idx || pre_idx {
                info.add_def(base);
            }
            OpClass::StorePair {
                base, off, post_idx, pre_idx, bytes: size.byte_size().saturating_mul(2),
            }
        }
        MOp::FpAlu { op: fp_op, dst, rn, rm, ra, .. } => {
            info.add_def(dst);
            info.add_use(rn);
            if let Some(m) = rm {
                info.add_use(m);
            }
            if let Some(a) = ra {
                info.add_use(a);
            }
            if matches!(fp_op, FpAluOp::Div | FpAluOp::Sqrt) {
                OpClass::FpDivSqrt
            } else if matches!(fp_op, FpAluOp::Madd | FpAluOp::Msub) {
                OpClass::FpExtended
            } else {
                OpClass::Fp
            }
        }
        MOp::FpCmp { rn, rm, .. } => {
            info.add_use(rn);
            info.add_use(rm);
            OpClass::Fp
        }
        MOp::Fcsel { dst, rn, rm, .. } => {
            info.add_def(dst);
            info.add_use(rn);
            info.add_use(rm);
            OpClass::Fp
        }
        MOp::VecAlu { op: vec_op, dst, rn, rm, .. } => {
            if !matches!(vec_op, VecAluOp::Zero | VecAluOp::MoviImm { .. }) {
                info.add_use(rn);
            }
            if let Some(m) = rm {
                info.add_use(m);
            }
            if vec_op.is_rmw() {
                info.add_use(dst);
            }
            info.add_def(dst);
            if matches!(
                vec_op,
                VecAluOp::Mul
                    | VecAluOp::Mla
                    | VecAluOp::Mls
                    | VecAluOp::Fmul
                    | VecAluOp::Fmla
                    | VecAluOp::Fmls
                    | VecAluOp::Sdot
                    | VecAluOp::Udot
                    | VecAluOp::Mull { .. }
            ) {
                OpClass::FpExtended
            } else {
                OpClass::Fp
            }
        }
        MOp::RawWord { defs_gpr, uses_gpr, defs_fp, uses_fp, is_mem_barrier, .. } => {
            info.phys_gpr_defs = defs_gpr;
            info.phys_gpr_uses = uses_gpr;
            info.phys_fp_defs = defs_fp;
            info.phys_fp_uses = uses_fp;
            if is_mem_barrier { OpClass::RawBarrier } else { OpClass::Alu }
        }
        MOp::Prfm { base, .. } => {
            info.add_use(base);
            OpClass::Prefetch
        }
        MOp::Crc32 { dst, rn, rm, .. } => {
            info.add_def(dst);
            info.add_use(rn);
            info.add_use(rm);
            OpClass::Crc
        }
        MOp::Sha256H { dst, rn, rm }
        | MOp::Sha256H2 { dst, rn, rm }
        | MOp::Sha256Su1 { dst, rn, rm } => {
            info.add_use(dst);
            info.add_use(rn);
            info.add_use(rm);
            info.add_def(dst);
            OpClass::FpExtended
        }
        MOp::Sha256Su0 { dst, rn } => {
            info.add_use(dst);
            info.add_use(rn);
            info.add_def(dst);
            OpClass::Fp
        }
        MOp::Ldar { dst, base, size } | MOp::Ldxr { dst, base, size, .. } => {
            info.add_def(dst);
            info.add_use(base);
            OpClass::AtomicLoad { base, bytes: size.byte_size() }
        }
        MOp::Stlr { src, base, size } => {
            info.add_use(src);
            info.add_use(base);
            OpClass::ReleaseStore { base, bytes: size.byte_size() }
        }
        MOp::LseRmw { dst, val, base, size, .. } => {
            info.add_def(dst);
            info.add_use(val);
            info.add_use(base);
            OpClass::AtomicRmw { base, bytes: size.byte_size() }
        }
        MOp::LseCas { dst_expected, new_val, base, size, .. } => {
            info.add_use(dst_expected);
            info.add_use(new_val);
            info.add_use(base);
            info.add_def(dst_expected);
            OpClass::AtomicRmw { base, bytes: size.byte_size() }
        }
        MOp::Stxr { status, src, base, size, .. } => {
            info.add_use(src);
            info.add_use(base);
            info.add_def(status);
            OpClass::ExclusiveStore { base, bytes: size.byte_size() }
        }
        MOp::Bl | MOp::BExt | MOp::B { .. } | MOp::BCond { .. } | MOp::Ret
        | MOp::Brk { .. } | MOp::Udf => OpClass::Branch,
        MOp::Nop => OpClass::Nop,
        MOp::ParallelCopy { .. } => OpClass::ParallelCopy,
    }
}

/// Returns `true` if instruction `op` is a conditional flag-reading branch (`b.cc`, not `al`/`nv`).
#[inline]
pub(super) fn is_flag_cond_branch(op: &MOp) -> bool {
    matches!(*op, MOp::BCond { cond, .. } if !matches!(cond, MCond::Al | MCond::Nv))
}

/// Returns `true` if `op` macro-op fuses with an immediately following `BCond` on Apple Silicon
/// and Arm Neoverse V3 (`cmp`/`tst`/`adds`/`subs`/`ands`).
#[inline]
pub(super) fn is_cmp_br_fusible(op: &MOp) -> bool {
    matches!(
        *op,
        MOp::CmpImm { .. }
            | MOp::CmpReg { .. }
            | MOp::TstImm { .. }
            | MOp::TstReg { .. }
            | MOp::AddImm { sets_flags: true, .. }
            | MOp::SubImm { sets_flags: true, .. }
            | MOp::AddReg { sets_flags: true, .. }
            | MOp::SubReg { sets_flags: true, .. }
            | MOp::LogicalImm { kind: LogicalKind::Ands, .. }
            | MOp::LogicalReg { kind: LogicalKind::Ands, .. }
    )
}

/// Returns the tested register if `op` is `Cbz` or `Cbnz`.
#[inline]
pub(super) fn cbz_tested_reg(op: &MOp) -> Option<MReg> {
    if let MOp::Cbz { rt, .. } | MOp::Cbnz { rt, .. } = *op {
        Some(rt)
    } else {
        None
    }
}

/// Returns `true` if `op` (`and` or `ubfm`) macro-op fuses with an adjacent `Cbz`/`Cbnz` testing `rt`.
#[inline]
pub(super) fn is_cbz_fusible(op: &MOp, rt: MReg) -> bool {
    matches!(
        *op,
        MOp::LogicalReg { dst, kind: LogicalKind::And, .. } | MOp::Ubfm { dst, .. } if dst == rt
    )
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct MemAccess {
    is_load: bool,
    is_store: bool,
    base: Option<MReg>,
    off: Option<i32>,
    bytes: u32,
}

impl MemAccess {
    const NONE: Self = Self {
        is_load: false,
        is_store: false,
        base: None,
        off: None,
        bytes: 0,
    };
}

#[derive(Clone, Copy, Debug)]
struct FacileOpInfo {
    regs: RegEffects,
    decode_uops: u8,
    issue_uops: u8,
    port_uops: u8,
    port_mask: u8,
    lat: u8,
    code_bytes: u8,
    mem: MemAccess,
    /// Constant self-update stride `(reg, delta)` for simple pointer IVs (`add r, r, #c`, post-idx).
    stride_update: Option<(MReg, i32)>,
}

impl FacileOpInfo {
    const EMPTY: Self = Self {
        regs: RegEffects::EMPTY,
        decode_uops: 0,
        issue_uops: 0,
        port_uops: 0,
        port_mask: 0,
        lat: 0,
        code_bytes: 0,
        mem: MemAccess::NONE,
        stride_update: None,
    };

    fn set_addr(&mut self, addr: AddrMode, bytes: u32, is_load: bool) {
        let (base, off) = match addr {
            AddrMode::BaseOff { base, off } => (base, Some(off)),
            AddrMode::ScaledIdx { base, .. } | AddrMode::UxtwIdx { base, .. } => (base, None),
            AddrMode::PostIdx { base, off } => {
                self.stride_update = Some((base, i32::from(off)));
                (base, Some(0))
            }
            AddrMode::PreIdx { base, off } => {
                self.stride_update = Some((base, i32::from(off)));
                (base, Some(i32::from(off)))
            }
        };
        self.mem = MemAccess { is_load, is_store: !is_load, base: Some(base), off, bytes };
    }
}

#[inline]
pub(super) fn is_adrp_add_pair(first: &MOp, second: &MOp) -> bool {
    let MOp::Adrp { dst } = *first else {
        return false;
    };
    matches!(*second, MOp::AddLo12 { rn, .. } if rn == dst)
}

#[inline]
pub(super) fn is_adrp_ldr_pair(first: &MOp, second: &MOp) -> bool {
    let MOp::Adrp { dst } = *first else {
        return false;
    };
    matches!(*second, MOp::Ldr { addr: AddrMode::BaseOff { base, .. }, .. } if base == dst)
}

#[inline]
fn is_cbz_pair(first: &MOp, second: &MOp) -> bool {
    cbz_tested_reg(second).is_some_and(|rt| is_cbz_fusible(first, rt))
}

#[inline]
fn mov_imm_words(imm: u64, wide: bool) -> u8 {
    let v = if wide { imm } else { imm & 0xffff_ffff };
    if v == 0 || (!v) == 0 || (!wide && (!v & 0xffff_ffff) == 0) {
        return 1;
    }
    let chunks = if wide { 4u32 } else { 2u32 };
    let mut non_zero = 0u8;
    let mut non_ones = 0u8;
    for hw in 0..chunks {
        let part = (v >> (hw * 16)) & 0xffff;
        if part != 0 {
            non_zero = non_zero.saturating_add(1);
        }
        if part != 0xffff {
            non_ones = non_ones.saturating_add(1);
        }
    }
    non_zero.min(non_ones).max(1)
}

#[inline]
fn clamp_port_mask(desired: u8, active: u8) -> u8 {
    let m = desired & active;
    if m != 0 {
        m
    } else if active != 0 {
        1u8 << active.trailing_zeros()
    } else {
        0
    }
}

fn classify_facile_op(
    op: MOp,
    flags: MInstFlags,
    vflag_def: u32,
    vflag_use: u32,
    target: FacileTarget,
) -> FacileOpInfo {
    let active = target.active_port_mask();
    let inst_b = target.inst_bytes_default.max(1);
    let load_lat = target.l1d_load_latency.max(1);
    let mul_lat = target.mul_latency.max(1);
    let fp_lat = target.fp_latency.max(1);

    let mut info = FacileOpInfo {
        decode_uops: 1,
        issue_uops: 1,
        port_uops: 1,
        code_bytes: inst_b,
        ..FacileOpInfo::EMPTY
    };

    let class = classify_op(op, vflag_def, vflag_use, &mut info.regs);
    let (ports, lat) = match class {
        OpClass::Alu | OpClass::RawBarrier => (PORT_MASK_INT_ALU, 1),
        OpClass::ParallelCopy | OpClass::Nop => {
            if matches!(class, OpClass::ParallelCopy) {
                info.decode_uops = 0;
                info.code_bytes = 0;
            }
            info.issue_uops = 0;
            info.port_uops = 0;
            (0, 0)
        }
        OpClass::MovImm { imm, wide } => {
            let w = mov_imm_words(imm, wide);
            info.decode_uops = w;
            info.issue_uops = w;
            info.port_uops = w;
            info.code_bytes = inst_b.saturating_mul(w);
            (PORT_MASK_INT_ALU, 1)
        }
        OpClass::Step { reg, delta } => {
            // A W-register write clears the high half of its X register.
            if matches!(op, MOp::AddImm { wide: true, .. } | MOp::SubImm { wide: true, .. }) {
                info.stride_update = Some((reg, delta));
            }
            (PORT_MASK_INT_ALU, 1)
        }
        OpClass::Mul => (PORT_INT_MUL, mul_lat),
        OpClass::Div => (PORT_INT_MUL, mul_lat.saturating_mul(3)),
        OpClass::Branch => (PORT_INT_BR, 1),
        OpClass::Load { addr, bytes } => {
            info.set_addr(addr, bytes, true);
            (PORT_MASK_LOAD, load_lat)
        }
        OpClass::Store { addr, bytes } => {
            info.set_addr(addr, bytes, false);
            (PORT_MASK_STORE, 1)
        }
        OpClass::LoadPair { base, off, post_idx, pre_idx, bytes }
        | OpClass::StorePair { base, off, post_idx, pre_idx, bytes } => {
            let is_load = matches!(class, OpClass::LoadPair { .. });
            let eff_off = if post_idx { 0 } else { i32::from(off) };
            if post_idx || pre_idx {
                info.stride_update = Some((base, i32::from(off)));
            }
            info.mem = MemAccess {
                is_load, is_store: !is_load, base: Some(base), off: Some(eff_off), bytes,
            };
            let ops = if bytes >= 32 { 2 } else { 1 };
            info.issue_uops = ops;
            info.port_uops = ops;
            if is_load { (PORT_MASK_LOAD, load_lat) } else { (PORT_MASK_STORE, 1) }
        }
        OpClass::Fp => (PORT_FP_SIMD, fp_lat),
        OpClass::FpExtended => (PORT_FP_SIMD, fp_lat.saturating_add(1)),
        OpClass::FpDivSqrt => (PORT_FP_SIMD, fp_lat.saturating_mul(3)),
        OpClass::Prefetch => (PORT_MASK_LOAD, 1),
        OpClass::Crc => (PORT_INT_MUL, 2),
        OpClass::AtomicLoad { base, bytes } => {
            info.set_addr(AddrMode::BaseOff { base, off: 0 }, bytes, true);
            (PORT_MASK_LOAD, load_lat.saturating_add(1))
        }
        OpClass::ReleaseStore { base, bytes } | OpClass::ExclusiveStore { base, bytes } => {
            info.set_addr(AddrMode::BaseOff { base, off: 0 }, bytes, false);
            let lat = if matches!(class, OpClass::ExclusiveStore { .. }) { load_lat } else { 1 };
            (PORT_MASK_STORE, lat)
        }
        OpClass::AtomicRmw { base, bytes } => {
            info.mem = MemAccess {
                is_load: true, is_store: true, base: Some(base), off: Some(0), bytes,
            };
            (PORT_MASK_MEM, load_lat.saturating_add(2))
        }
    };
    info.port_mask = if ports == 0 { 0 } else { clamp_port_mask(ports, active) };
    info.lat = lat;

    if flags.contains(MInstFlags::MEM_WRITE) && !info.mem.is_store {
        info.mem.is_store = true;
    }
    if flags.contains(MInstFlags::MEM_READ) && !info.mem.is_load {
        info.mem.is_load = true;
    }

    info
}

#[inline]
fn intervals_overlap(off_a: i64, bytes_a: u32, off_b: i64, bytes_b: u32) -> bool {
    let end_a = off_a.saturating_add(i64::from(bytes_a.max(1)));
    let end_b = off_b.saturating_add(i64::from(bytes_b.max(1)));
    off_a < end_b && off_b < end_a
}

/// Walk backwards from the load. Offsets are relative to the base *before*
/// each instruction, so include the store's writeback but not the load's.
fn base_delta(ci: FacileOpInfo, base: MReg, delta: i64) -> Option<i64> {
    if let Some((reg, step)) = ci.stride_update {
        if reg == base {
            return delta.checked_add(i64::from(step));
        }
    }
    let written = match base {
        MReg::P(PReg::Gpr(r)) => r > 30 || ci.regs.phys_gpr_defs & (1u32 << r) != 0,
        MReg::P(PReg::Sp) => ci.regs.phys_gpr_defs & (1u32 << 31) != 0,
        MReg::P(PReg::V(_) | PReg::Nzcv | PReg::Xzr) => true,
        MReg::V(v) => ci.regs.vreg_defs_slice().contains(&v.0),
    };
    if written { None } else { Some(delta) }
}

// -----------------------------------------------------------------------------
// 4. Hall Subset Port Bound, Peak Register Pressure, and Exact Karp RecMII
// -----------------------------------------------------------------------------

/// Exact Hall subset port-pressure bound `max_{S != ∅} uops(S) / |S|` via 7-bit SOS DP.
fn compute_hall_ports_mc(uops_by_mask: &[u32; NUM_PORT_SUBSETS], target: FacileTarget) -> u32 {
    let mut sos = *uops_by_mask;
    for bit in 0..NUM_PORT_GROUPS {
        let step = 1usize << bit;
        for group in sos.chunks_exact_mut(2 * step) {
            let (lower, upper) = group.split_at_mut(step);
            for (dst, &src) in upper.iter_mut().zip(lower.iter()) {
                *dst = dst.saturating_add(src);
            }
        }
    }

    let mut max_mc = 0u32;
    for (s, &uops) in sos.iter().enumerate().skip(1) {
        if uops == 0 {
            continue;
        }
        let mut cap = 0u32;
        for (g, &port_cap) in target.port_caps.iter().enumerate() {
            if (s & (1usize << g)) != 0 {
                cap = cap.saturating_add(u32::from(port_cap));
            }
        }
        if cap > 0 {
            let mc = div_ceil_mc(uops, cap);
            if mc > max_mc {
                max_mc = mc;
            }
        }
    }
    max_mc
}

/// Backward liveness sweep over `infos[0..n]` computing peak simultaneously live registers
/// (physical GPRs `X0..=X30` + physical FP/SIMD `V0..=V31` + distinct SSA `VReg`s).
fn compute_peak_regs(
    infos: &[FacileOpInfo],
    n: usize,
    is_loop: bool,
    virtual_pressure: &[u32; FACILE_MAX_INSTS],
) -> u16 {
    if n == 0 {
        return 0;
    }

    // Seed live-out with registers defined without a subsequent intra-slice consumer (and for loops,
    // upward-exposed registers that remain live across the backedge).
    let mut upward_gpr = 0u32;
    let mut upward_fp = 0u32;
    let mut seen_def_gpr = 0u32;
    let mut seen_def_fp = 0u32;
    let mut unconsumed_gpr = 0u32;
    let mut unconsumed_fp = 0u32;

    for ci in infos.iter().take(n) {
        let ug = ci.regs.phys_gpr_uses & 0x7fff_ffff;
        let uf = ci.regs.phys_fp_uses;
        upward_gpr |= ug & !seen_def_gpr;
        upward_fp |= uf & !seen_def_fp;

        unconsumed_gpr &= !ug;
        unconsumed_fp &= !uf;

        let dg = ci.regs.phys_gpr_defs & 0x7fff_ffff;
        let df = ci.regs.phys_fp_defs;
        seen_def_gpr |= dg;
        seen_def_fp |= df;
        unconsumed_gpr |= dg;
        unconsumed_fp |= df;
    }

    let mut live_gpr = unconsumed_gpr | if is_loop { upward_gpr } else { 0 };
    let mut live_fp = unconsumed_fp | if is_loop { upward_fp } else { 0 };

    // Each instruction's simultaneous set also covers its live-in and live-out.
    let mut peak = 0u32;
    for (ci, &pressure) in infos.iter().zip(virtual_pressure).take(n).rev() {
        let dg = ci.regs.phys_gpr_defs & 0x7fff_ffff;
        let df = ci.regs.phys_fp_defs;
        let ug = ci.regs.phys_gpr_uses & 0x7fff_ffff;
        let uf = ci.regs.phys_fp_uses;

        // Simultaneous live set while executing `i` (inputs read while outputs written).
        let during = (live_gpr | dg | ug)
            .count_ones()
            .saturating_add((live_fp | df | uf).count_ones())
            .saturating_add(pressure);
        if during > peak {
            peak = during;
        }

        live_gpr = (live_gpr & !dg) | ug;
        live_fp = (live_fp & !df) | uf;
    }

    u16_of(peak)
}

/// Exact Karp maximum cycle mean (in millicycles) on a small directed graph `adj[0..m][0..m]`
/// where every edge has loop distance `d = 1` and non-negative integer latency (`-1` = no edge).
fn karp_max_cycle_mean_mc(adj: &[[i32; MAX_REC_NODES]; MAX_REC_NODES], m: usize) -> Option<u32> {
    if m == 0 {
        return Some(0);
    }
    const NEG_INF: i32 = i32::MIN / 4;
    let mut dp = [[NEG_INF; MAX_REC_NODES]; MAX_REC_NODES + 1];
    dp.first_mut()?.get_mut(..m)?.fill(0);
    for k in 0..m {
        let (past, future) = dp.split_at_mut_checked(k + 1)?;
        let next = future.first_mut()?;
        for (&cur, row) in past.last()?.iter().zip(adj).take(m) {
            if cur <= NEG_INF / 2 {
                continue;
            }
            for (best, &w) in next.iter_mut().zip(row).take(m) {
                if w >= 0 {
                    *best = (*best).max(cur.saturating_add(w));
                }
            }
        }
    }

    let mut best_mc = 0u32;
    for (v, &fm) in dp.get(m)?.iter().enumerate().take(m) {
        if fm <= NEG_INF / 2 {
            continue;
        }
        let mut min_ratio_mc = u32::MAX;
        let mut saw_any = false;
        for (k, dp_row) in dp.iter().enumerate().take(m) {
            let fk = *dp_row.get(v)?;
            if fk <= NEG_INF / 2 {
                continue;
            }
            saw_any = true;
            let diff = fm.saturating_sub(fk);
            let ratio_mc = if diff <= 0 {
                0
            } else {
                let num = u64::from(diff.unsigned_abs()).saturating_mul(1000);
                let Ok(den) = u64::try_from(m - k) else { return None };
                u32::try_from(num / den + u64::from(num % den != 0)).unwrap_or(u32::MAX)
            };
            if ratio_mc < min_ratio_mc {
                min_ratio_mc = ratio_mc;
            }
        }
        if saw_any && min_ratio_mc > best_mc {
            best_mc = min_ratio_mc;
        }
    }
    Some(best_mc)
}

fn copy_operands<'a>(func: &'a MFunc<'_>, op: MOp) -> &'a [(MReg, MReg)] {
    if let MOp::ParallelCopy { start, len } = op {
        let start = to_idx_u32(start);
        let end = start.saturating_add(usize::from(len)).min(func.copy_pairs.len());
        return func.copy_pairs.get(start..end).unwrap_or(&[]);
    }
    &[]
}

fn analyze_indexed_ops(
    func: &MFunc<'_>,
    inst_indices: &[usize],
    is_loop: bool,
    target: FacileTarget,
) -> FacileCostVector {
    BrandedAlloc::scope(func.allocator(), |alloc| {
        analyze_graph(func, inst_indices, is_loop, target, alloc)
    }).unwrap_or(FacileCostVector {
        // Reserve saturated costs for an inconsistent internal graph. The
        // Pareto gate rejects this value for either side of a comparison.
        t_loop_millicycles: u32::MAX,
        l_crit_millicycles: u32::MAX,
        fused_uops: u32::MAX,
        peak_regs: u16::MAX,
        code_bytes: u32::MAX,
        binding_bottleneck: FacileBottleneck::Frontend,
    })
}

fn analyze_graph(
    func: &MFunc<'_>,
    inst_indices: &[usize],
    is_loop: bool,
    target: FacileTarget,
    alloc: &BrandedAlloc<'_, Alloc<'_>>,
) -> Option<FacileCostVector> {
    let n = inst_indices.len().min(FACILE_MAX_INSTS);
    if n == 0 {
        return Some(FacileCostVector {
            t_loop_millicycles: 0,
            l_crit_millicycles: 0,
            fused_uops: 0,
            peak_regs: 0,
            code_bytes: 0,
            binding_bottleneck: FacileBottleneck::Frontend,
        });
    }

    let active_ports = target.active_port_mask();
    let mut ops = [MOp::Nop; FACILE_MAX_INSTS];
    let mut infos = [FacileOpInfo::EMPTY; FACILE_MAX_INSTS];

    for (i, &g_idx) in inst_indices.iter().enumerate().take(n) {
        let op = func.ops.get(g_idx).copied()?;
        let flags = func.flags.get(g_idx).copied().unwrap_or(MInstFlags::NONE);
        let vdef = func.vflag_def.get(g_idx).copied().unwrap_or(NO_VFLAG);
        let vuse = func.vflag_use.get(g_idx).copied().unwrap_or(NO_VFLAG);
        *ops.get_mut(i)? = op;
        *infos.get_mut(i)? = classify_facile_op(op, flags, vdef, vuse, target);
    }

    // 1. Apply exact target macro-op fusion across adjacent instruction pairs.
    let mut fused_zero_edge = [false; FACILE_MAX_INSTS];
    let mut i = 0usize;
    while i + 1 < n {
        let a = ops.get(i).copied()?;
        let b = ops.get(i + 1).copied()?;
        let branch = target.fuses_cmp_br
            && ((is_cmp_br_fusible(&a) && is_flag_cond_branch(&b)) || is_cbz_pair(&a, &b));
        if branch || (target.fuses_adrp_add && is_adrp_add_pair(&a, &b)) {
            if branch {
                infos.get_mut(i)?.port_mask = clamp_port_mask(PORT_INT_BR, active_ports);
            }
            let second = infos.get_mut(i + 1)?;
            second.decode_uops = 0;
            second.issue_uops = 0;
            second.port_uops = 0;
            second.port_mask = 0;
            second.lat = 0;
        } else if target.fuses_adrp_add && is_adrp_ldr_pair(&a, &b) {
            let first = infos.get_mut(i)?;
            first.port_uops = 0;
            first.port_mask = 0;
            infos.get_mut(i + 1)?.decode_uops = 0;
        } else {
            i += 1;
            continue;
        }
        *fused_zero_edge.get_mut(i + 1)? = true;
        i += 2;
    }

    // 2. Accumulate frontend, issue, code bytes, and Hall port-mask histograms.
    let mut fused_uops = 0u32;
    let mut issued_uops = 0u32;
    let mut code_bytes = 0u32;
    let mut uops_by_mask = [0u32; NUM_PORT_SUBSETS];

    for ci in infos.iter().take(n) {
        fused_uops = fused_uops.saturating_add(u32::from(ci.decode_uops));
        issued_uops = issued_uops.saturating_add(u32::from(ci.issue_uops));
        code_bytes = code_bytes.saturating_add(u32::from(ci.code_bytes));
        if ci.port_uops > 0 && ci.port_mask != 0 {
            let m = usize::from(ci.port_mask) & (NUM_PORT_SUBSETS - 1);
            let bucket = uops_by_mask.get_mut(m)?;
            *bucket = bucket.saturating_add(u32::from(ci.port_uops));
        }
    }

    let fe_mc = div_ceil_mc(fused_uops, u32::from(target.decode_width.max(1)));
    let issue_mc = div_ceil_mc(issued_uops, u32::from(target.issue_width.max(1)));
    let ports_mc = compute_hall_ports_mc(&uops_by_mask, target);

    // 3. Build intra-iteration (`d = 0`) register RAW and `staticdeps` store->load forwarding DAGs.
    let mut d0_reg_succs = [0u128; FACILE_MAX_INSTS];
    let mut d0_mem_succs = [0u128; FACILE_MAX_INSTS];
    let mut d1_mem_succs = [0u128; FACILE_MAX_INSTS];
    let mut last_gpr_def = [None::<usize>; 32];
    let mut last_fp_def = [None::<usize>; 32];
    let mut last_flag_def: Option<usize> = None;

    // Parallel copies bypass the four-use/three-def RegEffects limit. Size
    // the sweep for both operands of every pair, including repeated sources.
    let capacity = infos.get(..n)?.iter().zip(ops.get(..n)?).map(|(ci, &op)| {
        ci.regs.vreg_uses_slice().len() + ci.regs.vreg_defs_slice().len()
            + 2 * copy_operands(func, op).len()
    }).sum::<usize>();
    let mut stack_events = [(0u32, 0u8, false); 7 * FACILE_MAX_INSTS];
    let overflow_len = if capacity > stack_events.len() { capacity } else { 0 };
    let mut overflow = LinearGuard::new(
        BrandedVec::from_elem_in(alloc, (0u32, 0u8, false), overflow_len),
        |v| v.free(alloc),
    );
    let events = if overflow_len == 0 {
        stack_events.get_mut(..capacity)?
    } else {
        overflow.as_mut_slice()
    };
    let mut count = 0usize;
    for (i, ci) in infos.iter_mut().take(n).enumerate() {
        let Ok(pos) = u8::try_from(i) else { return None }; // At most 128 instructions per window.
        for &id in ci.regs.vreg_uses_slice() {
            *events.get_mut(count)? = (id, pos, false);
            count += 1;
        }
        for &id in ci.regs.vreg_defs_slice() {
            *events.get_mut(count)? = (id, pos, true);
            count += 1;
        }
        for &(dst, src) in copy_operands(func, ops.get(i).copied()?) {
            for (reg, def) in [(src, false), (dst, true)] {
                let (gpr, fp) = if def {
                    (&mut ci.regs.phys_gpr_defs, &mut ci.regs.phys_fp_defs)
                } else {
                    (&mut ci.regs.phys_gpr_uses, &mut ci.regs.phys_fp_uses)
                };
                match reg {
                    MReg::V(v) => {
                        *events.get_mut(count)? = (v.0, pos, def);
                        count += 1;
                    }
                    MReg::P(PReg::Gpr(r)) if r <= 30 => *gpr |= 1u32 << r,
                    MReg::P(PReg::V(r)) if r <= 31 => *fp |= 1u32 << r,
                    MReg::P(PReg::Sp) => *gpr |= 1u32 << 31,
                    MReg::P(PReg::Gpr(_) | PReg::V(_) | PReg::Nzcv | PReg::Xzr) => {}
                }
            }
        }
    }
    // Sorting uses before defs makes simultaneous swaps read the old values.
    let events = events.get_mut(..count)?;
    events.sort_unstable();
    // Bound each later latch lookup to two events per instruction, even
    // when a copy broadcasts one source to thousands of destinations.
    let mut unique = 0usize;
    for i in 0..count {
        if unique == 0 || events.get(i).copied()? != events.get(unique - 1).copied()? {
            *events.get_mut(unique)? = events.get(i).copied()?;
            unique += 1;
        }
    }
    let events = events.get(..unique)?;
    let mut pressure_delta = [0i32; FACILE_MAX_INSTS + 1];
    let mut cursor = 0usize;
    while cursor < events.len() {
        let id = events.get(cursor).copied()?.0;
        let upward = !events.get(cursor).copied()?.2;
        let mut last_def = None::<usize>;
        let mut next = 0usize;
        let mut unconsumed = false;
        while cursor < events.len() && events.get(cursor).copied()?.0 == id {
            let (_, pos, def) = events.get(cursor).copied()?;
            let v = usize::from(pos);
            if def {
                last_def = Some(v);
            } else if let Some(u) = last_def {
                *d0_reg_succs.get_mut(u)? |= 1u128 << v;
            }
            // A use extends liveness back to the previous event. A def
            // starts a new interval. Count a read-modify-write only once.
            if next <= v {
                *pressure_delta.get_mut(if def { v } else { next })? += 1;
                *pressure_delta.get_mut(v + 1)? -= 1;
            }
            next = v + 1;
            unconsumed = def;
            cursor += 1;
        }
        if unconsumed || (is_loop && upward) {
            *pressure_delta.get_mut(next)? += 1;
            *pressure_delta.get_mut(n)? -= 1;
        }
    }
    let mut virtual_pressure = [0u32; FACILE_MAX_INSTS];
    let mut live = 0u32;
    for i in 0..n {
        live = live.saturating_add_signed(pressure_delta.get(i).copied()?);
        *virtual_pressure.get_mut(i)? = live;
    }

    let has_store = infos.get(..n)?.iter().any(|ci| ci.mem.is_store);
    for v in 0..n {
        let iv = infos.get(v).copied()?;

        // Physical GPR RAW edges from most recent defs.
        let mut g_uses = iv.regs.phys_gpr_uses;
        while g_uses != 0 {
            let r = to_idx_u32(g_uses.trailing_zeros());
            g_uses &= g_uses - 1;
            if let Some(u) = last_gpr_def.get(r).copied()? {
                *d0_reg_succs.get_mut(u)? |= 1u128 << v;
            }
        }
        // Physical FP/SIMD RAW edges from most recent defs.
        let mut f_uses = iv.regs.phys_fp_uses;
        while f_uses != 0 {
            let r = to_idx_u32(f_uses.trailing_zeros());
            f_uses &= f_uses - 1;
            if let Some(u) = last_fp_def.get(r).copied()? {
                *d0_reg_succs.get_mut(u)? |= 1u128 << v;
            }
        }
        // Architectural flag RAW edge.
        if iv.regs.reads_flags {
            if let Some(u) = last_flag_def {
                *d0_reg_succs.get_mut(u)? |= 1u128 << v;
            }
        }
        // Scan only the intervening updates, including the wraparound
        // for a previous-iteration store. A changed or unrelated base
        // cannot prove disjointness, even for distinct physical registers.
        if has_store && iv.mem.is_load {
            let mut delta = Some(0i64);
            let steps = if is_loop { v + n } else { v };
            for step in 0..steps {
                let u = if step < v { v - 1 - step } else { n - 1 - (step - v) };
                let ci = infos.get(u).copied()?;
                if let Some(base) = iv.mem.base {
                    if matches!(ops.get(u).copied()?, MOp::ParallelCopy { .. }) && matches!(base, MReg::V(_)) {
                        delta = None;
                    }
                    delta = delta.and_then(|d| base_delta(ci, base, d));
                }
                if !ci.mem.is_store {
                    continue;
                }
                if ci.mem.base == iv.mem.base {
                    if let (Some(so), Some(lo), Some(d)) = (ci.mem.off, iv.mem.off, delta) {
                        if !intervals_overlap(i64::from(so), ci.mem.bytes, i64::from(lo) + d, iv.mem.bytes) {
                            continue;
                        }
                    }
                }
                if step < v {
                    *d0_mem_succs.get_mut(u)? |= 1u128 << v;
                } else {
                    *d1_mem_succs.get_mut(u)? |= 1u128 << v;
                }
            }
        }

        // Update most recent defs after recording uses.
        let mut g_defs = iv.regs.phys_gpr_defs;
        while g_defs != 0 {
            let r = to_idx_u32(g_defs.trailing_zeros());
            g_defs &= g_defs - 1;
            *last_gpr_def.get_mut(r)? = Some(v);
        }
        let mut f_defs = iv.regs.phys_fp_defs;
        while f_defs != 0 {
            let r = to_idx_u32(f_defs.trailing_zeros());
            f_defs &= f_defs - 1;
            *last_fp_def.get_mut(r)? = Some(v);
        }
        if iv.regs.writes_flags {
            last_flag_def = Some(v);
        }
    }

    // 4. Compute intra-iteration critical path `L_crit` (including intra-iteration forwarding).
    let fwd_lat = target.store_to_load_fwd_latency.max(1);
    let mut crit_start = [0u32; FACILE_MAX_INSTS];
    let mut l_crit_cycles = 0u32;
    for u in 0..n {
        let u_start = crit_start.get(u).copied()?;
        let u_lat = u32::from(infos.get(u).copied()?.lat);
        let u_done = u_start.saturating_add(u_lat);
        if u_done > l_crit_cycles {
            l_crit_cycles = u_done;
        }

        let mut rmask = d0_reg_succs.get(u).copied()?;
        while rmask != 0 {
            let v = to_idx_u32(rmask.trailing_zeros());
            rmask &= rmask - 1;
            let edge_w = if v == u + 1 && fused_zero_edge.get(v).copied()? { 0 } else { u_lat };
            let cand = u_start.saturating_add(edge_w);
            let best = crit_start.get_mut(v)?;
            *best = (*best).max(cand);
        }
        let mut mmask = d0_mem_succs.get(u).copied()?;
        while mmask != 0 {
            let v = to_idx_u32(mmask.trailing_zeros());
            mmask &= mmask - 1;
            let cand = u_start.saturating_add(u32::from(fwd_lat));
            let best = crit_start.get_mut(v)?;
            *best = (*best).max(cand);
        }
    }
    // At most 128 byte-sized latencies plus one forwarding delay.
    let l_crit_millicycles = l_crit_cycles * 1000;

    // 5. Loop-carried (`d = 1`) recurrence & `staticdeps` memory-carried Karp `RecMII`.
    let mut rec_mii_reg_mc = 0u32;
    let mut rec_mii_all_mc = 0u32;

    if is_loop {
        let mut d1_reg_succs = [0u128; FACILE_MAX_INSTS];

        // 5a. Upward-exposed GPR & FP reads connect from the block's last def (`d = 1`).
        let mut killed_gpr = 0u32;
        let mut killed_fp = 0u32;
        let mut killed_flags = false;
        for v in 0..n {
            let iv = infos.get(v).copied()?;
            let mut g_up = iv.regs.phys_gpr_uses & !killed_gpr;
            while g_up != 0 {
                let r = to_idx_u32(g_up.trailing_zeros());
                g_up &= g_up - 1;
                if let Some(u) = last_gpr_def.get(r).copied()? {
                    *d1_reg_succs.get_mut(u)? |= 1u128 << v;
                }
            }
            let mut f_up = iv.regs.phys_fp_uses & !killed_fp;
            while f_up != 0 {
                let r = to_idx_u32(f_up.trailing_zeros());
                f_up &= f_up - 1;
                if let Some(u) = last_fp_def.get(r).copied()? {
                    *d1_reg_succs.get_mut(u)? |= 1u128 << v;
                }
            }
            if iv.regs.reads_flags && !killed_flags {
                if let Some(u) = last_flag_def {
                    *d1_reg_succs.get_mut(u)? |= 1u128 << v;
                }
            }
            killed_flags |= iv.regs.writes_flags;
            killed_gpr |= iv.regs.phys_gpr_defs;
            killed_fp |= iv.regs.phys_fp_defs;
        }

        // 5b. SSA latch `ParallelCopy` backedges (`(dst, src)` feeds upward-exposed `dst` reads).
        for (p_idx, &op) in ops.iter().enumerate().take(n) {
            for &(dst, src) in copy_operands(func, op) {
                if let (MReg::V(vd), MReg::V(vs)) = (dst, src) {
                    let end = events.partition_point(|&(id, pos, _)| {
                        id < vs.0 || (id == vs.0 && usize::from(pos) < p_idx)
                    });
                    let producer = events.get(..end)?.iter().rev()
                        .take_while(|event| event.0 == vs.0)
                        .find(|event| event.2);
                    if let Some(&(_, pos, _)) = producer {
                        let u = usize::from(pos);
                        let start = events.partition_point(|event| event.0 < vd.0);
                        for &(id, use_pos, def) in events.get(start..)? {
                            if id != vd.0 || def {
                                break;
                            }
                            *d1_reg_succs.get_mut(u)? |= 1u128 << use_pos;
                        }
                    }
                }
            }
        }

        // 5c. Keep all previous-iteration memory edges as bitsets.
        // A large memory graph must not crowd out a tractable register graph.
        let mut reg_targets = 0u128;
        let mut mem_targets = 0u128;
        for u in 0..n {
            reg_targets |= d1_reg_succs.get(u).copied()?;
            mem_targets |= d1_mem_succs.get(u).copied()?;
        }
        let all_targets = reg_targets | mem_targets;
        let exact_all = to_idx_u32(all_targets.count_ones()) <= MAX_REC_NODES;
        let exact_reg = to_idx_u32(reg_targets.count_ones()) <= MAX_REC_NODES;
        let mut targets = if exact_all { all_targets } else { reg_targets };
        if !exact_reg {
            // A register-only backedge costs its producer's latency (at least one).
            for u in 0..n {
                if d1_reg_succs.get(u).copied()? != 0 {
                    let path = crit_start.get(u).copied()? + u32::from(infos.get(u).copied()?.lat.max(1));
                    rec_mii_reg_mc = rec_mii_reg_mc.max(path * 1000);
                }
            }
        }
        if !exact_all {
            // Only charge forwarding latency to a graph with memory edges.
            if mem_targets == 0 && d0_mem_succs.get(..n)?.iter().all(|&mask| mask == 0) {
                rec_mii_all_mc = rec_mii_reg_mc;
            } else {
                rec_mii_all_mc = rec_mii_reg_mc.max((l_crit_cycles + u32::from(fwd_lat)) * 1000);
            }
        }
        let mut rec_nodes = [0usize; MAX_REC_NODES];
        let mut inst_to_node = [u8::MAX; FACILE_MAX_INSTS];
        let mut m = 0usize;
        while exact_reg && targets != 0 {
            let tgt = to_idx_u32(targets.trailing_zeros());
            targets &= targets - 1;
            let Ok(node) = u8::try_from(m) else { return None };
            *inst_to_node.get_mut(tgt)? = node;
            *rec_nodes.get_mut(m)? = tgt;
            m += 1;
        }

        if m > 0 {
            let fwd_lat = i32::from(fwd_lat);
            let mut adj_reg = [[-1i32; MAX_REC_NODES]; MAX_REC_NODES];
            let mut adj_all = [[-1i32; MAX_REC_NODES]; MAX_REC_NODES];

            for src_node in 0..m {
                let start_inst = rec_nodes.get(src_node).copied()?;
                let mut dist_reg = [-1i32; FACILE_MAX_INSTS];
                let mut dist_all = [-1i32; FACILE_MAX_INSTS];
                *dist_reg.get_mut(start_inst)? = 0;
                if exact_all {
                    *dist_all.get_mut(start_inst)? = 0;
                }

                for u in start_inst..n {
                    let dr = dist_reg.get(u).copied()?;
                    let da = dist_all.get(u).copied()?;
                    if dr < 0 && da < 0 {
                        continue;
                    }
                    let u_lat = i32::from(infos.get(u).copied()?.lat);
                    let mut rmask = d0_reg_succs.get(u).copied()?;
                    while rmask != 0 {
                        let v = to_idx_u32(rmask.trailing_zeros());
                        rmask &= rmask - 1;
                        let edge_w = if v == u + 1 && fused_zero_edge.get(v).copied()? { 0 } else { u_lat };
                        if dr >= 0 {
                            let cand = dr.saturating_add(edge_w);
                            let best = dist_reg.get_mut(v)?;
                            *best = (*best).max(cand);
                        }
                        if da >= 0 {
                            let cand = da.saturating_add(edge_w);
                            let best = dist_all.get_mut(v)?;
                            *best = (*best).max(cand);
                        }
                    }
                    if da >= 0 {
                        let mut mmask = d0_mem_succs.get(u).copied()?;
                        while mmask != 0 {
                            let v = to_idx_u32(mmask.trailing_zeros());
                            mmask &= mmask - 1;
                            let cand = da.saturating_add(fwd_lat);
                            let best = dist_all.get_mut(v)?;
                            *best = (*best).max(cand);
                        }
                    }
                }

                for from in 0..n {
                    let mut mask = d1_reg_succs.get(from).copied()?;
                    if exact_all {
                        mask |= d1_mem_succs.get(from).copied()?;
                    }
                    while mask != 0 {
                        let to = to_idx_u32(mask.trailing_zeros());
                        mask &= mask - 1;
                        let dst = usize::from(inst_to_node.get(to).copied()?);
                        let bit = 1u128 << to;
                        let mut lat = 0i32;
                        if d1_reg_succs.get(from).copied()? & bit != 0 {
                            lat = i32::from(infos.get(from).copied()?.lat.max(1));
                            if dist_reg.get(from).copied()? >= 0 {
                                let edge = adj_reg.get_mut(src_node)?.get_mut(dst)?;
                                *edge = (*edge).max(dist_reg.get(from).copied()? + lat);
                            }
                        }
                        if d1_mem_succs.get(from).copied()? & bit != 0 {
                            lat = lat.max(fwd_lat);
                        }
                        if dist_all.get(from).copied()? >= 0 {
                            let edge = adj_all.get_mut(src_node)?.get_mut(dst)?;
                            *edge = (*edge).max(dist_all.get(from).copied()? + lat);
                        }
                    }
                }
            }

            rec_mii_reg_mc = karp_max_cycle_mean_mc(&adj_reg, m)?;
            if exact_all {
                rec_mii_all_mc = karp_max_cycle_mean_mc(&adj_all, m)?;
            } else {
                rec_mii_all_mc = rec_mii_all_mc.max(rec_mii_reg_mc);
            }
        }
    }

    let peak_regs = compute_peak_regs(&infos, n, is_loop, &virtual_pressure);
    let rec_mii_mc = if is_loop { rec_mii_all_mc } else { 0 };
    let t_loop_millicycles = fe_mc.max(issue_mc).max(ports_mc).max(rec_mii_mc);

    let binding_bottleneck = if t_loop_millicycles == 0 {
        FacileBottleneck::Frontend
    } else if rec_mii_mc == t_loop_millicycles && rec_mii_mc > 0 {
        if rec_mii_all_mc > rec_mii_reg_mc {
            FacileBottleneck::MemoryCarried
        } else {
            FacileBottleneck::RecMii
        }
    } else if ports_mc == t_loop_millicycles {
        FacileBottleneck::Ports
    } else if issue_mc == t_loop_millicycles && issue_mc > fe_mc {
        FacileBottleneck::Issue
    } else {
        FacileBottleneck::Frontend
    };

    Some(FacileCostVector {
        t_loop_millicycles,
        l_crit_millicycles,
        fused_uops,
        peak_regs,
        code_bytes,
        binding_bottleneck,
    })
}

// -----------------------------------------------------------------------------
// 5. Public Entry Points (`analyze_mfunc_block`, `analyze_window_with_order`)
// -----------------------------------------------------------------------------

/// Analyzes basic block `block` of `func` with the analytical `Facile` + `staticdeps` cost model.
///
/// Caps analysis at [`FACILE_MAX_INSTS`] (`128`) instructions. Parallel copies also
/// require visiting their side-table entries.
pub fn analyze_mfunc_block(
    func: &MFunc<'_>,
    block: MBlock,
    is_loop: bool,
    target: FacileTarget,
) -> FacileCostVector {
    let range = func.block_inst_range(block);
    let start = range.start.min(func.ops.len());
    let end = range.end.min(func.ops.len());
    if start >= end {
        return FacileCostVector {
            t_loop_millicycles: 0,
            l_crit_millicycles: 0,
            fused_uops: 0,
            peak_regs: 0,
            code_bytes: 0,
            binding_bottleneck: FacileBottleneck::Frontend,
        };
    }

    let len = (end - start).min(FACILE_MAX_INSTS);
    let mut indices = [0usize; FACILE_MAX_INSTS];
    for (i, slot) in indices.iter_mut().enumerate().take(len) {
        *slot = start + i;
    }
    analyze_indexed_ops(func, indices.get(..len).unwrap_or(&[]), is_loop, target)
}

/// Analyzes a candidate permutation `order[0..len]` of window `func.ops[w_start..w_start + len]`
/// (plus an optional immediately-following branch terminator at `w_start + len` when `include_tail_branch`
/// is set) without mutating `func`. Used live by `msched` to compare Greedy vs. Beam-4 schedules
/// and guard against `Facile` cost regressions.
pub fn analyze_window_with_order(
    func: &MFunc<'_>,
    w_start: usize,
    order: &[usize],
    include_tail_branch: bool,
    is_loop: bool,
    target: FacileTarget,
) -> FacileCostVector {
    let n_ops = func.ops.len();
    let max_body = if include_tail_branch { FACILE_MAX_INSTS - 1 } else { FACILE_MAX_INSTS };
    let body_len = order.len().min(max_body);
    let mut indices = [0usize; FACILE_MAX_INSTS];
    let mut count = 0usize;
    let mut slots = indices.iter_mut();

    for &local in order.iter().take(body_len) {
        let g = w_start.saturating_add(local);
        if g < n_ops && let Some(slot) = slots.next() {
            *slot = g;
            count += 1;
        }
    }
    if include_tail_branch {
        let tail = w_start.saturating_add(order.len());
        if tail < n_ops && let Some(slot) = slots.next() {
            *slot = tail;
            count += 1;
        }
    }

    analyze_indexed_ops(func, indices.get(..count).unwrap_or(&[]), is_loop, target)
}

// -----------------------------------------------------------------------------
// 6. Unit Tests
// -----------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use blaze_own::Alloc;
    use blaze_tier::Os;

    use super::{
        FacileBottleneck, FacileCostVector, FacileTarget, ParetoRejectReason, ParetoVerdict,
        analyze_mfunc_block, pareto_strictly_better,
    };
    use crate::opt::mfunc::{
        AddrMode, DEFAULT_RET_LIVE_GPRS, FpAluOp, MCond, MFunc, MFuncOpts, MInstFlags, MOp, MReg,
        MemSize, PReg,
    };

    fn test_alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    fn new_post_ra() -> MFunc<'static> {
        MFunc::new(MFuncOpts {
            os: Os::MacOs,
            is_ssa: false,
            ret_live_gprs: DEFAULT_RET_LIVE_GPRS,
            alloc: test_alloc(),
        })
    }

    #[test]
    fn facile_presets_match_calibrated_microarchitectures() {
        assert_eq!(FacileTarget::APPLE_M5.decode_width, 10);
        assert_eq!(FacileTarget::APPLE_M5.int_alu_ports(), 8);
        assert_eq!(FacileTarget::APPLE_M5.load_ports(), 3);
        assert_eq!(FacileTarget::APPLE_M5.store_ports(), 2);
        assert_eq!(FacileTarget::APPLE_M5.fp_simd_ports(), 4);
        assert_eq!(FacileTarget::APPLE_M5.branch_ports(), 2);
        assert_eq!(FacileTarget::APPLE_M5.l1d_load_latency, 3);
        assert!(FacileTarget::APPLE_M5.fuses_cmp_br);
        assert!(FacileTarget::APPLE_M5.fuses_adrp_add);

        assert_eq!(FacileTarget::APPLE_M1.decode_width, 8);
        assert_eq!(FacileTarget::APPLE_M1.int_alu_ports(), 6);
        assert_eq!(FacileTarget::APPLE_M1.load_ports(), 4);
        assert_eq!(FacileTarget::APPLE_M1.store_ports(), 4);
        assert_eq!(FacileTarget::APPLE_M1.fp_simd_ports(), 4);
        assert!(FacileTarget::APPLE_M1.fuses_cmp_br);
        assert!(!FacileTarget::APPLE_M1.fuses_adrp_add);

        assert_eq!(FacileTarget::X86_64_ZEN5.decode_width, 8);
        assert_eq!(FacileTarget::X86_64_ZEN5.int_alu_ports(), 6);
        assert_eq!(FacileTarget::X86_64_ZEN5.load_ports(), 4);
        assert_eq!(FacileTarget::X86_64_ZEN5.store_ports(), 2);

        assert_eq!(FacileTarget::X86_64_ICL.decode_width, 5);
        assert_eq!(FacileTarget::X86_64_ICL.int_alu_ports(), 4);
        assert_eq!(FacileTarget::X86_64_ICL.load_ports(), 2);
        assert_eq!(FacileTarget::X86_64_ICL.store_ports(), 2);
    }

    #[test]
    fn facile_distinguishes_ports_recmii_memory_carried_and_frontend_bottlenecks() {
        // 1. Ports bottleneck: 9 independent loads on M5 (3 load pipes -> 3000 mc vs FE 1000 mc).
        {
            let mut f = new_post_ra();
            let b = f.new_block(true);
            f.begin_block(b);
            for k in 0..9u8 {
                let off = i32::from(k) * 8;
                f.push_inst(
                    MOp::Ldr {
                        dst: MReg::gpr(k + 2),
                        addr: AddrMode::BaseOff { base: MReg::p(PReg::X1), off },
                        size: MemSize::X64,
                        signed: false,
                    },
                    MInstFlags::MEM_READ,
                );
            }
            let i_subs = f.push_inst(
                MOp::SubImm {
                    dst: MReg::p(PReg::X0),
                    rn: MReg::p(PReg::X0),
                    imm12: 1,
                    shift12: false,
                    wide: true,
                    sets_flags: true,
                },
                MInstFlags::NONE,
            );
            f.set_vflag_def(i_subs, 0);
            let i_br = f.push_inst(
                MOp::BCond { cond: MCond::Ne, target: b },
                MInstFlags::TERMINATOR,
            );
            f.set_vflag_use(i_br, 0);
            f.end_block(b);

            let cv = analyze_mfunc_block(&f, b, true, FacileTarget::APPLE_M5);
            assert_eq!(cv.binding_bottleneck, FacileBottleneck::Ports);
            assert_eq!(cv.t_loop_millicycles, 3000);
            assert_eq!(cv.fused_uops, 10);
        }

        // 2. Register RecMII bottleneck: `mul x2, x2, x3; mul x2, x2, x4` loop recurrence = 6c (6000 mc).
        {
            let mut f = new_post_ra();
            let b = f.new_block(true);
            f.begin_block(b);
            f.push_inst(
                MOp::Mul {
                    dst: MReg::p(PReg::X2),
                    rn: MReg::p(PReg::X2),
                    rm: MReg::p(PReg::X3),
                    wide: true,
                },
                MInstFlags::NONE,
            );
            f.push_inst(
                MOp::Mul {
                    dst: MReg::p(PReg::X2),
                    rn: MReg::p(PReg::X2),
                    rm: MReg::p(PReg::X4),
                    wide: true,
                },
                MInstFlags::NONE,
            );
            let i_subs = f.push_inst(
                MOp::SubImm {
                    dst: MReg::p(PReg::X0),
                    rn: MReg::p(PReg::X0),
                    imm12: 1,
                    shift12: false,
                    wide: true,
                    sets_flags: true,
                },
                MInstFlags::NONE,
            );
            f.set_vflag_def(i_subs, 0);
            let i_br = f.push_inst(
                MOp::BCond { cond: MCond::Ne, target: b },
                MInstFlags::TERMINATOR,
            );
            f.set_vflag_use(i_br, 0);
            f.end_block(b);

            let cv = analyze_mfunc_block(&f, b, true, FacileTarget::APPLE_M5);
            assert_eq!(cv.binding_bottleneck, FacileBottleneck::RecMii);
            assert_eq!(cv.t_loop_millicycles, 6000);
        }

        // 3. `staticdeps` MemoryCarried bottleneck: in-place memory recurrence
        //    `ldr x2, [x1, #0]; add x2, x2, #1; str x2, [x1, #0]` -> 3c load + 1c add + 4c fwd = 8000 mc!
        {
            let mut f = new_post_ra();
            let b = f.new_block(true);
            f.begin_block(b);
            f.push_inst(
                MOp::Ldr {
                    dst: MReg::p(PReg::X2),
                    addr: AddrMode::BaseOff { base: MReg::p(PReg::X1), off: 0 },
                    size: MemSize::X64,
                    signed: false,
                },
                MInstFlags::MEM_READ,
            );
            f.push_inst(
                MOp::AddImm {
                    dst: MReg::p(PReg::X2),
                    rn: MReg::p(PReg::X2),
                    imm12: 1,
                    shift12: false,
                    wide: true,
                    sets_flags: false,
                },
                MInstFlags::NONE,
            );
            f.push_inst(
                MOp::Str {
                    src: MReg::p(PReg::X2),
                    addr: AddrMode::BaseOff { base: MReg::p(PReg::X1), off: 0 },
                    size: MemSize::X64,
                },
                MInstFlags::MEM_WRITE,
            );
            let i_subs = f.push_inst(
                MOp::SubImm {
                    dst: MReg::p(PReg::X0),
                    rn: MReg::p(PReg::X0),
                    imm12: 1,
                    shift12: false,
                    wide: true,
                    sets_flags: true,
                },
                MInstFlags::NONE,
            );
            f.set_vflag_def(i_subs, 0);
            let i_br = f.push_inst(
                MOp::BCond { cond: MCond::Ne, target: b },
                MInstFlags::TERMINATOR,
            );
            f.set_vflag_use(i_br, 0);
            f.end_block(b);

            let cv = analyze_mfunc_block(&f, b, true, FacileTarget::APPLE_M5);
            assert_eq!(cv.binding_bottleneck, FacileBottleneck::MemoryCarried);
            assert_eq!(cv.t_loop_millicycles, 8000);
        }

        // 4. Frontend bottleneck on M5 (10-wide decode): balanced mix of 5 ALU + 3 LD + 2 ST + 4 FP
        //    + 1 fused branch = 15 fused µOps (1.5c FE = 1500 mc, all port groups <= 1.0c = 1000 mc!).
        {
            let mut f = new_post_ra();
            let b = f.new_block(true);
            f.begin_block(b);
            for k in 0..5u8 {
                f.push_inst(
                    MOp::AddImm {
                        dst: MReg::gpr(k + 4),
                        rn: MReg::p(PReg::X3),
                        imm12: u16::from(k) + 1,
                        shift12: false,
                        wide: true,
                        sets_flags: false,
                    },
                    MInstFlags::NONE,
                );
            }
            for k in 0..3u8 {
                f.push_inst(
                    MOp::Ldr {
                        dst: MReg::gpr(k + 10),
                        addr: AddrMode::BaseOff {
                            base: MReg::p(PReg::X1),
                            off: i32::from(k) * 8,
                        },
                        size: MemSize::X64,
                        signed: false,
                    },
                    MInstFlags::MEM_READ,
                );
            }
            for k in 0..2u8 {
                f.push_inst(
                    MOp::Str {
                        src: MReg::p(PReg::X3),
                        addr: AddrMode::BaseOff {
                            base: MReg::p(PReg::X2),
                            off: i32::from(k) * 8,
                        },
                        size: MemSize::X64,
                    },
                    MInstFlags::MEM_WRITE,
                );
            }
            for k in 0..4u8 {
                f.push_inst(
                    MOp::FpAlu {
                        op: FpAluOp::Add,
                        dst: MReg::vec(k + 4),
                        rn: MReg::vec(0),
                        rm: Some(MReg::vec(1)),
                        ra: None,
                        double: true,
                    },
                    MInstFlags::NONE,
                );
            }
            let i_subs = f.push_inst(
                MOp::SubImm {
                    dst: MReg::p(PReg::X0),
                    rn: MReg::p(PReg::X0),
                    imm12: 1,
                    shift12: false,
                    wide: true,
                    sets_flags: true,
                },
                MInstFlags::NONE,
            );
            f.set_vflag_def(i_subs, 0);
            let i_br = f.push_inst(
                MOp::BCond { cond: MCond::Ne, target: b },
                MInstFlags::TERMINATOR,
            );
            f.set_vflag_use(i_br, 0);
            f.end_block(b);

            let cv = analyze_mfunc_block(&f, b, true, FacileTarget::APPLE_M5);
            assert_eq!(cv.binding_bottleneck, FacileBottleneck::Frontend);
            assert_eq!(cv.fused_uops, 15);
            assert_eq!(cv.t_loop_millicycles, 1500);
        }
    }

    #[test]
    fn facile_rewards_m5_macro_op_fusion_and_rejects_uop_or_reg_bloat() {
        // Compare `adrp + addlo12` + `subs + b.ne` on Apple M5 vs Apple M1 (no `adrp+add` fusion).
        let mut f = new_post_ra();
        let b = f.new_block(true);
        f.begin_block(b);
        f.push_inst(MOp::Adrp { dst: MReg::p(PReg::X9) }, MInstFlags::NONE);
        f.push_inst(
            MOp::AddLo12 { dst: MReg::p(PReg::X9), rn: MReg::p(PReg::X9) },
            MInstFlags::NONE,
        );
        let i_subs = f.push_inst(
            MOp::SubImm {
                dst: MReg::p(PReg::X0),
                rn: MReg::p(PReg::X0),
                imm12: 1,
                shift12: false,
                wide: true,
                sets_flags: true,
            },
            MInstFlags::NONE,
        );
        f.set_vflag_def(i_subs, 0);
        let i_br = f.push_inst(
            MOp::BCond { cond: MCond::Ne, target: b },
            MInstFlags::TERMINATOR,
        );
        f.set_vflag_use(i_br, 0);
        f.end_block(b);

        let cv_m5 = analyze_mfunc_block(&f, b, true, FacileTarget::APPLE_M5);
        let cv_m1 = analyze_mfunc_block(&f, b, true, FacileTarget::APPLE_M1);
        assert_eq!(cv_m5.fused_uops, 2, "M5 fuses both adrp+addlo12 and subs+b.ne into 2 uops");
        assert_eq!(cv_m1.fused_uops, 3, "M1 fuses subs+b.ne but NOT adrp+addlo12 (3 uops)");
        assert_eq!(cv_m5.l_crit_millicycles, 1000, "M5 executes fused adrp+addlo12 in 1 cycle");
        assert_eq!(cv_m1.l_crit_millicycles, 2000, "M1 executes unfused adrp->addlo12 in 2 cycles");

        // Compare Pareto verdicts: strict win passes, µOp bloat and register spill bloat reject!
        let base = FacileCostVector {
            t_loop_millicycles: 3000,
            l_crit_millicycles: 4000,
            fused_uops: 10,
            peak_regs: 12,
            code_bytes: 40,
            binding_bottleneck: FacileBottleneck::Ports,
        };
        let strict_win = FacileCostVector {
            t_loop_millicycles: 2000,
            l_crit_millicycles: 3000,
            fused_uops: 9,
            peak_regs: 12,
            code_bytes: 36,
            binding_bottleneck: FacileBottleneck::Ports,
        };
        assert_eq!(
            pareto_strictly_better(base, strict_win, true),
            ParetoVerdict::StrictlyBetter
        );

        let uop_bloat = FacileCostVector {
            t_loop_millicycles: 2000,
            fused_uops: 11,
            ..base
        };
        assert_eq!(
            pareto_strictly_better(base, uop_bloat, true),
            ParetoVerdict::Rejected(ParetoRejectReason::FusedUopsRegressed {
                before: 10,
                after: 11,
            })
        );

        let reg_bloat = FacileCostVector {
            t_loop_millicycles: 2000,
            peak_regs: 14,
            ..base
        };
        assert_eq!(
            pareto_strictly_better(base, reg_bloat, true),
            ParetoVerdict::Rejected(ParetoRejectReason::PeakRegsRegressed {
                before: 12,
                after: 14,
            })
        );
    }
}
