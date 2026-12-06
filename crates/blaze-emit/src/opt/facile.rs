#![forbid(unsafe_code)]
//! `Facile` Analytical Microarchitectural Cost Model (IISWC '23) + `staticdeps` Memory-Carried
//! Store-to-Load Forwarding Dependence Analysis over typed [`super::mfunc::MFunc`].
//!
//! Computes the exact analytical steady-state loop throughput bound
//! `T_loop = max(FE, Issue, Ports, RecMII)` in sub-microsecond, zero-allocation, `#![no_std]`
//! integer arithmetic:
//! 1. **Macro-Op Fusion (`FE` & `Issue`)**: accounts for target-specific adjacent fusion pairs
//!    (`adds`/`subs`/`ands`/`cmp`/`tst` + `b.cc`, `and`/`ubfm` + `cbz`/`cbnz`, and Apple M5
//!    `adrp` + `addlo12`/`ldr [base, #off]`).
//! 2. **Hall Subset Port Pressure (`Ports`)**: exact `max_{S != ∅} uops(S) / |S|` over the 7
//!    disjoint hardware port groups via 7-bit Sum-over-Subsets DP (`2^7 = 128` states, zero LP
//!    solver needed, captures shared ALU/MUL/BR and shared Load/Store AGU contention exactly).
//! 3. **Exact `RecMII` + `staticdeps` Memory-Carried Forwarding**: condenses intra-iteration
//!    (`d = 0`) DAG paths and loop-carried (`d = 1`) register + stride-aware store-to-load
//!    forwarding edges, then computes exact maximum cycle mean via Karp's theorem. Comparing
//!    `RecMII` with vs. without memory-carried edges causally distinguishes
//!    [`FacileBottleneck::MemoryCarried`] from [`FacileBottleneck::RecMii`].
//! 4. **5-Metric Pareto Dominance ([`pareto_strictly_better`])**: requires a strict win on
//!    `t_loop_millicycles` (loops) or `l_crit_millicycles` (straight-line) with zero regression on
//!    `fused_uops`, `peak_regs`, and `code_bytes`.

use super::mfunc::{
    AddrMode, FpAluOp, LogicalKind, MBlock, MCond, MFunc, MInstFlags, MOp, MReg, NO_VFLAG, PReg,
    VecAluOp,
};
use super::msched::TargetModel;

/// Maximum instructions analyzed in one stack-only `Facile` slice (matches `msched::WINDOW_MAX`).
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
fn to_idx_u32(v: u32) -> usize {
    usize::try_from(v).unwrap_or(usize::MAX)
}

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
    let q = scaled.div_ceil(w);
    u32::try_from(q).unwrap_or(u32::MAX)
}

// -----------------------------------------------------------------------------
// 1. Calibrated `FacileTarget` Microarchitecture Presets
// -----------------------------------------------------------------------------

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
        self.port_caps[0].saturating_add(self.port_caps[1]).saturating_add(self.port_caps[2])
    }

    /// Total load-capable ports (`LOAD_ONLY + LDST_SHARED`).
    #[inline]
    pub const fn load_ports(self) -> u8 {
        self.port_caps[3].saturating_add(self.port_caps[5])
    }

    /// Total store-capable ports (`STORE_ONLY + LDST_SHARED`).
    #[inline]
    pub const fn store_ports(self) -> u8 {
        self.port_caps[4].saturating_add(self.port_caps[5])
    }

    /// Total FP/SIMD ports (`FP_SIMD`).
    #[inline]
    pub const fn fp_simd_ports(self) -> u8 {
        self.port_caps[6]
    }

    /// Total branch execution ports (`INT_BR`).
    #[inline]
    pub const fn branch_ports(self) -> u8 {
        self.port_caps[2]
    }

    /// Bitmask of port groups whose capacity is strictly positive.
    #[inline]
    const fn active_port_mask(self) -> u8 {
        let mut mask = 0u8;
        let mut g = 0usize;
        while g < NUM_PORT_GROUPS {
            if self.port_caps[g] > 0 {
                mask |= 1u8 << g;
            }
            g += 1;
        }
        mask
    }

    /// Maps a [`TargetModel`] from `msched` to its calibrated [`FacileTarget`].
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
    phys_gpr_defs: u32,
    phys_gpr_uses: u32,
    phys_fp_defs: u32,
    phys_fp_uses: u32,
    vreg_defs: [u32; 3],
    vreg_def_len: u8,
    vreg_uses: [u32; 4],
    vreg_use_len: u8,
    writes_flags: bool,
    reads_flags: bool,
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
        decode_uops: 0,
        issue_uops: 0,
        port_uops: 0,
        port_mask: 0,
        lat: 0,
        code_bytes: 0,
        mem: MemAccess::NONE,
        stride_update: None,
    };

    #[inline]
    fn add_def(&mut self, reg: MReg) {
        match reg {
            MReg::P(PReg::Gpr(r)) if r <= 30 => self.phys_gpr_defs |= 1u32 << r,
            MReg::P(PReg::Sp) => self.phys_gpr_defs |= 1u32 << 31,
            MReg::P(PReg::V(r)) if r <= 31 => self.phys_fp_defs |= 1u32 << r,
            MReg::P(PReg::Nzcv) => self.writes_flags = true,
            MReg::P(PReg::Gpr(_) | PReg::V(_) | PReg::Xzr) => {}
            MReg::V(v) => {
                let len = usize::from(self.vreg_def_len);
                for &existing in self.vreg_defs.get(..len).unwrap_or(&[]) {
                    if existing == v.0 {
                        return;
                    }
                }
                if let Some(slot) = self.vreg_defs.get_mut(len) {
                    *slot = v.0;
                    self.vreg_def_len = self.vreg_def_len.saturating_add(1);
                }
            }
        }
    }

    #[inline]
    fn add_use(&mut self, reg: MReg) {
        match reg {
            MReg::P(PReg::Gpr(r)) if r <= 30 => self.phys_gpr_uses |= 1u32 << r,
            MReg::P(PReg::Sp) => self.phys_gpr_uses |= 1u32 << 31,
            MReg::P(PReg::V(r)) if r <= 31 => self.phys_fp_uses |= 1u32 << r,
            MReg::P(PReg::Nzcv) => self.reads_flags = true,
            MReg::P(PReg::Gpr(_) | PReg::V(_) | PReg::Xzr) => {}
            MReg::V(v) => {
                let len = usize::from(self.vreg_use_len);
                for &existing in self.vreg_uses.get(..len).unwrap_or(&[]) {
                    if existing == v.0 {
                        return;
                    }
                }
                if let Some(slot) = self.vreg_uses.get_mut(len) {
                    *slot = v.0;
                    self.vreg_use_len = self.vreg_use_len.saturating_add(1);
                }
            }
        }
    }

    #[inline]
    fn add_addr(&mut self, addr: AddrMode, bytes: u32, is_load: bool, is_store: bool) {
        match addr {
            AddrMode::BaseOff { base, off } => {
                self.add_use(base);
                self.mem = MemAccess {
                    is_load,
                    is_store,
                    base: Some(base),
                    off: Some(off),
                    bytes,
                };
            }
            AddrMode::ScaledIdx { base, idx, .. } | AddrMode::UxtwIdx { base, idx, .. } => {
                self.add_use(base);
                self.add_use(idx);
                self.mem = MemAccess {
                    is_load,
                    is_store,
                    base: Some(base),
                    off: None,
                    bytes,
                };
            }
            AddrMode::PostIdx { base, off } => {
                self.add_use(base);
                self.add_def(base);
                self.mem = MemAccess {
                    is_load,
                    is_store,
                    base: Some(base),
                    off: Some(0),
                    bytes,
                };
                self.stride_update = Some((base, i32::from(off)));
            }
            AddrMode::PreIdx { base, off } => {
                self.add_use(base);
                self.add_def(base);
                self.mem = MemAccess {
                    is_load,
                    is_store,
                    base: Some(base),
                    off: Some(i32::from(off)),
                    bytes,
                };
                self.stride_update = Some((base, i32::from(off)));
            }
        }
    }
}

#[inline]
fn is_flag_cond_branch(op: &MOp) -> bool {
    matches!(*op, MOp::BCond { cond, .. } if !matches!(cond, MCond::Al | MCond::Nv))
}

#[inline]
fn is_cmp_br_fusible(op: &MOp) -> bool {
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

#[inline]
fn is_adrp_add_pair(first: &MOp, second: &MOp) -> bool {
    let MOp::Adrp { dst } = *first else {
        return false;
    };
    matches!(*second, MOp::AddLo12 { rn, .. } if rn == dst)
}

#[inline]
fn is_adrp_ldr_pair(first: &MOp, second: &MOp) -> bool {
    let MOp::Adrp { dst } = *first else {
        return false;
    };
    matches!(*second, MOp::Ldr { addr: AddrMode::BaseOff { base, .. }, .. } if base == dst)
}

#[inline]
fn is_cbz_pair(first: &MOp, second: &MOp) -> bool {
    let rt = match *second {
        MOp::Cbz { rt, .. } | MOp::Cbnz { rt, .. } => rt,
        _ => return false,
    };
    matches!(
        *first,
        MOp::LogicalReg { dst, kind: LogicalKind::And, .. } | MOp::Ubfm { dst, .. } if dst == rt
    )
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
        writes_flags: op.writes_flags() || vflag_def != NO_VFLAG,
        reads_flags: op.reads_flags() || vflag_use != NO_VFLAG,
        decode_uops: 1,
        issue_uops: 1,
        port_uops: 1,
        port_mask: clamp_port_mask(PORT_MASK_INT_ALU, active),
        lat: 1,
        code_bytes: inst_b,
        ..FacileOpInfo::EMPTY
    };

    match op {
        MOp::ParallelCopy { .. } => {
            info.decode_uops = 0;
            info.issue_uops = 0;
            info.port_uops = 0;
            info.port_mask = 0;
            info.lat = 0;
            info.code_bytes = 0;
        }
        MOp::Nop => {
            info.issue_uops = 0;
            info.port_uops = 0;
            info.port_mask = 0;
            info.lat = 0;
        }
        MOp::MovImm { dst, imm, wide } => {
            info.add_def(dst);
            let w = mov_imm_words(imm, wide);
            info.decode_uops = w;
            info.issue_uops = w;
            info.port_uops = w;
            info.code_bytes = inst_b.saturating_mul(w);
        }
        MOp::Adrp { dst } | MOp::AdrTable { dst, .. } => {
            info.add_def(dst);
        }
        MOp::AddImm { dst, rn, imm12, shift12, .. } => {
            info.add_def(dst);
            info.add_use(rn);
            if dst == rn {
                let delta = if shift12 { i32::from(imm12) << 12 } else { i32::from(imm12) };
                info.stride_update = Some((dst, delta));
            }
        }
        MOp::SubImm { dst, rn, imm12, shift12, .. } => {
            info.add_def(dst);
            info.add_use(rn);
            if dst == rn {
                let delta = if shift12 { i32::from(imm12) << 12 } else { i32::from(imm12) };
                info.stride_update = Some((dst, delta.saturating_neg()));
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
        }
        MOp::Bfxil { dst, rn, .. } => {
            info.add_use(dst);
            info.add_use(rn);
            info.add_def(dst);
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
        }
        MOp::Mul { dst, rn, rm, .. }
        | MOp::Umulh { dst, rn, rm }
        | MOp::Smulh { dst, rn, rm } => {
            info.add_def(dst);
            info.add_use(rn);
            info.add_use(rm);
            info.port_mask = clamp_port_mask(PORT_INT_MUL, active);
            info.lat = mul_lat;
        }
        MOp::Madd { dst, rn, rm, ra, .. } | MOp::Msub { dst, rn, rm, ra, .. } => {
            info.add_def(dst);
            info.add_use(rn);
            info.add_use(rm);
            info.add_use(ra);
            info.port_mask = clamp_port_mask(PORT_INT_MUL, active);
            info.lat = mul_lat;
        }
        MOp::Udiv { dst, rn, rm, .. } | MOp::Sdiv { dst, rn, rm, .. } => {
            info.add_def(dst);
            info.add_use(rn);
            info.add_use(rm);
            info.port_mask = clamp_port_mask(PORT_INT_MUL, active);
            info.lat = mul_lat.saturating_mul(3);
        }
        MOp::CmpImm { rn, .. } | MOp::TstImm { rn, .. } | MOp::CcmpImm { rn, .. } => {
            info.add_use(rn);
        }
        MOp::CmpReg { rn, rm, .. } | MOp::TstReg { rn, rm, .. } | MOp::CcmpReg { rn, rm, .. } => {
            info.add_use(rn);
            info.add_use(rm);
        }
        MOp::Blr { target: reg }
        | MOp::Br { target: reg }
        | MOp::Cbz { rt: reg, .. }
        | MOp::Cbnz { rt: reg, .. }
        | MOp::Tbz { rt: reg, .. }
        | MOp::Tbnz { rt: reg, .. } => {
            info.add_use(reg);
            info.port_mask = clamp_port_mask(PORT_INT_BR, active);
        }
        MOp::Bl | MOp::BExt | MOp::B { .. } | MOp::BCond { .. } | MOp::Ret => {
            info.port_mask = clamp_port_mask(PORT_INT_BR, active);
        }
        MOp::Brk { .. } | MOp::Udf => {
            info.port_mask = clamp_port_mask(PORT_INT_BR, active);
        }
        MOp::Ldr { dst, addr, size, .. } => {
            info.add_addr(addr, size.byte_size(), true, false);
            info.add_def(dst);
            info.port_mask = clamp_port_mask(PORT_MASK_LOAD, active);
            info.lat = load_lat;
        }
        MOp::Str { src, addr, size } => {
            info.add_use(src);
            info.add_addr(addr, size.byte_size(), false, true);
            info.port_mask = clamp_port_mask(PORT_MASK_STORE, active);
            info.lat = 1;
        }
        MOp::Ldp { dst0, dst1, base, off, size, post_idx, pre_idx } => {
            info.add_use(base);
            info.add_def(dst0);
            info.add_def(dst1);
            let bytes = size.byte_size().saturating_mul(2);
            let eff_off = if post_idx { 0 } else { i32::from(off) };
            if post_idx || pre_idx {
                info.add_def(base);
                info.stride_update = Some((base, i32::from(off)));
            }
            info.mem = MemAccess {
                is_load: true,
                is_store: false,
                base: Some(base),
                off: Some(eff_off),
                bytes,
            };
            let ops = if bytes >= 32 { 2 } else { 1 };
            info.issue_uops = ops;
            info.port_uops = ops;
            info.port_mask = clamp_port_mask(PORT_MASK_LOAD, active);
            info.lat = load_lat;
        }
        MOp::Stp { src0, src1, base, off, size, post_idx, pre_idx } => {
            info.add_use(src0);
            info.add_use(src1);
            info.add_use(base);
            let bytes = size.byte_size().saturating_mul(2);
            let eff_off = if post_idx { 0 } else { i32::from(off) };
            if post_idx || pre_idx {
                info.add_def(base);
                info.stride_update = Some((base, i32::from(off)));
            }
            info.mem = MemAccess {
                is_load: false,
                is_store: true,
                base: Some(base),
                off: Some(eff_off),
                bytes,
            };
            let ops = if bytes >= 32 { 2 } else { 1 };
            info.issue_uops = ops;
            info.port_uops = ops;
            info.port_mask = clamp_port_mask(PORT_MASK_STORE, active);
            info.lat = 1;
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
            info.port_mask = clamp_port_mask(PORT_FP_SIMD, active);
            info.lat = if matches!(fp_op, FpAluOp::Div | FpAluOp::Sqrt) {
                fp_lat.saturating_mul(3)
            } else if matches!(fp_op, FpAluOp::Madd | FpAluOp::Msub) {
                fp_lat.saturating_add(1)
            } else {
                fp_lat
            };
        }
        MOp::FpCmp { rn, rm, .. } => {
            info.add_use(rn);
            info.add_use(rm);
            info.port_mask = clamp_port_mask(PORT_FP_SIMD, active);
            info.lat = fp_lat;
        }
        MOp::Fcsel { dst, rn, rm, .. } => {
            info.add_def(dst);
            info.add_use(rn);
            info.add_use(rm);
            info.port_mask = clamp_port_mask(PORT_FP_SIMD, active);
            info.lat = fp_lat;
        }
        MOp::VecAlu { op: vec_op, dst, rn, rm, .. } => {
            if !matches!(vec_op, VecAluOp::Zero | VecAluOp::MoviImm { .. }) {
                info.add_use(rn);
            }
            if let Some(m) = rm {
                info.add_use(m);
            }
            if matches!(
                vec_op,
                VecAluOp::Bsl
                    | VecAluOp::Bit
                    | VecAluOp::Bif
                    | VecAluOp::Mla
                    | VecAluOp::Mls
                    | VecAluOp::Fmla
                    | VecAluOp::Fmls
                    | VecAluOp::InsGpr { .. }
                    | VecAluOp::InsElem0 { .. }
                    | VecAluOp::Sdot
                    | VecAluOp::Udot
            ) {
                info.add_use(dst);
            }
            info.add_def(dst);
            info.port_mask = clamp_port_mask(PORT_FP_SIMD, active);
            info.lat = if matches!(
                vec_op,
                VecAluOp::Mul
                    | VecAluOp::Mla
                    | VecAluOp::Mls
                    | VecAluOp::Fmul
                    | VecAluOp::Fmla
                    | VecAluOp::Fmls
                    | VecAluOp::Sdot
                    | VecAluOp::Udot
                    | VecAluOp::Umull2d
                    | VecAluOp::Umull2_2d
            ) {
                fp_lat.saturating_add(1)
            } else {
                fp_lat
            };
        }
        MOp::Prfm { base, .. } => {
            info.add_use(base);
            info.port_mask = clamp_port_mask(PORT_MASK_LOAD, active);
            info.lat = 1;
        }
        MOp::Crc32 { dst, rn, rm, .. } => {
            info.add_def(dst);
            info.add_use(rn);
            info.add_use(rm);
            info.port_mask = clamp_port_mask(PORT_INT_MUL, active);
            info.lat = 2;
        }
        MOp::Sha256H { dst, rn, rm }
        | MOp::Sha256H2 { dst, rn, rm }
        | MOp::Sha256Su1 { dst, rn, rm } => {
            info.add_use(dst);
            info.add_use(rn);
            info.add_use(rm);
            info.add_def(dst);
            info.port_mask = clamp_port_mask(PORT_FP_SIMD, active);
            info.lat = fp_lat.saturating_add(1);
        }
        MOp::Sha256Su0 { dst, rn } => {
            info.add_use(dst);
            info.add_use(rn);
            info.add_def(dst);
            info.port_mask = clamp_port_mask(PORT_FP_SIMD, active);
            info.lat = fp_lat;
        }
        MOp::Ldar { dst, base, size } | MOp::Ldxr { dst, base, size, .. } => {
            info.add_def(dst);
            info.add_use(base);
            info.mem = MemAccess {
                is_load: true,
                is_store: false,
                base: Some(base),
                off: Some(0),
                bytes: size.byte_size(),
            };
            info.port_mask = clamp_port_mask(PORT_MASK_LOAD, active);
            info.lat = load_lat.saturating_add(1);
        }
        MOp::Stlr { src, base, size } => {
            info.add_use(src);
            info.add_use(base);
            info.mem = MemAccess {
                is_load: false,
                is_store: true,
                base: Some(base),
                off: Some(0),
                bytes: size.byte_size(),
            };
            info.port_mask = clamp_port_mask(PORT_MASK_STORE, active);
            info.lat = 1;
        }
        MOp::LseRmw { dst, val, base, size, .. } => {
            info.add_def(dst);
            info.add_use(val);
            info.add_use(base);
            info.mem = MemAccess {
                is_load: true,
                is_store: true,
                base: Some(base),
                off: Some(0),
                bytes: size.byte_size(),
            };
            info.port_mask = clamp_port_mask(PORT_MASK_MEM, active);
            info.lat = load_lat.saturating_add(2);
        }
        MOp::LseCas { dst_expected, new_val, base, size, .. } => {
            info.add_use(dst_expected);
            info.add_use(new_val);
            info.add_use(base);
            info.add_def(dst_expected);
            info.mem = MemAccess {
                is_load: true,
                is_store: true,
                base: Some(base),
                off: Some(0),
                bytes: size.byte_size(),
            };
            info.port_mask = clamp_port_mask(PORT_MASK_MEM, active);
            info.lat = load_lat.saturating_add(2);
        }
        MOp::Stxr { status, src, base, size, .. } => {
            info.add_use(src);
            info.add_use(base);
            info.add_def(status);
            info.mem = MemAccess {
                is_load: false,
                is_store: true,
                base: Some(base),
                off: Some(0),
                bytes: size.byte_size(),
            };
            info.port_mask = clamp_port_mask(PORT_MASK_STORE, active);
            info.lat = load_lat;
        }
        MOp::RawWord { defs_gpr, uses_gpr, defs_fp, uses_fp, .. } => {
            info.phys_gpr_defs = defs_gpr;
            info.phys_gpr_uses = uses_gpr;
            info.phys_fp_defs = defs_fp;
            info.phys_fp_uses = uses_fp;
        }
    }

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

/// `staticdeps` same-iteration store-to-load forwarding predicate.
#[inline]
fn mem_may_forward_same_iter(store: MemAccess, load: MemAccess) -> bool {
    if !store.is_store || !load.is_load {
        return false;
    }
    match (store.base, load.base) {
        (Some(sb), Some(lb)) if sb == lb => match (store.off, load.off) {
            (Some(so), Some(lo)) => {
                intervals_overlap(i64::from(so), store.bytes, i64::from(lo), load.bytes)
            }
            _ => true,
        },
        (Some(MReg::P(PReg::Sp)), _) | (_, Some(MReg::P(PReg::Sp))) => false,
        (Some(_), Some(_)) => false,
        _ => true,
    }
}

/// `staticdeps` loop-carried (`d = 1`) store-to-load forwarding predicate with constant base stride.
///
/// If base `b` advances by `stride` per iteration, store at `b + so` in iteration `k` forwards to
/// load at `(b + stride) + lo` in iteration `k + 1` iff `[so, so + s_bytes)` overlaps
/// `[lo + stride, lo + stride + l_bytes)`.
#[inline]
fn mem_may_forward_next_iter(store: MemAccess, load: MemAccess, base_stride: Option<i64>) -> bool {
    if !store.is_store || !load.is_load {
        return false;
    }
    match (store.base, load.base) {
        (Some(sb), Some(lb)) if sb == lb => match (store.off, load.off, base_stride) {
            (Some(so), Some(lo), Some(stride)) => {
                let next_lo = i64::from(lo).saturating_add(stride);
                intervals_overlap(i64::from(so), store.bytes, next_lo, load.bytes)
            }
            (Some(so), Some(lo), None) => {
                intervals_overlap(i64::from(so), store.bytes, i64::from(lo), load.bytes)
            }
            _ => true,
        },
        (Some(MReg::P(PReg::Sp)), _) | (_, Some(MReg::P(PReg::Sp))) => false,
        (Some(_), Some(_)) => false,
        _ => true,
    }
}

// -----------------------------------------------------------------------------
// 4. Hall Subset Port Bound, Peak Register Pressure, and Exact Karp RecMII
// -----------------------------------------------------------------------------

/// Exact Hall subset port-pressure bound `max_{S != ∅} uops(S) / |S|` via 7-bit SOS DP.
fn compute_hall_ports_mc(uops_by_mask: &[u32; NUM_PORT_SUBSETS], target: FacileTarget) -> u32 {
    let mut sos = *uops_by_mask;
    for bit in 0..NUM_PORT_GROUPS {
        let step = 1usize << bit;
        for s in 0..NUM_PORT_SUBSETS {
            if (s & step) != 0 {
                sos[s] = sos[s].saturating_add(sos[s ^ step]);
            }
        }
    }

    let mut max_mc = 0u32;
    for s in 1..NUM_PORT_SUBSETS {
        let uops = sos[s];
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
fn compute_peak_regs(infos: &[FacileOpInfo], n: usize, is_loop: bool) -> u16 {
    if n == 0 {
        return 0;
    }

    // Compact up to 128 distinct SSA VRegs appearing in the slice into `0..n_vregs`.
    let mut vreg_ids = [0u32; FACILE_MAX_INSTS];
    let mut n_vregs = 0usize;
    let map_vreg = |id: u32, table: &mut [u32; FACILE_MAX_INSTS], count: &mut usize| -> Option<usize> {
        for (idx, &existing) in table.iter().enumerate().take(*count) {
            if existing == id {
                return Some(idx);
            }
        }
        if *count < FACILE_MAX_INSTS {
            let idx = *count;
            table[idx] = id;
            *count += 1;
            Some(idx)
        } else {
            None
        }
    };

    let mut vdef_masks = [0u128; FACILE_MAX_INSTS];
    let mut vuse_masks = [0u128; FACILE_MAX_INSTS];
    for (i, ci) in infos.iter().enumerate().take(n) {
        let mut dm = 0u128;
        for &v in ci.vreg_defs.get(..usize::from(ci.vreg_def_len)).unwrap_or(&[]) {
            if let Some(lid) = map_vreg(v, &mut vreg_ids, &mut n_vregs) {
                dm |= 1u128 << lid;
            }
        }
        let mut um = 0u128;
        for &v in ci.vreg_uses.get(..usize::from(ci.vreg_use_len)).unwrap_or(&[]) {
            if let Some(lid) = map_vreg(v, &mut vreg_ids, &mut n_vregs) {
                um |= 1u128 << lid;
            }
        }
        vdef_masks[i] = dm;
        vuse_masks[i] = um;
    }

    // Seed live-out with registers defined without a subsequent intra-slice consumer (and for loops,
    // upward-exposed registers that remain live across the backedge).
    let mut upward_gpr = 0u32;
    let mut upward_fp = 0u32;
    let mut upward_v = 0u128;
    let mut seen_def_gpr = 0u32;
    let mut seen_def_fp = 0u32;
    let mut seen_def_v = 0u128;
    let mut unconsumed_gpr = 0u32;
    let mut unconsumed_fp = 0u32;
    let mut unconsumed_v = 0u128;

    for (i, ci) in infos.iter().enumerate().take(n) {
        let ug = ci.phys_gpr_uses & 0x7fff_ffff;
        let uf = ci.phys_fp_uses;
        let uv = vuse_masks[i];
        upward_gpr |= ug & !seen_def_gpr;
        upward_fp |= uf & !seen_def_fp;
        upward_v |= uv & !seen_def_v;

        unconsumed_gpr &= !ug;
        unconsumed_fp &= !uf;
        unconsumed_v &= !uv;

        let dg = ci.phys_gpr_defs & 0x7fff_ffff;
        let df = ci.phys_fp_defs;
        let dv = vdef_masks[i];
        seen_def_gpr |= dg;
        seen_def_fp |= df;
        seen_def_v |= dv;
        unconsumed_gpr |= dg;
        unconsumed_fp |= df;
        unconsumed_v |= dv;
    }

    let mut live_gpr = unconsumed_gpr | if is_loop { upward_gpr } else { 0 };
    let mut live_fp = unconsumed_fp | if is_loop { upward_fp } else { 0 };
    let mut live_v = unconsumed_v | if is_loop { upward_v } else { 0 };

    let mut peak = live_gpr
        .count_ones()
        .saturating_add(live_fp.count_ones())
        .saturating_add(live_v.count_ones());

    for i in (0..n).rev() {
        let ci = infos[i];
        let dg = ci.phys_gpr_defs & 0x7fff_ffff;
        let df = ci.phys_fp_defs;
        let dv = vdef_masks[i];
        let ug = ci.phys_gpr_uses & 0x7fff_ffff;
        let uf = ci.phys_fp_uses;
        let uv = vuse_masks[i];

        // Simultaneous live set while executing `i` (inputs read while outputs written).
        let during = (live_gpr | dg | ug)
            .count_ones()
            .saturating_add((live_fp | df | uf).count_ones())
            .saturating_add((live_v | dv | uv).count_ones());
        if during > peak {
            peak = during;
        }

        live_gpr = (live_gpr & !dg) | ug;
        live_fp = (live_fp & !df) | uf;
        live_v = (live_v & !dv) | uv;

        let before = live_gpr
            .count_ones()
            .saturating_add(live_fp.count_ones())
            .saturating_add(live_v.count_ones());
        if before > peak {
            peak = before;
        }
    }

    u16_of(peak)
}

/// Exact Karp maximum cycle mean (in millicycles) on a small directed graph `adj[0..m][0..m]`
/// where every edge has loop distance `d = 1` and non-negative integer latency (`-1` = no edge).
fn karp_max_cycle_mean_mc(adj: &[[i32; MAX_REC_NODES]; MAX_REC_NODES], m: usize) -> u32 {
    if m == 0 {
        return 0;
    }
    const NEG_INF: i32 = i32::MIN / 4;
    let mut dp = [[NEG_INF; MAX_REC_NODES]; MAX_REC_NODES + 1];
    for cell in dp[0].iter_mut().take(m) {
        *cell = 0;
    }

    for k in 0..m {
        for (u, row) in adj.iter().enumerate().take(m) {
            let cur = dp[k][u];
            if cur <= NEG_INF / 2 {
                continue;
            }
            for (v, &w) in row.iter().enumerate().take(m) {
                if w >= 0 {
                    let cand = cur.saturating_add(w);
                    if cand > dp[k + 1][v] {
                        dp[k + 1][v] = cand;
                    }
                }
            }
        }
    }

    let mut best_mc = 0u32;
    for (v, &fm) in dp[m].iter().enumerate().take(m) {
        if fm <= NEG_INF / 2 {
            continue;
        }
        let mut min_ratio_mc = u32::MAX;
        let mut saw_any = false;
        for (k, dp_row) in dp.iter().enumerate().take(m) {
            let fk = dp_row[v];
            if fk <= NEG_INF / 2 {
                continue;
            }
            saw_any = true;
            let diff = fm.saturating_sub(fk);
            let ratio_mc = if diff <= 0 {
                0
            } else {
                let num = u64::try_from(diff).unwrap_or(0).saturating_mul(1000);
                let den = u64::try_from(m - k).unwrap_or(1);
                u32::try_from(num.div_ceil(den)).unwrap_or(u32::MAX)
            };
            if ratio_mc < min_ratio_mc {
                min_ratio_mc = ratio_mc;
            }
        }
        if saw_any && min_ratio_mc > best_mc {
            best_mc = min_ratio_mc;
        }
    }
    best_mc
}

#[derive(Clone, Copy)]
struct BackEdge {
    from: u8,
    to: u8,
    lat: u8,
    is_mem: bool,
}

/// Core stack-only `Facile` analyzer over an ordered slice of instructions (`n <= FACILE_MAX_INSTS`).
fn analyze_indexed_ops(
    func: &MFunc<'_>,
    inst_indices: &[usize],
    is_loop: bool,
    target: FacileTarget,
) -> FacileCostVector {
    let n = inst_indices.len().min(FACILE_MAX_INSTS);
    if n == 0 {
        return FacileCostVector {
            t_loop_millicycles: 0,
            l_crit_millicycles: 0,
            fused_uops: 0,
            peak_regs: 0,
            code_bytes: 0,
            binding_bottleneck: FacileBottleneck::Frontend,
        };
    }

    let active_ports = target.active_port_mask();
    let mut ops = [MOp::Nop; FACILE_MAX_INSTS];
    let mut infos = [FacileOpInfo::EMPTY; FACILE_MAX_INSTS];

    for (i, &g_idx) in inst_indices.iter().enumerate().take(n) {
        let op = func.ops.get(g_idx).copied().unwrap_or(MOp::Nop);
        let flags = func.flags.get(g_idx).copied().unwrap_or(MInstFlags::NONE);
        let vdef = func.vflag_def.get(g_idx).copied().unwrap_or(NO_VFLAG);
        let vuse = func.vflag_use.get(g_idx).copied().unwrap_or(NO_VFLAG);
        ops[i] = op;
        infos[i] = classify_facile_op(op, flags, vdef, vuse, target);
    }

    // 1. Apply exact target macro-op fusion across adjacent instruction pairs.
    let mut fused_zero_edge = [false; FACILE_MAX_INSTS];
    let mut i = 0usize;
    while i + 1 < n {
        let a = ops[i];
        let b = ops[i + 1];
        if target.fuses_cmp_br && ((is_cmp_br_fusible(&a) && is_flag_cond_branch(&b)) || is_cbz_pair(&a, &b)) {
            infos[i].port_mask = clamp_port_mask(PORT_INT_BR, active_ports);
            infos[i + 1].decode_uops = 0;
            infos[i + 1].issue_uops = 0;
            infos[i + 1].port_uops = 0;
            infos[i + 1].port_mask = 0;
            infos[i + 1].lat = 0;
            fused_zero_edge[i + 1] = true;
            i += 2;
            continue;
        }
        if target.fuses_adrp_add && is_adrp_add_pair(&a, &b) {
            infos[i + 1].decode_uops = 0;
            infos[i + 1].issue_uops = 0;
            infos[i + 1].port_uops = 0;
            infos[i + 1].port_mask = 0;
            infos[i + 1].lat = 0;
            fused_zero_edge[i + 1] = true;
            i += 2;
            continue;
        }
        if target.fuses_adrp_add && is_adrp_ldr_pair(&a, &b) {
            infos[i].port_uops = 0;
            infos[i].port_mask = 0;
            infos[i + 1].decode_uops = 0;
            fused_zero_edge[i + 1] = true;
            i += 2;
            continue;
        }
        i += 1;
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
            uops_by_mask[m] = uops_by_mask[m].saturating_add(u32::from(ci.port_uops));
        }
    }

    let fe_mc = div_ceil_mc(fused_uops, u32::from(target.decode_width.max(1)));
    let issue_mc = div_ceil_mc(issued_uops, u32::from(target.issue_width.max(1)));
    let ports_mc = compute_hall_ports_mc(&uops_by_mask, target);

    // 3. Build intra-iteration (`d = 0`) register RAW and `staticdeps` store->load forwarding DAGs.
    let mut d0_reg_succs = [0u128; FACILE_MAX_INSTS];
    let mut d0_mem_succs = [0u128; FACILE_MAX_INSTS];
    let mut last_gpr_def = [None::<usize>; 32];
    let mut last_fp_def = [None::<usize>; 32];
    let mut last_flag_def: Option<usize> = None;

    for v in 0..n {
        let iv = infos[v];

        // Physical GPR RAW edges from most recent defs.
        let mut g_uses = iv.phys_gpr_uses;
        while g_uses != 0 {
            let r = to_idx_u32(g_uses.trailing_zeros());
            g_uses &= g_uses - 1;
            if let Some(u) = last_gpr_def[r] {
                d0_reg_succs[u] |= 1u128 << v;
            }
        }
        // Physical FP/SIMD RAW edges from most recent defs.
        let mut f_uses = iv.phys_fp_uses;
        while f_uses != 0 {
            let r = to_idx_u32(f_uses.trailing_zeros());
            f_uses &= f_uses - 1;
            if let Some(u) = last_fp_def[r] {
                d0_reg_succs[u] |= 1u128 << v;
            }
        }
        // Architectural flag RAW edge.
        if iv.reads_flags
            && let Some(u) = last_flag_def
        {
            d0_reg_succs[u] |= 1u128 << v;
        }
        // Virtual register RAW edges (scan backward for most recent def of each used VReg).
        for &vu in iv.vreg_uses.get(..usize::from(iv.vreg_use_len)).unwrap_or(&[]) {
            for u in (0..v).rev() {
                let defs = infos[u].vreg_defs.get(..usize::from(infos[u].vreg_def_len)).unwrap_or(&[]);
                if defs.contains(&vu) {
                    d0_reg_succs[u] |= 1u128 << v;
                    break;
                }
            }
        }
        // `staticdeps` intra-iteration store->load forwarding edges.
        if iv.mem.is_load {
            for u in (0..v).rev() {
                if mem_may_forward_same_iter(infos[u].mem, iv.mem) {
                    d0_mem_succs[u] |= 1u128 << v;
                    if infos[u].mem.base == iv.mem.base
                        && infos[u].mem.off.is_some()
                        && infos[u].mem.off == iv.mem.off
                        && infos[u].mem.bytes >= iv.mem.bytes
                    {
                        break;
                    }
                }
            }
        }

        // Update most recent defs after recording uses.
        let mut g_defs = iv.phys_gpr_defs;
        while g_defs != 0 {
            let r = to_idx_u32(g_defs.trailing_zeros());
            g_defs &= g_defs - 1;
            last_gpr_def[r] = Some(v);
        }
        let mut f_defs = iv.phys_fp_defs;
        while f_defs != 0 {
            let r = to_idx_u32(f_defs.trailing_zeros());
            f_defs &= f_defs - 1;
            last_fp_def[r] = Some(v);
        }
        if iv.writes_flags {
            last_flag_def = Some(v);
        }
    }

    // 4. Compute intra-iteration critical path `L_crit` (including intra-iteration forwarding).
    let fwd_lat = i32::from(target.store_to_load_fwd_latency.max(1));
    let mut crit_start = [0i32; FACILE_MAX_INSTS];
    let mut l_crit_cycles = 0i32;
    for u in 0..n {
        let u_start = crit_start[u];
        let u_lat = i32::from(infos[u].lat);
        let u_done = u_start.saturating_add(u_lat);
        if u_done > l_crit_cycles {
            l_crit_cycles = u_done;
        }

        let mut rmask = d0_reg_succs[u];
        while rmask != 0 {
            let v = to_idx_u32(rmask.trailing_zeros());
            rmask &= rmask - 1;
            let edge_w = if v == u + 1 && fused_zero_edge[v] { 0 } else { u_lat };
            let cand = u_start.saturating_add(edge_w);
            if cand > crit_start[v] {
                crit_start[v] = cand;
            }
        }
        let mut mmask = d0_mem_succs[u];
        while mmask != 0 {
            let v = to_idx_u32(mmask.trailing_zeros());
            mmask &= mmask - 1;
            let cand = u_start.saturating_add(fwd_lat);
            if cand > crit_start[v] {
                crit_start[v] = cand;
            }
        }
    }
    let l_crit_millicycles = u32::try_from(l_crit_cycles)
        .unwrap_or(0)
        .saturating_mul(1000);

    // 5. Loop-carried (`d = 1`) recurrence & `staticdeps` memory-carried Karp `RecMII`.
    let mut rec_mii_reg_mc = 0u32;
    let mut rec_mii_all_mc = 0u32;

    if is_loop {
        let mut back_edges = [BackEdge { from: 0, to: 0, lat: 0, is_mem: false }; FACILE_MAX_INSTS * 2];
        let mut n_back = 0usize;
        let mut push_back = |from: usize, to: usize, lat: u8, is_mem: bool| {
            if n_back < back_edges.len() {
                back_edges[n_back] = BackEdge {
                    from: u8::try_from(from).unwrap_or(0),
                    to: u8::try_from(to).unwrap_or(0),
                    lat,
                    is_mem,
                };
                n_back += 1;
            }
        };

        // 5a. Upward-exposed GPR & FP reads connect from the block's last def (`d = 1`).
        let mut killed_gpr = 0u32;
        let mut killed_fp = 0u32;
        for v in 0..n {
            let iv = infos[v];
            let mut g_up = (iv.phys_gpr_uses & 0x7fff_ffff) & !killed_gpr;
            while g_up != 0 {
                let r = to_idx_u32(g_up.trailing_zeros());
                g_up &= g_up - 1;
                if let Some(u) = last_gpr_def[r] {
                    push_back(u, v, infos[u].lat.max(1), false);
                }
            }
            let mut f_up = iv.phys_fp_uses & !killed_fp;
            while f_up != 0 {
                let r = to_idx_u32(f_up.trailing_zeros());
                f_up &= f_up - 1;
                if let Some(u) = last_fp_def[r] {
                    push_back(u, v, infos[u].lat.max(1), false);
                }
            }
            killed_gpr |= iv.phys_gpr_defs & 0x7fff_ffff;
            killed_fp |= iv.phys_fp_defs;
        }

        // 5b. SSA latch `ParallelCopy` backedges (`(dst, src)` feeds upward-exposed `dst` reads).
        for (p_idx, &op) in ops.iter().enumerate().take(n) {
            if let MOp::ParallelCopy { start, len } = op {
                let cs = to_idx_u32(start);
                let ce = cs.saturating_add(usize::from(len)).min(func.copy_pairs.len());
                for &(dst, src) in func.copy_pairs.get(cs..ce).unwrap_or(&[]) {
                    if let (MReg::V(vd), MReg::V(vs)) = (dst, src) {
                        let mut producer = None;
                        for u in (0..p_idx).rev() {
                            let defs = infos[u]
                                .vreg_defs
                                .get(..usize::from(infos[u].vreg_def_len))
                                .unwrap_or(&[]);
                            if defs.contains(&vs.0) {
                                producer = Some(u);
                                break;
                            }
                        }
                        if let Some(u) = producer {
                            for (v, iv) in infos.iter().enumerate().take(n) {
                                let uses = iv
                                    .vreg_uses
                                    .get(..usize::from(iv.vreg_use_len))
                                    .unwrap_or(&[]);
                                if uses.contains(&vd.0) {
                                    push_back(u, v, infos[u].lat.max(1), false);
                                }
                            }
                        }
                    }
                }
            }
        }

        // 5c. Compute per-base net constant stride across the loop body for `staticdeps`.
        let mut stride_regs = [MReg::XZR; 16];
        let mut stride_vals = [0i64; 16];
        let mut stride_valid = [false; 16];
        let mut n_strides = 0usize;
        for ci in infos.iter().take(n) {
            if let Some((reg, delta)) = ci.stride_update {
                let mut found = None;
                for (s, &sr) in stride_regs.iter().enumerate().take(n_strides) {
                    if sr == reg {
                        found = Some(s);
                        break;
                    }
                }
                if let Some(s) = found {
                    stride_vals[s] = stride_vals[s].saturating_add(i64::from(delta));
                } else if n_strides < stride_regs.len() {
                    stride_regs[n_strides] = reg;
                    stride_vals[n_strides] = i64::from(delta);
                    stride_valid[n_strides] = true;
                    n_strides += 1;
                }
            }
        }
        // Invalidate any tracked stride register overwritten by a non-constant instruction.
        for ci in infos.iter().take(n) {
            for s in 0..n_strides {
                if !stride_valid[s] {
                    continue;
                }
                let reg = stride_regs[s];
                let writes_reg = match reg {
                    MReg::P(PReg::Gpr(r)) if r <= 30 => (ci.phys_gpr_defs & (1u32 << r)) != 0,
                    MReg::V(v) => ci
                        .vreg_defs
                        .get(..usize::from(ci.vreg_def_len))
                        .unwrap_or(&[])
                        .contains(&v.0),
                    _ => false,
                };
                if writes_reg && ci.stride_update.is_none_or(|(sr, _)| sr != reg) {
                    stride_valid[s] = false;
                }
            }
        }

        // 5d. `staticdeps` loop-carried (`d = 1`) store->load forwarding edges.
        for u in 0..n {
            if !infos[u].mem.is_store {
                continue;
            }
            let base_stride = infos[u].mem.base.and_then(|base| {
                for s in 0..n_strides {
                    if stride_regs[s] == base {
                        return if stride_valid[s] { Some(stride_vals[s]) } else { None };
                    }
                }
                Some(0i64)
            });
            for v in 0..n {
                if !infos[v].mem.is_load {
                    continue;
                }
                if mem_may_forward_next_iter(infos[u].mem, infos[v].mem, base_stride) {
                    push_back(u, v, target.store_to_load_fwd_latency.max(1), true);
                }
            }
        }

        // 5e. Condense `d = 0` DAG paths onto `V_back` (`m <= MAX_REC_NODES`) and run Karp twice
        //     (register-only vs. register + `staticdeps` memory-carried).
        let mut rec_nodes = [0usize; MAX_REC_NODES];
        let mut inst_to_node = [u8::MAX; FACILE_MAX_INSTS];
        let mut m = 0usize;
        for be in back_edges.iter().take(n_back) {
            let tgt = usize::from(be.to);
            if inst_to_node[tgt] == u8::MAX && m < MAX_REC_NODES {
                inst_to_node[tgt] = u8::try_from(m).unwrap_or(u8::MAX);
                rec_nodes[m] = tgt;
                m += 1;
            }
        }

        if m > 0 {
            let mut adj_reg = [[-1i32; MAX_REC_NODES]; MAX_REC_NODES];
            let mut adj_all = [[-1i32; MAX_REC_NODES]; MAX_REC_NODES];

            for src_node in 0..m {
                let start_inst = rec_nodes[src_node];
                let mut dist_reg = [-1i32; FACILE_MAX_INSTS];
                let mut dist_all = [-1i32; FACILE_MAX_INSTS];
                dist_reg[start_inst] = 0;
                dist_all[start_inst] = 0;

                for u in start_inst..n {
                    let dr = dist_reg[u];
                    let da = dist_all[u];
                    if dr < 0 && da < 0 {
                        continue;
                    }
                    let u_lat = i32::from(infos[u].lat);
                    let mut rmask = d0_reg_succs[u];
                    while rmask != 0 {
                        let v = to_idx_u32(rmask.trailing_zeros());
                        rmask &= rmask - 1;
                        let edge_w = if v == u + 1 && fused_zero_edge[v] { 0 } else { u_lat };
                        if dr >= 0 {
                            let cand = dr.saturating_add(edge_w);
                            if cand > dist_reg[v] {
                                dist_reg[v] = cand;
                            }
                        }
                        if da >= 0 {
                            let cand = da.saturating_add(edge_w);
                            if cand > dist_all[v] {
                                dist_all[v] = cand;
                            }
                        }
                    }
                    if da >= 0 {
                        let mut mmask = d0_mem_succs[u];
                        while mmask != 0 {
                            let v = to_idx_u32(mmask.trailing_zeros());
                            mmask &= mmask - 1;
                            let cand = da.saturating_add(fwd_lat);
                            if cand > dist_all[v] {
                                dist_all[v] = cand;
                            }
                        }
                    }
                }

                for be in back_edges.iter().take(n_back) {
                    let from = usize::from(be.from);
                    let to = usize::from(be.to);
                    let dst_node = usize::from(inst_to_node[to]);
                    if dst_node >= m {
                        continue;
                    }
                    let bl = i32::from(be.lat);
                    if !be.is_mem && dist_reg[from] >= 0 {
                        let total = dist_reg[from].saturating_add(bl);
                        if total > adj_reg[src_node][dst_node] {
                            adj_reg[src_node][dst_node] = total;
                        }
                    }
                    if dist_all[from] >= 0 {
                        let total = dist_all[from].saturating_add(bl);
                        if total > adj_all[src_node][dst_node] {
                            adj_all[src_node][dst_node] = total;
                        }
                    }
                }
            }

            rec_mii_reg_mc = karp_max_cycle_mean_mc(&adj_reg, m);
            rec_mii_all_mc = karp_max_cycle_mean_mc(&adj_all, m);
        }
    }

    let peak_regs = compute_peak_regs(&infos, n, is_loop);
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

    FacileCostVector {
        t_loop_millicycles,
        l_crit_millicycles,
        fused_uops,
        peak_regs,
        code_bytes,
        binding_bottleneck,
    }
}

// -----------------------------------------------------------------------------
// 5. Public Entry Points (`analyze_mfunc_block`, `analyze_window_with_order`)
// -----------------------------------------------------------------------------

/// Analyzes basic block `block` of `func` with the analytical `Facile` + `staticdeps` cost model.
///
/// Caps analysis cleanly at [`FACILE_MAX_INSTS`] (`128`) instructions so cost evaluation stays
/// strictly `O(1)` bounded and stack-only.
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

    for &local in order.iter().take(body_len) {
        let g = w_start.saturating_add(local);
        if g < n_ops {
            indices[count] = g;
            count += 1;
        }
    }
    if include_tail_branch {
        let tail = w_start.saturating_add(order.len());
        if tail < n_ops && count < FACILE_MAX_INSTS {
            indices[count] = tail;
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
