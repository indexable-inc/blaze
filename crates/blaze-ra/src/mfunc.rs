//! Typed AArch64 machine SSA, structural verification and register allocation costs.
//!
//! Replaces `u32`-word disassembly (`mach_a64.rs`) with a strongly typed, safety-by-construction
//! Structure-of-Arrays (SoA) machine IR backed by the caller's explicit [`Alloc`]:
//! - Separate [`PReg::Gpr`], [`PReg::Sp`], [`PReg::Xzr`], [`PReg::V`], and [`PReg::Nzcv`]
//!   variants make ARM64 register-31 `SP` vs `XZR` confusion impossible at the type level.
//! - Explicit virtual flags (`vflag_def`, `vflag_use`) enforce the architectural single-live-NZCV
//!   invariant both pre-RA (SSA) and post-RA.
//! - Instruction metadata ([`MNote`]) stays attached through allocation for final encoding.

use core::fmt;
use core::ops::Range;

use blaze_cfg_layout::scalar::{ceil_usize, to_idx, trunc_u32, u32_of};
use blaze_enc_a64::enc::{self, Cond, Lse, Size};
use blaze_own::{Alloc, DropWith, LinearGuard, blaze_int::{Cast, idx}, cap};
use blaze_tier::{Os, RelocKind};

/// Byte offset of the Windows ARM64 TLS array in the thread environment block at X18.
pub const TEB_TLS_ARRAY_OFFSET: i32 = 0x58;

/// Sentinel `vflag_def` / `vflag_use` value meaning "no virtual flag".
pub const NO_VFLAG: u32 = u32::MAX;

/// Sentinel `note_idx` / `MNote::next` value meaning "no attached note".
pub const NO_NOTE: u32 = u32::MAX;

/// Conservative default GPR bitmask live at `ret`: `X0..=X7`, `X19..=X30`, and `SP`.
pub const DEFAULT_RET_LIVE_GPRS: u32 = 0xfff8_00ff;

/// Single canonical AAPCS64 register & compact-unwind table shared by `mra`, `mra_fast`,
/// `misel`, `edge_csel`, and `shrink_wrap` (Rule 30: one concept, one home).
pub mod a64_abi {
    /// Callee-saved GPRs (`X19..=X28`; `X29`/`X30` appended only when leaf frame allows).
    pub const CALLEE_SAVED_GPRS: [u8; 10] = [19, 20, 21, 22, 23, 24, 25, 26, 27, 28];

    /// X23 hostcalls, X24..X26 slice state and X27 metering stay pinned across tiers.
    /// Keep these bits in the ABI save masks so explicit physical writes remain visible.
    pub const SFI_PINNED_GPR_MASK: u32 = 0b1_1111 << 23;

    /// Callee-saved low halves (`D8..=D15`). AAPCS64 preserves no full Q register.
    pub const CALLEE_SAVED_FPS: [u8; 8] = [8, 9, 10, 11, 12, 13, 14, 15];

    /// Canonical ARM64 compact-unwind callee-saved GPR pairs (`(lo, hi)`).
    pub const UNWIND_X_PAIRS: [(u8, u8); 5] = [
        (19, 20),
        (21, 22),
        (23, 24),
        (25, 26),
        (27, 28),
    ];

    /// Canonical ARM64 compact-unwind callee-saved FP pairs (`(lo, hi)`).
    pub const UNWIND_D_PAIRS: [(u8, u8); 4] = [
        (8, 9),
        (10, 11),
        (12, 13),
        (14, 15),
    ];

    /// Bitmask of callee-saved GPRs (`X19..=X29`: bits 19..=29).
    pub const CALLEE_SAVED_GPR_MASK: u32 = 0x3ff8_0000;

    /// Bitmask of callee-saved GPRs including `LR` (`X19..=X30`: bits 19..=30) for zero-call leaves.
    pub const CALLEE_SAVED_GPR_LEAF_LR_MASK: u32 = 0x7ff8_0000;

    /// Bitmask of callee-saved low halves (`D8..=D15`: bits 8..=15).
    pub const CALLEE_SAVED_FP_MASK: u32 = 0x0000_ff00;

    /// Bitmask of AAPCS64 call argument / indirect-result physical regs (`X0..=X8`, `V0..=V7`).
    pub const CALL_ARG_PHYS_MASK: u64 = 0x0000_01ff | (0x0000_00ffu64 << 32);

    /// Union of AAPCS64 (`X0..=X8`, `V0..=V7`) and `InternalFast` (`X9..=X15`, `V16..=V23`)
    /// call argument physical registers.
    pub const ALL_CALL_ARG_PHYS_MASK: u64 =
        CALL_ARG_PHYS_MASK | 0x0000_fe00 | (0x00ff_0000u64 << 32);

    /// Bitmask of AAPCS64 return-value physical regs (`X0..=X7`, `V0..=V7`).
    pub const RET_VAL_PHYS_MASK: u64 = 0x0000_00ff | (0x0000_00ffu64 << 32);

    /// Combined mask of saved GPRs (`X19..=X30`), `SP` (bit 31), and `D8..=D15`.
    pub const CALLEE_SAVED_WITH_SP_MASK: u64 =
        u32_to_u64(CALLEE_SAVED_GPR_LEAF_LR_MASK)
            | (1u64 << 31)
            | (u32_to_u64(CALLEE_SAVED_FP_MASK) << 32);

    #[inline]
    const fn u32_to_u64(v: u32) -> u64 {
        super::Cast::<u32, u64>::widen(v)
    }

    /// True if GPR hardware number `r` is callee-saved (`X19..=X28`, plus `X29`/`X30` if `include_fp_lr`).
    #[inline]
    pub const fn is_callee_saved_gpr(r: u8, include_fp_lr: bool) -> bool {
        let mask = if include_fp_lr {
            CALLEE_SAVED_GPR_LEAF_LR_MASK
        } else {
            CALLEE_SAVED_GPR_MASK & !(1u32 << 29)
        };
        r < 32 && (mask & (1u32 << r)) != 0
    }

    /// True if the low 64 bits of register `v` are callee-saved (`D8..=D15`).
    #[inline]
    pub const fn is_callee_saved_fp(v: u8) -> bool {
        v < 32 && (CALLEE_SAVED_FP_MASK & (1u32 << v)) != 0
    }

    /// True if `(hi, lo)` matches one of ARM64's canonical compact-unwind GPR pairs.
    #[inline]
    pub const fn is_canonical_unwind_x_pair(hi: u8, lo: u8) -> bool {
        let mut pairs = UNWIND_X_PAIRS.as_slice();
        while let Some((&(p_lo, p_hi), rest)) = pairs.split_first() {
            if lo == p_lo && hi == p_hi {
                return true;
            }
            pairs = rest;
        }
        false
    }

    /// True if `(hi, lo)` matches one of ARM64's canonical compact-unwind FP pairs.
    #[inline]
    pub const fn is_canonical_unwind_d_pair(hi: u8, lo: u8) -> bool {
        let mut pairs = UNWIND_D_PAIRS.as_slice();
        while let Some((&(p_lo, p_hi), rest)) = pairs.split_first() {
            if lo == p_lo && hi == p_hi {
                return true;
            }
            pairs = rest;
        }
        false
    }

    const _: () = {
        let mut gpr_bits = 0u32;
        let mut registers = CALLEE_SAVED_GPRS.as_slice();
        while let Some((&reg, rest)) = registers.split_first() {
            gpr_bits |= 1u32 << reg;
            registers = rest;
        }
        assert!(gpr_bits | (1u32 << 29) == CALLEE_SAVED_GPR_MASK);
        assert!(gpr_bits | (1u32 << 29) | (1u32 << 30) == CALLEE_SAVED_GPR_LEAF_LR_MASK);

        let mut pair_gpr_bits = 0u32;
        let mut pairs = UNWIND_X_PAIRS.as_slice();
        while let Some((&(lo, hi), rest)) = pairs.split_first() {
            assert!(hi == lo + 1);
            pair_gpr_bits |= (1u32 << lo) | (1u32 << hi);
            pairs = rest;
        }
        assert!(pair_gpr_bits == gpr_bits);

        let mut fp_bits = 0u32;
        let mut registers = CALLEE_SAVED_FPS.as_slice();
        while let Some((&reg, rest)) = registers.split_first() {
            fp_bits |= 1u32 << reg;
            registers = rest;
        }
        assert!(fp_bits == CALLEE_SAVED_FP_MASK);

        let mut pair_fp_bits = 0u32;
        let mut pairs = UNWIND_D_PAIRS.as_slice();
        while let Some((&(lo, hi), rest)) = pairs.split_first() {
            assert!(hi == lo + 1);
            pair_fp_bits |= (1u32 << lo) | (1u32 << hi);
            pairs = rest;
        }
        assert!(pair_fp_bits == fp_bits);
        assert!((super::DEFAULT_RET_LIVE_GPRS & CALLEE_SAVED_GPR_LEAF_LR_MASK) == CALLEE_SAVED_GPR_LEAF_LR_MASK);
    };
}

// -----------------------------------------------------------------------------
// Zero-`as` numeric conversion helpers
// -----------------------------------------------------------------------------

#[inline]
const fn u8_to_u32(v: u8) -> u32 {
    u32::from_le_bytes([v, 0, 0, 0])
}

/// Halfword of a zero-extended immediate, numbered from the least significant end.
#[inline]
pub const fn chunk16(v: u64, hw: u32) -> u32 {
    if hw >= 4 {
        return 0;
    }
    let shifted = v >> (hw * 16);
    trunc_u32(shifted) & 0xffff
}

// -----------------------------------------------------------------------------
// Core typed identifiers & operands (Rules 73, 76, 85)
// -----------------------------------------------------------------------------

/// SSA virtual register identifier (index into [`MFunc::vreg_class`]).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct VReg(pub u32);

/// Register bank and width class of a [`VReg`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum VRegClass {
    /// 32-bit general-purpose integer (`W` view).
    Gpr32,
    /// 64-bit general-purpose integer or pointer (`X` view).
    Gpr64,
    /// 32-bit IEEE-754 scalar float (`S` view).
    Fp32,
    /// 64-bit IEEE-754 scalar float (`D` view).
    Fp64,
    /// 128-bit NEON SIMD vector (`Q`/`V` view).
    Vec128,
    /// Explicit virtual NZCV condition flags.
    Nzcv,
}

impl VRegClass {
    #[inline]
    pub const fn is_gpr(self) -> bool {
        matches!(self, Self::Gpr32 | Self::Gpr64)
    }

    #[inline]
    pub const fn is_fp_or_vec(self) -> bool {
        matches!(self, Self::Fp32 | Self::Fp64 | Self::Vec128)
    }

    #[inline]
    pub const fn is_flags(self) -> bool {
        matches!(self, Self::Nzcv)
    }
}

/// Physical AArch64 register with type-level separation of `SP` vs `XZR` (both hardware reg 31).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum PReg {
    /// General-purpose register `X0..=X30` (`0..=30`; never 31).
    Gpr(u8),
    /// Stack pointer (`SP`). Only legal in `SP`-accepting operand positions.
    Sp,
    /// Zero register (`XZR` / `WZR`). Only legal in `ZR`-accepting operand positions.
    Xzr,
    /// SIMD / FP register `V0..=V31` (`0..=31`).
    V(u8),
    /// Physical `NZCV` condition flags register.
    Nzcv,
}

impl PReg {
    pub const X0: Self = Self::Gpr(0);
    pub const X1: Self = Self::Gpr(1);
    pub const X2: Self = Self::Gpr(2);
    pub const X3: Self = Self::Gpr(3);
    pub const X4: Self = Self::Gpr(4);
    pub const X5: Self = Self::Gpr(5);
    pub const X6: Self = Self::Gpr(6);
    pub const X7: Self = Self::Gpr(7);
    pub const X8: Self = Self::Gpr(8);
    pub const X9: Self = Self::Gpr(9);
    pub const X10: Self = Self::Gpr(10);
    pub const X11: Self = Self::Gpr(11);
    pub const X12: Self = Self::Gpr(12);
    pub const X13: Self = Self::Gpr(13);
    pub const X14: Self = Self::Gpr(14);
    pub const X15: Self = Self::Gpr(15);
    pub const X16: Self = Self::Gpr(16);
    pub const X17: Self = Self::Gpr(17);
    pub const X18: Self = Self::Gpr(18);
    pub const X19: Self = Self::Gpr(19);
    pub const X20: Self = Self::Gpr(20);
    pub const X21: Self = Self::Gpr(21);
    pub const X22: Self = Self::Gpr(22);
    pub const X23: Self = Self::Gpr(23);
    pub const X24: Self = Self::Gpr(24);
    pub const X25: Self = Self::Gpr(25);
    pub const X26: Self = Self::Gpr(26);
    pub const X27: Self = Self::Gpr(27);
    pub const X28: Self = Self::Gpr(28);
    pub const FP: Self = Self::Gpr(29);
    pub const LR: Self = Self::Gpr(30);

    /// Hardware 5-bit register number for a GPR-or-`XZR` operand (`Sp` is rejected).
    #[inline]
    pub const fn gpr_or_zr_enc(self) -> Option<u32> {
        match self {
            Self::Gpr(r) if r <= 30 => Some(u8_to_u32(r)),
            Self::Xzr => Some(enc::ZR),
            Self::Gpr(_) | Self::Sp | Self::V(_) | Self::Nzcv => None,
        }
    }

    /// Hardware 5-bit register number for a GPR-or-`SP` operand (`Xzr` is rejected).
    #[inline]
    pub const fn gpr_or_sp_enc(self) -> Option<u32> {
        match self {
            Self::Gpr(r) if r <= 30 => Some(u8_to_u32(r)),
            Self::Sp => Some(enc::SP),
            Self::Gpr(_) | Self::Xzr | Self::V(_) | Self::Nzcv => None,
        }
    }

    /// Hardware 5-bit register number for a SIMD/FP `V0..=V31` operand.
    #[inline]
    pub const fn vec_enc(self) -> Option<u32> {
        match self {
            Self::V(r) if r <= 31 => Some(u8_to_u32(r)),
            Self::V(_) | Self::Gpr(_) | Self::Sp | Self::Xzr | Self::Nzcv => None,
        }
    }

    /// Whether `self` is an architecturally valid register encoding (independent of OS).
    #[inline]
    pub const fn is_arch_valid(self) -> bool {
        match self {
            Self::Gpr(r) => r <= 30,
            Self::V(r) => r <= 31,
            Self::Sp | Self::Xzr | Self::Nzcv => true,
        }
    }

    /// Whether `self` is reserved by the platform ABI (`X18` on macOS and Windows).
    #[inline]
    pub const fn is_os_reserved(self, os: Os) -> bool {
        matches!((self, os), (Self::Gpr(18), Os::MacOs | Os::Windows))
    }
}

/// Machine register operand: either an SSA virtual register or a physical AArch64 register.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum MReg {
    V(VReg),
    P(PReg),
}

impl MReg {
    pub const SP: Self = Self::P(PReg::Sp);
    pub const XZR: Self = Self::P(PReg::Xzr);
    pub const NZCV: Self = Self::P(PReg::Nzcv);

    #[inline]
    pub const fn v(id: u32) -> Self {
        Self::V(VReg(id))
    }

    #[inline]
    pub const fn p(reg: PReg) -> Self {
        Self::P(reg)
    }

    #[inline]
    pub const fn gpr(r: u8) -> Self {
        Self::P(PReg::Gpr(r))
    }

    #[inline]
    pub const fn vec(r: u8) -> Self {
        Self::P(PReg::V(r))
    }

    #[inline]
    pub const fn is_virtual(self) -> bool {
        matches!(self, Self::V(_))
    }

    #[inline]
    pub const fn as_phys(self) -> Option<PReg> {
        match self {
            Self::P(p) => Some(p),
            Self::V(_) => None,
        }
    }

    #[inline]
    pub const fn as_virt(self) -> Option<VReg> {
        match self {
            Self::V(v) => Some(v),
            Self::P(_) => None,
        }
    }
}

/// Basic block index in [`MFunc::block_insts`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct MBlock(pub u32);

/// Instruction index in [`MFunc::ops`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct MInst(pub u32);

/// Shifted-register ALU shift kind and immediate amount.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum MShift {
    Lsl(u8),
    Lsr(u8),
    Asr(u8),
}

impl MShift {
    #[inline]
    pub const fn kind_bits(self) -> u32 {
        match self {
            Self::Lsl(_) => 0,
            Self::Lsr(_) => 1,
            Self::Asr(_) => 2,
        }
    }

    #[inline]
    pub const fn amount(self) -> u8 {
        match self {
            Self::Lsl(n) | Self::Lsr(n) | Self::Asr(n) => n,
        }
    }
}

/// Extended-register operand extension for `AddExt` / `SubExt`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum MExt {
    Uxtb,
    Uxth,
    Uxtw,
    Sxtw,
}

/// Memory access width and register file classification.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum MemSize {
    B8,
    H16,
    W32,
    X64,
    S32,
    D64,
    Q128,
}

impl MemSize {
    #[inline]
    pub const fn is_fp_or_vec(self) -> bool {
        matches!(self, Self::S32 | Self::D64 | Self::Q128)
    }

    #[inline]
    pub const fn byte_size(self) -> u32 {
        match self {
            Self::B8 => 1,
            Self::H16 => 2,
            Self::W32 | Self::S32 => 4,
            Self::X64 | Self::D64 => 8,
            Self::Q128 => 16,
        }
    }

    #[inline]
    pub const fn scale_shift(self) -> u8 {
        match self {
            Self::B8 => 0,
            Self::H16 => 1,
            Self::W32 | Self::S32 => 2,
            Self::X64 | Self::D64 => 3,
            Self::Q128 => 4,
        }
    }

    #[inline]
    pub const fn to_enc_size(self) -> Option<Size> {
        match self {
            Self::B8 => Some(Size::B),
            Self::H16 => Some(Size::H),
            Self::W32 | Self::S32 => Some(Size::W),
            Self::X64 | Self::D64 => Some(Size::X),
            Self::Q128 => None,
        }
    }
}

/// Memory addressing mode for `Ldr` and `Str`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum AddrMode {
    /// `[base, #off]` (scaled unsigned `imm12` or unscaled signed `simm9` in `-256..=255`).
    BaseOff { base: MReg, off: i32 },
    /// `[base, idx{, lsl #shift}]` (`shift` is `0` or `size.scale_shift()`).
    ScaledIdx { base: MReg, idx: MReg, shift: u8 },
    /// `[base, w_idx, uxtw{ #shift}]` (zero-extended 32-bit index; `shift` is `0` or `size.scale_shift()`).
    UxtwIdx { base: MReg, idx: MReg, shift: u8 },
    /// `[base], #off` (post-index writeback, `off` in `-256..=255`).
    PostIdx { base: MReg, off: i16 },
    /// `[base, #off]!` (pre-index writeback, `off` in `-256..=255`).
    PreIdx { base: MReg, off: i16 },
}

/// AArch64 condition code (typed wrapper over [`blaze_enc_a64::enc::Cond`]).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum MCond {
    Eq = 0,
    Ne = 1,
    Hs = 2,
    Lo = 3,
    Mi = 4,
    Pl = 5,
    Vs = 6,
    Vc = 7,
    Hi = 8,
    Ls = 9,
    Ge = 10,
    Lt = 11,
    Gt = 12,
    Le = 13,
    Al = 14,
    Nv = 15,
}

impl MCond {
    /// Logically opposite condition code (flips bit 0; note `Al`/`Nv` are both unconditional).
    #[inline]
    pub const fn invert(self) -> Self {
        match self {
            Self::Eq => Self::Ne,
            Self::Ne => Self::Eq,
            Self::Hs => Self::Lo,
            Self::Lo => Self::Hs,
            Self::Mi => Self::Pl,
            Self::Pl => Self::Mi,
            Self::Vs => Self::Vc,
            Self::Vc => Self::Vs,
            Self::Hi => Self::Ls,
            Self::Ls => Self::Hi,
            Self::Ge => Self::Lt,
            Self::Lt => Self::Ge,
            Self::Gt => Self::Le,
            Self::Le => Self::Gt,
            Self::Al => Self::Nv,
            Self::Nv => Self::Al,
        }
    }

    #[inline]
    pub const fn to_enc(self) -> Cond {
        match self {
            Self::Eq => Cond::Eq,
            Self::Ne => Cond::Ne,
            Self::Hs => Cond::Hs,
            Self::Lo => Cond::Lo,
            Self::Mi => Cond::Mi,
            Self::Pl => Cond::Pl,
            Self::Vs => Cond::Vs,
            Self::Vc => Cond::Vc,
            Self::Hi => Cond::Hi,
            Self::Ls => Cond::Ls,
            Self::Ge => Cond::Ge,
            Self::Lt => Cond::Lt,
            Self::Gt => Cond::Gt,
            Self::Le => Cond::Le,
            Self::Al => Cond::Al,
            Self::Nv => Cond::Nv,
        }
    }

    #[inline]
    pub const fn from_enc(c: Cond) -> Self {
        match c {
            Cond::Eq => Self::Eq,
            Cond::Ne => Self::Ne,
            Cond::Hs => Self::Hs,
            Cond::Lo => Self::Lo,
            Cond::Mi => Self::Mi,
            Cond::Pl => Self::Pl,
            Cond::Vs => Self::Vs,
            Cond::Vc => Self::Vc,
            Cond::Hi => Self::Hi,
            Cond::Ls => Self::Ls,
            Cond::Ge => Self::Ge,
            Cond::Lt => Self::Lt,
            Cond::Gt => Self::Gt,
            Cond::Le => Self::Le,
            Cond::Al => Self::Al,
            Cond::Nv => Self::Nv,
        }
    }
}

/// Bitwise logical operation family.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum LogicalKind {
    And,
    Orr,
    Eor,
    Ands,
}

/// Variable-shift operation family.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ShiftKind {
    Lsl,
    Lsr,
    Asr,
    Ror,
}

/// Typed wrapper over [`blaze_enc_a64::enc::Lse`] for [`MOp::LseRmw`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum MLseOp {
    Add,
    Clr,
    Eor,
    Set,
    Smax,
    Smin,
    Umax,
    Umin,
    Swp,
}

impl MLseOp {
    #[inline]
    pub const fn to_enc(self) -> Lse {
        match self {
            Self::Add => Lse::Add,
            Self::Clr => Lse::Clr,
            Self::Eor => Lse::Eor,
            Self::Set => Lse::Set,
            Self::Smax => Lse::Smax,
            Self::Smin => Lse::Smin,
            Self::Umax => Lse::Umax,
            Self::Umin => Lse::Umin,
            Self::Swp => Lse::Swp,
        }
    }
}

/// Local PC-relative micro-kernel stub appended once at the end of `mencode` for [`MNoteKind::LocalStub`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum LocalStubKind {
    Sme2GemmF32,
    Sme2GemmF64,
    Sme2GemmI8I32,
    Sme2GemmU8U32,
    Sme2GemmBf16F32,
    Sme2GemmF16F32,
    Sme2EpilogueF32,
    Sme2EpilogueF32Relu,
}

/// Scalar floating-point operation selector for [`MOp::FpAlu`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FpAluOp {
    Add,
    Sub,
    Mul,
    Div,
    FminNm,
    FmaxNm,
    Fmin,
    Fmax,
    Madd,
    Msub,
    Mov,
    Neg,
    Abs,
    Sqrt,
    RintN,
    RintP,
    RintM,
    RintZ,
    RintA,
    /// `fcvt dd, sn` (`f32` -> `f64`).
    CvtS2D,
    /// `fcvt sd, dn` (`f64` -> `f32`).
    CvtD2S,
    /// `fmov dd/sd, xn/wn` (bitcast GPR -> FP).
    MovFromGpr,
    /// `fmov xd/wd, dn/sn` (bitcast FP -> GPR).
    MovToGpr,
    /// `scvtf dd/sd, xn/wn`.
    Scvtf { int_wide: bool },
    /// `ucvtf dd/sd, xn/wn`.
    Ucvtf { int_wide: bool },
    /// `fcvtzs xd/wd, dn/sn`.
    Fcvtzs { int_wide: bool },
    /// `fcvtzu xd/wd, dn/sn`.
    Fcvtzu { int_wide: bool },
}

/// 128-bit NEON SIMD operation selector for [`MOp::VecAlu`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum VecAluOp {
    Zero,
    Mov,
    Not,
    And,
    Orr,
    Eor,
    /// `bsl vd.16b, vn.16b, vm.16b` (`vd` is also read).
    Bsl,
    /// `bit vd.16b, vn.16b, vm.16b` (`vd` is also read).
    Bit,
    /// `bif vd.16b, vn.16b, vm.16b` (`vd` is also read).
    Bif,
    Add,
    Sub,
    Mul,
    /// `mla vd.T, vn.T, vm.T` (`vd` is also read).
    Mla,
    /// `mls vd.T, vn.T, vm.T` (`vd` is also read).
    Mls,
    Smin,
    Smax,
    Umin,
    Umax,
    Sqadd,
    Uqadd,
    Sqsub,
    Uqsub,
    Fadd,
    Fsub,
    Fmul,
    Fdiv,
    Fneg,
    Fabs,
    Fsqrt,
    Fmin,
    Fmax,
    FminNm,
    FmaxNm,
    /// `fmla vd.T, vn.T, vm.T` (`vd` is also read).
    Fmla,
    /// `fmls vd.T, vn.T, vm.T` (`vd` is also read).
    Fmls,
    Cmeq,
    Cmgt,
    Cmge,
    Cmhi,
    Cmhs,
    /// `dup vd.T, rn` (`rn` is a GPR).
    DupGen,
    /// `dup vd.T, vn.Ts[0]`.
    DupElem0,
    /// `addv b/h/s, vn.T`.
    Addv,
    /// `addp dd, vn.2d`.
    AddpD,
    /// `addp vd.T, vn.T, vm.T` (vector pairwise integer add).
    Addp,
    /// `faddp sd/dd, vn.2s/2d`.
    FaddpScalar,
    /// `faddp vd.4s/2d, vn.4s/2d, vm.4s/2d`.
    FaddpV,
    /// `uminv bd, vn.16b`.
    UminvB,
    /// `umov wd/xd, vn.Ts[lane]` (`dst` is a GPR).
    UmovLane { lane: u8 },
    /// `ext vd.16b, vn.16b, vm.16b, #imm4`.
    Ext { imm4: u8 },
    /// `tbl vd.16b, {vn.16b}, vm.16b` (16-byte single-table permute; indices >= 16 yield 0).
    Tbl1,
    /// `neg vd.T, vn.T` (`elem_size`: `0=16b, 1=8h, 2=4s, 3=2d`).
    Neg,
    /// `ushl vd.T, vn.T, vm.T` (unsigned variable shift left; negative lane count shifts right logically).
    Ushl,
    /// `sshl vd.T, vn.T, vm.T` (signed variable shift left; negative lane count shifts right arithmetically).
    Sshl,
    /// `shl vd.T, vn.T, #shift` (`shift < (8 << elem_size)`).
    ShlImm { shift: u8 },
    /// `ushr vd.T, vn.T, #shift` (`1 <= shift <= (8 << elem_size)`).
    UshrImm { shift: u8 },
    /// `sshr vd.T, vn.T, #shift` (`1 <= shift <= (8 << elem_size)`).
    SshrImm { shift: u8 },
    /// `rev32 vd.T, vn.T` (`elem_size`: `0=16b, 1=8h`).
    Rev32,
    /// `rev16 vd.16b, vn.16b`.
    Rev16,
    /// `rev64 vd.T, vn.T` (`elem_size`: `0=16b, 1=8h, 2=4s`).
    Rev64,
    /// `ins vd.Ts[lane], rn` (`dst` is RMW vector, `rn` is GPR; `elem_size`: `0=b, 1=h, 2=s, 3=d`).
    InsGpr { lane: u8 },
    /// `ins vd.Ts[lane], vn.Ts[0]` (`dst` is RMW vector, `rn` is FP scalar/vector; `elem_size`: `2=s, 3=d`).
    InsElem0 { lane: u8 },
    /// `sdot vd.4s, vn.16b, vm.16b` (`dst` is RMW vector).
    Sdot,
    /// `udot vd.4s, vn.16b, vm.16b` (`dst` is RMW vector).
    Udot,
    /// `fcvtl vd.4s, vn.4h`.
    Fcvtl4h,
    /// `fcvtl2 vd.4s, vn.8h`.
    Fcvtl2_8h,
    /// `fcvtn vd.4h, vn.4s`.
    Fcvtn4s,
    /// `bfcvtn vd.4h, vn.4s`.
    Bfcvtn4s,
    /// `shll vd.4s, vn.4h, #16`.
    Shll4h16,
    /// `shll2 vd.4s, vn.8h, #16`.
    Shll2_8h16,
    /// `movi vd.16b, #imm8` (zero-operand rematerializable constant vector).
    MoviImm { imm8: u8 },
    /// `cnt vd.16b, vn.16b` (per-byte population count).
    Cnt16b,
    /// Pairwise widening add `[SU]ADDLP`, or `[SU]ADALP` into `dst`. Size is the source lane (B/H/S).
    Addlp { signed: bool, accumulate: bool },
    /// `xtn vd.2s, vn.2d`.
    Xtn2s,
    /// `[SU]MULL{2}`, or `[SU]MLAL{2}` into `dst`. Size is the source lane (B/H/S).
    Mull { signed: bool, high: bool, accumulate: bool },
    /// `uzp2 vd.4s, vn.4s, vm.4s`.
    Uzp2_4s,
}

impl VecAluOp {
    /// True if this NEON op reads `dst` in addition to writing it.
    #[inline]
    pub const fn is_rmw(self) -> bool {
        matches!(
            self,
            Self::Bsl
                | Self::Bit
                | Self::Bif
                | Self::Mla
                | Self::Mls
                | Self::Fmla
                | Self::Fmls
                | Self::InsGpr { .. }
                | Self::InsElem0 { .. }
                | Self::Sdot
                | Self::Udot
                | Self::Mull { accumulate: true, .. }
                | Self::Addlp { accumulate: true, .. }
        )
    }
}

/// Typed AArch64 machine instruction enum.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum MOp {
    Mov { dst: MReg, src: MReg, wide: bool },
    MovImm { dst: MReg, imm: u64, wide: bool },
    MovSp { dst: MReg, src: MReg },
    AddImm { dst: MReg, rn: MReg, imm12: u16, shift12: bool, wide: bool, sets_flags: bool },
    SubImm { dst: MReg, rn: MReg, imm12: u16, shift12: bool, wide: bool, sets_flags: bool },
    AddReg { dst: MReg, rn: MReg, rm: MReg, shift: Option<MShift>, wide: bool, sets_flags: bool },
    SubReg { dst: MReg, rn: MReg, rm: MReg, shift: Option<MShift>, wide: bool, sets_flags: bool },
    AddExt { dst: MReg, rn: MReg, rm: MReg, ext: MExt, wide: bool, sets_flags: bool },
    SubExt { dst: MReg, rn: MReg, rm: MReg, ext: MExt, wide: bool, sets_flags: bool },
    LogicalImm { dst: MReg, rn: MReg, imm: u64, kind: LogicalKind, wide: bool },
    LogicalReg { dst: MReg, rn: MReg, rm: MReg, shift: Option<MShift>, invert_rm: bool, kind: LogicalKind, wide: bool },
    Mvn { dst: MReg, rm: MReg, shift: Option<MShift>, wide: bool },
    ShiftVar { dst: MReg, rn: MReg, rm: MReg, kind: ShiftKind, wide: bool },
    Ubfm { dst: MReg, rn: MReg, immr: u8, imms: u8, wide: bool },
    Sbfm { dst: MReg, rn: MReg, immr: u8, imms: u8, wide: bool },
    Bfxil { dst: MReg, rn: MReg, lsb: u8, width: u8, wide: bool },
    Extr { dst: MReg, rn: MReg, rm: MReg, lsb: u8, wide: bool },
    Rbit { dst: MReg, rn: MReg, wide: bool },
    Clz { dst: MReg, rn: MReg, wide: bool },
    Rev { dst: MReg, rn: MReg, wide: bool },
    Mul { dst: MReg, rn: MReg, rm: MReg, wide: bool },
    Madd { dst: MReg, rn: MReg, rm: MReg, ra: MReg, wide: bool },
    Msub { dst: MReg, rn: MReg, rm: MReg, ra: MReg, wide: bool },
    Umulh { dst: MReg, rn: MReg, rm: MReg },
    Smulh { dst: MReg, rn: MReg, rm: MReg },
    /// 64-bit add/sub with carry (`adc` / `adcs` / `sbc` / `sbcs`) for multi-word `i128` ops.
    CarryAddSub { dst: MReg, rn: MReg, rm: MReg, is_sub: bool, sets_flags: bool },
    Udiv { dst: MReg, rn: MReg, rm: MReg, wide: bool },
    Sdiv { dst: MReg, rn: MReg, rm: MReg, wide: bool },
    Umin { dst: MReg, rn: MReg, rm: MReg, wide: bool },
    Umax { dst: MReg, rn: MReg, rm: MReg, wide: bool },
    Smin { dst: MReg, rn: MReg, rm: MReg, wide: bool },
    Smax { dst: MReg, rn: MReg, rm: MReg, wide: bool },
    CmpImm { rn: MReg, imm12: u16, shift12: bool, wide: bool },
    CmpReg { rn: MReg, rm: MReg, shift: Option<MShift>, wide: bool },
    TstImm { rn: MReg, imm: u64, wide: bool },
    TstReg { rn: MReg, rm: MReg, wide: bool },
    CcmpImm { rn: MReg, imm5: u8, nzcv: u8, cond: MCond, wide: bool },
    CcmpReg { rn: MReg, rm: MReg, nzcv: u8, cond: MCond, wide: bool },
    Csel { dst: MReg, rn: MReg, rm: MReg, cond: MCond, wide: bool },
    Csinc { dst: MReg, rn: MReg, rm: MReg, cond: MCond, wide: bool },
    Csinv { dst: MReg, rn: MReg, rm: MReg, cond: MCond, wide: bool },
    Csneg { dst: MReg, rn: MReg, rm: MReg, cond: MCond, wide: bool },
    Ldr { dst: MReg, addr: AddrMode, size: MemSize, signed: bool },
    Str { src: MReg, addr: AddrMode, size: MemSize },
    Ldp { dst0: MReg, dst1: MReg, base: MReg, off: i16, size: MemSize, post_idx: bool, pre_idx: bool },
    Stp { src0: MReg, src1: MReg, base: MReg, off: i16, size: MemSize, post_idx: bool, pre_idx: bool },
    FpAlu { op: FpAluOp, dst: MReg, rn: MReg, rm: Option<MReg>, ra: Option<MReg>, double: bool },
    FpCmp { rn: MReg, rm: MReg, double: bool },
    Fcsel { dst: MReg, rn: MReg, rm: MReg, cond: MCond, double: bool },
    VecAlu { op: VecAluOp, dst: MReg, rn: MReg, rm: Option<MReg>, elem_size: u8 },
    Adrp { dst: MReg },
    AddLo12 { dst: MReg, rn: MReg },
    AdrTable { dst: MReg, table_id: u32 },
    Bl,
    /// External `b <imm26>` tail-call branch (patched via `RelocKind::Branch26` under `CallMode::DirectBl`).
    BExt,
    Blr { target: MReg },
    Br { target: MReg },
    B { target: MBlock },
    BCond { cond: MCond, target: MBlock },
    Cbz { rt: MReg, target: MBlock, wide: bool },
    Cbnz { rt: MReg, target: MBlock, wide: bool },
    Tbz { rt: MReg, bit: u8, target: MBlock },
    Tbnz { rt: MReg, bit: u8, target: MBlock },
    Ret,
    Brk { imm: u16 },
    Prfm { base: MReg, imm12: u16 },
    /// Hardware CRC32 / CRC32C (`crc32{,c}{b,h,w,x}`): `size` is log2 bytes (`0`=b, `1`=h, `2`=w, `3`=x).
    Crc32 { dst: MReg, rn: MReg, rm: MReg, castagnoli: bool, size: u8 },
    /// ARMv8-A Cryptographic Extension `sha256h qd, qn, vm.4s` (`dst` is read and overwritten).
    Sha256H { dst: MReg, rn: MReg, rm: MReg },
    /// ARMv8-A Cryptographic Extension `sha256h2 qd, qn, vm.4s` (`dst` is read and overwritten).
    Sha256H2 { dst: MReg, rn: MReg, rm: MReg },
    /// ARMv8-A Cryptographic Extension `sha256su0 vd.4s, vn.4s` (`dst` is read and overwritten).
    Sha256Su0 { dst: MReg, rn: MReg },
    /// ARMv8-A Cryptographic Extension `sha256su1 vd.4s, vn.4s, vm.4s` (`dst` is read and overwritten).
    Sha256Su1 { dst: MReg, rn: MReg, rm: MReg },
    /// Load-acquire (`ldarb`/`ldarh`/`ldar`).
    Ldar { dst: MReg, base: MReg, size: MemSize },
    /// Store-release (`stlrb`/`stlrh`/`stlr`).
    Stlr { src: MReg, base: MReg, size: MemSize },
    /// FEAT_LSE atomic RMW (`ldadd`/`ldclr`/`ldeor`/`ldset`/`ldsmax`/`ldsmin`/`ldumax`/`ldumin`/`swp`).
    LseRmw { op: MLseOp, dst: MReg, val: MReg, base: MReg, size: MemSize, acq: bool, rel: bool },
    /// FEAT_LSE compare-and-swap (`cas`/`casa`/`casl`/`casal`): `dst_expected` is read AND overwritten with old memory value.
    LseCas { dst_expected: MReg, new_val: MReg, base: MReg, size: MemSize, acq: bool, rel: bool },
    /// Load-exclusive (`ldxr`/`ldaxr`) for LL/SC fallback atomics.
    Ldxr { dst: MReg, base: MReg, size: MemSize, acq: bool },
    /// Store-exclusive (`stxr`/`stlxr`) for LL/SC fallback atomics (`status` is early-clobber, distinct from `src`/`base`).
    Stxr { status: MReg, src: MReg, base: MReg, size: MemSize, rel: bool },
    Udf,
    Nop,
    /// SSA-only parallel register copy referencing `MFunc::copy_pairs[start..start + len]`.
    ParallelCopy { start: u32, len: u16 },
    /// Escape hatch for rare LSE/SME2/CRC32/sysreg words with explicit register/flag effects.
    RawWord {
        word: u32,
        defs_gpr: u32,
        uses_gpr: u32,
        defs_fp: u32,
        uses_fp: u32,
        writes_flags: bool,
        reads_flags: bool,
        is_mem_barrier: bool,
    },
}

// These are IDs, not instruction or block records.
const _: () = {
    assert!(core::mem::size_of::<MInst>() == 4);
    assert!(core::mem::size_of::<MBlock>() == 4);
    assert!(core::mem::size_of::<VReg>() == 4);
    assert!(core::mem::size_of::<MInstFlags>() == 2);
};

// mblaze uses a separate tag and payload layout for data-carrying enums.
// In Rust, four MRegs plus the opcode and width round up to five words.
#[cfg(not(mblaze))]
const _: () = {
    assert!(core::mem::size_of::<PReg>() == 2);
    assert!(core::mem::size_of::<MReg>() == 8);
    assert!(core::mem::size_of::<Option<MReg>>() == 8);
    assert!(core::mem::size_of::<AddrMode>() == 20);
    #[cfg(target_pointer_width = "64")]
    assert!(core::mem::size_of::<MOp>() == 40);
    #[cfg(not(target_pointer_width = "64"))]
    assert!(core::mem::size_of::<MOp>() <= 40);
};

/// How AArch64 encodes `base ± off` for a frame offset `off` (any `u32`): the one home of that
/// split, taken by misel's pre-RA `SP + off` addresses, its prologue/epilogue `SP` adjustments,
/// far saves and incoming-argument loads, and mra's far spill slots. A frame of any size is
/// addressed; nothing refuses a function for its frame.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FrameOffForm {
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
    pub fn of(off: u32) -> Self {
        match (u16::try_from(off >> 12), u16::try_from(off & 0xfff)) {
            (Ok(0), Ok(lo)) => Self::Low(lo),
            (Ok(hi), Ok(0)) if hi <= 0xfff => Self::High(hi),
            (Ok(hi), Ok(lo)) if hi <= 0xfff => Self::HighLow(hi, lo),
            // A page count past `imm12` (16 MiB and up): the offset goes in a register.
            (Ok(_), Ok(_)) | (Err(_), Ok(_)) | (Ok(_), Err(_)) | (Err(_), Err(_)) => Self::Reg(off),
        }
    }

    /// Whether the form writes a register besides `dst` (`HighLow`'s page sum, `Reg`'s offset).
    pub const fn needs_mid(self) -> bool {
        matches!(self, Self::HighLow(..) | Self::Reg(_))
    }
}

/// The one or two instructions putting `base ± off` in `dst` ([`FrameOffForm`]), as an array
/// and the count of it to emit. `base` and `dst` may be `SP`. `mid` is read only by the forms
/// that [`FrameOffForm::needs_mid`]: for `HighLow` any register an immediate `add` writes (`SP`,
/// `dst` itself, or a fresh vreg in SSA); for `Reg` a general register other than `base`.
pub fn frame_off_ops(
    dst: MReg,
    base: MReg,
    off: u32,
    mid: MReg,
    is_sub: bool,
) -> ([MOp; 2], usize) {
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

/// The size class is independent of fallthrough. Even B.cond AL/NV has the
/// relaxable encoding, although it is an unconditional terminator.
pub enum EncodingSize {
    One,
    Relaxable,
    MovImm { dst: MReg, imm: u64, wide: bool },
    ParallelCopy,
}

struct InstFacts {
    size: EncodingSize,
    branch_target: Option<MBlock>,
    max_fp_uses: u32,
    writes_flags: bool,
    reads_flags: bool,
    is_unconditional_terminator: bool,
    is_conditional_branch: bool,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<InstFacts>() == 40);

impl MOp {
    #[inline]
    const fn facts(&self) -> InstFacts {
        let mut facts = InstFacts {
            writes_flags: false,
            reads_flags: false,
            is_unconditional_terminator: false,
            is_conditional_branch: false,
            branch_target: None,
            max_fp_uses: 0,
            size: EncodingSize::One,
        };
        match *self {
            Self::MovImm { dst, imm, wide } => facts.size = EncodingSize::MovImm { dst, imm, wide },
            Self::ParallelCopy { .. } => facts.size = EncodingSize::ParallelCopy,
            Self::AddImm { sets_flags, .. }
            | Self::SubImm { sets_flags, .. }
            | Self::AddReg { sets_flags, .. }
            | Self::SubReg { sets_flags, .. }
            | Self::AddExt { sets_flags, .. }
            | Self::SubExt { sets_flags, .. } => facts.writes_flags = sets_flags,
            Self::CarryAddSub { sets_flags, .. } => {
                facts.writes_flags = sets_flags;
                facts.reads_flags = true;
            }
            Self::LogicalImm { kind, .. } | Self::LogicalReg { kind, .. } => {
                facts.writes_flags = matches!(kind, LogicalKind::Ands);
            }
            Self::CmpImm { .. }
            | Self::CmpReg { .. }
            | Self::TstImm { .. }
            | Self::TstReg { .. }
            | Self::Bl
            | Self::Blr { .. } => facts.writes_flags = true,
            Self::CcmpImm { .. } | Self::CcmpReg { .. } => {
                facts.writes_flags = true;
                facts.reads_flags = true;
            }
            Self::Csel { .. } | Self::Csinc { .. } | Self::Csinv { .. } | Self::Csneg { .. } => {
                facts.reads_flags = true;
            }
            Self::BExt => {
                facts.writes_flags = true;
                facts.is_unconditional_terminator = true;
            }
            Self::Br { .. } | Self::Ret | Self::Brk { .. } | Self::Udf => {
                facts.is_unconditional_terminator = true;
            }
            Self::B { target } => {
                facts.branch_target = Some(target);
                facts.is_unconditional_terminator = true;
            }
            Self::BCond { cond, target } => {
                let conditional = !matches!(cond, MCond::Al | MCond::Nv);
                facts.reads_flags = conditional;
                facts.is_conditional_branch = conditional;
                facts.is_unconditional_terminator = !conditional;
                facts.branch_target = Some(target);
                facts.size = EncodingSize::Relaxable;
            }
            Self::Cbz { target, .. }
            | Self::Cbnz { target, .. }
            | Self::Tbz { target, .. }
            | Self::Tbnz { target, .. } => {
                facts.is_conditional_branch = true;
                facts.branch_target = Some(target);
                facts.size = EncodingSize::Relaxable;
            }
            Self::Sha256H { .. } | Self::Sha256H2 { .. } | Self::Sha256Su1 { .. } => {
                facts.max_fp_uses = 3;
            }
            Self::Sha256Su0 { .. } => facts.max_fp_uses = 2,
            Self::FpCmp { .. } => {
                facts.writes_flags = true;
                facts.max_fp_uses = 2;
            }
            Self::Fcsel { .. } => {
                facts.reads_flags = true;
                facts.max_fp_uses = 2;
            }
            Self::FpAlu { rm, ra, .. } => {
                facts.max_fp_uses = 1 + if rm.is_some() { 1 } else { 0 } + if ra.is_some() { 1 } else { 0 };
            }
            Self::VecAlu { op, rm, .. } => {
                if !matches!(op, VecAluOp::Zero | VecAluOp::MoviImm { .. }) {
                    facts.max_fp_uses = 1 + if op.is_rmw() { 1 } else { 0 } + if rm.is_some() { 1 } else { 0 };
                }
            }
            Self::Stp { size, .. } => facts.max_fp_uses = if size.is_fp_or_vec() { 2 } else { 0 },
            Self::Str { size, .. } => facts.max_fp_uses = if size.is_fp_or_vec() { 1 } else { 0 },
            Self::RawWord { word, writes_flags, reads_flags, uses_fp, .. } => {
                facts.writes_flags = writes_flags;
                facts.reads_flags = reads_flags;
                facts.is_unconditional_terminator = enc::is_unconditional_terminator(word);
                facts.max_fp_uses = uses_fp.count_ones();
            }
            Self::Mov { .. }
            | Self::MovSp { .. }
            | Self::Mvn { .. }
            | Self::ShiftVar { .. }
            | Self::Ubfm { .. }
            | Self::Sbfm { .. }
            | Self::Bfxil { .. }
            | Self::Extr { .. }
            | Self::Rbit { .. }
            | Self::Clz { .. }
            | Self::Rev { .. }
            | Self::Mul { .. }
            | Self::Madd { .. }
            | Self::Msub { .. }
            | Self::Umulh { .. }
            | Self::Smulh { .. }
            | Self::Udiv { .. }
            | Self::Sdiv { .. }
            | Self::Umin { .. }
            | Self::Umax { .. }
            | Self::Smin { .. }
            | Self::Smax { .. }
            | Self::Ldr { .. }
            | Self::Ldp { .. }
            | Self::Adrp { .. }
            | Self::AddLo12 { .. }
            | Self::AdrTable { .. }
            | Self::Prfm { .. }
            | Self::Crc32 { .. }
            | Self::Ldar { .. }
            | Self::Stlr { .. }
            | Self::LseRmw { .. }
            | Self::LseCas { .. }
            | Self::Ldxr { .. }
            | Self::Stxr { .. }
            | Self::Nop => {}
        }
        facts
    }

    /// Size class for branch relaxation and immediate materialization.
    #[inline]
    pub const fn encoding_size(&self) -> EncodingSize {
        self.facts().size
    }

    /// True if this instruction writes the architectural `NZCV` flags (including calls).
    #[inline]
    pub const fn writes_flags(&self) -> bool {
        self.facts().writes_flags
    }

    /// True if this instruction reads the architectural `NZCV` flags.
    #[inline]
    pub const fn reads_flags(&self) -> bool {
        self.facts().reads_flags
    }

    /// True if this instruction never falls through to the next instruction.
    #[inline]
    pub const fn is_unconditional_terminator(&self) -> bool {
        self.facts().is_unconditional_terminator
    }

    /// True if this instruction is a conditional branch to an internal [`MBlock`] (exhaustive over
    /// all `MOp` variants so new branch opcodes cannot silently fall through).
    #[inline]
    pub const fn is_conditional_branch(&self) -> bool {
        self.facts().is_conditional_branch
    }

    /// Returns the internal [`MBlock`] branch target, if any (exhaustive over all `MOp` variants).
    #[inline]
    pub const fn branch_target(&self) -> Option<MBlock> {
        self.facts().branch_target
    }

    /// Retargets an internal [`MBlock`] branch in place, returning `true` if `self` had a target
    /// (exhaustive over all `MOp` variants so new branch opcodes cannot silently keep stale targets).
    #[inline]
    pub const fn retarget_branch(&mut self, new_target: MBlock) -> bool {
        match self {
            Self::B { target }
            | Self::BCond { target, .. }
            | Self::Cbz { target, .. }
            | Self::Cbnz { target, .. }
            | Self::Tbz { target, .. }
            | Self::Tbnz { target, .. } => {
                *target = new_target;
                true
            }
            Self::Mov { .. }
            | Self::MovImm { .. }
            | Self::MovSp { .. }
            | Self::AddImm { .. }
            | Self::SubImm { .. }
            | Self::AddReg { .. }
            | Self::SubReg { .. }
            | Self::AddExt { .. }
            | Self::SubExt { .. }
            | Self::LogicalImm { .. }
            | Self::LogicalReg { .. }
            | Self::Mvn { .. }
            | Self::ShiftVar { .. }
            | Self::Ubfm { .. }
            | Self::Sbfm { .. }
            | Self::Bfxil { .. }
            | Self::Extr { .. }
            | Self::Rbit { .. }
            | Self::Clz { .. }
            | Self::Rev { .. }
            | Self::Mul { .. }
            | Self::Madd { .. }
            | Self::Msub { .. }
            | Self::Umulh { .. }
            | Self::Smulh { .. }
            | Self::CarryAddSub { .. }
            | Self::Udiv { .. }
            | Self::Sdiv { .. }
            | Self::Umin { .. }
            | Self::Umax { .. }
            | Self::Smin { .. }
            | Self::Smax { .. }
            | Self::CmpImm { .. }
            | Self::CmpReg { .. }
            | Self::TstImm { .. }
            | Self::TstReg { .. }
            | Self::CcmpImm { .. }
            | Self::CcmpReg { .. }
            | Self::Csel { .. }
            | Self::Csinc { .. }
            | Self::Csinv { .. }
            | Self::Csneg { .. }
            | Self::Ldr { .. }
            | Self::Str { .. }
            | Self::Ldp { .. }
            | Self::Stp { .. }
            | Self::FpAlu { .. }
            | Self::FpCmp { .. }
            | Self::Fcsel { .. }
            | Self::VecAlu { .. }
            | Self::Adrp { .. }
            | Self::AddLo12 { .. }
            | Self::AdrTable { .. }
            | Self::Bl
            | Self::BExt
            | Self::Blr { .. }
            | Self::Br { .. }
            | Self::Ret
            | Self::Brk { .. }
            | Self::Prfm { .. }
            | Self::Crc32 { .. }
            | Self::Sha256H { .. }
            | Self::Sha256H2 { .. }
            | Self::Sha256Su0 { .. }
            | Self::Sha256Su1 { .. }
            | Self::Ldar { .. }
            | Self::Stlr { .. }
            | Self::LseRmw { .. }
            | Self::LseCas { .. }
            | Self::Ldxr { .. }
            | Self::Stxr { .. }
            | Self::Udf
            | Self::Nop
            | Self::RawWord { .. }
            | Self::ParallelCopy { .. } => false,
        }
    }

    /// Maximum distinct FP/NEON register uses of any single non-`ParallelCopy` [`MOp`].
    ///
    /// `mra.rs` enforces `const { assert!(MOp::MAX_FP_USES <= FP_SCRATCHES.len()) }` so every
    /// instruction's spilled FP/NEON operands fit in the reserved FP scratch registers by
    /// construction.
    pub const MAX_FP_USES: usize = 3;

    /// Upper bound on distinct FP/NEON register uses read by this single [`MOp`] (exhaustive over
    /// all variants so any new FP/NEON instruction must declare its scratch demand here).
    #[inline]
    pub const fn max_fp_uses(&self) -> usize {
        idx(self.facts().max_fp_uses)
    }
}

// -----------------------------------------------------------------------------
// Instruction flags & attached metadata notes
// -----------------------------------------------------------------------------

/// Per-instruction attribute bitset stored in [`MFunc::flags`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default, Debug)]
pub struct MInstFlags(pub u16);

impl MInstFlags {
    pub const NONE: Self = Self(0);
    pub const PINNED: Self = Self(1 << 0);
    pub const VOLATILE: Self = Self(1 << 1);
    pub const MAY_TRAP: Self = Self(1 << 2);
    pub const CALL: Self = Self(1 << 3);
    pub const TERMINATOR: Self = Self(1 << 4);
    pub const MEM_READ: Self = Self(1 << 5);
    pub const MEM_WRITE: Self = Self(1 << 6);
    pub const MEM_BARRIER: Self = Self(1 << 7);
    pub const REMATERIALIZABLE: Self = Self(1 << 8);
    pub const COLD: Self = Self(1 << 9);

    #[inline]
    pub const fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0
    }

    #[inline]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }
}

/// Kind of side-band metadata attached to an instruction via [`MFunc::notes`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum MNoteKind {
    /// Code relocation at this instruction's exact emitted byte offset.
    Reloc { kind: RelocKind, target: u32, addend: i64 },
    /// Trap-table row index anchored at this instruction's exact emitted byte offset.
    Trap { trap_idx: u32 },
    /// Unwind row index anchored at this instruction's exact emitted byte offset.
    Unwind { unwind_idx: u32 },
    /// Marks a volatile memory access that must not be elided, merged, or reordered.
    Volatile,
    /// Anchors an `adr` / jump-table base address site for table `table_id`.
    JumpTableAnchor { table_id: u32 },
    /// Per-call-site IPRA clobber bitmask (`0..31` = GPR, `32..63` = FP/SIMD) attached directly
    /// to each `Bl` / `Blr` instruction so `mopt` block relocations/pruning and `msched`
    /// instruction reordering can never desynchronize call-site clobbers.
    CallClobbers { mask: u64 },
    /// Local PC-relative micro-kernel stub call site (`MOp::Bl` patched in `mencode`).
    LocalStub { kind: LocalStubKind },
}

/// Linked-list node in [`MFunc::notes`] allowing multiple notes per instruction with zero extra arrays.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct MNote {
    pub kind: MNoteKind,
    /// Next note index in [`MFunc::notes`], or [`NO_NOTE`].
    pub next: u32,
}

// -----------------------------------------------------------------------------
// Flat SoA Machine Function (`MFunc<'a>`)
// -----------------------------------------------------------------------------

/// Construction options for [`MFunc::new`] (Rule 83).
pub struct MFuncOpts<'a> {
    pub os: Os,
    pub is_ssa: bool,
    pub ret_live_gprs: u32,
    pub alloc: Alloc<'a>,
}

/// Read-only metadata columns. Only their owner can grow or replace them.
struct MFuncMetadata<'a> {
    alloc: Alloc<'a>,
    /// Side-band metadata pool (relocs, traps, unwind rows, volatile markers, jump-table anchors).
    notes: cap::Vec<MNote>,
    /// Register class for each [`VReg`] (index = `VReg.0`).
    vreg_class: cap::Vec<VRegClass>,
}

impl Drop for MFuncMetadata<'_> {
    fn drop(&mut self) {
        with alloc = self.alloc {
            self.notes.clear_and_free();
            self.vreg_class.clear_and_free();
        }
    }
}

/// Flat Structure-of-Arrays (SoA) AArch64 Machine IR function.
///
/// Builders reserve `u32::MAX` for missing IDs. On exhaustion they latch
/// [`MVerifyError::BuilderLimit`] for verification and both allocation paths.
/// A parallel copy must fit a `u16` pair count and a `u32` end offset.
pub struct MFunc<'a> {
    metadata: MFuncMetadata<'a>,
    /// Typed machine operations (index = [`MInst`]).
    pub ops: cap::Vec<MOp>,
    /// Per-instruction attribute flags (parallel to `ops`).
    pub flags: cap::Vec<MInstFlags>,
    /// Per-instruction defined virtual flag ID, or [`NO_VFLAG`] (parallel to `ops`).
    pub vflag_def: cap::Vec<u32>,
    /// Per-instruction consumed virtual flag ID, or [`NO_VFLAG`] (parallel to `ops`).
    pub vflag_use: cap::Vec<u32>,
    /// Per-instruction head index into `notes`, or [`NO_NOTE`] (parallel to `ops`).
    pub note_idx: cap::Vec<u32>,
    /// Per-block half-open instruction range `(start, end)` into `ops` (index = [`MBlock`]).
    pub block_insts: cap::Vec<(u32, u32)>,
    /// Physical layout order of blocks for code emission.
    pub block_order: cap::Vec<MBlock>,
    /// Whether each block requires 16-byte instruction alignment (parallel to `block_insts`).
    pub block_align16: cap::Vec<bool>,
    /// CSR offsets for CFG predecessors (`block_preds_off[b]..block_preds_off[b + 1]`).
    pub block_preds_off: cap::Vec<u32>,
    /// CSR data for CFG predecessors.
    pub block_preds_data: cap::Vec<MBlock>,
    /// CSR offsets for CFG successors (`block_succs_off[b]..block_succs_off[b + 1]`).
    pub block_succs_off: cap::Vec<u32>,
    /// CSR data for CFG successors.
    pub block_succs_data: cap::Vec<MBlock>,
    /// `(dst, src)` register pairs referenced by [`MOp::ParallelCopy`].
    pub copy_pairs: cap::Vec<(MReg, MReg)>,
    /// Incoming physical arguments forwarded implicitly to calls (X0..X8 in bits 0..8,
    /// V0..V7 in bits 32..39). Explicit entry and call copies need no declaration.
    pub entry_live_phys: u64,
    /// Bitmask of GPRs live-out at `ret`.
    pub ret_live_gprs: u32,
    /// Bitmask of FP/vector registers live-out at `ret`, including passthrough results.
    pub ret_live_fps: u32,
    /// Target operating system (controls platform-reserved registers such as `X18` on macOS and Windows).
    pub os: Os,
    /// `true` prior to register allocation (`VReg` and `ParallelCopy` allowed); `false` post-RA.
    pub is_ssa: bool,
    /// BuilderLimit is the only error latched before structural verification.
    build_limit_exceeded: bool,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<MFunc<'static>>() <= 392);

impl Drop for MFunc<'_> {
    fn drop(&mut self) {
        with alloc = self.metadata.alloc {
            self.ops.clear_and_free();
            self.flags.clear_and_free();
            self.vflag_def.clear_and_free();
            self.vflag_use.clear_and_free();
            self.note_idx.clear_and_free();
            self.block_insts.clear_and_free();
            self.block_order.clear_and_free();
            self.block_align16.clear_and_free();
            self.block_preds_off.clear_and_free();
            self.block_preds_data.clear_and_free();
            self.block_succs_off.clear_and_free();
            self.block_succs_data.clear_and_free();
            self.copy_pairs.clear_and_free();
        }
    }
}

impl<'a> MFunc<'a> {
    /// Allocator shared by the instruction, block, and metadata columns.
    #[inline]
    pub fn allocator(&self) -> Alloc<'a> {
        self.metadata.alloc
    }

    /// Side-band metadata shared by the per-instruction note chains.
    pub fn notes(&self) -> &cap::Vec<MNote> {
        &self.metadata.notes
    }

    /// Register classes in virtual register ID order.
    pub fn vreg_class(&self) -> &[VRegClass] {
        self.metadata.vreg_class.as_slice()
    }

    pub(crate) fn check_build(&self) -> Result<(), MVerifyError> {
        if self.build_limit_exceeded {
            Err(MVerifyError::BuilderLimit)
        } else {
            Ok(())
        }
    }

    /// Copy shared tables before appending the source's instructions.
    pub fn copy_metadata_from(&mut self, src: &MFunc<'_>) {
        self.build_limit_exceeded |= src.build_limit_exceeded;
        with alloc = self.metadata.alloc {
            self.metadata.notes.extend_from_slice(src.notes());
            self.metadata.vreg_class.extend_from_slice(src.vreg_class());
            self.copy_pairs.extend_from_slice(src.copy_pairs.as_slice());
        }
    }

    /// Append an existing note, preserving its chain link during a rebuild.
    pub fn push_note(&mut self, note: MNote) {
        if self.notes().len() >= idx(NO_NOTE) {
            self.build_limit_exceeded = true;
            return;
        }
        with alloc = self.metadata.alloc { self.metadata.notes.push(note); }
    }

    /// Declared ABI result registers, excluding callee-saved live-outs.
    pub fn ret_live_phys(&self) -> u64 {
        (u64::from(self.ret_live_gprs) | (u64::from(self.ret_live_fps) << 32)) & a64_abi::RET_VAL_PHYS_MASK
    }

    /// Creates an empty [`MFunc`] backed by `opts.alloc`.
    pub fn new(opts: MFuncOpts<'a>) -> Self {
        Self::with_capacity(opts, 0, 0, 0)
    }

    /// Creates an empty [`MFunc`] with pre-sized SoA instruction, block, and note columns so
    /// lockstep `push_inst` calls on a bump `Frame` avoid interleaved geometric doubling leaks.
    pub fn with_capacity(opts: MFuncOpts<'a>, inst_cap: usize, block_cap: usize, note_cap: usize) -> Self {
        Self::with_full_capacity(opts, inst_cap, block_cap, note_cap, 0, 0)
    }

    /// Creates an empty [`MFunc`] with pre-sized SoA instruction, block, note, `vreg_class`, and
    /// `copy_pairs` columns so every lockstep push on a bump `Frame` performs zero reallocations.
    pub fn with_full_capacity(
        opts: MFuncOpts<'a>,
        inst_cap: usize,
        block_cap: usize,
        note_cap: usize,
        vreg_cap: usize,
        copy_pair_cap: usize,
    ) -> Self {
        // Establish ownership of every column before the first fallible allocation.
        let mut func = Self {
            ops: cap::Vec::new(),
            flags: cap::Vec::new(),
            vflag_def: cap::Vec::new(),
            vflag_use: cap::Vec::new(),
            note_idx: cap::Vec::new(),
            block_insts: cap::Vec::new(),
            block_order: cap::Vec::new(),
            block_align16: cap::Vec::new(),
            block_preds_off: cap::Vec::new(),
            block_preds_data: cap::Vec::new(),
            block_succs_off: cap::Vec::new(),
            block_succs_data: cap::Vec::new(),
            copy_pairs: cap::Vec::new(),
            metadata: MFuncMetadata {
                alloc: opts.alloc,
                notes: cap::Vec::new(),
                vreg_class: cap::Vec::new(),
            },
            build_limit_exceeded: false,
            os: opts.os,
            is_ssa: opts.is_ssa,
            ret_live_gprs: opts.ret_live_gprs,
            ret_live_fps: 0,
            entry_live_phys: 0,
        };
        with alloc = func.allocator() {
            func.ops.reserve_exact(inst_cap);
            func.flags.reserve_exact(inst_cap);
            func.vflag_def.reserve_exact(inst_cap);
            func.vflag_use.reserve_exact(inst_cap);
            func.note_idx.reserve_exact(inst_cap);
            func.block_insts.reserve_exact(block_cap);
            func.block_order.reserve_exact(block_cap);
            func.block_align16.reserve_exact(block_cap);
            func.metadata.notes.reserve_exact(note_cap);
            func.metadata.vreg_class.reserve_exact(vreg_cap);
            func.copy_pairs.reserve_exact(copy_pair_cap);
        }
        func
    }

    /// Creates a pre-sized rebuild target matching `src` plus `extra_insts` / `extra_blocks`,
    /// preserving the OS and ABI masks so rebuilding passes (`insert_prologue_epilogue`,
    /// `lower_sfi_mfunc`, `edge_csel`, `shrink_wrap`, `direct_isel`) never leak via interleaved
    /// multi-`Vec` geometric doubling on a bump `Frame`.
    pub fn with_rebuild_capacity(
        src: &MFunc<'_>,
        is_ssa: bool,
        extra_insts: usize,
        extra_blocks: usize,
        alloc: Alloc<'a>,
    ) -> Self {
        let mut rebuilt = Self::with_full_capacity(
            MFuncOpts {
                os: src.os,
                is_ssa,
                ret_live_gprs: src.ret_live_gprs,
                alloc,
            },
            src.ops.len().saturating_add(extra_insts),
            src.block_align16.len().saturating_add(extra_blocks),
            src.notes().len(),
            src.vreg_class().len(),
            src.copy_pairs.len(),
        );
        rebuilt.build_limit_exceeded = src.build_limit_exceeded;
        rebuilt.ret_live_fps = src.ret_live_fps;
        rebuilt.entry_live_phys = src.entry_live_phys;
        rebuilt
    }

    /// Copies instruction `idx` from `src` into `self` with its flags, virtual-flag links, and
    /// side-band `note_idx` preserved verbatim.
    #[inline]
    pub fn copy_inst_from(&mut self, src: &MFunc<'_>, idx: usize) -> Option<MInst> {
        let &op = src.ops.get(idx)?;
        let &fl = src.flags.get(idx)?;
        let &vdef = src.vflag_def.get(idx)?;
        let &vuse = src.vflag_use.get(idx)?;
        let &note = src.note_idx.get(idx)?;
        let inst = self.try_push_inst(op, fl)?;
        if vdef != NO_VFLAG {
            self.set_vflag_def(inst, vdef);
        }
        if vuse != NO_VFLAG {
            self.set_vflag_use(inst, vuse);
        }
        if note != NO_NOTE {
            if let Some(slot) = self.note_idx.get_mut(to_idx(inst.0)) {
                *slot = note;
            }
        }
        Some(inst)
    }

    /// Allocates a new virtual register of `class`.
    #[inline]
    pub fn alloc_vreg(&mut self, class: VRegClass) -> VReg {
        let Some(id) = u32_of(self.vreg_class().len()).filter(|&id| id != u32::MAX) else {
            self.build_limit_exceeded = true;
            return VReg(u32::MAX);
        };
        with alloc = self.metadata.alloc { self.metadata.vreg_class.push(class); }
        VReg(id)
    }

    /// Allocates a new basic block with empty range `(0, 0)` and alignment preference `align16`.
    #[inline]
    pub fn new_block(&mut self, align16: bool) -> MBlock {
        let Some(id) = u32_of(self.block_insts.len()).filter(|&id| id != u32::MAX) else {
            self.build_limit_exceeded = true;
            return MBlock(u32::MAX);
        };
        with alloc = self.allocator() {
            self.block_insts.push((0, 0));
            self.block_align16.push(align16);
        }
        MBlock(id)
    }

    /// Marks the start of `block` at the current instruction cursor and appends it to `block_order`.
    #[inline]
    pub fn begin_block(&mut self, block: MBlock) {
        let Some(cur) = u32_of(self.ops.len()) else {
            self.build_limit_exceeded = true;
            return;
        };
        if let Some(slot) = self.block_insts.get_mut(to_idx(block.0)) {
            *slot = (cur, cur);
        }
        with alloc = self.allocator() { self.block_order.push(block); }
    }

    /// Closes `block` at the current instruction cursor.
    #[inline]
    pub fn end_block(&mut self, block: MBlock) {
        let Some(cur) = u32_of(self.ops.len()) else {
            self.build_limit_exceeded = true;
            return;
        };
        if let Some(slot) = self.block_insts.get_mut(to_idx(block.0)) {
            slot.1 = cur;
        }
    }

    /// Appends one machine instruction to all SoA columns in lockstep.
    #[inline]
    pub fn push_inst(&mut self, op: MOp, flags: MInstFlags) -> MInst {
        self.try_push_inst(op, flags).unwrap_or_else(|| {
            self.build_limit_exceeded = true;
            MInst(u32::MAX)
        })
    }

    #[inline]
    pub fn try_push_inst(&mut self, op: MOp, flags: MInstFlags) -> Option<MInst> {
        let idx = u32_of(self.ops.len()).filter(|&idx| idx != u32::MAX)?;
        with alloc = self.allocator() {
            self.ops.push(op);
            self.flags.push(flags);
            self.vflag_def.push(NO_VFLAG);
            self.vflag_use.push(NO_VFLAG);
            self.note_idx.push(NO_NOTE);
        }
        Some(MInst(idx))
    }

    /// Records the virtual flag ID defined by `inst`.
    #[inline]
    pub fn set_vflag_def(&mut self, inst: MInst, vflag: u32) {
        if let Some(slot) = self.vflag_def.get_mut(to_idx(inst.0)) {
            *slot = vflag;
        }
    }

    /// Records the virtual flag ID consumed by `inst`.
    #[inline]
    pub fn set_vflag_use(&mut self, inst: MInst, vflag: u32) {
        if let Some(slot) = self.vflag_use.get_mut(to_idx(inst.0)) {
            *slot = vflag;
        }
    }

    /// Attaches a side-band [`MNoteKind`] to `inst` (supports multiple notes per instruction).
    #[inline]
    pub fn attach_note(&mut self, inst: MInst, kind: MNoteKind) {
        let Some(head) = self.note_idx.get_mut(to_idx(inst.0)) else {
            return;
        };
        let next = *head;
        let Some(idx) = u32_of(self.metadata.notes.len()).filter(|&idx| idx != NO_NOTE) else {
            self.build_limit_exceeded = true;
            return;
        };
        with alloc = self.metadata.alloc { self.metadata.notes.push(MNote { kind, next }); }
        *head = idx;
    }

    /// Appends a [`MOp::ParallelCopy`] instruction with `pairs` copied into `copy_pairs`.
    pub fn push_parallel_copy(&mut self, pairs: &[(MReg, MReg)], flags: MInstFlags) -> MInst {
        self.try_push_parallel_copy(pairs, flags).unwrap_or_else(|| {
            self.build_limit_exceeded = true;
            MInst(u32::MAX)
        })
    }

    /// Check the complete range and instruction ID before extending either column.
    pub fn try_push_parallel_copy(
        &mut self,
        pairs: &[(MReg, MReg)],
        flags: MInstFlags,
    ) -> Option<MInst> {
        let start = u32_of(self.copy_pairs.len())?;
        let Ok(len) = u16::try_from(pairs.len()) else { return None };
        start.checked_add(u32::from(len))?;
        let inst = self.try_push_inst(MOp::ParallelCopy { start, len }, flags)?;
        with alloc = self.allocator() { self.copy_pairs.extend_from_slice(pairs); }
        Some(inst)
    }

    /// Returns the instruction range of `block`, or `0..0` if out of bounds.
    #[inline]
    pub fn block_inst_range(&self, block: MBlock) -> Range<usize> {
        match self.block_insts.get(to_idx(block.0)) {
            Some(&(s, e)) => to_idx(s)..to_idx(e),
            None => 0..0,
        }
    }

    /// Returns the predecessor blocks of `block` from the CSR arrays.
    #[inline]
    pub fn block_preds(&self, block: MBlock) -> &[MBlock] {
        let b = to_idx(block.0);
        let (Some(&s), Some(&e)) = (self.block_preds_off.get(b), self.block_preds_off.get(b.saturating_add(1))) else {
            return &[];
        };
        self.block_preds_data.get(to_idx(s)..to_idx(e)).unwrap_or(&[])
    }

    /// Returns the successor blocks of `block` from the CSR arrays.
    #[inline]
    pub fn block_succs(&self, block: MBlock) -> &[MBlock] {
        let b = to_idx(block.0);
        let (Some(&s), Some(&e)) = (self.block_succs_off.get(b), self.block_succs_off.get(b.saturating_add(1))) else {
            return &[];
        };
        self.block_succs_data.get(to_idx(s)..to_idx(e)).unwrap_or(&[])
    }

    /// Rebuilds `block_succs_*` and `block_preds_*` CSR arrays from `block_order` and terminators.
    #[blaze::max_complexity(O(N))]
    pub fn rebuild_cfg(&mut self, scratch: Alloc<'_>) {
        let num_blocks = self.block_insts.len();
        with alloc = self.allocator() {
            self.block_succs_off.clear();
            self.block_succs_data.clear();
            self.block_preds_off.clear();
            self.block_preds_data.clear();
        }

        if num_blocks == 0 {
            return;
        }

        // Single-slab per-block scratch: `(fallthrough, pred_count -> pred_cursor, seen_stamp)`.
        // `seen_stamp` deduplicates each block's successors in O(1) per edge (no O(S^2) `.contains()`
        // on large jump-table/switch blocks).
        let mut blk_scratch = LinearGuard::new(
            with alloc = scratch {
                cap::Soa::<(u32, u32, u32)>::from_elem((u32::MAX, 0, u32::MAX), num_blocks)
            },
            |columns| columns.drop_with(scratch),
        );
        let (fallthrough, pred_cursor, seen_stamp) = blk_scratch.columns_mut();
        for pair in self.block_order.windows(2) {
            if let [cur, next] = *pair {
                let b = to_idx(cur.0);
                if let Some(slot) = fallthrough.get_mut(b) {
                    *slot = next.0;
                }
            }
        }

        with alloc = self.allocator() {
            // Pass 1: build `block_succs_off` / `block_succs_data` and count predecessors.
            self.block_succs_off.reserve(num_blocks + 1);
            self.block_succs_data.reserve(num_blocks.saturating_mul(2));
            for b in 0..num_blocks {
                self.block_succs_off.push(u32_of(self.block_succs_data.len()).unwrap_or(u32::MAX));
                let b_stamp = u32_of(b).unwrap_or(u32::MAX);
                let (start, end) = self.block_insts.get(b).copied().unwrap_or((0, 0));
                let s = to_idx(start);
                let e = to_idx(end).min(self.ops.len());
                let mut has_uncond = false;

                if let Some(ops_slice) = self.ops.get(s..e) {
                    // complexity-proof: CSR per-block instruction slice visits each instruction once total (O(N))
                    for op in ops_slice {
                        if let Some(target) = op.branch_target() {
                            let t_idx = to_idx(target.0);
                            if let Some(stamp_slot) = seen_stamp.get_mut(t_idx).filter(|stamp| **stamp != b_stamp) {
                                *stamp_slot = b_stamp;
                                self.block_succs_data.push(target);
                                if let Some(c) = pred_cursor.get_mut(t_idx) {
                                    *c = c.saturating_add(1);
                                }
                            }
                        }
                        if op.is_unconditional_terminator() {
                            has_uncond = true;
                        }
                    }
                }
                if !has_uncond {
                    let ft = fallthrough.get(b).copied().unwrap_or(u32::MAX);
                    if ft != u32::MAX {
                        let ft_blk = MBlock(ft);
                        let ft_idx = to_idx(ft);
                        if let Some(stamp_slot) = seen_stamp.get_mut(ft_idx).filter(|stamp| **stamp != b_stamp) {
                            *stamp_slot = b_stamp;
                            self.block_succs_data.push(ft_blk);
                            if let Some(c) = pred_cursor.get_mut(ft_idx) {
                                *c = c.saturating_add(1);
                            }
                        }
                    }
                }
            }
            self.block_succs_off.push(u32_of(self.block_succs_data.len()).unwrap_or(u32::MAX));

            // Pass 2: prefix-sum `pred_cursor` in place into `block_preds_off` and fill `block_preds_data`.
            self.block_preds_off.reserve(num_blocks + 1);
            let mut total: u32 = 0;
            for slot in pred_cursor.iter_mut() {
                let c = *slot;
                self.block_preds_off.push(total);
                *slot = total;
                total = total.saturating_add(c);
            }
            self.block_preds_off.push(total);

            let total_usize = to_idx(total);
            self.block_preds_data.reserve(total_usize);
            for _ in 0..total_usize {
                self.block_preds_data.push(MBlock(0));
            }
        }
        for b in 0..num_blocks {
            let b_id = MBlock(u32_of(b).unwrap_or(u32::MAX));
            let ss = to_idx(self.block_succs_off.get(b).copied().unwrap_or(0));
            let se = to_idx(self.block_succs_off.get(b + 1).copied().unwrap_or(0));
            // complexity-proof: CSR per-block successor slice visits each CFG edge once total (O(V + E))
            for &succ_blk in self.block_succs_data.get(ss..se).unwrap_or(&[]) {
                let succ = to_idx(succ_blk.0);
                if let Some(cur) = pred_cursor.get_mut(succ) {
                    let dst = to_idx(*cur);
                    if let Some(slot) = self.block_preds_data.get_mut(dst) {
                        *slot = b_id;
                        *cur = cur.saturating_add(1);
                    }
                }
            }
        }
    }
}

// -----------------------------------------------------------------------------
// Structural Verifier (`mverify`)
// -----------------------------------------------------------------------------

/// Expected operand register class / physical-register role for verification.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OperandRole {
    /// Physical `Gpr(0..=30)` or `Xzr`; virtual `Gpr32 | Gpr64`.
    GprOrZr,
    /// Physical `Gpr(0..=30)` or `Sp`; virtual `Gpr32 | Gpr64`.
    GprOrSp,
    /// Physical `V(0..=31)`; virtual `Fp32`.
    Fp32,
    /// Physical `V(0..=31)`; virtual `Fp64`.
    Fp64,
    /// Physical `V(0..=31)`; virtual `Vec128`.
    Vec128,
    /// Low 64 bits of a SIMD register, virtual `Fp64 | Vec128`.
    Fp64OrVec,
    /// Physical `V(0..=31)`; virtual `Fp32 | Fp64 | Vec128` (scalar reduction output in `V`).
    FpOrVec,
}

/// Typed structural verification error returned by [`mverify`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MVerifyError {
    /// A builder exceeded its register, instruction, note, block or copy range.
    BuilderLimit,
    /// One of the parallel SoA arrays does not match `ops.len()` or `block_insts.len()`.
    ColumnLengthMismatch,
    /// `block_order` is empty.
    EmptyFunction,
    /// `block_order` references an out-of-bounds block.
    BlockOutOfBounds { block: MBlock },
    /// `block_order` lists the same block more than once.
    DuplicateBlockInOrder { block: MBlock },
    /// `block_insts[block]` has `start > end` or `end > ops.len()`.
    InvalidBlockRange { block: MBlock, start: u32, end: u32 },
    /// CSR predecessor or successor arrays are malformed.
    InvalidCfgCsr { block: MBlock },
    /// A branch references an out-of-bounds target block.
    InvalidBranchTarget { inst: MInst, target: MBlock },
    /// An instruction appears after an unconditional terminator, or a non-branch follows a conditional branch.
    InvalidTerminatorPlacement { block: MBlock, inst: MInst },
    /// The last block in `block_order` can fall off the end of the function.
    MissingExitTerminator { block: MBlock },
    /// An instruction's `note_idx` chain is out of bounds or cyclic.
    InvalidNoteChain { inst: MInst, note: u32 },
    /// A `VReg` appears when `func.is_ssa == false`.
    UnloweredVReg { inst: MInst, vreg: VReg },
    /// A `ParallelCopy` appears when `func.is_ssa == false`.
    UnloweredParallelCopy { inst: MInst },
    /// `ParallelCopy` range exceeds `copy_pairs.len()`.
    InvalidParallelCopyRange { inst: MInst },
    /// `VReg` index exceeds `vreg_class.len()`.
    VRegOutOfBounds { inst: MInst, vreg: VReg },
    /// `VReg` register class is incompatible with this operand position.
    VRegClassMismatch { inst: MInst, vreg: VReg, actual: VRegClass, expected: OperandRole },
    /// `PReg` carries an architecturally invalid register number (`Gpr(>30)` or `V(>31)`).
    InvalidPReg { inst: MInst, preg: PReg },
    /// `PReg` is reserved by the target OS (`X18` on macOS and Windows).
    ReservedPlatformReg { inst: MInst, preg: PReg },
    /// `PReg` is illegal for this operand role (e.g. `Sp` in `GprOrZr`, `Xzr` as memory base).
    IllegalPRegForOperand { inst: MInst, preg: PReg, expected: OperandRole },
    /// Instruction immediate, shift, bitfield, or addressing mode violates AArch64 ISA rules.
    InvalidEncodingOperand { inst: MInst },
    /// `vflag_def` is set on an instruction that does not write `NZCV`.
    VFlagDefOnNonFlagWriter { inst: MInst, vflag: u32 },
    /// `vflag_use` is set on an instruction that does not read `NZCV`.
    VFlagUseOnNonFlagReader { inst: MInst, vflag: u32 },
    /// Two live virtual flags overlap (a `vflag` was clobbered before its use).
    OverlappingLiveVFlags { block: MBlock, inst: MInst, expected: u32, active: Option<u32> },
    /// A `vflag_use` references a virtual flag not defined earlier in the block.
    UndefinedVFlagUse { block: MBlock, inst: MInst, vflag: u32 },
}

impl fmt::Display for MVerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

/// Verifies structural, ISA operand, register-class, platform-ABI, and single-live-`VFlag`
/// invariants of `func` (works both pre-RA `is_ssa == true` and post-RA `is_ssa == false`).
pub fn mverify(func: &MFunc<'_>) -> Result<(), MVerifyError> {
    func.check_build()?;
    let n_ops = func.ops.len();
    let n_blocks = func.block_insts.len();

    // 1. Lockstep SoA column lengths.
    if func.flags.len() != n_ops
        || func.vflag_def.len() != n_ops
        || func.vflag_use.len() != n_ops
        || func.note_idx.len() != n_ops
        || func.block_align16.len() != n_blocks
    {
        return Err(MVerifyError::ColumnLengthMismatch);
    }

    if func.block_order.is_empty() || n_blocks == 0 {
        return Err(MVerifyError::EmptyFunction);
    }

    // 2. Validate every block range.
    for (b, &(start, end)) in func.block_insts.iter().enumerate() {
        if start > end || to_idx(end) > n_ops {
            return Err(MVerifyError::InvalidBlockRange {
                block: MBlock(u32_of(b).unwrap_or(u32::MAX)),
                start,
                end,
            });
        }
    }

    // 3. Index the emitted layout once. A block ID can exist without being laid out.
    let mut local = [0u64; 64];
    let mut large;
    let seen = if n_blocks <= 4096 {
        local.as_mut_slice()
    } else {
        let words = ceil_usize(n_blocks, 64);
        large = with alloc = func.metadata.alloc {
            crate::scratch_vec(cap::Vec::from_elem(0u64, words))
        };
        large.as_mut_slice()
    };
    for &blk in func.block_order.iter() {
        let idx = to_idx(blk.0);
        if idx >= n_blocks {
            return Err(MVerifyError::BlockOutOfBounds { block: blk });
        }
        let slot = seen.get_mut(idx >> 6).ok_or(MVerifyError::BlockOutOfBounds { block: blk })?;
        let bit = 1u64 << (idx & 63);
        if (*slot & bit) != 0 {
            return Err(MVerifyError::DuplicateBlockInOrder { block: blk });
        }
        *slot |= bit;
    }

    // 4. Validate CSR predecessor/successor arrays if populated.
    verify_csr(&func.block_preds_off, &func.block_preds_data, n_blocks)?;
    verify_csr(&func.block_succs_off, &func.block_succs_data, n_blocks)?;

    // 5. Validate note chains for all instructions.
    let n_notes = func.notes().len();
    for (i, &head) in func.note_idx.iter().enumerate() {
        let mut cur = head;
        let mut steps: usize = 0;
        while cur != NO_NOTE {
            let ci = to_idx(cur);
            let Some(note) = func.notes().get(ci).filter(|_| steps < n_notes) else {
                return Err(MVerifyError::InvalidNoteChain {
                    inst: MInst(u32_of(i).unwrap_or(u32::MAX)),
                    note: cur,
                });
            };
            cur = note.next;
            steps += 1;
        }
    }

    // 6. Validate each block in `block_order`: terminators, operands, and single-live-VFlag.
    let last_order_pos = func.block_order.len() - 1;
    for (order_pos, &blk) in func.block_order.iter().enumerate() {
        let Some(&(start, end)) = func.block_insts.get(to_idx(blk.0)) else {
            return Err(MVerifyError::BlockOutOfBounds { block: blk });
        };
        let s = to_idx(start);
        let e = to_idx(end);

        let mut seen_cond_branch = false;
        let mut seen_uncond_term = false;
        let mut active_vflag: Option<u32> = None;

        for i in s..e {
            let inst = MInst(u32_of(i).unwrap_or(u32::MAX));
            let Some(op) = func.ops.get(i) else {
                return Err(MVerifyError::InvalidBlockRange { block: blk, start, end });
            };

            // Terminator placement checks.
            if seen_uncond_term {
                return Err(MVerifyError::InvalidTerminatorPlacement { block: blk, inst });
            }
            if seen_cond_branch && !op.is_conditional_branch() && !op.is_unconditional_terminator() {
                return Err(MVerifyError::InvalidTerminatorPlacement { block: blk, inst });
            }
            if let Some(target) = op.branch_target() {
                let idx = to_idx(target.0);
                if idx >= n_blocks || seen.get(idx >> 6).is_none_or(|word| word & (1u64 << (idx & 63)) == 0) {
                    return Err(MVerifyError::InvalidBranchTarget { inst, target });
                }
            }
            if op.is_conditional_branch() {
                seen_cond_branch = true;
            }
            if op.is_unconditional_terminator() {
                seen_uncond_term = true;
            }

            // Instruction operand & register legality checks.
            verify_op(func, inst, op)?;

            // Virtual flag single-live-NZCV check: uses BEFORE defs (e.g. `Ccmp` reads then writes).
            let vuse = func.vflag_use.get(i).copied().unwrap_or(NO_VFLAG);
            if vuse != NO_VFLAG {
                if !op.reads_flags() {
                    return Err(MVerifyError::VFlagUseOnNonFlagReader { inst, vflag: vuse });
                }
                if active_vflag != Some(vuse) {
                    let was_defined_earlier = func.vflag_def.get(s..i).unwrap_or(&[]).contains(&vuse);
                    if was_defined_earlier {
                        return Err(MVerifyError::OverlappingLiveVFlags {
                            block: blk,
                            inst,
                            expected: vuse,
                            active: active_vflag,
                        });
                    }
                    return Err(MVerifyError::UndefinedVFlagUse {
                        block: blk,
                        inst,
                        vflag: vuse,
                    });
                }
            }

            let vdef = func.vflag_def.get(i).copied().unwrap_or(NO_VFLAG);
            if vdef != NO_VFLAG {
                if !op.writes_flags() {
                    return Err(MVerifyError::VFlagDefOnNonFlagWriter { inst, vflag: vdef });
                }
                active_vflag = Some(vdef);
            } else if op.writes_flags() {
                // Physical flag clobber (e.g. `Bl`, `Blr`, unannotated `Cmp`, `RawWord { writes_flags }`).
                active_vflag = None;
            }
        }

        if order_pos == last_order_pos && !seen_uncond_term {
            return Err(MVerifyError::MissingExitTerminator { block: blk });
        }
    }

    Ok(())
}

fn verify_csr(off: &[u32], data: &[MBlock], n_blocks: usize) -> Result<(), MVerifyError> {
    if off.is_empty() && data.is_empty() {
        return Ok(());
    }
    if off.len() != n_blocks + 1
        || off.first() != Some(&0)
        || off.get(n_blocks).copied().map(to_idx) != Some(data.len())
    {
        return Err(MVerifyError::InvalidCfgCsr { block: MBlock(0) });
    }
    for b in 0..n_blocks {
        let block = MBlock(u32_of(b).unwrap_or(u32::MAX));
        let (Some(&start_u), Some(&end_u)) = (off.get(b), off.get(b + 1)) else {
            return Err(MVerifyError::InvalidCfgCsr { block });
        };
        if start_u > end_u {
            return Err(MVerifyError::InvalidCfgCsr { block });
        }
        let s = to_idx(start_u);
        let e = to_idx(end_u);
        let Some(targets) = data.get(s..e) else {
            return Err(MVerifyError::InvalidCfgCsr { block });
        };
        for &target in targets {
            if to_idx(target.0) >= n_blocks {
                return Err(MVerifyError::InvalidCfgCsr { block });
            }
        }
    }
    Ok(())
}

fn verify_reg(func: &MFunc<'_>, inst: MInst, reg: MReg, role: OperandRole) -> Result<(), MVerifyError> {
    match reg {
        MReg::V(vreg) => {
            if !func.is_ssa {
                return Err(MVerifyError::UnloweredVReg { inst, vreg });
            }
            let Some(&actual) = func.vreg_class().get(to_idx(vreg.0)) else {
                return Err(MVerifyError::VRegOutOfBounds { inst, vreg });
            };
            let ok = match role {
                OperandRole::GprOrZr | OperandRole::GprOrSp => actual.is_gpr(),
                OperandRole::Fp32 => actual == VRegClass::Fp32,
                OperandRole::Fp64 => actual == VRegClass::Fp64,
                OperandRole::Vec128 => actual == VRegClass::Vec128,
                OperandRole::Fp64OrVec => matches!(actual, VRegClass::Fp64 | VRegClass::Vec128),
                OperandRole::FpOrVec => actual.is_fp_or_vec(),
            };
            if !ok {
                return Err(MVerifyError::VRegClassMismatch {
                    inst,
                    vreg,
                    actual,
                    expected: role,
                });
            }
            Ok(())
        }
        MReg::P(preg) => {
            if !preg.is_arch_valid() {
                return Err(MVerifyError::InvalidPReg { inst, preg });
            }
            if preg.is_os_reserved(func.os) {
                return Err(MVerifyError::ReservedPlatformReg { inst, preg });
            }
            let ok = match role {
                OperandRole::GprOrZr => preg.gpr_or_zr_enc().is_some(),
                OperandRole::GprOrSp => preg.gpr_or_sp_enc().is_some(),
                OperandRole::Fp32 | OperandRole::Fp64 | OperandRole::Vec128
                | OperandRole::Fp64OrVec | OperandRole::FpOrVec => {
                    preg.vec_enc().is_some()
                }
            };
            if !ok {
                return Err(MVerifyError::IllegalPRegForOperand {
                    inst,
                    preg,
                    expected: role,
                });
            }
            Ok(())
        }
    }
}

fn mem_value_role(size: MemSize) -> OperandRole {
    match size {
        MemSize::B8 | MemSize::H16 | MemSize::W32 | MemSize::X64 => OperandRole::GprOrZr,
        MemSize::S32 => OperandRole::Fp32,
        MemSize::D64 => OperandRole::Fp64,
        MemSize::Q128 => OperandRole::Vec128,
    }
}

fn verify_shift(inst: MInst, shift: Option<MShift>, wide: bool) -> Result<(), MVerifyError> {
    if let Some(sh) = shift {
        let max = if wide { 63 } else { 31 };
        if sh.amount() > max {
            return Err(MVerifyError::InvalidEncodingOperand { inst });
        }
    }
    Ok(())
}

fn verify_addr_mode(
    func: &MFunc<'_>,
    inst: MInst,
    addr: AddrMode,
    size: MemSize,
    value: MReg,
    is_load: bool,
) -> Result<(), MVerifyError> {
    match addr {
        AddrMode::BaseOff { base, off } => {
            // The one platform-register access allowed by the Windows TLS ABI.
            // The destination has already been checked. No stores or writeback.
            let tls_array = func.os == Os::Windows && base == MReg::p(PReg::X18)
                && off == TEB_TLS_ARRAY_OFFSET
                && size == MemSize::X64 && is_load;
            if !tls_array {
                verify_reg(func, inst, base, OperandRole::GprOrSp)?;
            }
            let bytes = i32::try_from(size.byte_size()).unwrap_or(16);
            let scaled_ok = off >= 0 && (off % bytes) == 0 && (off / bytes) <= 4095;
            let unscaled_ok = (-256..=255).contains(&off);
            if !scaled_ok && !unscaled_ok {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
        }
        AddrMode::ScaledIdx { base, idx, shift } | AddrMode::UxtwIdx { base, idx, shift } => {
            verify_reg(func, inst, base, OperandRole::GprOrSp)?;
            verify_reg(func, inst, idx, OperandRole::GprOrZr)?;
            if shift != 0 && shift != size.scale_shift() {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
        }
        AddrMode::PostIdx { base, off } | AddrMode::PreIdx { base, off } => {
            verify_reg(func, inst, base, OperandRole::GprOrSp)?;
            if !(-256..=255).contains(&off) {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            // Writeback cannot alias the integer data register on either loads or stores.
            if !size.is_fp_or_vec() && value == base {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
        }
    }
    Ok(())
}

fn verify_pair_mem(
    func: &MFunc<'_>,
    inst: MInst,
    r0: MReg,
    r1: MReg,
    base: MReg,
    off: i16,
    size: MemSize,
    post_idx: bool,
    pre_idx: bool,
    is_load: bool,
) -> Result<(), MVerifyError> {
    if matches!(size, MemSize::B8 | MemSize::H16) || (post_idx && pre_idx) {
        return Err(MVerifyError::InvalidEncodingOperand { inst });
    }
    let val_role = mem_value_role(size);
    verify_reg(func, inst, r0, val_role)?;
    verify_reg(func, inst, r1, val_role)?;
    verify_reg(func, inst, base, OperandRole::GprOrSp)?;

    let bytes = i32::try_from(size.byte_size()).unwrap_or(8);
    let off32 = i32::from(off);
    if (off32 % bytes) != 0 {
        return Err(MVerifyError::InvalidEncodingOperand { inst });
    }
    let scaled = off32 / bytes;
    if !(-64..=63).contains(&scaled) {
        return Err(MVerifyError::InvalidEncodingOperand { inst });
    }
    if is_load && r0 == r1 {
        return Err(MVerifyError::InvalidEncodingOperand { inst });
    }
    if (post_idx || pre_idx) && !size.is_fp_or_vec() && (base == r0 || base == r1) {
        return Err(MVerifyError::InvalidEncodingOperand { inst });
    }
    Ok(())
}

fn verify_op(func: &MFunc<'_>, inst: MInst, op: &MOp) -> Result<(), MVerifyError> {
    match *op {
        MOp::Mov { dst: a, src: b, .. }
        | MOp::Rbit { dst: a, rn: b, .. }
        | MOp::Clz { dst: a, rn: b, .. }
        | MOp::Rev { dst: a, rn: b, .. }
        | MOp::TstReg { rn: a, rm: b, .. } => {
            verify_reg(func, inst, a, OperandRole::GprOrZr)?;
            verify_reg(func, inst, b, OperandRole::GprOrZr)?;
        }
        MOp::MovImm { dst: reg, .. }
        | MOp::Adrp { dst: reg }
        | MOp::AdrTable { dst: reg, .. }
        | MOp::Blr { target: reg }
        | MOp::Br { target: reg }
        | MOp::Cbz { rt: reg, .. }
        | MOp::Cbnz { rt: reg, .. } => {
            verify_reg(func, inst, reg, OperandRole::GprOrZr)?;
        }
        MOp::MovSp { dst, src } | MOp::AddLo12 { dst, rn: src } => {
            verify_reg(func, inst, dst, OperandRole::GprOrSp)?;
            verify_reg(func, inst, src, OperandRole::GprOrSp)?;
        }
        MOp::AddImm { dst, rn, imm12, sets_flags, .. }
        | MOp::SubImm { dst, rn, imm12, sets_flags, .. } => {
            let dst_role = if sets_flags { OperandRole::GprOrZr } else { OperandRole::GprOrSp };
            verify_reg(func, inst, dst, dst_role)?;
            verify_reg(func, inst, rn, OperandRole::GprOrSp)?;
            if imm12 > 0xfff {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
        }
        MOp::AddReg { dst, rn, rm, shift, wide, .. }
        | MOp::SubReg { dst, rn, rm, shift, wide, .. }
        | MOp::LogicalReg { dst, rn, rm, shift, wide, .. } => {
            verify_reg(func, inst, dst, OperandRole::GprOrZr)?;
            verify_reg(func, inst, rn, OperandRole::GprOrZr)?;
            verify_reg(func, inst, rm, OperandRole::GprOrZr)?;
            verify_shift(inst, shift, wide)?;
        }
        MOp::AddExt { dst, rn, rm, sets_flags, .. }
        | MOp::SubExt { dst, rn, rm, sets_flags, .. } => {
            let dst_role = if sets_flags { OperandRole::GprOrZr } else { OperandRole::GprOrSp };
            verify_reg(func, inst, dst, dst_role)?;
            verify_reg(func, inst, rn, OperandRole::GprOrSp)?;
            verify_reg(func, inst, rm, OperandRole::GprOrZr)?;
        }
        MOp::LogicalImm { dst, rn, imm, kind, wide } => {
            let dst_role = match kind {
                LogicalKind::Ands => OperandRole::GprOrZr,
                LogicalKind::And | LogicalKind::Orr | LogicalKind::Eor => OperandRole::GprOrSp,
            };
            verify_reg(func, inst, dst, dst_role)?;
            verify_reg(func, inst, rn, OperandRole::GprOrZr)?;
            let width = if wide { 64 } else { 32 };
            if enc::logical_imm(imm, width).is_none() {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
        }
        MOp::Mvn { dst, rm, shift, wide } => {
            verify_reg(func, inst, dst, OperandRole::GprOrZr)?;
            verify_reg(func, inst, rm, OperandRole::GprOrZr)?;
            verify_shift(inst, shift, wide)?;
        }
        MOp::ShiftVar { dst, rn, rm, .. }
        | MOp::Mul { dst, rn, rm, .. }
        | MOp::Umulh { dst, rn, rm }
        | MOp::Smulh { dst, rn, rm }
        | MOp::CarryAddSub { dst, rn, rm, .. }
        | MOp::Udiv { dst, rn, rm, .. }
        | MOp::Sdiv { dst, rn, rm, .. }
        | MOp::Umin { dst, rn, rm, .. }
        | MOp::Umax { dst, rn, rm, .. }
        | MOp::Smin { dst, rn, rm, .. }
        | MOp::Smax { dst, rn, rm, .. }
        | MOp::Csel { dst, rn, rm, .. }
        | MOp::Csinc { dst, rn, rm, .. }
        | MOp::Csinv { dst, rn, rm, .. }
        | MOp::Csneg { dst, rn, rm, .. } => {
            verify_reg(func, inst, dst, OperandRole::GprOrZr)?;
            verify_reg(func, inst, rn, OperandRole::GprOrZr)?;
            verify_reg(func, inst, rm, OperandRole::GprOrZr)?;
        }
        MOp::Madd { dst, rn, rm, ra, .. } | MOp::Msub { dst, rn, rm, ra, .. } => {
            verify_reg(func, inst, dst, OperandRole::GprOrZr)?;
            verify_reg(func, inst, rn, OperandRole::GprOrZr)?;
            verify_reg(func, inst, rm, OperandRole::GprOrZr)?;
            verify_reg(func, inst, ra, OperandRole::GprOrZr)?;
        }
        MOp::Ubfm { dst, rn, immr, imms, wide } | MOp::Sbfm { dst, rn, immr, imms, wide } => {
            verify_reg(func, inst, dst, OperandRole::GprOrZr)?;
            verify_reg(func, inst, rn, OperandRole::GprOrZr)?;
            let max = if wide { 63 } else { 31 };
            if immr > max || imms > max {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
        }
        MOp::Bfxil { dst, rn, lsb, width, wide } => {
            verify_reg(func, inst, dst, OperandRole::GprOrZr)?;
            verify_reg(func, inst, rn, OperandRole::GprOrZr)?;
            let max_bits = if wide { 64u16 } else { 32u16 };
            if width == 0 || u16::from(lsb) + u16::from(width) > max_bits {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
        }
        MOp::Extr { dst, rn, rm, lsb, wide } => {
            verify_reg(func, inst, dst, OperandRole::GprOrZr)?;
            verify_reg(func, inst, rn, OperandRole::GprOrZr)?;
            verify_reg(func, inst, rm, OperandRole::GprOrZr)?;
            let max = if wide { 63 } else { 31 };
            if lsb > max {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
        }
        MOp::CmpImm { rn, imm12, .. } => {
            verify_reg(func, inst, rn, OperandRole::GprOrSp)?;
            if imm12 > 0xfff {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
        }
        MOp::CmpReg { rn, rm, shift, wide } => {
            verify_reg(func, inst, rn, OperandRole::GprOrZr)?;
            verify_reg(func, inst, rm, OperandRole::GprOrZr)?;
            verify_shift(inst, shift, wide)?;
        }
        MOp::TstImm { rn, imm, wide } => {
            verify_reg(func, inst, rn, OperandRole::GprOrZr)?;
            let width = if wide { 64 } else { 32 };
            if enc::logical_imm(imm, width).is_none() {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
        }
        MOp::CcmpImm { rn, imm5, nzcv, .. } => {
            verify_reg(func, inst, rn, OperandRole::GprOrZr)?;
            if imm5 > 31 || nzcv > 15 {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
        }
        MOp::CcmpReg { rn, rm, nzcv, .. } => {
            verify_reg(func, inst, rn, OperandRole::GprOrZr)?;
            verify_reg(func, inst, rm, OperandRole::GprOrZr)?;
            if nzcv > 15 {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
        }
        MOp::Ldr { dst, addr, size, signed } => {
            if signed && (size == MemSize::X64 || size.is_fp_or_vec()) {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            verify_reg(func, inst, dst, mem_value_role(size))?;
            verify_addr_mode(func, inst, addr, size, dst, true)?;
        }
        MOp::Str { src, addr, size } => {
            verify_reg(func, inst, src, mem_value_role(size))?;
            verify_addr_mode(func, inst, addr, size, src, false)?;
        }
        MOp::Ldp { dst0, dst1, base, off, size, post_idx, pre_idx } => {
            verify_pair_mem(func, inst, dst0, dst1, base, off, size, post_idx, pre_idx, true)?;
        }
        MOp::Stp { src0, src1, base, off, size, post_idx, pre_idx } => {
            verify_pair_mem(func, inst, src0, src1, base, off, size, post_idx, pre_idx, false)?;
        }
        MOp::FpAlu { op: fp_op, dst, rn, rm, ra, double } => {
            verify_fp_alu(func, inst, fp_op, dst, rn, rm, ra, double)?;
        }
        MOp::FpCmp { rn, rm, double } => {
            let role = if double { OperandRole::Fp64 } else { OperandRole::Fp32 };
            verify_reg(func, inst, rn, role)?;
            verify_reg(func, inst, rm, role)?;
        }
        MOp::Fcsel { dst, rn, rm, double, .. } => {
            let role = if double { OperandRole::Fp64 } else { OperandRole::Fp32 };
            verify_reg(func, inst, dst, role)?;
            verify_reg(func, inst, rn, role)?;
            verify_reg(func, inst, rm, role)?;
        }
        MOp::VecAlu { op: vec_op, dst, rn, rm, elem_size } => {
            verify_vec_alu(func, inst, vec_op, dst, rn, rm, elem_size)?;
        }
        MOp::Tbz { rt, bit, .. } | MOp::Tbnz { rt, bit, .. } => {
            verify_reg(func, inst, rt, OperandRole::GprOrZr)?;
            if bit > 63 {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
        }
        MOp::ParallelCopy { start, len } => {
            if !func.is_ssa {
                return Err(MVerifyError::UnloweredParallelCopy { inst });
            }
            let s = to_idx(start);
            let e = s.saturating_add(usize::from(len));
            let Some(pairs) = func.copy_pairs.get(s..e) else {
                return Err(MVerifyError::InvalidParallelCopyRange { inst });
            };
            for &(dst, src) in pairs {
                verify_copy_reg(func, inst, dst)?;
                verify_copy_reg(func, inst, src)?;
            }
        }
        MOp::RawWord { defs_gpr, uses_gpr, .. } => {
            if PReg::X18.is_os_reserved(func.os) && (((defs_gpr | uses_gpr) & (1u32 << 18)) != 0) {
                return Err(MVerifyError::ReservedPlatformReg { inst, preg: PReg::X18 });
            }
        }
        MOp::Prfm { base, imm12 } => {
            verify_reg(func, inst, base, OperandRole::GprOrSp)?;
            if imm12 >= 4096 {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
        }
        MOp::Crc32 { dst, rn, rm, size, .. } => {
            if size > 3 {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            verify_reg(func, inst, dst, OperandRole::GprOrZr)?;
            verify_reg(func, inst, rn, OperandRole::GprOrZr)?;
            verify_reg(func, inst, rm, OperandRole::GprOrZr)?;
        }
        MOp::Sha256H { dst, rn, rm }
        | MOp::Sha256H2 { dst, rn, rm }
        | MOp::Sha256Su1 { dst, rn, rm } => {
            verify_reg(func, inst, dst, OperandRole::Vec128)?;
            verify_reg(func, inst, rn, OperandRole::Vec128)?;
            verify_reg(func, inst, rm, OperandRole::Vec128)?;
        }
        MOp::Sha256Su0 { dst, rn } => {
            verify_reg(func, inst, dst, OperandRole::Vec128)?;
            verify_reg(func, inst, rn, OperandRole::Vec128)?;
        }
        MOp::Ldar { dst, base, size } | MOp::Ldxr { dst, base, size, .. } => {
            if size.is_fp_or_vec() {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            verify_reg(func, inst, dst, OperandRole::GprOrZr)?;
            verify_reg(func, inst, base, OperandRole::GprOrSp)?;
        }
        MOp::Stlr { src, base, size } => {
            if size.is_fp_or_vec() {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            verify_reg(func, inst, src, OperandRole::GprOrZr)?;
            verify_reg(func, inst, base, OperandRole::GprOrSp)?;
        }
        MOp::LseRmw { dst, val, base, size, .. } => {
            if size.is_fp_or_vec() {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            verify_reg(func, inst, dst, OperandRole::GprOrZr)?;
            verify_reg(func, inst, val, OperandRole::GprOrZr)?;
            verify_reg(func, inst, base, OperandRole::GprOrSp)?;
        }
        MOp::LseCas { dst_expected, new_val, base, size, .. } => {
            if size.is_fp_or_vec() {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            verify_reg(func, inst, dst_expected, OperandRole::GprOrZr)?;
            verify_reg(func, inst, new_val, OperandRole::GprOrZr)?;
            verify_reg(func, inst, base, OperandRole::GprOrSp)?;
        }
        MOp::Stxr { status, src, base, size, .. } => {
            if size.is_fp_or_vec() {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            verify_reg(func, inst, status, OperandRole::GprOrZr)?;
            verify_reg(func, inst, src, OperandRole::GprOrZr)?;
            verify_reg(func, inst, base, OperandRole::GprOrSp)?;
            if status == src || status == base {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
        }
        MOp::Bl | MOp::BExt | MOp::B { .. } | MOp::BCond { .. } | MOp::Ret | MOp::Brk { .. } | MOp::Udf | MOp::Nop => {}
    }
    Ok(())
}

fn verify_copy_reg(func: &MFunc<'_>, inst: MInst, reg: MReg) -> Result<(), MVerifyError> {
    match reg {
        MReg::V(vreg) => {
            if !func.is_ssa {
                return Err(MVerifyError::UnloweredVReg { inst, vreg });
            }
            let Some(&cls) = func.vreg_class().get(to_idx(vreg.0)) else {
                return Err(MVerifyError::VRegOutOfBounds { inst, vreg });
            };
            if cls.is_flags() {
                return Err(MVerifyError::VRegClassMismatch {
                    inst,
                    vreg,
                    actual: cls,
                    expected: OperandRole::GprOrZr,
                });
            }
            Ok(())
        }
        MReg::P(preg) => {
            if !preg.is_arch_valid() {
                return Err(MVerifyError::InvalidPReg { inst, preg });
            }
            if preg.is_os_reserved(func.os) {
                return Err(MVerifyError::ReservedPlatformReg { inst, preg });
            }
            if matches!(preg, PReg::Nzcv) {
                return Err(MVerifyError::IllegalPRegForOperand {
                    inst,
                    preg,
                    expected: OperandRole::GprOrZr,
                });
            }
            Ok(())
        }
    }
}

fn verify_fp_alu(
    func: &MFunc<'_>,
    inst: MInst,
    fp_op: FpAluOp,
    dst: MReg,
    rn: MReg,
    rm: Option<MReg>,
    ra: Option<MReg>,
    double: bool,
) -> Result<(), MVerifyError> {
    let fp_role = if double { OperandRole::Fp64 } else { OperandRole::Fp32 };
    match fp_op {
        FpAluOp::Add
        | FpAluOp::Sub
        | FpAluOp::Mul
        | FpAluOp::Div
        | FpAluOp::FminNm
        | FpAluOp::FmaxNm
        | FpAluOp::Fmin
        | FpAluOp::Fmax => {
            verify_reg(func, inst, dst, fp_role)?;
            verify_reg(func, inst, rn, fp_role)?;
            let Some(m) = rm else {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            };
            verify_reg(func, inst, m, fp_role)?;
        }
        FpAluOp::Madd | FpAluOp::Msub => {
            verify_reg(func, inst, dst, fp_role)?;
            verify_reg(func, inst, rn, fp_role)?;
            let (Some(m), Some(a)) = (rm, ra) else {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            };
            verify_reg(func, inst, m, fp_role)?;
            verify_reg(func, inst, a, fp_role)?;
        }
        FpAluOp::Mov
        | FpAluOp::Neg
        | FpAluOp::Abs
        | FpAluOp::Sqrt
        | FpAluOp::RintN
        | FpAluOp::RintP
        | FpAluOp::RintM
        | FpAluOp::RintZ
        | FpAluOp::RintA => {
            verify_reg(func, inst, dst, fp_role)?;
            verify_reg(func, inst, rn, fp_role)?;
        }
        FpAluOp::CvtS2D => {
            verify_reg(func, inst, dst, OperandRole::Fp64)?;
            verify_reg(func, inst, rn, OperandRole::Fp32)?;
        }
        FpAluOp::CvtD2S => {
            verify_reg(func, inst, dst, OperandRole::Fp32)?;
            verify_reg(func, inst, rn, OperandRole::Fp64)?;
        }
        FpAluOp::MovFromGpr | FpAluOp::Scvtf { .. } | FpAluOp::Ucvtf { .. } => {
            verify_reg(func, inst, dst, fp_role)?;
            verify_reg(func, inst, rn, OperandRole::GprOrZr)?;
        }
        FpAluOp::MovToGpr | FpAluOp::Fcvtzs { .. } | FpAluOp::Fcvtzu { .. } => {
            verify_reg(func, inst, dst, OperandRole::GprOrZr)?;
            verify_reg(func, inst, rn, fp_role)?;
        }
    }
    Ok(())
}

fn verify_vec_alu(
    func: &MFunc<'_>,
    inst: MInst,
    vec_op: VecAluOp,
    dst: MReg,
    rn: MReg,
    rm: Option<MReg>,
    elem_size: u8,
) -> Result<(), MVerifyError> {
    match vec_op {
        VecAluOp::Zero => {
            verify_reg(func, inst, dst, OperandRole::Vec128)?;
        }
        VecAluOp::Mov => {
            verify_reg(func, inst, dst, OperandRole::FpOrVec)?;
            verify_reg(func, inst, rn, OperandRole::FpOrVec)?;
        }
        VecAluOp::Not => {
            verify_reg(func, inst, dst, OperandRole::Vec128)?;
            verify_reg(func, inst, rn, OperandRole::Vec128)?;
        }
        VecAluOp::And | VecAluOp::Orr | VecAluOp::Eor | VecAluOp::Bsl | VecAluOp::Bit | VecAluOp::Bif => {
            verify_reg(func, inst, dst, OperandRole::Vec128)?;
            verify_reg(func, inst, rn, OperandRole::Vec128)?;
            let Some(m) = rm else {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            };
            verify_reg(func, inst, m, OperandRole::Vec128)?;
        }
        VecAluOp::Tbl1 => {
            verify_reg(func, inst, dst, OperandRole::FpOrVec)?;
            verify_reg(func, inst, rn, OperandRole::FpOrVec)?;
            let Some(m) = rm else {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            };
            verify_reg(func, inst, m, OperandRole::Vec128)?;
        }
        VecAluOp::Add
        | VecAluOp::Sub
        | VecAluOp::Addp
        | VecAluOp::Sqadd
        | VecAluOp::Uqadd
        | VecAluOp::Sqsub
        | VecAluOp::Uqsub
        | VecAluOp::Cmeq
        | VecAluOp::Cmgt
        | VecAluOp::Cmge
        | VecAluOp::Cmhi
        | VecAluOp::Cmhs
        | VecAluOp::Ushl
        | VecAluOp::Sshl => {
            if elem_size > 3 {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            verify_reg(func, inst, dst, OperandRole::Vec128)?;
            verify_reg(func, inst, rn, OperandRole::Vec128)?;
            let Some(m) = rm else {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            };
            verify_reg(func, inst, m, OperandRole::Vec128)?;
        }
        VecAluOp::Mul
        | VecAluOp::Mla
        | VecAluOp::Mls
        | VecAluOp::Smin
        | VecAluOp::Smax
        | VecAluOp::Umin
        | VecAluOp::Umax => {
            if elem_size > 2 {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            verify_reg(func, inst, dst, OperandRole::Vec128)?;
            verify_reg(func, inst, rn, OperandRole::Vec128)?;
            let Some(m) = rm else {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            };
            verify_reg(func, inst, m, OperandRole::Vec128)?;
        }
        VecAluOp::Fadd
        | VecAluOp::Fsub
        | VecAluOp::Fmul
        | VecAluOp::Fdiv
        | VecAluOp::Fmin
        | VecAluOp::Fmax
        | VecAluOp::FminNm
        | VecAluOp::FmaxNm
        | VecAluOp::Fmla
        | VecAluOp::Fmls
        | VecAluOp::FaddpV => {
            if elem_size != 2 && elem_size != 3 {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            verify_reg(func, inst, dst, OperandRole::Vec128)?;
            verify_reg(func, inst, rn, OperandRole::Vec128)?;
            let Some(m) = rm else {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            };
            verify_reg(func, inst, m, OperandRole::Vec128)?;
        }
        VecAluOp::Fneg | VecAluOp::Fabs | VecAluOp::Fsqrt => {
            if (elem_size != 2 && elem_size != 3) || rm.is_some() {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            verify_reg(func, inst, dst, OperandRole::Vec128)?;
            verify_reg(func, inst, rn, OperandRole::Vec128)?;
        }
        VecAluOp::DupGen => {
            if elem_size > 3 {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            verify_reg(func, inst, dst, OperandRole::Vec128)?;
            verify_reg(func, inst, rn, OperandRole::GprOrZr)?;
        }
        VecAluOp::DupElem0 => {
            if elem_size != 2 && elem_size != 3 {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            verify_reg(func, inst, dst, OperandRole::Vec128)?;
            verify_reg(func, inst, rn, OperandRole::FpOrVec)?;
        }
        VecAluOp::Addv => {
            if elem_size > 2 {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            verify_reg(func, inst, dst, OperandRole::FpOrVec)?;
            verify_reg(func, inst, rn, OperandRole::Vec128)?;
        }
        VecAluOp::AddpD | VecAluOp::UminvB => {
            verify_reg(func, inst, dst, OperandRole::FpOrVec)?;
            verify_reg(func, inst, rn, OperandRole::Vec128)?;
        }
        VecAluOp::FaddpScalar => {
            if elem_size != 2 && elem_size != 3 {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            verify_reg(func, inst, dst, OperandRole::FpOrVec)?;
            verify_reg(func, inst, rn, OperandRole::Vec128)?;
        }
        VecAluOp::UmovLane { lane } => {
            if elem_size > 3 || u32::from(lane) >= (16u32 >> u32::from(elem_size)) {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            verify_reg(func, inst, dst, OperandRole::GprOrZr)?;
            verify_reg(func, inst, rn, OperandRole::Vec128)?;
        }
        VecAluOp::Ext { imm4 } => {
            if imm4 > 15 {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            verify_reg(func, inst, dst, OperandRole::FpOrVec)?;
            verify_reg(func, inst, rn, OperandRole::Vec128)?;
            let Some(m) = rm else {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            };
            verify_reg(func, inst, m, OperandRole::Vec128)?;
        }
        VecAluOp::Neg => {
            if elem_size > 3 {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            verify_reg(func, inst, dst, OperandRole::Vec128)?;
            verify_reg(func, inst, rn, OperandRole::Vec128)?;
        }
        VecAluOp::ShlImm { shift } => {
            if elem_size > 3 || u32::from(shift) >= (8u32 << u32::from(elem_size)) {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            verify_reg(func, inst, dst, OperandRole::Vec128)?;
            verify_reg(func, inst, rn, OperandRole::Vec128)?;
        }
        VecAluOp::UshrImm { shift } => {
            if elem_size > 3 || shift == 0 || u32::from(shift) > (8u32 << u32::from(elem_size)) {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            verify_reg(func, inst, dst, OperandRole::Vec128)?;
            verify_reg(func, inst, rn, OperandRole::Vec128)?;
        }
        VecAluOp::SshrImm { shift } => {
            if elem_size > 3 || shift == 0 || u32::from(shift) > (8u32 << u32::from(elem_size)) {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            verify_reg(func, inst, dst, OperandRole::FpOrVec)?;
            verify_reg(func, inst, rn, OperandRole::Vec128)?;
        }
        VecAluOp::Rev32 => {
            if elem_size > 1 {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            verify_reg(func, inst, dst, OperandRole::Vec128)?;
            verify_reg(func, inst, rn, OperandRole::Vec128)?;
        }
        VecAluOp::Rev16 => {
            verify_reg(func, inst, dst, OperandRole::Vec128)?;
            verify_reg(func, inst, rn, OperandRole::Vec128)?;
        }
        VecAluOp::Rev64 => {
            if elem_size > 2 {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            verify_reg(func, inst, dst, OperandRole::Vec128)?;
            verify_reg(func, inst, rn, OperandRole::Vec128)?;
        }
        VecAluOp::InsGpr { lane } => {
            if elem_size > 3 || u32::from(lane) >= (16u32 >> u32::from(elem_size)) {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            verify_reg(func, inst, dst, OperandRole::Vec128)?;
            verify_reg(func, inst, rn, OperandRole::GprOrZr)?;
        }
        VecAluOp::InsElem0 { lane } => {
            if (elem_size != 2 && elem_size != 3) || u32::from(lane) >= (16u32 >> u32::from(elem_size)) {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            verify_reg(func, inst, dst, OperandRole::Vec128)?;
            verify_reg(func, inst, rn, OperandRole::FpOrVec)?;
        }
        VecAluOp::Sdot | VecAluOp::Udot | VecAluOp::Uzp2_4s => {
            verify_reg(func, inst, dst, OperandRole::Vec128)?;
            verify_reg(func, inst, rn, OperandRole::Vec128)?;
            let Some(m) = rm else {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            };
            verify_reg(func, inst, m, OperandRole::Vec128)?;
        }
        VecAluOp::Fcvtl4h
        | VecAluOp::Fcvtl2_8h
        | VecAluOp::Fcvtn4s
        | VecAluOp::Bfcvtn4s
        | VecAluOp::Shll4h16
        | VecAluOp::Shll2_8h16
        | VecAluOp::Cnt16b
        | VecAluOp::Xtn2s => {
            verify_reg(func, inst, dst, OperandRole::Vec128)?;
            verify_reg(func, inst, rn, OperandRole::Vec128)?;
        }
        VecAluOp::Mull { high, .. } => {
            if elem_size > 2 {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            let m = rm.ok_or(MVerifyError::InvalidEncodingOperand { inst })?;
            let src = if high { OperandRole::Vec128 } else { OperandRole::Fp64OrVec };
            verify_reg(func, inst, dst, OperandRole::Vec128)?;
            verify_reg(func, inst, rn, src)?;
            verify_reg(func, inst, m, src)?;
        }
        VecAluOp::Addlp { .. } => {
            if elem_size > 2 || rm.is_some() {
                return Err(MVerifyError::InvalidEncodingOperand { inst });
            }
            verify_reg(func, inst, dst, OperandRole::Vec128)?;
            verify_reg(func, inst, rn, OperandRole::Vec128)?;
        }
        VecAluOp::MoviImm { .. } => {
            verify_reg(func, inst, dst, OperandRole::Vec128)?;
        }
    }
    Ok(())
}

/// Each bit in the move-wide mask selects one halfword to materialize, low first.
pub enum MovImmPlan {
    Logical(u32),
    MoveWide { invert: bool, mask: u32 },
}

impl MovImmPlan {
    #[inline]
    pub fn word_count(self) -> u32 {
        match self {
            Self::Logical(_) => 1,
            Self::MoveWide { mask, .. } => mask.count_ones(),
        }
    }
}

/// Prefer MOVZ over MOVN on ties. ORR is only worthwhile for a multiword
/// sequence, and its destination encoding 31 denotes SP instead of ZR.
#[inline]
pub fn mov_imm_plan(imm: u64, wide: bool, allow_orr: bool) -> MovImmPlan {
    let mut movz = 0u32;
    let mut movn = 0u32;
    let halfwords = if wide { 4 } else { 2 };
    for hw in 0..halfwords {
        let half = chunk16(imm, hw);
        if half != 0 {
            movz |= 1 << hw;
        }
        if half != 0xffff {
            movn |= 1 << hw;
        }
    }
    let invert = movn.count_ones() < movz.count_ones();
    let mask = if invert { movn } else { movz };
    if allow_orr && mask.count_ones() > 1 {
        let (value, bits) = if wide { (imm, 64) } else { (imm & 0xffff_ffff, 32) };
        if let Some(nrs) = enc::logical_imm(value, bits) {
            return MovImmPlan::Logical(trunc_u32(nrs));
        }
    }
    // Even an all-zero or all-one value needs a seed instruction.
    MovImmPlan::MoveWide { invert, mask: if mask == 0 { 1 } else { mask } }
}

/// Cost for a general-purpose destination where ORR is legal.
#[inline]
pub fn mov_imm_inst_cost(imm: u64, wide: bool) -> u32 {
    mov_imm_plan(imm, wide, true).word_count()
}

#[cfg(test)]
mod tests {
    use blaze_tier::Os;

    use super::{MBlock, MFunc, MInstFlags, MOp, MVerifyError, mverify};
    use crate::mra::fixtures::new_ssa;

    fn single_block() -> MFunc<'static> {
        let mut func = new_ssa(Os::MacOs);
        let entry = func.new_block(false);
        func.begin_block(entry);
        func.push_inst(MOp::Ret, MInstFlags::TERMINATOR);
        func.end_block(entry);
        assert_eq!(mverify(&func), Ok(()));
        func
    }

    #[test]
    fn rejects_nonzero_predecessor_prefix() {
        let mut func = single_block();
        with alloc = func.allocator() {
            func.block_preds_off.extend_from_slice(&[1, 1]);
            func.block_preds_data.push(MBlock(1));
        }
        assert_eq!(mverify(&func), Err(MVerifyError::InvalidCfgCsr { block: MBlock(0) }));
    }

    #[test]
    fn rejects_nonzero_successor_prefix() {
        let mut func = single_block();
        with alloc = func.allocator() {
            func.block_succs_off.extend_from_slice(&[1, 1]);
            func.block_succs_data.push(MBlock(1));
        }
        assert_eq!(mverify(&func), Err(MVerifyError::InvalidCfgCsr { block: MBlock(0) }));
    }
}
