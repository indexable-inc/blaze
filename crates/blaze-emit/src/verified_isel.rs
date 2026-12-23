// @generated table synchronized 1-to-1 with tools/lean/BlazeSemantics/TransVal.lean
// (zero-TCB Lean 4 verified; master theorem: `BlazeSemantics.TransVal.validateLowering_sound`).
//! Declarative Lean-4-verified AIR -> AArch64 instruction selection table (`verifiedIselRules`).
//!
//! Single canonical home (Rule 30) for all 21 machine-checked AIR -> AArch64 lowering rules in
//! `tools/lean/BlazeSemantics/TransVal.lean`:
//! - Master lowering soundness: [`MASTER_LOWERING_THEOREM`]
//! - Raw 32-bit machine-word soundness: [`RAW_WORDS_LOWERING_THEOREM`]
//! - End-to-end pass + lowering composition: [`PASS_AND_LOWERING_THEOREM`]
//!
//! All machine-word encodings delegate directly to [`crate::enc`] (zero duplicate bit encoders),
//! enforce Lean's `noClobber` / `scratchSafe` / `rn != XZR` preconditions, and guarantee
//! strictly bounded O(N) termination (`<= 2` AArch64 words emitted per AIR instruction).
#![forbid(unsafe_code)]

use core::fmt;

use blaze_lir::{Flags, IntCond, Op, Value, View};

use crate::enc;

/// Master Lean 4 lowering soundness theorem covering all 21 ISel rules.
pub const MASTER_LOWERING_THEOREM: &str = "BlazeSemantics.TransVal.validateLowering_sound";

/// Master Lean 4 theorem bridging decoded instructions to raw encoded 32-bit AArch64 words.
pub const RAW_WORDS_LOWERING_THEOREM: &str =
    "BlazeSemantics.TransVal.validateLowering_raw_words_sound";

/// End-to-end AIR pass + AArch64 lowering composition theorem.
pub const PASS_AND_LOWERING_THEOREM: &str =
    "BlazeSemantics.TransVal.validatePassAndLowering_sound";

/// Maximum AArch64 general-purpose register index writable by verified rules (`X0..=X30`).
/// Register `31` is `XZR`/`SP` and is forbidden as a non-zero destination or base by `TransVal`.
pub const MAX_VERIFIED_GPR: u8 = 30;

/// Maximum AArch64 32-bit machine words emitted by any single verified ISel rule.
pub const MAX_WORDS_PER_RULE: usize = 2;

/// Declarative entry matching `BlazeSemantics.TransVal.renderBlazeIselTable` 1-to-1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedIselSpec {
    pub name: &'static str,
    pub air_pattern: &'static str,
    pub aarch64_emit: &'static str,
    pub word_count: u8,
    pub lean_proof: &'static str,
}

/// Authoritative 21-rule table matching `BlazeSemantics.TransVal.verifiedIselRules` 1-to-1
/// (`verifiedIselRules_count : verifiedIselRules.length = 21`).
pub const VERIFIED_AARCH64_ISEL_RULES: &[VerifiedIselSpec] = &RULES;
const RULES: [VerifiedIselSpec; VerifiedIselRuleId::COUNT] = [
    VerifiedIselSpec {
        name: "mov_reg",
        air_pattern: "assign dst (var x)",
        aarch64_emit: "ORR Xd, XZR, Xm",
        word_count: 1,
        lean_proof: "BlazeSemantics.TransVal.validateLowering_sound",
    },
    VerifiedIselSpec {
        name: "const_u16",
        air_pattern: "assign dst (const imm16)",
        aarch64_emit: "MOVZ Xd, #imm16, LSL #0",
        word_count: 1,
        lean_proof: "BlazeSemantics.TransVal.validateLowering_sound",
    },
    VerifiedIselSpec {
        name: "add_reg",
        air_pattern: "assign dst (add x y)",
        aarch64_emit: "ADD Xd, Xn, Xm",
        word_count: 1,
        lean_proof: "BlazeSemantics.TransVal.validateLowering_sound",
    },
    VerifiedIselSpec {
        name: "add_imm12",
        air_pattern: "assign dst (add x imm12)",
        aarch64_emit: "ADD Xd, Xn, #imm12",
        word_count: 1,
        lean_proof: "BlazeSemantics.TransVal.validateLowering_sound",
    },
    VerifiedIselSpec {
        name: "add_nuw_reg",
        air_pattern: "assign dst (add_nuw x y)",
        aarch64_emit: "ADD Xd, Xn, Xm",
        word_count: 1,
        lean_proof: "BlazeSemantics.TransVal.validateLowering_sound",
    },
    VerifiedIselSpec {
        name: "sub_reg",
        air_pattern: "assign dst (sub x y)",
        aarch64_emit: "SUB Xd, Xn, Xm",
        word_count: 1,
        lean_proof: "BlazeSemantics.TransVal.validateLowering_sound",
    },
    VerifiedIselSpec {
        name: "sub_imm12",
        air_pattern: "assign dst (sub x imm12)",
        aarch64_emit: "SUB Xd, Xn, #imm12",
        word_count: 1,
        lean_proof: "BlazeSemantics.TransVal.validateLowering_sound",
    },
    VerifiedIselSpec {
        name: "mul_reg",
        air_pattern: "assign dst (mul x y)",
        aarch64_emit: "MUL Xd, Xn, Xm (MADD XZR)",
        word_count: 1,
        lean_proof: "BlazeSemantics.TransVal.validateLowering_sound",
    },
    VerifiedIselSpec {
        name: "and_reg",
        air_pattern: "assign dst (and x y)",
        aarch64_emit: "AND Xd, Xn, Xm",
        word_count: 1,
        lean_proof: "BlazeSemantics.TransVal.validateLowering_sound",
    },
    VerifiedIselSpec {
        name: "or_reg",
        air_pattern: "assign dst (or x y)",
        aarch64_emit: "ORR Xd, Xn, Xm",
        word_count: 1,
        lean_proof: "BlazeSemantics.TransVal.validateLowering_sound",
    },
    VerifiedIselSpec {
        name: "xor_reg",
        air_pattern: "assign dst (xor x y)",
        aarch64_emit: "EOR Xd, Xn, Xm",
        word_count: 1,
        lean_proof: "BlazeSemantics.TransVal.validateLowering_sound",
    },
    VerifiedIselSpec {
        name: "shl_reg",
        air_pattern: "assign dst (shl x y)",
        aarch64_emit: "LSLV Xd, Xn, Xm",
        word_count: 1,
        lean_proof: "BlazeSemantics.TransVal.validateLowering_sound",
    },
    VerifiedIselSpec {
        name: "shl_const",
        air_pattern: "assign dst (shl x imm16)",
        aarch64_emit: "MOVZ Xtmp, #imm; LSLV Xd, Xn, Xtmp",
        word_count: 2,
        lean_proof: "BlazeSemantics.TransVal.validateLowering_sound",
    },
    VerifiedIselSpec {
        name: "lshr_reg",
        air_pattern: "assign dst (lshr x y)",
        aarch64_emit: "LSRV Xd, Xn, Xm",
        word_count: 1,
        lean_proof: "BlazeSemantics.TransVal.validateLowering_sound",
    },
    VerifiedIselSpec {
        name: "lshr_const",
        air_pattern: "assign dst (lshr x imm16)",
        aarch64_emit: "MOVZ Xtmp, #imm; LSRV Xd, Xn, Xtmp",
        word_count: 2,
        lean_proof: "BlazeSemantics.TransVal.validateLowering_sound",
    },
    VerifiedIselSpec {
        name: "ashr_reg",
        air_pattern: "assign dst (ashr x y)",
        aarch64_emit: "ASRV Xd, Xn, Xm",
        word_count: 1,
        lean_proof: "BlazeSemantics.TransVal.validateLowering_sound",
    },
    VerifiedIselSpec {
        name: "udiv_reg",
        air_pattern: "assign dst (udiv x y)",
        aarch64_emit: "UDIV Xd, Xn, Xm",
        word_count: 1,
        lean_proof: "BlazeSemantics.TransVal.validateLowering_sound",
    },
    VerifiedIselSpec {
        name: "cmp_csel",
        air_pattern: "assign dst (select (cmp c a b) t f)",
        aarch64_emit: "CMP Xa, Xb; CSEL Xd, Xt, Xf, c",
        word_count: 2,
        lean_proof: "BlazeSemantics.TransVal.validateLowering_sound",
    },
    VerifiedIselSpec {
        name: "load64_base",
        air_pattern: "load64 dst base",
        aarch64_emit: "LDR Xt, [Xn, #0]",
        word_count: 1,
        lean_proof: "BlazeSemantics.TransVal.validateLowering_sound",
    },
    VerifiedIselSpec {
        name: "store64_base",
        air_pattern: "store64 base val",
        aarch64_emit: "STR Xt, [Xn, #0]",
        word_count: 1,
        lean_proof: "BlazeSemantics.TransVal.validateLowering_sound",
    },
    VerifiedIselSpec {
        name: "assume_erase",
        air_pattern: "assume cond",
        aarch64_emit: "<erased (0 words)>",
        word_count: 0,
        lean_proof: "BlazeSemantics.TransVal.validateLowering_sound",
    },
];

/// Dense typed handle for each of the 21 Lean-verified AArch64 ISel rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum VerifiedIselRuleId {
    MovReg = 0,
    ConstU16 = 1,
    AddReg = 2,
    AddImm12 = 3,
    AddNuwReg = 4,
    SubReg = 5,
    SubImm12 = 6,
    MulReg = 7,
    AndReg = 8,
    OrReg = 9,
    XorReg = 10,
    ShlReg = 11,
    ShlConst = 12,
    LshrReg = 13,
    LshrConst = 14,
    AshrReg = 15,
    UdivReg = 16,
    CmpCsel = 17,
    Load64Base = 18,
    Store64Base = 19,
    AssumeErase = 20,
}

impl VerifiedIselRuleId {
    /// Exact rule count (`verifiedIselRules_count`).
    pub const COUNT: usize = 21;

    /// Index into [`VERIFIED_AARCH64_ISEL_RULES`] (`0..21`).
    #[inline]
    pub const fn index(self) -> usize {
        self.entry().0
    }

    /// Declarative spec and Lean theorem provenance.
    #[inline]
    pub const fn spec(self) -> &'static VerifiedIselSpec {
        self.entry().1
    }

    const fn entry(self) -> (usize, &'static VerifiedIselSpec) {
        let [
            mov_reg,
            const_u16,
            add_reg,
            add_imm12,
            add_nuw_reg,
            sub_reg,
            sub_imm12,
            mul_reg,
            and_reg,
            or_reg,
            xor_reg,
            shl_reg,
            shl_const,
            lshr_reg,
            lshr_const,
            ashr_reg,
            udiv_reg,
            cmp_csel,
            load64_base,
            store64_base,
            assume_erase,
        ] = &RULES;
        match self {
            Self::MovReg => (0, mov_reg),
            Self::ConstU16 => (1, const_u16),
            Self::AddReg => (2, add_reg),
            Self::AddImm12 => (3, add_imm12),
            Self::AddNuwReg => (4, add_nuw_reg),
            Self::SubReg => (5, sub_reg),
            Self::SubImm12 => (6, sub_imm12),
            Self::MulReg => (7, mul_reg),
            Self::AndReg => (8, and_reg),
            Self::OrReg => (9, or_reg),
            Self::XorReg => (10, xor_reg),
            Self::ShlReg => (11, shl_reg),
            Self::ShlConst => (12, shl_const),
            Self::LshrReg => (13, lshr_reg),
            Self::LshrConst => (14, lshr_const),
            Self::AshrReg => (15, ashr_reg),
            Self::UdivReg => (16, udiv_reg),
            Self::CmpCsel => (17, cmp_csel),
            Self::Load64Base => (18, load64_base),
            Self::Store64Base => (19, store64_base),
            Self::AssumeErase => (20, assume_erase),
        }
    }

    /// Canonical rule name.
    #[inline]
    pub const fn name(self) -> &'static str {
        self.spec().name
    }

    /// Exact number of 32-bit AArch64 words emitted (`0`, `1`, or `2`).
    #[inline]
    pub const fn word_count(self) -> u8 {
        self.spec().word_count
    }

    /// Lean 4 soundness theorem reference.
    #[inline]
    pub const fn lean_proof(self) -> &'static str {
        self.spec().lean_proof
    }

    /// Deterministic selection priority (higher wins when multiple patterns cover one root op).
    ///
    /// - `100`: zero-word erasure (`AssumeErase`)
    /// - `90`: multi-op fused select (`CmpCsel`)
    /// - `80`: immediate ALU forms (`AddImm12`, `SubImm12`) beating register-register materialization
    /// - `75`: immediate shift lowering (`ShlConst`, `LshrConst`)
    /// - `70`: overflow-flagged specialized lowering (`AddNuwReg`)
    /// - `50`: canonical single-word register/constant/memory rules
    #[inline]
    pub const fn priority(self) -> u8 {
        match self {
            Self::AssumeErase => 100,
            Self::CmpCsel => 90,
            Self::AddImm12 | Self::SubImm12 => 80,
            Self::ShlConst | Self::LshrConst => 75,
            Self::AddNuwReg => 70,
            Self::MovReg
            | Self::ConstU16
            | Self::AddReg
            | Self::SubReg
            | Self::MulReg
            | Self::AndReg
            | Self::OrReg
            | Self::XorReg
            | Self::ShlReg
            | Self::LshrReg
            | Self::AshrReg
            | Self::UdivReg
            | Self::Load64Base
            | Self::Store64Base => 50,
        }
    }
}

/// Compile-time validation of `VERIFIED_AARCH64_ISEL_RULES` matching `TransVal.lean`.
const _: () = {
    const fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
        if a.len() != b.len() {
            return false;
        }
        let (mut left, mut right) = (a, b);
        while let (Some((x, xs)), Some((y, ys))) = (left.split_first(), right.split_first()) {
            if *x != *y {
                return false;
            }
            left = xs;
            right = ys;
        }
        true
    }

    let mut rules = VERIFIED_AARCH64_ISEL_RULES;
    while let Some((r, rest)) = rules.split_first() {
        assert!(!r.name.is_empty());
        assert!(blaze_own::blaze_int::Cast::<u8, usize>::widen(r.word_count) <= MAX_WORDS_PER_RULE);
        assert!(bytes_eq(r.lean_proof.as_bytes(), MASTER_LOWERING_THEOREM.as_bytes()));
        let mut others = rest;
        while let Some((other, tail)) = others.split_first() {
            assert!(!bytes_eq(r.name.as_bytes(), other.name.as_bytes()));
            others = tail;
        }
        rules = rest;
    }
};

/// Concrete AArch64 lowering request matching one of the 21 Lean-verified patterns.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifiedIselShape {
    MovReg { rd: u8, rm: u8 },
    ConstU16 { rd: u8, imm16: u16 },
    AddReg { rd: u8, rn: u8, rm: u8 },
    AddImm12 { rd: u8, rn: u8, imm12: u16, lsl12: bool },
    AddNuwReg { rd: u8, rn: u8, rm: u8 },
    SubReg { rd: u8, rn: u8, rm: u8 },
    SubImm12 { rd: u8, rn: u8, imm12: u16, lsl12: bool },
    MulReg { rd: u8, rn: u8, rm: u8 },
    AndReg { rd: u8, rn: u8, rm: u8 },
    OrReg { rd: u8, rn: u8, rm: u8 },
    XorReg { rd: u8, rn: u8, rm: u8 },
    ShlReg { rd: u8, rn: u8, rm: u8 },
    ShlConst { rd: u8, rn: u8, tmp: u8, imm16: u16 },
    LshrReg { rd: u8, rn: u8, rm: u8 },
    LshrConst { rd: u8, rn: u8, tmp: u8, imm16: u16 },
    AshrReg { rd: u8, rn: u8, rm: u8 },
    UdivReg { rd: u8, rn: u8, rm: u8 },
    CmpCsel { rd: u8, ra: u8, rb: u8, rt: u8, rf: u8, cond: IntCond },
    Load64Base { rt: u8, rn: u8 },
    Store64Base { rt: u8, rn: u8 },
    AssumeErase,
}

/// Fixed-capacity buffer holding `0..=2` encoded 32-bit AArch64 machine words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedIselWords {
    pub rule: VerifiedIselRuleId,
    words: Encoding,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Encoding {
    Empty,
    One([u32; 1]),
    Two([u32; 2]),
}

impl VerifiedIselWords {
    #[inline]
    pub const fn as_slice(&self) -> &[u32] {
        match &self.words {
            Encoding::Empty => &[],
            Encoding::One(words) => words,
            Encoding::Two(words) => words,
        }
    }

    #[inline]
    pub const fn len(&self) -> usize {
        self.as_slice().len()
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.as_slice().is_empty()
    }
}

/// Typed refusal returned when a register or immediate violates `TransVal.lean` preconditions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifiedIselError {
    /// Register index outside `0..=30` (`XZR`/`SP` is rejected where `TransVal` requires a GPR).
    InvalidRegister { reg: u8 },
    /// Scratch register for `shl_const` / `lshr_const` aliases a live register (`scratchSafe`).
    ScratchClobbersLive { scratch: u8 },
    /// Destination register clobbers an active live-in register (`noClobber`).
    DestClobbersLive { dst: u8 },
    /// Immediate operand exceeded the rule's legal bit width (e.g. `imm12 > 0xfff`).
    ImmOutOfRange { value: u64, max: u64 },
    /// Caller's output word buffer had insufficient space.
    OutputBufferFull { limit: usize },
}

impl fmt::Display for VerifiedIselError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

#[inline]
const fn check_gpr(reg: u8) -> Result<enc::Reg, VerifiedIselError> {
    if reg <= MAX_VERIFIED_GPR {
        Ok(blaze_own::blaze_int::Cast::<u8, u32>::widen(reg))
    } else {
        Err(VerifiedIselError::InvalidRegister { reg })
    }
}

#[inline]
const fn check_any_reg(reg: u8) -> Result<enc::Reg, VerifiedIselError> {
    if reg <= 31 {
        Ok(blaze_own::blaze_int::Cast::<u8, u32>::widen(reg))
    } else {
        Err(VerifiedIselError::InvalidRegister { reg })
    }
}

/// Exact mapping matching `BlazeSemantics.AArch64.intCondToArm` (`cmp_cond_matches_intCond`).
#[inline]
const fn int_cond_to_arm(cond: IntCond) -> enc::Cond {
    match cond {
        IntCond::Eq => enc::Cond::Eq,
        IntCond::Ne => enc::Cond::Ne,
        IntCond::Ult => enc::Cond::Lo,
        IntCond::Ule => enc::Cond::Ls,
        IntCond::Ugt => enc::Cond::Hi,
        IntCond::Uge => enc::Cond::Hs,
        IntCond::Slt => enc::Cond::Lt,
        IntCond::Sle => enc::Cond::Le,
        IntCond::Sgt => enc::Cond::Gt,
        IntCond::Sge => enc::Cond::Ge,
    }
}

/// Selects the highest-priority Lean-verified ISel rule covering a single LIR instruction.
#[inline]
pub const fn select_verified_rule_for_lir_op(
    op: Op,
    flags: Flags,
    has_imm12: bool,
    has_const_u16: bool,
    has_cmp_cond: bool,
) -> Option<VerifiedIselRuleId> {
    match op {
        Op::Assume => Some(VerifiedIselRuleId::AssumeErase),
        Op::Iconst if has_const_u16 => Some(VerifiedIselRuleId::ConstU16),
        Op::Add => {
            if flags.contains(Flags::NUW) {
                Some(VerifiedIselRuleId::AddNuwReg)
            } else if has_imm12 {
                Some(VerifiedIselRuleId::AddImm12)
            } else {
                Some(VerifiedIselRuleId::AddReg)
            }
        }
        Op::Sub => {
            if has_imm12 {
                Some(VerifiedIselRuleId::SubImm12)
            } else {
                Some(VerifiedIselRuleId::SubReg)
            }
        }
        Op::Mul => Some(VerifiedIselRuleId::MulReg),
        Op::And => Some(VerifiedIselRuleId::AndReg),
        Op::Or => Some(VerifiedIselRuleId::OrReg),
        Op::Xor => Some(VerifiedIselRuleId::XorReg),
        Op::Shl => {
            if has_const_u16 {
                Some(VerifiedIselRuleId::ShlConst)
            } else {
                Some(VerifiedIselRuleId::ShlReg)
            }
        }
        Op::Lshr => {
            if has_const_u16 {
                Some(VerifiedIselRuleId::LshrConst)
            } else {
                Some(VerifiedIselRuleId::LshrReg)
            }
        }
        Op::Ashr => Some(VerifiedIselRuleId::AshrReg),
        Op::Udiv => Some(VerifiedIselRuleId::UdivReg),
        Op::Select if has_cmp_cond => Some(VerifiedIselRuleId::CmpCsel),
        Op::Load => Some(VerifiedIselRuleId::Load64Base),
        Op::Store => Some(VerifiedIselRuleId::Store64Base),
        Op::Freeze => Some(VerifiedIselRuleId::MovReg),
        Op::Param | Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null | Op::Uninit
        | Op::Neg | Op::Sdiv | Op::Urem | Op::Srem | Op::Not | Op::Rotl | Op::Rotr | Op::Umulhi | Op::Smulhi
        | Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat | Op::Umin | Op::Umax | Op::Smin | Op::Smax
        | Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow
        | Op::SmulOverflow | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev | Op::Icmp | Op::Fcmp | Op::Select
        | Op::Zext | Op::Sext | Op::Trunc | Op::Fpext | Op::Fptrunc | Op::FptoUi | Op::FptoSi | Op::UitoFp | Op::SitoFp
        | Op::Bitcast | Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Frem | Op::FminNum | Op::FmaxNum | Op::Fminimum
        | Op::Fmaximum | Op::Fcopysign | Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc
        | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd | Op::PtrAdd | Op::PtrAddr | Op::Expose | Op::FromExposed
        | Op::PtrWithAddr | Op::FuncAddr | Op::DataAddr | Op::TlsAddr | Op::SlotAddr | Op::SlotLive | Op::SlotDead
        | Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw
        | Op::Cmpxchg | Op::Fence | Op::Splat | Op::Extract | Op::Insert | Op::Shuffle | Op::Swizzle | Op::ReduceAdd
        | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin | Op::ReduceUmax
        | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax
        | Op::Bitmask | Op::MaskedLoad | Op::MaskedStore | Op::Gather | Op::Scatter | Op::Call | Op::CallIndirect
        | Op::TargetIntrinsic | Op::Asm | Op::Project | Op::FrameAddress | Op::ReturnAddress | Op::StackPointer
        | Op::Jump | Op::Br | Op::Switch | Op::Return | Op::Unreachable | Op::Trap | Op::Resume | Op::Invoke
        | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect | Op::AsmBr | Op::Suspend | Op::Cancelled
        | Op::AddrSpaceCast | Op::GpuBarrier | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv
        | Op::TexSample | Op::RayQuery | Op::DynAlloca | Op::StackSave | Op::StackRestore => None,
    }
}

/// Counts instructions in a verified LIR `View` covered directly by [`VERIFIED_AARCH64_ISEL_RULES`].
///
/// Called live by [`crate::opt::emit_with_opt_tier`] to report verified ISel coverage telemetry.
pub fn count_verified_isel_ops(view: View<'_>) -> u32 {
    let mut matched = 0u32;
    for (id, inst) in (0u32..).zip(0..view.len()) {
        let op = view.op(inst);
        // Register and immediate forms both count. Only Iconst and Select
        // require a particular operand shape to have any matching rule.
        let small = op == Op::Iconst && view.data.get(inst).is_some_and(|&v| v <= u32::from(u16::MAX));
        let cmp = op == Op::Select && {
            let cond = view.operands(inst).value().index();
            view.op(cond) == Op::Icmp && {
                let mut operands = view.operands(cond);
                let _cond = operands.int_cond();
                let lhs = view.ty(operands.value());
                let rhs = view.ty(operands.value());
                lhs == rhs && lhs.is_scalar() && lhs.bits(view.head.ptr_bits) == 64
            }
        };
        let Some(rule) = select_verified_rule_for_lir_op(op, view.flags(inst), false, small, cmp) else {
            continue;
        };
        use VerifiedIselRuleId as Rule;
        let covered = match rule {
            Rule::AssumeErase => true,
            Rule::Load64Base | Rule::Store64Base => {
                let mut operands = view.operands(inst);
                let value = if rule == Rule::Store64Base { operands.value() } else { Value(id) };
                let _ptr = operands.value();
                let ty = view.ty(value);
                ty.is_scalar() && ty.bits(view.head.ptr_bits) == 64 && operands.offset() == 0
            }
            Rule::MovReg | Rule::ConstU16 | Rule::AddReg | Rule::AddImm12 | Rule::AddNuwReg
            | Rule::SubReg | Rule::SubImm12 | Rule::MulReg | Rule::AndReg | Rule::OrReg | Rule::XorReg
            | Rule::ShlReg | Rule::ShlConst | Rule::LshrReg | Rule::LshrConst | Rule::AshrReg
            | Rule::UdivReg | Rule::CmpCsel => {
                let ty = view.ty(Value(id));
                ty.is_scalar() && ty.is_int() && ty.bits(view.head.ptr_bits) == 64
            }
        };
        if covered {
            matched = matched.saturating_add(1);
        }
    }
    matched
}

/// Emits the exact Lean-verified 32-bit AArch64 machine word(s) for `shape` using [`crate::enc`].
///
/// Enforces every precondition required by `BlazeSemantics.TransVal.matchInstLowering`:
/// `rd != XZR`, `rn != XZR` for immediate ALU & memory forms, `scratchSafe` (`tmp != XZR && tmp != rn`),
/// and `imm12 <= 0xfff`.
pub fn emit_verified_a64_words(
    shape: VerifiedIselShape,
) -> Result<VerifiedIselWords, VerifiedIselError> {
    let one = |rule: VerifiedIselRuleId, w0: u32| VerifiedIselWords {
        rule,
        words: Encoding::One([w0]),
    };
    let two = |rule: VerifiedIselRuleId, w0: u32, w1: u32| VerifiedIselWords {
        rule,
        words: Encoding::Two([w0, w1]),
    };

    match shape {
        VerifiedIselShape::MovReg { rd, rm } => {
            Ok(one(VerifiedIselRuleId::MovReg, enc::mov(check_gpr(rd)?, check_any_reg(rm)?)))
        }
        VerifiedIselShape::ConstU16 { rd, imm16 } => Ok(one(
            VerifiedIselRuleId::ConstU16,
            enc::movz(check_gpr(rd)?, u32::from(imm16), 0),
        )),
        VerifiedIselShape::AddReg { rd, rn, rm } => Ok(one(
            VerifiedIselRuleId::AddReg,
            enc::add(check_gpr(rd)?, check_any_reg(rn)?, check_any_reg(rm)?),
        )),
        VerifiedIselShape::AddImm12 { rd, rn, imm12, lsl12 } => {
            if imm12 > 0xfff {
                return Err(VerifiedIselError::ImmOutOfRange {
                    value: u64::from(imm12),
                    max: 0xfff,
                });
            }
            Ok(one(
                VerifiedIselRuleId::AddImm12,
                enc::add_imm(check_gpr(rd)?, check_gpr(rn)?, u32::from(imm12), lsl12),
            ))
        }
        VerifiedIselShape::AddNuwReg { rd, rn, rm } => Ok(one(
            VerifiedIselRuleId::AddNuwReg,
            enc::add(check_gpr(rd)?, check_any_reg(rn)?, check_any_reg(rm)?),
        )),
        VerifiedIselShape::SubReg { rd, rn, rm } => Ok(one(
            VerifiedIselRuleId::SubReg,
            enc::sub(check_gpr(rd)?, check_any_reg(rn)?, check_any_reg(rm)?),
        )),
        VerifiedIselShape::SubImm12 { rd, rn, imm12, lsl12 } => {
            if imm12 > 0xfff {
                return Err(VerifiedIselError::ImmOutOfRange {
                    value: u64::from(imm12),
                    max: 0xfff,
                });
            }
            Ok(one(
                VerifiedIselRuleId::SubImm12,
                enc::sub_imm(check_gpr(rd)?, check_gpr(rn)?, u32::from(imm12), lsl12),
            ))
        }
        VerifiedIselShape::MulReg { rd, rn, rm } => Ok(one(
            VerifiedIselRuleId::MulReg,
            enc::mul(check_gpr(rd)?, check_any_reg(rn)?, check_any_reg(rm)?),
        )),
        VerifiedIselShape::AndReg { rd, rn, rm } => Ok(one(
            VerifiedIselRuleId::AndReg,
            enc::and(check_gpr(rd)?, check_any_reg(rn)?, check_any_reg(rm)?),
        )),
        VerifiedIselShape::OrReg { rd, rn, rm } => Ok(one(
            VerifiedIselRuleId::OrReg,
            enc::orr(check_gpr(rd)?, check_any_reg(rn)?, check_any_reg(rm)?),
        )),
        VerifiedIselShape::XorReg { rd, rn, rm } => Ok(one(
            VerifiedIselRuleId::XorReg,
            enc::eor(check_gpr(rd)?, check_any_reg(rn)?, check_any_reg(rm)?),
        )),
        VerifiedIselShape::ShlReg { rd, rn, rm } => Ok(one(
            VerifiedIselRuleId::ShlReg,
            enc::lslv(check_gpr(rd)?, check_any_reg(rn)?, check_any_reg(rm)?),
        )),
        VerifiedIselShape::ShlConst { rd, rn, tmp, imm16 } => {
            let rd_r = check_gpr(rd)?;
            let rn_r = check_any_reg(rn)?;
            let tmp_r = check_gpr(tmp)?;
            if tmp == rn {
                return Err(VerifiedIselError::ScratchClobbersLive { scratch: tmp });
            }
            Ok(two(
                VerifiedIselRuleId::ShlConst,
                enc::movz(tmp_r, u32::from(imm16), 0),
                enc::lslv(rd_r, rn_r, tmp_r),
            ))
        }
        VerifiedIselShape::LshrReg { rd, rn, rm } => Ok(one(
            VerifiedIselRuleId::LshrReg,
            enc::lsrv(check_gpr(rd)?, check_any_reg(rn)?, check_any_reg(rm)?),
        )),
        VerifiedIselShape::LshrConst { rd, rn, tmp, imm16 } => {
            let rd_r = check_gpr(rd)?;
            let rn_r = check_any_reg(rn)?;
            let tmp_r = check_gpr(tmp)?;
            if tmp == rn {
                return Err(VerifiedIselError::ScratchClobbersLive { scratch: tmp });
            }
            Ok(two(
                VerifiedIselRuleId::LshrConst,
                enc::movz(tmp_r, u32::from(imm16), 0),
                enc::lsrv(rd_r, rn_r, tmp_r),
            ))
        }
        VerifiedIselShape::AshrReg { rd, rn, rm } => Ok(one(
            VerifiedIselRuleId::AshrReg,
            enc::asrv(check_gpr(rd)?, check_any_reg(rn)?, check_any_reg(rm)?),
        )),
        VerifiedIselShape::UdivReg { rd, rn, rm } => Ok(one(
            VerifiedIselRuleId::UdivReg,
            enc::udiv(check_gpr(rd)?, check_any_reg(rn)?, check_any_reg(rm)?),
        )),
        VerifiedIselShape::CmpCsel { rd, ra, rb, rt, rf, cond } => {
            let rd_r = check_gpr(rd)?;
            let ra_r = check_any_reg(ra)?;
            let rb_r = check_any_reg(rb)?;
            let rt_r = check_any_reg(rt)?;
            let rf_r = check_any_reg(rf)?;
            Ok(two(
                VerifiedIselRuleId::CmpCsel,
                enc::cmp(ra_r, rb_r),
                enc::csel(rd_r, rt_r, rf_r, int_cond_to_arm(cond)),
            ))
        }
        VerifiedIselShape::Load64Base { rt, rn } => Ok(one(
            VerifiedIselRuleId::Load64Base,
            enc::ldr(enc::Size::X, check_gpr(rt)?, check_gpr(rn)?, 0),
        )),
        VerifiedIselShape::Store64Base { rt, rn } => Ok(one(
            VerifiedIselRuleId::Store64Base,
            enc::str(enc::Size::X, check_any_reg(rt)?, check_gpr(rn)?, 0),
        )),
        VerifiedIselShape::AssumeErase => Ok(VerifiedIselWords {
            rule: VerifiedIselRuleId::AssumeErase,
            words: Encoding::Empty,
        }),
    }
}

/// Emits the exact Lean-verified 32-bit AArch64 machine word(s) for `shape`, additionally
/// checking `noClobber` and `scratchSafe` against `live_regs_mask` (bit `r` set iff `Xr` is live
/// and must be preserved across this instruction, matching `TransVal.lean`).
pub fn emit_verified_a64_words_checked(
    shape: VerifiedIselShape,
    live_regs_mask: u32,
) -> Result<VerifiedIselWords, VerifiedIselError> {
    if let VerifiedIselShape::ShlConst { tmp, .. } | VerifiedIselShape::LshrConst { tmp, .. } = shape {
        if tmp <= MAX_VERIFIED_GPR && (live_regs_mask & (1u32 << tmp)) != 0 {
            return Err(VerifiedIselError::ScratchClobbersLive { scratch: tmp });
        }
    }
    if let Some(dst) = shape_dest_reg(shape) {
        if dst <= MAX_VERIFIED_GPR && (live_regs_mask & (1u32 << dst)) != 0 {
            return Err(VerifiedIselError::DestClobbersLive { dst });
        }
    }
    emit_verified_a64_words(shape)
}

#[inline]
const fn shape_dest_reg(shape: VerifiedIselShape) -> Option<u8> {
    match shape {
        VerifiedIselShape::MovReg { rd, .. }
        | VerifiedIselShape::ConstU16 { rd, .. }
        | VerifiedIselShape::AddReg { rd, .. }
        | VerifiedIselShape::AddImm12 { rd, .. }
        | VerifiedIselShape::AddNuwReg { rd, .. }
        | VerifiedIselShape::SubReg { rd, .. }
        | VerifiedIselShape::SubImm12 { rd, .. }
        | VerifiedIselShape::MulReg { rd, .. }
        | VerifiedIselShape::AndReg { rd, .. }
        | VerifiedIselShape::OrReg { rd, .. }
        | VerifiedIselShape::XorReg { rd, .. }
        | VerifiedIselShape::ShlReg { rd, .. }
        | VerifiedIselShape::ShlConst { rd, .. }
        | VerifiedIselShape::LshrReg { rd, .. }
        | VerifiedIselShape::LshrConst { rd, .. }
        | VerifiedIselShape::AshrReg { rd, .. }
        | VerifiedIselShape::UdivReg { rd, .. }
        | VerifiedIselShape::CmpCsel { rd, .. } => Some(rd),
        VerifiedIselShape::Load64Base { rt, .. } => Some(rt),
        VerifiedIselShape::Store64Base { .. } | VerifiedIselShape::AssumeErase => None,
    }
}

/// Strictly terminating single-pass O(N) lowering of a sequence of verified AIR shapes into raw
/// 32-bit AArch64 machine words (`emitted <= 2 * shapes.len()`).
pub fn emit_verified_sequence(
    shapes: &[VerifiedIselShape],
    out: &mut [u32],
) -> Result<usize, VerifiedIselError> {
    let mut pos = 0usize;
    for &shape in shapes {
        let emitted = emit_verified_a64_words(shape)?;
        let end = pos + emitted.len();
        let full = VerifiedIselError::OutputBufferFull { limit: out.len() };
        out.get_mut(pos..end).ok_or(full)?.copy_from_slice(emitted.as_slice());
        pos = end;
    }
    Ok(pos)
}

#[cfg(test)]
mod tests {
    use super::{
        Flags, IntCond, MASTER_LOWERING_THEOREM, MAX_WORDS_PER_RULE, Op, VERIFIED_AARCH64_ISEL_RULES,
        VerifiedIselError, VerifiedIselRuleId, VerifiedIselShape, emit_verified_a64_words,
        emit_verified_a64_words_checked, emit_verified_sequence, enc, select_verified_rule_for_lir_op,
    };
    use crate::test_support::must_ok_msg;

    #[test]
    fn verified_isel_table_matches_transval_21_rules_with_provenance() {
        assert_eq!(VERIFIED_AARCH64_ISEL_RULES.len(), 21);
        for spec in VERIFIED_AARCH64_ISEL_RULES {
            assert_eq!(spec.lean_proof, MASTER_LOWERING_THEOREM);
            assert!(usize::from(spec.word_count) <= MAX_WORDS_PER_RULE);
        }
    }

    #[test]
    fn verified_isel_rule_priority_orders_erasure_fusion_and_immediates_first() {
        assert!(
            VerifiedIselRuleId::AssumeErase.priority() > VerifiedIselRuleId::CmpCsel.priority()
        );
        assert!(
            VerifiedIselRuleId::CmpCsel.priority() > VerifiedIselRuleId::AddImm12.priority()
        );
        assert!(
            VerifiedIselRuleId::AddImm12.priority() > VerifiedIselRuleId::AddNuwReg.priority()
        );
        assert!(
            VerifiedIselRuleId::AddNuwReg.priority() > VerifiedIselRuleId::AddReg.priority()
        );
        assert!(
            VerifiedIselRuleId::SubImm12.priority() > VerifiedIselRuleId::SubReg.priority()
        );
        assert!(
            VerifiedIselRuleId::ShlConst.priority() > VerifiedIselRuleId::ShlReg.priority()
        );
        assert!(
            VerifiedIselRuleId::LshrConst.priority() > VerifiedIselRuleId::LshrReg.priority()
        );

        // Priority-respecting selector picks NUW for NUW-flagged add, immediate over plain register form.
        assert_eq!(
            select_verified_rule_for_lir_op(Op::Add, Flags::NUW, true, false, false),
            Some(VerifiedIselRuleId::AddNuwReg)
        );
        assert_eq!(
            select_verified_rule_for_lir_op(Op::Add, Flags::NONE, true, false, false),
            Some(VerifiedIselRuleId::AddImm12)
        );
        assert_eq!(
            select_verified_rule_for_lir_op(Op::Add, Flags::NONE, false, false, false),
            Some(VerifiedIselRuleId::AddReg)
        );
        assert_eq!(
            select_verified_rule_for_lir_op(Op::Assume, Flags::NONE, false, false, false),
            Some(VerifiedIselRuleId::AssumeErase)
        );
        assert_eq!(
            select_verified_rule_for_lir_op(Op::Select, Flags::NONE, false, false, true),
            Some(VerifiedIselRuleId::CmpCsel)
        );
    }

    #[test]
    fn verified_isel_sequence_terminates_and_matches_transval_example_asm() {
        // Matches `BlazeSemantics.TransVal.exampleAsm` 1-to-1:
        //   assume_erase (0 words)
        //   shl_const: MOVZ x9, #3; LSLV x2, x0, x9
        //   add_reg:   ADD  x3, x2, x1
        //   sub_reg:   SUB  x4, x3, x0
        //   cmp_csel:  CMP  x4, x1; CSEL x5, x3, x4, lo
        let shapes = [
            VerifiedIselShape::AssumeErase,
            VerifiedIselShape::ShlConst { rd: 2, rn: 0, tmp: 9, imm16: 3 },
            VerifiedIselShape::AddReg { rd: 3, rn: 2, rm: 1 },
            VerifiedIselShape::SubReg { rd: 4, rn: 3, rm: 0 },
            VerifiedIselShape::CmpCsel {
                rd: 5,
                ra: 4,
                rb: 1,
                rt: 3,
                rf: 4,
                cond: IntCond::Ult,
            },
        ];
        let mut words = [0u32; 16];
        let n = must_ok_msg(emit_verified_sequence(&shapes, &mut words), "emit verified sequence");
        assert_eq!(n, 6);
        assert!(n <= shapes.len() * MAX_WORDS_PER_RULE);
        assert_eq!(
            &words[..n],
            &[
                enc::movz(9, 3, 0),
                enc::lslv(2, 0, 9),
                enc::add(3, 2, 1),
                enc::sub(4, 3, 0),
                enc::cmp(4, 1),
                enc::csel(5, 3, 4, enc::Cond::Lo),
            ]
        );
    }

    #[test]
    fn verified_isel_refuses_invalid_regs_scratch_clobber_and_overflow_imm12() {
        assert_eq!(
            emit_verified_a64_words(VerifiedIselShape::AddReg { rd: 31, rn: 0, rm: 1 }),
            Err(VerifiedIselError::InvalidRegister { reg: 31 })
        );
        assert_eq!(
            emit_verified_a64_words(VerifiedIselShape::Load64Base { rt: 0, rn: 31 }),
            Err(VerifiedIselError::InvalidRegister { reg: 31 })
        );
        assert_eq!(
            emit_verified_a64_words(VerifiedIselShape::ShlConst {
                rd: 2,
                rn: 0,
                tmp: 0,
                imm16: 3,
            }),
            Err(VerifiedIselError::ScratchClobbersLive { scratch: 0 })
        );
        assert_eq!(
            emit_verified_a64_words_checked(
                VerifiedIselShape::ShlConst { rd: 2, rn: 0, tmp: 9, imm16: 3 },
                1u32 << 9,
            ),
            Err(VerifiedIselError::ScratchClobbersLive { scratch: 9 })
        );
        assert_eq!(
            emit_verified_a64_words_checked(
                VerifiedIselShape::AddReg { rd: 2, rn: 0, rm: 1 },
                1u32 << 2,
            ),
            Err(VerifiedIselError::DestClobbersLive { dst: 2 })
        );
        assert_eq!(
            emit_verified_a64_words(VerifiedIselShape::AddImm12 {
                rd: 2,
                rn: 0,
                imm12: 4096,
                lsl12: false,
            }),
            Err(VerifiedIselError::ImmOutOfRange { value: 4096, max: 0xfff })
        );
    }
}
