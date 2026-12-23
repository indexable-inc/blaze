//! AArch64 SFI binary verifier mirroring the Lean executable specifications.
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]` binary checker with:
//! - zero external dependencies,
//! - zero heap allocation,
//! - zero `core::fmt`,
//! - zero `as` casts,
//! - Rule-74 private-field proof token [`VerifiedAarch64Blob`] constructible only by the verifier.
//!
//! `Basic`, `Slh` and `Strict` match the addressing rules of
//! `tools/lean/BlazeAarch64/BinaryVerifier.lean` bit-for-bit. They admit no extended
//! register forms or LDUR/STUR. No policy permits LDUR/STUR on SP.
//! `Uxtw4GiB` and narrow `AndMaskPht` accesses are tenant-only extensions for
//! `blaze-emit`, outside Lean's soundness theorem. Metering has a separate specification.

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![deny(blaze::as_cast)]
#![forbid(unsafe_code)]

pub mod constants_gen;

use constants_gen::{
    AARCH64_AND_REG_BITS, AARCH64_AND_REG_MASK, AARCH64_BCOND_BITS, AARCH64_BCOND_MASK,
    AARCH64_BL_BITS, AARCH64_BL_MASK, AARCH64_BLR_BITS, AARCH64_BLR_MASK, AARCH64_BR_BITS,
    AARCH64_BR_MASK, AARCH64_BRK_BITS, AARCH64_BRK_MASK, AARCH64_BTI_C, AARCH64_CSDB,
    AARCH64_CSEL_BITS, AARCH64_CSEL_MASK, AARCH64_HOSTCALL_BLR, AARCH64_HOSTCALL_LDR_BITS,
    AARCH64_HOSTCALL_LDR_MASK, AARCH64_LDR_IMM64_BITS, AARCH64_LDR_IMM64_MASK,
    AARCH64_LDR_REG64_BITS, AARCH64_LDR_REG64_MASK, AARCH64_MRS_BITS, AARCH64_MRS_MASK,
    AARCH64_MSR_SSBS_0, AARCH64_MSR_SSBS_1, AARCH64_NOP, AARCH64_RET_BITS, AARCH64_RET_MASK,
    AARCH64_SB, AARCH64_STR_IMM64_BITS, AARCH64_STR_IMM64_MASK, AARCH64_STR_REG64_BITS,
    AARCH64_STR_REG64_MASK, AARCH64_SUBS_IMM_BITS, AARCH64_SUBS_IMM_MASK, AARCH64_SVC_BITS,
    AARCH64_SVC_MASK, FUEL_REG, HOSTCALL_SCRATCH_REG, HOSTCALL_TABLE_REG, HOSTCALL_TABLE_SLOTS,
    LR_REG, MAX_SFI_FRAME_BYTES, SLICE_BASE_REG, SLICE_LEN_REG, SLICE_MASK_REG, SP_REG, XZR_REG,
};

/// Verification hardening policy enforced on raw 32-bit AArch64 machine words.
///
/// The first three policies mirror `BlazeAarch64.VerifyPolicy`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SfiVerifyPolicy {
    /// Forbidden-instruction rejection + verified `x23` hostcalls + `x27` fuel-metered loops +
    /// `[x26, x26 + 2^k)` slice isolation.
    Basic,
    /// `Basic` + mandatory `BTI c` (`0xD503_245F`) at word 0.
    Slh,
    /// `Slh` + mandatory `MSR SSBS, #0` (`0xD503_403F`) at word 1.
    Strict,
    /// LFI-style 4 GiB slice. All four integer widths may use `[x26, wN, uxtw]`
    /// without scaling or a preceding guard, or LDUR/STUR with `[x26, #0..255]`.
    Uxtw4GiB,
    /// Monocle Spectre-PHT mask. All four integer widths require unscaled
    /// `[x26, xN]` immediately after `and xN, src, x25`. No LDUR/STUR.
    AndMaskPht,
}

/// Rule-74 private-field proof token returned by the AArch64 verifier.
///
/// Downstream loaders accept `VerifiedAarch64Blob<'_>` so verification runs once and cannot be
/// bypassed or duplicated.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct VerifiedAarch64Blob<'a> {
    words: &'a [u32],
    policy: SfiVerifyPolicy,
    instruction_metered: bool,
    hostcall_count: u32,
    fuel_check_count: u32,
    tenant_mem_count: u32,
}

impl<'a> VerifiedAarch64Blob<'a> {
    /// The verified 32-bit AArch64 machine words.
    #[inline]
    pub const fn words(&self) -> &'a [u32] {
        self.words
    }

    /// The policy under which this blob was verified.
    #[inline]
    pub const fn policy(&self) -> SfiVerifyPolicy {
        self.policy
    }

    /// Number of verified `x23` hostcall trampolines (`ldr x16, [x23, #imm]; blr x16`).
    #[inline]
    pub const fn hostcall_count(&self) -> u32 {
        self.hostcall_count
    }

    /// Whether this proof includes exact instruction charges.
    #[inline]
    pub const fn is_instruction_metered(&self) -> bool {
        self.instruction_metered
    }

    /// Number of verified `x27` fuel-decrement guards.
    #[inline]
    pub const fn fuel_check_count(&self) -> u32 {
        self.fuel_check_count
    }

    /// Number of verified tenant accesses, including self-contained UXTW and LDUR/STUR forms.
    #[inline]
    pub const fn tenant_mem_count(&self) -> u32 {
        self.tenant_mem_count
    }

    /// Number of 32-bit instruction words in the verified blob.
    #[inline]
    pub const fn len(&self) -> usize {
        self.words.len()
    }
}

/// Typed, loud refusal returned by [`verify_aarch64_blob`] naming the exact word index and
/// offending 32-bit AArch64 instruction (Rule 3 `no-fallback`, Rule 19 `errors-name-the-thing`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SfiVerifyError {
    /// Machine-code blob is empty (`words.is_empty()`).
    EmptyBlob,
    /// Blob address, proof count or cumulative charge exceeds its machine representation.
    BlobTooLarge { len: usize },
    /// Entry word 0 is not `BTI c` (`0xD503_245F`) under `Slh` or `Strict`.
    MissingEntryBtiC { word: u32 },
    /// Entry word 1 is not `MSR SSBS, #0` (`0xD503_403F`) under `Strict` (also catches privileged
    /// `MSR SPSel, #0` = `0xD500_40BF`).
    MissingEntryMsrSsbs0 { word: u32 },
    /// Hardened metered entry lacks the `SB` at the end of its hardening prefix.
    MissingEntrySb { index: usize, word: u32 },
    /// Forbidden Armv8-A `SVC #imm16` supervisor syscall word.
    ForbiddenSvc { index: usize, word: u32 },
    /// Forbidden Armv8-A `MRS Xt, <sysreg>` read (e.g. `CNTVCT_EL0` raw hardware timer).
    ForbiddenMrs { index: usize, word: u32 },
    /// Instruction is outside the Lean-4 verified AArch64 subset (includes `MSR SPSel`, `SMC`,
    /// `HVC`, `UDF`, arbitrary system instructions, etc.).
    UnknownInstruction { index: usize, word: u32 },
    /// Forbidden indirect/direct control transfer (`BR`, `BL`, non-`LR` `RET`).
    ForbiddenIndirectTransfer { index: usize, word: u32 },
    /// `BLR` is not a verified `x23` hostcall trampoline (`ldr x16, [x23, #imm]` followed by `blr x16`).
    UnverifiedHostcallTrampoline { index: usize, word: u32 },
    /// Invalid SP assignment or unbalanced stack frame.
    InvalidSpUpdate { index: usize, word: u32 },
    /// Stack frame exceeds MAX_SFI_FRAME_BYTES.
    FrameTooLarge { index: usize, word: u32 },
    /// Stack memory access exceeds the current frame depth.
    StackAccessOutOfBounds { index: usize, word: u32 },
    /// Hostcall slot exceeds the verified table bounds.
    HostcallSlotOutOfBounds { index: usize, word: u32, slot: u16 },
    /// Non-stack, non-slice, non-verified-hostcall memory base register.
    DisallowedMemoryBase { index: usize, word: u32 },
    /// Instruction writes an immutable pinned sandbox ABI register (`x18, x23, x24, x25, x26, x30`).
    PinnedAbiRegModified { index: usize, word: u32, reg: u8 },
    /// Instruction writes the pinned fuel counter `x27` outside a verified fuel decrement.
    UncheckedFuelRegWrite { index: usize, word: u32 },
    /// Missing guard, forbidden offset register or negative LDUR/STUR displacement.
    /// For an immediate displacement, `offset_reg` is XZR.
    UnprotectedTenantMemory { index: usize, word: u32, offset_reg: u8 },
    /// Register-offset width, extension or scale forbidden by this policy.
    InvalidUxtwExtension { index: usize, word: u32, option: u8, scaled: bool },
    /// Relative branch targets an index outside `0..words.len()`.
    BranchOutOfBounds { index: usize, word: u32, target: i64 },
    /// Relative branch reenters a framed prologue or enters a guard or epilogue mid-sequence.
    BranchIntoGuardInterior { index: usize, word: u32, target: usize },
    /// Backward branch (`delta <= 0`) is not immediately preceded by a verified `x27` fuel check.
    UnmeteredBackwardBranch { index: usize, word: u32 },
    /// The entry or a block beginning lacks the required instruction charge.
    MissingFuelCharge { index: usize, word: u32 },
    /// A metered branch targets an instruction that is not a block entry.
    BranchIntoMeteredPayload { index: usize, word: u32, target: usize },
    /// The total immediate charge differs from the payload instruction count.
    WrongFuelCharge { index: usize, word: u32, charged: usize, actual: usize },
    /// A reserved out-of-fuel trap appears inside the charged payload.
    UnexpectedFuelTrap { index: usize, word: u32 },
    /// The final instruction can fall through the end of the metered blob.
    UnterminatedMeteredBlock { index: usize, word: u32 },
}

impl SfiVerifyError {
    /// Static human-readable reason for diagnostics without `core::fmt`.
    pub const fn reason(&self) -> &'static str {
        match *self {
            Self::EmptyBlob => "empty AArch64 code blob",
            Self::BlobTooLarge { .. } => "AArch64 code blob exceeds address or counter bounds",
            Self::MissingEntryBtiC { .. } => "entry word 0 must be BTI c (0xD503_245F)",
            Self::MissingEntryMsrSsbs0 { .. } => "entry word 1 must be MSR SSBS, #0 (0xD503_403F)",
            Self::MissingEntrySb { .. } => "hardened metered entry must end its prefix with SB",
            Self::ForbiddenSvc { .. } => "forbidden SVC supervisor syscall instruction",
            Self::ForbiddenMrs { .. } => "forbidden MRS system-register/timer read instruction",
            Self::UnknownInstruction { .. } => "instruction outside Lean-4 verified AArch64 subset",
            Self::ForbiddenIndirectTransfer { .. } => {
                "forbidden BR, BL, or non-LR RET control transfer"
            }
            Self::UnverifiedHostcallTrampoline { .. } => {
                "BLR must be x16 immediately preceded by ldr x16, [x23, #imm]"
            }
            Self::InvalidSpUpdate { .. } => "invalid SP assignment or unbalanced stack frame",
            Self::FrameTooLarge { .. } => "stack frame exceeds MAX_SFI_FRAME_BYTES",
            Self::StackAccessOutOfBounds { .. } => "stack memory access exceeds the current frame depth",
            Self::HostcallSlotOutOfBounds { .. } => "hostcall slot exceeds the verified table bounds",
            Self::DisallowedMemoryBase { .. } => {
                "memory access must target SP, x26 slice base, or verified x23 hostcall slot"
            }
            Self::PinnedAbiRegModified { .. } => {
                "modification of immutable pinned ABI register (x18/x23/x24/x25/x26/x30)"
            }
            Self::UncheckedFuelRegWrite { .. } => {
                "modification of fuel register x27 outside a verified decrement and trap guard"
            }
            Self::UnprotectedTenantMemory { .. } => {
                "tenant slice memory access has a forbidden offset or lacks its required guard"
            }
            Self::InvalidUxtwExtension { .. } => {
                "tenant register-offset memory access uses an unsupported width, scale or extension"
            }
            Self::BranchOutOfBounds { .. } => "branch target lies outside code blob",
            Self::BranchIntoGuardInterior { .. } => {
                "branch reenters a framed prologue or bypasses a guard or epilogue entry"
            }
            Self::UnmeteredBackwardBranch { .. } => {
                "backward branch lacks preceding subs x27, x27, #w + b.le brk fuel guard"
            }
            Self::MissingFuelCharge { .. } => "metered block lacks a verified fuel charge",
            Self::BranchIntoMeteredPayload { .. } => "branch bypasses the start of a fuel charge",
            Self::WrongFuelCharge { .. } => "fuel charge differs from the number of payload instructions",
            Self::UnexpectedFuelTrap { .. } => "out-of-fuel trap occurs inside charged payload",
            Self::UnterminatedMeteredBlock { .. } => "metered block falls through the end of the blob",
        }
    }

    /// Word index associated with this verification failure (`0` for blob-level/entry errors).
    pub const fn word_index(&self) -> usize {
        match *self {
            Self::EmptyBlob | Self::BlobTooLarge { .. } | Self::MissingEntryBtiC { .. } => 0,
            Self::MissingEntryMsrSsbs0 { .. } => 1,
            Self::MissingEntrySb { index, .. }
            | Self::ForbiddenSvc { index, .. }
            | Self::ForbiddenMrs { index, .. }
            | Self::UnknownInstruction { index, .. }
            | Self::ForbiddenIndirectTransfer { index, .. }
            | Self::UnverifiedHostcallTrampoline { index, .. }
            | Self::InvalidSpUpdate { index, .. }
            | Self::FrameTooLarge { index, .. }
            | Self::StackAccessOutOfBounds { index, .. }
            | Self::HostcallSlotOutOfBounds { index, .. }
            | Self::DisallowedMemoryBase { index, .. }
            | Self::PinnedAbiRegModified { index, .. }
            | Self::UncheckedFuelRegWrite { index, .. }
            | Self::UnprotectedTenantMemory { index, .. }
            | Self::InvalidUxtwExtension { index, .. }
            | Self::BranchOutOfBounds { index, .. }
            | Self::BranchIntoGuardInterior { index, .. }
            | Self::UnmeteredBackwardBranch { index, .. }
            | Self::MissingFuelCharge { index, .. }
            | Self::BranchIntoMeteredPayload { index, .. }
            | Self::WrongFuelCharge { index, .. }
            | Self::UnexpectedFuelTrap { index, .. }
            | Self::UnterminatedMeteredBlock { index, .. } => index,
        }
    }

    /// Offending 32-bit machine word (`0` for `EmptyBlob` / `BlobTooLarge`).
    pub const fn word(&self) -> u32 {
        match *self {
            Self::EmptyBlob | Self::BlobTooLarge { .. } => 0,
            Self::MissingEntryBtiC { word }
            | Self::MissingEntryMsrSsbs0 { word }
            | Self::MissingEntrySb { word, .. }
            | Self::ForbiddenSvc { word, .. }
            | Self::ForbiddenMrs { word, .. }
            | Self::UnknownInstruction { word, .. }
            | Self::ForbiddenIndirectTransfer { word, .. }
            | Self::UnverifiedHostcallTrampoline { word, .. }
            | Self::InvalidSpUpdate { word, .. }
            | Self::FrameTooLarge { word, .. }
            | Self::StackAccessOutOfBounds { word, .. }
            | Self::HostcallSlotOutOfBounds { word, .. }
            | Self::DisallowedMemoryBase { word, .. }
            | Self::PinnedAbiRegModified { word, .. }
            | Self::UncheckedFuelRegWrite { word, .. }
            | Self::UnprotectedTenantMemory { word, .. }
            | Self::InvalidUxtwExtension { word, .. }
            | Self::BranchOutOfBounds { word, .. }
            | Self::BranchIntoGuardInterior { word, .. }
            | Self::UnmeteredBackwardBranch { word, .. }
            | Self::MissingFuelCharge { word, .. }
            | Self::BranchIntoMeteredPayload { word, .. }
            | Self::WrongFuelCharge { word, .. }
            | Self::UnexpectedFuelTrap { word, .. }
            | Self::UnterminatedMeteredBlock { word, .. } => word,
        }
    }
}

// -----------------------------------------------------------------------------
// Zero-`as` bit-field extraction helpers
// -----------------------------------------------------------------------------

#[inline]
const fn bits_u8(w: u32, lsb: u32, width: u32) -> u8 {
    let [low, ..] = bits_u32(w, lsb, width).to_le_bytes();
    low
}

#[inline]
const fn bits_u16(w: u32, lsb: u32, width: u32) -> u16 {
    let [lo, hi, ..] = bits_u32(w, lsb, width).to_le_bytes();
    u16::from_le_bytes([lo, hi])
}

#[inline]
const fn bits_u32(w: u32, lsb: u32, width: u32) -> u32 {
    w.strict_shr(lsb) & !u32::MAX.unbounded_shl(width)
}

#[inline]
const fn sign_extend_i64(val: u32, width: u32) -> i64 {
    let shift = 64u32.strict_sub(width);
    let [a, b, c, d] = val.to_le_bytes();
    let v = u64::from_le_bytes([a, b, c, d, 0, 0, 0, 0]);
    i64::from_le_bytes(v.strict_shl(shift).to_le_bytes()).strict_shr(shift)
}

// -----------------------------------------------------------------------------
// Lean decoder and tenant-slice extensions
// -----------------------------------------------------------------------------

/// AArch64 condition codes (exact 4-bit Armv8-A encodings).
const COND_HS: u8 = 0b0010;
const COND_LO: u8 = 0b0011;
const COND_LE: u8 = 0b1101;

const OUT_OF_FUEL_BRK: u32 = AARCH64_BRK_BITS | (0xfe12 << 5);
const DIV_ZERO_BRK: u32 = AARCH64_BRK_BITS | (0xff00 << 5);
const DIV_OVERFLOW_BRK: u32 = AARCH64_BRK_BITS | (0xff01 << 5);
// The emitter also uses UNREACHABLE for the dedicated SLH bounds trap.
const SFI_BOUNDS_BRK: u32 = AARCH64_BRK_BITS | (0xff02 << 5);

/// AArch64 register-offset load/store extension `option` field (bits `15:13`).
const EXT_OPT_UXTW: u8 = 0b010;
const EXT_OPT_LSL: u8 = 0b011;

// Integer transfers only. Bits 31:30 encode width, which does not change
// the tenant offset rule. Bits 11:10 exclude writeback and unprivileged forms.
const AARCH64_MEM_OFFSET_MASK: u32 = 0x3FE0_0C00;
const AARCH64_LDR_REG_EXT_BITS: u32 = 0x3860_0800;
const AARCH64_STR_REG_EXT_BITS: u32 = 0x3820_0800;
const AARCH64_LDUR_BITS: u32 = 0x3840_0000;
const AARCH64_STUR_BITS: u32 = 0x3800_0000;

#[derive(Clone, Copy, PartialEq, Eq)]
enum ArmInst {
    AddImm { rd: u8, rn: u8, imm12: u16, lsl12: bool },
    AddsImm { rd: u8 },
    SubImm { rd: u8, rn: u8, imm12: u16, lsl12: bool },
    SubsImm { rd: u8, rn: u8, imm12: u16, lsl12: bool },
    Movz { rd: u8 },
    Movk { rd: u8 },
    AddReg { rd: u8 },
    AddsReg { rd: u8 },
    SubReg { rd: u8 },
    SubsReg { rd: u8, rn: u8, rm: u8 },
    AndReg { rd: u8, rn: u8, rm: u8 },
    OrrReg { rd: u8 },
    EorReg { rd: u8 },
    Lslv { rd: u8 },
    Lsrv { rd: u8 },
    Asrv { rd: u8 },
    Madd { rd: u8 },
    Udiv { rd: u8 },
    Sdiv { rd: u8 },
    Csel { rd: u8, rn: u8, rm: u8, cond: u8 },
    LdrImm64 { rt: u8, rn: u8, imm12: u16 },
    StrImm64 { rn: u8, imm12: u16 },
    LdrReg64 { rt: u8, rn: u8, rm: u8 },
    StrReg64 { rn: u8, rm: u8 },
    LdrRegExt { rt: u8, rn: u8, rm: u8, option: u8, scaled: bool },
    StrRegExt { rn: u8, rm: u8, option: u8, scaled: bool },
    Ldur { rt: u8, rn: u8, imm9: i64 },
    Stur { rn: u8, imm9: i64 },
    LdrbImm { rt: u8, rn: u8, imm12: u16 },
    StrbImm { rn: u8, imm12: u16 },
    StpPre64 { rn: u8, imm7: i64 },
    LdpPost64 { rt: u8, rt2: u8, rn: u8, imm7: i64 },
    StpOff64 { rn: u8, imm7: i64 },
    LdpOff64 { rt: u8, rt2: u8, rn: u8, imm7: i64 },
    B { delta: i64 },
    Bl,
    BCond { cond: u8, delta: i64 },
    Cbz { delta: i64 },
    Cbnz { delta: i64 },
    Br,
    Blr { rn: u8 },
    Ret { rn: u8 },
    Nop,
    Csdb,
    Sb,
    BtiC,
    MsrSsbs { val: bool },
    Brk,
}

/// Decode canonical 64-bit LSL before the broader tenant encodings.
/// Preserve even unsupported option bits for precise policy errors.
const fn decode(w: u32) -> Option<ArmInst> {
    if w == AARCH64_NOP {
        Some(ArmInst::Nop)
    } else if w == AARCH64_CSDB {
        Some(ArmInst::Csdb)
    } else if w == AARCH64_SB {
        Some(ArmInst::Sb)
    } else if w == AARCH64_BTI_C {
        Some(ArmInst::BtiC)
    } else if w == AARCH64_MSR_SSBS_0 {
        Some(ArmInst::MsrSsbs { val: false })
    } else if w == AARCH64_MSR_SSBS_1 {
        Some(ArmInst::MsrSsbs { val: true })
    } else if (w & AARCH64_BRK_MASK) == AARCH64_BRK_BITS {
        Some(ArmInst::Brk)
    } else if (w & AARCH64_BR_MASK) == AARCH64_BR_BITS {
        Some(ArmInst::Br)
    } else if (w & AARCH64_BLR_MASK) == AARCH64_BLR_BITS {
        Some(ArmInst::Blr { rn: bits_u8(w, 5, 5) })
    } else if (w & AARCH64_RET_MASK) == AARCH64_RET_BITS {
        Some(ArmInst::Ret { rn: bits_u8(w, 5, 5) })
    } else if bits_u32(w, 26, 6) == 0b000101 {
        Some(ArmInst::B { delta: sign_extend_i64(bits_u32(w, 0, 26), 26) })
    } else if (w & AARCH64_BL_MASK) == AARCH64_BL_BITS {
        Some(ArmInst::Bl)
    } else if (w & AARCH64_BCOND_MASK) == AARCH64_BCOND_BITS {
        Some(ArmInst::BCond {
            cond: bits_u8(w, 0, 4),
            delta: sign_extend_i64(bits_u32(w, 5, 19), 19),
        })
    } else if bits_u32(w, 24, 8) == 0b1011_0100 {
        Some(ArmInst::Cbz { delta: sign_extend_i64(bits_u32(w, 5, 19), 19) })
    } else if bits_u32(w, 24, 8) == 0b1011_0101 {
        Some(ArmInst::Cbnz { delta: sign_extend_i64(bits_u32(w, 5, 19), 19) })
    } else if bits_u32(w, 23, 9) == 0b1_1010_0101 {
        Some(ArmInst::Movz { rd: bits_u8(w, 0, 5) })
    } else if bits_u32(w, 23, 9) == 0b1_1110_0101 {
        Some(ArmInst::Movk { rd: bits_u8(w, 0, 5) })
    } else if bits_u32(w, 23, 9) == 0b1_0010_0010 {
        Some(ArmInst::AddImm {
            rd: bits_u8(w, 0, 5),
            rn: bits_u8(w, 5, 5),
            imm12: bits_u16(w, 10, 12),
            lsl12: bits_u8(w, 22, 1) == 1,
        })
    } else if bits_u32(w, 23, 9) == 0b1_0110_0010 {
        Some(ArmInst::AddsImm { rd: bits_u8(w, 0, 5) })
    } else if bits_u32(w, 23, 9) == 0b1_1010_0010 {
        Some(ArmInst::SubImm {
            rd: bits_u8(w, 0, 5),
            rn: bits_u8(w, 5, 5),
            imm12: bits_u16(w, 10, 12),
            lsl12: bits_u8(w, 22, 1) == 1,
        })
    } else if (w & AARCH64_SUBS_IMM_MASK) == AARCH64_SUBS_IMM_BITS {
        Some(ArmInst::SubsImm {
            rd: bits_u8(w, 0, 5),
            rn: bits_u8(w, 5, 5),
            imm12: bits_u16(w, 10, 12),
            lsl12: bits_u8(w, 22, 1) == 1,
        })
    } else if bits_u32(w, 21, 11) == 0b100_0101_1000 && bits_u32(w, 10, 6) == 0 {
        Some(ArmInst::AddReg { rd: bits_u8(w, 0, 5) })
    } else if bits_u32(w, 21, 11) == 0b101_0101_1000 && bits_u32(w, 10, 6) == 0 {
        Some(ArmInst::AddsReg { rd: bits_u8(w, 0, 5) })
    } else if bits_u32(w, 21, 11) == 0b110_0101_1000 && bits_u32(w, 10, 6) == 0 {
        Some(ArmInst::SubReg { rd: bits_u8(w, 0, 5) })
    } else if bits_u32(w, 21, 11) == 0b111_0101_1000 && bits_u32(w, 10, 6) == 0 {
        Some(ArmInst::SubsReg {
            rd: bits_u8(w, 0, 5),
            rn: bits_u8(w, 5, 5),
            rm: bits_u8(w, 16, 5),
        })
    } else if (w & AARCH64_AND_REG_MASK) == AARCH64_AND_REG_BITS {
        Some(ArmInst::AndReg {
            rd: bits_u8(w, 0, 5),
            rn: bits_u8(w, 5, 5),
            rm: bits_u8(w, 16, 5),
        })
    } else if bits_u32(w, 21, 11) == 0b101_0101_0000 && bits_u32(w, 10, 6) == 0 {
        Some(ArmInst::OrrReg { rd: bits_u8(w, 0, 5) })
    } else if bits_u32(w, 21, 11) == 0b110_0101_0000 && bits_u32(w, 10, 6) == 0 {
        Some(ArmInst::EorReg { rd: bits_u8(w, 0, 5) })
    } else if bits_u32(w, 21, 11) == 0b100_1101_0110 && bits_u32(w, 10, 6) == 0b00_0010 {
        Some(ArmInst::Udiv { rd: bits_u8(w, 0, 5) })
    } else if bits_u32(w, 21, 11) == 0b100_1101_0110 && bits_u32(w, 10, 6) == 0b00_0011 {
        Some(ArmInst::Sdiv { rd: bits_u8(w, 0, 5) })
    } else if bits_u32(w, 21, 11) == 0b100_1101_0110 && bits_u32(w, 10, 6) == 0b00_1000 {
        Some(ArmInst::Lslv { rd: bits_u8(w, 0, 5) })
    } else if bits_u32(w, 21, 11) == 0b100_1101_0110 && bits_u32(w, 10, 6) == 0b00_1001 {
        Some(ArmInst::Lsrv { rd: bits_u8(w, 0, 5) })
    } else if bits_u32(w, 21, 11) == 0b100_1101_0110 && bits_u32(w, 10, 6) == 0b00_1010 {
        Some(ArmInst::Asrv { rd: bits_u8(w, 0, 5) })
    } else if bits_u32(w, 21, 11) == 0b100_1101_1000 && bits_u32(w, 15, 1) == 0 {
        Some(ArmInst::Madd { rd: bits_u8(w, 0, 5) })
    } else if (w & AARCH64_CSEL_MASK) == AARCH64_CSEL_BITS {
        Some(ArmInst::Csel {
            rd: bits_u8(w, 0, 5),
            rn: bits_u8(w, 5, 5),
            rm: bits_u8(w, 16, 5),
            cond: bits_u8(w, 12, 4),
        })
    } else if (w & AARCH64_LDR_IMM64_MASK) == AARCH64_LDR_IMM64_BITS {
        Some(ArmInst::LdrImm64 {
            rt: bits_u8(w, 0, 5),
            rn: bits_u8(w, 5, 5),
            imm12: bits_u16(w, 10, 12),
        })
    } else if (w & AARCH64_STR_IMM64_MASK) == AARCH64_STR_IMM64_BITS {
        Some(ArmInst::StrImm64 {
            rn: bits_u8(w, 5, 5),
            imm12: bits_u16(w, 10, 12),
        })
    } else if bits_u32(w, 22, 10) == 0b00_1110_0101 {
        Some(ArmInst::LdrbImm {
            rt: bits_u8(w, 0, 5),
            rn: bits_u8(w, 5, 5),
            imm12: bits_u16(w, 10, 12),
        })
    } else if bits_u32(w, 22, 10) == 0b00_1110_0100 {
        Some(ArmInst::StrbImm {
            rn: bits_u8(w, 5, 5),
            imm12: bits_u16(w, 10, 12),
        })
    } else if (w & AARCH64_LDR_REG64_MASK) == AARCH64_LDR_REG64_BITS {
        Some(ArmInst::LdrReg64 {
            rt: bits_u8(w, 0, 5),
            rn: bits_u8(w, 5, 5),
            rm: bits_u8(w, 16, 5),
        })
    } else if (w & AARCH64_STR_REG64_MASK) == AARCH64_STR_REG64_BITS {
        Some(ArmInst::StrReg64 { rn: bits_u8(w, 5, 5), rm: bits_u8(w, 16, 5) })
    } else if matches!(
        w & AARCH64_MEM_OFFSET_MASK,
        AARCH64_LDR_REG_EXT_BITS | AARCH64_STR_REG_EXT_BITS
    ) {
        let rn = bits_u8(w, 5, 5);
        let rm = bits_u8(w, 16, 5);
        let option = bits_u8(w, 13, 3);
        let scaled = bits_u8(w, 12, 1) != 0;
        if w & AARCH64_MEM_OFFSET_MASK == AARCH64_LDR_REG_EXT_BITS {
            Some(ArmInst::LdrRegExt { rt: bits_u8(w, 0, 5), rn, rm, option, scaled })
        } else {
            Some(ArmInst::StrRegExt { rn, rm, option, scaled })
        }
    } else if matches!(w & AARCH64_MEM_OFFSET_MASK, AARCH64_LDUR_BITS | AARCH64_STUR_BITS) {
        let rn = bits_u8(w, 5, 5);
        let imm9 = sign_extend_i64(bits_u32(w, 12, 9), 9);
        if w & AARCH64_MEM_OFFSET_MASK == AARCH64_LDUR_BITS {
            Some(ArmInst::Ldur { rt: bits_u8(w, 0, 5), rn, imm9 })
        } else {
            Some(ArmInst::Stur { rn, imm9 })
        }
    } else if bits_u32(w, 22, 10) == 0b10_1010_0110 {
        Some(ArmInst::StpPre64 {
            rn: bits_u8(w, 5, 5),
            imm7: sign_extend_i64(bits_u32(w, 15, 7), 7),
        })
    } else if bits_u32(w, 22, 10) == 0b10_1010_0011 {
        Some(ArmInst::LdpPost64 {
            rt: bits_u8(w, 0, 5),
            rt2: bits_u8(w, 10, 5),
            rn: bits_u8(w, 5, 5),
            imm7: sign_extend_i64(bits_u32(w, 15, 7), 7),
        })
    } else if bits_u32(w, 22, 10) == 0b10_1010_0100 {
        Some(ArmInst::StpOff64 {
            rn: bits_u8(w, 5, 5),
            imm7: sign_extend_i64(bits_u32(w, 15, 7), 7),
        })
    } else if bits_u32(w, 22, 10) == 0b10_1010_0101 {
        Some(ArmInst::LdpOff64 {
            rt: bits_u8(w, 0, 5),
            rt2: bits_u8(w, 10, 5),
            rn: bits_u8(w, 5, 5),
            imm7: sign_extend_i64(bits_u32(w, 15, 7), 7),
        })
    } else {
        None
    }
}

// -----------------------------------------------------------------------------
// Binary verifier predicates
// -----------------------------------------------------------------------------

#[inline]
const fn is_svc_word(w: u32) -> bool {
    (w & AARCH64_SVC_MASK) == AARCH64_SVC_BITS
}

#[inline]
const fn is_mrs_word(w: u32) -> bool {
    (w & AARCH64_MRS_MASK) == AARCH64_MRS_BITS
}

#[inline]
const fn is_pinned_abi_reg(r: u8) -> bool {
    r == 18 // platform register, including shadow call stack ABIs
        || r == HOSTCALL_TABLE_REG
        || r == SLICE_BASE_REG
        || r == SLICE_MASK_REG
        || r == SLICE_LEN_REG
        || r == LR_REG
}

#[inline]
const fn is_reserved_reg(r: u8) -> bool {
    is_pinned_abi_reg(r) || r == FUEL_REG
}

#[inline]
const fn is_hostcall_load_word(w: u32) -> bool {
    (w & AARCH64_HOSTCALL_LDR_MASK) == AARCH64_HOSTCALL_LDR_BITS
        && bits_u16(w, 10, 12) < HOSTCALL_TABLE_SLOTS
}

#[inline]
fn is_hostcall_trampoline_start(words: &[u32], i: usize) -> bool {
    matches!(words.get(i..), Some(&[w, AARCH64_HOSTCALL_BLR, ..]) if is_hostcall_load_word(w))
}

#[inline]
fn is_verified_hostcall_blr_at(words: &[u32], i: usize) -> bool {
    match i.checked_sub(1) {
        Some(prev) => is_hostcall_trampoline_start(words, prev),
        None => false,
    }
}

#[inline]
const fn is_hostcall_load_inst(inst: ArmInst) -> bool {
    matches!(inst, ArmInst::LdrImm64 { rt: HOSTCALL_SCRATCH_REG, rn: HOSTCALL_TABLE_REG, imm12 }
        if imm12 < HOSTCALL_TABLE_SLOTS)
}

#[inline]
const fn branch_delta(inst: ArmInst) -> Option<i64> {
    if let ArmInst::B { delta }
        | ArmInst::BCond { delta, .. }
        | ArmInst::Cbz { delta }
        | ArmInst::Cbnz { delta } = inst
    {
        Some(delta)
    } else {
        None
    }
}

#[inline]
const fn fuel_decrement(inst: ArmInst) -> Option<u16> {
    if let ArmInst::SubsImm { rd: FUEL_REG, rn: FUEL_REG, imm12, lsl12: false } = inst {
        if imm12 != 0 {
            return Some(imm12);
        }
    }
    None
}

fn branch_target(i: usize, delta: i64) -> Option<i64> {
    let Ok(index) = i64::try_from(i) else { return None };
    index.checked_add(delta)
}

fn fuel_check_cost(words: &[u32], i: usize, instruction_metered: bool) -> Option<u16> {
    let cost = fuel_decrement(decode(*words.get(i)?)?)?;
    let next = i.checked_add(1)?;
    let ArmInst::BCond { cond, delta } = decode(*words.get(next)?)? else {
        return None;
    };
    let Ok(target) = usize::try_from(branch_target(next, delta)?) else { return None };
    let word = *words.get(target)?;
    if instruction_metered {
        (cond == COND_LO && word == OUT_OF_FUEL_BRK).then_some(cost)
    } else {
        (cond == COND_LE && matches!(decode(word), Some(ArmInst::Brk))).then_some(cost)
    }
}

fn is_backward_branch_at(words: &[u32], i: usize) -> bool {
    let Some(&w) = words.get(i) else {
        return false;
    };
    let Some(inst) = decode(w) else {
        return false;
    };
    match branch_delta(inst) {
        Some(delta) => delta <= 0,
        None => false,
    }
}

#[inline]
const fn tenant_mem_off_reg(inst: ArmInst) -> Option<u8> {
    if let ArmInst::LdrReg64 { rn: SLICE_BASE_REG, rm, .. }
        | ArmInst::StrReg64 { rn: SLICE_BASE_REG, rm } = inst
    {
        Some(rm)
    } else {
        None
    }
}

fn is_mask_guarded_at(words: &[u32], i: usize, rm: u8) -> bool {
    let Some(prev) = i.checked_sub(1) else {
        return false;
    };
    let Some(&w) = words.get(prev) else {
        return false;
    };
    matches!(
        decode(w),
        Some(ArmInst::AndReg { rd, rn, rm: rmask })
            if rd == rm && (rmask == SLICE_MASK_REG || rn == SLICE_MASK_REG)
    )
}

fn is_slh_guarded_at(words: &[u32], i: usize, rm: u8) -> bool {
    let Some(i0) = i.checked_sub(4) else {
        return false;
    };
    let Some(&[w0, w1, w2, w3]) = words.get(i0..i) else {
        return false;
    };
    matches!(
        (decode(w0), decode(w1), decode(w2), decode(w3)),
        (
            Some(ArmInst::SubsReg { rd: XZR_REG, rn, rm: SLICE_LEN_REG }),
            Some(ArmInst::BCond { cond: COND_HS, .. }),
            Some(ArmInst::Csel { rd: cd, rn: cn, rm: XZR_REG, cond: COND_LO }),
            Some(ArmInst::Csdb),
        ) if rn == rm && cd == rm && cn == rm
    )
}

fn is_slh_tenant_mem_at(words: &[u32], idx: usize) -> bool {
    let Some(&w) = words.get(idx) else {
        return false;
    };
    let Some(inst) = decode(w) else {
        return false;
    };
    match tenant_mem_off_reg(inst) {
        Some(rm) => is_slh_guarded_at(words, idx, rm),
        None => false,
    }
}

fn is_guard_interior(
    words: &[u32],
    j: usize,
    policy: SfiVerifyPolicy,
    instruction_metered: bool,
) -> bool {
    if j.checked_sub(1).is_some_and(|prev| fuel_check_cost(words, prev, instruction_metered).is_some())
        || (!instruction_metered && is_backward_branch_at(words, j))
        || is_verified_hostcall_blr_at(words, j)
    {
        return true;
    }
    let Some(inst) = words.get(j).copied().and_then(decode) else {
        return false;
    };
    match policy {
        // Neither UXTW nor immediate offsets depend on a preceding instruction.
        SfiVerifyPolicy::Uxtw4GiB => false,
        SfiVerifyPolicy::AndMaskPht => {
            tenant_mem_off_reg(inst).is_some() || matches!(
                inst,
                ArmInst::LdrRegExt { rn: SLICE_BASE_REG, option: EXT_OPT_LSL, scaled: false, .. }
                | ArmInst::StrRegExt { rn: SLICE_BASE_REG, option: EXT_OPT_LSL, scaled: false, .. }
            )
        }
        SfiVerifyPolicy::Basic | SfiVerifyPolicy::Slh | SfiVerifyPolicy::Strict => {
            // j indexes a u32 slice, so these lookaheads fit usize.
            tenant_mem_off_reg(inst).is_some()
                || is_slh_tenant_mem_at(words, j.strict_add(1))
                || is_slh_tenant_mem_at(words, j.strict_add(2))
                || is_slh_tenant_mem_at(words, j.strict_add(3))
        }
    }
}

/// Lean's writtenGprs, padded with XZR (never pinned or fuel). SP writeback
/// also encodes as 31 and is checked separately by FrameScan.
const fn written_gprs(inst: ArmInst) -> [u8; 3] {
    match inst {
        ArmInst::AddImm { rd, .. }
        | ArmInst::AddsImm { rd }
        | ArmInst::SubImm { rd, .. }
        | ArmInst::SubsImm { rd, .. }
        | ArmInst::Movz { rd }
        | ArmInst::Movk { rd }
        | ArmInst::AddReg { rd }
        | ArmInst::AddsReg { rd }
        | ArmInst::SubReg { rd }
        | ArmInst::SubsReg { rd, .. }
        | ArmInst::AndReg { rd, .. }
        | ArmInst::OrrReg { rd }
        | ArmInst::EorReg { rd }
        | ArmInst::Lslv { rd }
        | ArmInst::Lsrv { rd }
        | ArmInst::Asrv { rd }
        | ArmInst::Madd { rd }
        | ArmInst::Udiv { rd }
        | ArmInst::Sdiv { rd }
        | ArmInst::Csel { rd, .. } => [rd, XZR_REG, XZR_REG],
        ArmInst::LdrImm64 { rt, .. }
        | ArmInst::LdrReg64 { rt, .. }
        | ArmInst::LdrRegExt { rt, .. }
        | ArmInst::Ldur { rt, .. }
        | ArmInst::LdrbImm { rt, .. } => [rt, XZR_REG, XZR_REG],
        ArmInst::StpPre64 { rn, .. } => [rn, XZR_REG, XZR_REG],
        ArmInst::LdpPost64 { rt, rt2, rn, .. } => [rt, rt2, rn],
        ArmInst::LdpOff64 { rt, rt2, .. } => [rt, rt2, XZR_REG],
        ArmInst::Bl | ArmInst::Blr { .. } => [LR_REG, XZR_REG, XZR_REG],
        ArmInst::StrImm64 { .. }
        | ArmInst::StrReg64 { .. }
        | ArmInst::StrRegExt { .. }
        | ArmInst::Stur { .. }
        | ArmInst::StrbImm { .. }
        | ArmInst::StpOff64 { .. }
        | ArmInst::B { .. }
        | ArmInst::BCond { .. }
        | ArmInst::Cbz { .. }
        | ArmInst::Cbnz { .. }
        | ArmInst::Br
        | ArmInst::Ret { .. }
        | ArmInst::Nop
        | ArmInst::Csdb
        | ArmInst::Sb
        | ArmInst::BtiC
        | ArmInst::MsrSsbs { .. }
        | ArmInst::Brk => [XZR_REG; 3],
    }
}

/// Positive for allocation, negative for release. The largest shifted imm12 is < 2^24.
fn depth_change(inst: ArmInst) -> i64 {
    if let ArmInst::SubImm { rd: SP_REG, rn: SP_REG, imm12, lsl12 }
        | ArmInst::AddImm { rd: SP_REG, rn: SP_REG, imm12, lsl12 } = inst
    {
        let bytes = i64::from(imm12) << if lsl12 { 12 } else { 0 };
        if matches!(inst, ArmInst::SubImm { .. }) { bytes } else { bytes.strict_neg() }
    } else if let ArmInst::StpPre64 { rn: SP_REG, imm7 }
        | ArmInst::LdpPost64 { rn: SP_REG, imm7, .. } = inst
    {
        imm7.strict_mul(-8)
    } else {
        0
    }
}

struct FrameScan {
    prologue_end: usize,
    frame_bytes: i64,
    depth: i64,
}

impl FrameScan {
    fn new(words: &[u32]) -> Result<Self, SfiVerifyError> {
        let mut frame = Self { prologue_end: 0, frame_bytes: 0, depth: 0 };
        for (index, &word) in words.iter().enumerate() {
            // This pass only sizes the frame. The ordered scan below reports
            // every undecodable word with its specific diagnostic.
            let Some(inst) = decode(word) else { continue };
            let change = depth_change(inst);
            if change > 0 && matches!(inst, ArmInst::SubImm { .. } | ArmInst::StpPre64 { .. }) {
                frame.frame_bytes = frame.frame_bytes.checked_add(change)
                    .ok_or(SfiVerifyError::FrameTooLarge { index, word })?;
                if frame.frame_bytes > i64::from(MAX_SFI_FRAME_BYTES) {
                    return Err(SfiVerifyError::FrameTooLarge { index, word });
                }
                frame.prologue_end = index.strict_add(1);
            }
        }
        Ok(frame)
    }

    /// At body entries the depth is exactly frame_bytes. Only RET can end a
    /// release sequence, so the next (non-fallthrough) block starts at full depth.
    fn check(
        &mut self,
        words: &[u32],
        index: usize,
        word: u32,
        inst: ArmInst,
        instruction_metered: bool,
    ) -> Result<(), SfiVerifyError> {
        let invalid = SfiVerifyError::InvalidSpUpdate { index, word };
        let bad_base = SfiVerifyError::DisallowedMemoryBase { index, word };
        let prologue = index < self.prologue_end;
        let change = depth_change(inst);
        let after = self.depth.checked_add(change).ok_or(invalid)?;
        if after < 0 || after > self.frame_bytes || (prologue && change < 0) {
            return Err(invalid);
        }
        let stack = |rn: u8, offset: i64, size: i64, depth: i64| {
            if rn != SP_REG {
                Err(bad_base)
            } else if offset < 0 || offset.checked_add(size).is_none_or(|end| end > depth) {
                Err(SfiVerifyError::StackAccessOutOfBounds { index, word })
            } else {
                Ok(())
            }
        };
        match inst {
            ArmInst::AddImm { rd, rn, .. } | ArmInst::SubImm { rd, rn, .. } => {
                if rd == SP_REG && rn != SP_REG {
                    return Err(invalid);
                }
            }
            ArmInst::StpPre64 { rn, imm7 } => {
                if imm7 >= 0 || !prologue {
                    return Err(invalid);
                }
                stack(rn, 0, 16, after)?;
            }
            ArmInst::LdpPost64 { rn, imm7, .. } => {
                if imm7 <= 0 {
                    return Err(invalid);
                }
                stack(rn, 0, 16, self.depth)?;
            }
            ArmInst::StpOff64 { rn, imm7 } | ArmInst::LdpOff64 { rn, imm7, .. } => {
                stack(rn, imm7.strict_mul(8), 16, self.depth)?;
            }
            ArmInst::LdrImm64 { rn: HOSTCALL_TABLE_REG, imm12: slot, .. } => {
                if slot >= HOSTCALL_TABLE_SLOTS {
                    return Err(SfiVerifyError::HostcallSlotOutOfBounds { index, word, slot });
                }
                if !is_hostcall_load_inst(inst) || !is_hostcall_trampoline_start(words, index) {
                    return Err(bad_base);
                }
            }
            ArmInst::LdrImm64 { rn, imm12, .. } | ArmInst::StrImm64 { rn, imm12 } => {
                stack(rn, i64::from(imm12).strict_mul(8), 8, self.depth)?;
            }
            ArmInst::LdrbImm { rn, imm12, .. } | ArmInst::StrbImm { rn, imm12 } => {
                stack(rn, i64::from(imm12), 1, self.depth)?;
            }
            ArmInst::LdrReg64 { rn, .. } | ArmInst::StrReg64 { rn, .. }
            | ArmInst::LdrRegExt { rn, .. } | ArmInst::StrRegExt { rn, .. }
            | ArmInst::Ldur { rn, .. } | ArmInst::Stur { rn, .. } => {
                if rn != SLICE_BASE_REG {
                    return Err(bad_base);
                }
            }
            ArmInst::Ret { .. } => {
                if prologue || self.depth != 0 {
                    return Err(invalid);
                }
                self.depth = self.frame_bytes;
                return Ok(());
            }
            ArmInst::B { .. } | ArmInst::BCond { .. } | ArmInst::Cbz { .. }
            | ArmInst::Cbnz { .. } | ArmInst::Blr { .. } | ArmInst::Brk
            | ArmInst::Br | ArmInst::Bl => {
                if prologue {
                    if index == 0 || fuel_check_cost(words, index - 1, instruction_metered).is_none() {
                        return Err(invalid);
                    }
                } else if self.depth != self.frame_bytes {
                    return Err(invalid);
                }
            }
            ArmInst::AddsImm { .. } | ArmInst::SubsImm { .. }
            | ArmInst::Movz { .. } | ArmInst::Movk { .. }
            | ArmInst::AddReg { .. } | ArmInst::AddsReg { .. }
            | ArmInst::SubReg { .. } | ArmInst::SubsReg { .. }
            | ArmInst::AndReg { .. } | ArmInst::OrrReg { .. } | ArmInst::EorReg { .. }
            | ArmInst::Lslv { .. } | ArmInst::Lsrv { .. } | ArmInst::Asrv { .. }
            | ArmInst::Madd { .. } | ArmInst::Udiv { .. } | ArmInst::Sdiv { .. }
            | ArmInst::Csel { .. } | ArmInst::Nop | ArmInst::Csdb | ArmInst::Sb
            | ArmInst::BtiC | ArmInst::MsrSsbs { .. } => {}
        }
        self.depth = after;
        Ok(())
    }
}

/// An epilogue interior begins *after* its first release and includes its RET.
/// FrameScan already proved that every release sequence ends at a RET.
fn next_interior(interior: bool, word: u32) -> bool {
    if word == constants_gen::AARCH64_RET {
        false
    } else {
        interior || decode(word).is_some_and(|inst| depth_change(inst) < 0)
    }
}

/// Index targets in windows as wide as the longest signed branch displacement.
/// Each branch source is inspected for at most three windows. One bit per
/// checkpoint bounds replay to 511 words even for arbitrarily long epilogues.
fn check_epilogue_targets(words: &[u32]) -> Result<(), SfiVerifyError> {
    const REACH: usize = 1 << 25;
    const CHECKPOINTS: usize = 1 << 16;
    let too_large = SfiVerifyError::BlobTooLarge { len: words.len() };
    let mut interior = false;
    for (number, window) in words.chunks(REACH).enumerate() {
        let start = number.checked_mul(REACH).ok_or(too_large)?;
        let end = start.checked_add(window.len()).ok_or(too_large)?;
        let stride = window.len().div_ceil(CHECKPOINTS);
        let mut bits = [0u8; CHECKPOINTS / 8];
        for (block, chunk) in window.chunks(stride).enumerate() {
            if interior {
                *bits.get_mut(block / 8).ok_or(too_large)? |= 1 << (block % 8);
            }
            for &word in chunk {
                interior = next_interior(interior, word);
            }
        }
        let first = start.saturating_sub(REACH);
        let last = words.len().min(end.saturating_add(REACH));
        let sources = words.get(first..last).ok_or(too_large)?;
        for (offset, &word) in sources.iter().enumerate() {
            let Some(delta) = decode(word).and_then(branch_delta) else { continue };
            let index = first.checked_add(offset).ok_or(too_large)?;
            let target = checked_target(words, index, word, delta)?;
            if !(start..end).contains(&target) {
                continue;
            }
            let local = target.checked_sub(start).ok_or(too_large)?;
            let block = local.checked_div(stride).ok_or(too_large)?;
            let byte = *bits.get(block / 8).ok_or(too_large)?;
            let mut inside = byte & (1 << (block % 8)) != 0;
            let checkpoint = block.checked_mul(stride).ok_or(too_large)?;
            for &prev in window.get(checkpoint..local).ok_or(too_large)? {
                inside = next_interior(inside, prev);
            }
            if inside {
                return Err(SfiVerifyError::BranchIntoGuardInterior { index, word, target });
            }
        }
    }
    Ok(())
}

fn checked_target(words: &[u32], index: usize, word: u32, delta: i64) -> Result<usize, SfiVerifyError> {
    let target = branch_target(index, delta)
        .ok_or(SfiVerifyError::BlobTooLarge { len: words.len() })?;
    if let Ok(tgt) = usize::try_from(target) {
        if tgt < words.len() {
            return Ok(tgt);
        }
    }
    Err(SfiVerifyError::BranchOutOfBounds { index, word, target })
}

struct MeteredBlock {
    start: usize,
    word: u32,
    charged: usize,
    actual: usize,
}

impl MeteredBlock {
    fn check_cost(&self) -> Result<(), SfiVerifyError> {
        if self.actual != self.charged {
            return Err(SfiVerifyError::WrongFuelCharge {
                index: self.start,
                word: self.word,
                charged: self.charged,
                actual: self.actual,
            });
        }
        Ok(())
    }
}

struct MeteredScan {
    entry: usize,
    block: Option<MeteredBlock>,
}

impl MeteredScan {
    fn check(
        &mut self,
        words: &[u32],
        i: usize,
        word: u32,
        inst: ArmInst,
        cost: Option<u16>,
        target: Option<usize>,
    ) -> Result<(), SfiVerifyError> {
        if i < self.entry {
            return Ok(());
        }
        if let Some(cost) = cost {
            if let Some(block) = &mut self.block {
                if i.checked_sub(2).is_some_and(|prev| fuel_check_cost(words, prev, true).is_some()) {
                    block.charged = block.charged.checked_add(usize::from(cost))
                        .ok_or(SfiVerifyError::BlobTooLarge { len: words.len() })?;
                    return Ok(());
                }
            }
            if let Some(block) = &self.block {
                block.check_cost()?;
            }
            self.block = Some(MeteredBlock {
                start: i,
                word,
                charged: usize::from(cost),
                actual: if i == self.entry { self.entry } else { 0 },
            });
            return Ok(());
        }
        if i.checked_sub(1).is_some_and(|prev| fuel_check_cost(words, prev, true).is_some()) {
            return Ok(());
        }
        let Some(block) = &mut self.block else {
            if i != self.entry && matches!(word, OUT_OF_FUEL_BRK | SFI_BOUNDS_BRK) {
                return Ok(());
            }
            return Err(SfiVerifyError::MissingFuelCharge { index: i, word });
        };
        if word == OUT_OF_FUEL_BRK {
            return Err(SfiVerifyError::UnexpectedFuelTrap { index: i, word });
        }
        // Every tenant transfer, including narrow and immediate forms, costs one instruction.
        block.actual = block.actual.checked_add(1)
            .ok_or(SfiVerifyError::BlobTooLarge { len: words.len() })?;
        if block.actual > block.charged {
            return block.check_cost();
        }

        if let Some(target) = target {
            // The SLH branch can only leave the prepaid block by trapping. Its fallthrough
            // consumes the comparison flags, so no fuel guard may intervene before CSEL.
            if words.get(target) == Some(&SFI_BOUNDS_BRK) && is_slh_tenant_mem_at(words, i.strict_add(3)) {
                return Ok(());
            }
            let continuation = target.checked_sub(2)
                .is_some_and(|prev| fuel_check_cost(words, prev, true).is_some());
            if target != 0
                && (target <= self.entry || continuation || fuel_check_cost(words, target, true).is_none())
            {
                return Err(SfiVerifyError::BranchIntoMeteredPayload { index: i, word, target });
            }
        }

        let index = i.strict_add(1);
        if matches!(inst, ArmInst::BCond { .. } | ArmInst::Cbz { .. } | ArmInst::Cbnz { .. } | ArmInst::Blr { .. })
            && fuel_check_cost(words, index, true).is_none()
        {
            return Err(SfiVerifyError::MissingFuelCharge { index, word: words.get(index).copied().unwrap_or(0) });
        }
        if target.is_some() || matches!(inst, ArmInst::Ret { .. } | ArmInst::Brk | ArmInst::Blr { .. }) {
            block.check_cost()?;
            self.block = None;
        }
        Ok(())
    }
}

/// Mark only failure destinations of verified guards. Conditional branches
/// reach four windows in either direction, bounding work even for dense traps.
fn check_trap_targets(words: &[u32], metered: bool) -> Result<(), SfiVerifyError> {
    const WINDOW: usize = 1 << 16;
    const REACH: usize = 1 << 18;
    let limit = SfiVerifyError::BlobTooLarge { len: words.len() };
    for (number, chunk) in words.chunks(WINDOW).enumerate() {
        if !chunk.iter().any(|&word| word & AARCH64_BRK_MASK == AARCH64_BRK_BITS) {
            continue;
        }
        let start = number.checked_mul(WINDOW).ok_or(limit)?;
        let end = start.checked_add(chunk.len()).ok_or(limit)?;
        let first = start.saturating_sub(REACH);
        let last = words.len().min(end.saturating_add(REACH));
        let mut marked = [0u8; WINDOW / 8];
        for (offset, &word) in words.get(first..last).ok_or(limit)?.iter().enumerate() {
            let Some(ArmInst::BCond { delta, .. }) = decode(word) else { continue };
            let i = first.checked_add(offset).ok_or(limit)?;
            let target = checked_target(words, i, word, delta)?;
            if (start..end).contains(&target)
                && (i.checked_sub(1).is_some_and(|p| fuel_check_cost(words, p, metered).is_some())
                    || is_slh_tenant_mem_at(words, i.strict_add(3)))
            {
                let bit = target.checked_sub(start).ok_or(limit)?;
                *marked.get_mut(bit / 8).ok_or(limit)? |= 1 << (bit % 8);
            }
        }
        for (bit, &word) in chunk.iter().enumerate() {
            if word & AARCH64_BRK_MASK != AARCH64_BRK_BITS
                || *marked.get(bit / 8).ok_or(limit)? & (1 << (bit % 8)) != 0
            {
                continue;
            }
            let index = start.checked_add(bit).ok_or(limit)?;
            // misel emits division and unreachable traps as ordinary block terminators.
            // MeteredScan requires a charge for division. For the shared 0xff02
            // encoding, only B, RET and BRK can precede an uncharged trap.
            // Conditional transfers and BLR require a fresh charge on fallthrough
            // unless the branch itself belongs to a fuel or SLH guard.
            if matches!(word, DIV_ZERO_BRK | DIV_OVERFLOW_BRK) {
                continue;
            }
            if word == SFI_BOUNDS_BRK {
                if !metered {
                    continue;
                }
                if let Some(prev) = index.checked_sub(1).and_then(|p| words.get(p)).copied().and_then(decode) {
                    if !matches!(prev, ArmInst::B { .. } | ArmInst::Ret { .. } | ArmInst::Brk) {
                        continue;
                    }
                }
            }
            return Err(SfiVerifyError::UnknownInstruction { index, word });
        }
    }
    Ok(())
}

/// Refines `BlazeAarch64.verifyAarch64Blob` with platform register preservation,
/// guard and compiler trap validation and entry/exit SSBS placement. The caller supplies the
/// initial register and address-space assumptions of `verifyAarch64Blob_sound`.
/// 1. Entry hardening (`BTI c` under `Slh`/`Strict`, plus `MSR SSBS, #0` under `Strict`).
/// 2. Zero `SVC`, zero `MRS`, zero unknown instructions, zero `BR`/`BL`/non-`LR` `RET`.
/// 3. Every `BLR` is a verified `x23` hostcall trampoline (`ldr x16, [x23, #imm]; blr x16`).
/// 4. Tenant accesses use x26 and the selected policy's mask, SLH or self-contained offset.
/// 5. Immutable pinned ABI registers (`x18, x23, x24, x25, x26, x30`) are never clobbered.
/// 6. Every `x27` fuel write and every backward branch is guarded by `subs x27, x27, #w; b.le brk`.
/// 7. Zero branches target out-of-bounds, a framed prologue, or any guard or epilogue interior.
/// 8. Every SP access fits the current bounded depth and every RET restores the entry SP.
pub fn verify_aarch64_blob(
    words: &[u32],
    policy: SfiVerifyPolicy,
) -> Result<VerifiedAarch64Blob<'_>, SfiVerifyError> {
    verify_blob(words, policy, false)
}

/// Verifies DeCl-style instruction metering in addition to Tier-1 SFI isolation.
///
/// Every directed entry to a block passes through a positive `x27` charge with a
/// `B.LO` to `BRK #0xfe12`. The cost counts the whole block's ordinary instructions,
/// including transfers and the entry hardening prefix. Guard instructions and
/// dedicated failure traps are outside this cost. The host initializes unsigned
/// fuel in `x27` and trusted hostcalls preserve it.
pub fn verify_aarch64_metered_blob(
    words: &[u32],
    policy: SfiVerifyPolicy,
) -> Result<VerifiedAarch64Blob<'_>, SfiVerifyError> {
    verify_blob(words, policy, true)
}

fn verify_blob(
    words: &[u32],
    policy: SfiVerifyPolicy,
    instruction_metered: bool,
) -> Result<VerifiedAarch64Blob<'_>, SfiVerifyError> {
    let &w0 = words.first().ok_or(SfiVerifyError::EmptyBlob)?;
    let Ok(len_u64) = u64::try_from(words.len()) else {
        return Err(SfiVerifyError::BlobTooLarge { len: words.len() });
    };
    if len_u64.checked_mul(4).is_none() || i64::try_from(words.len()).is_err() {
        return Err(SfiVerifyError::BlobTooLarge { len: words.len() });
    }

    // 1. Entry hardening policy (`checkEntryPolicy`).
    match policy {
        SfiVerifyPolicy::Basic | SfiVerifyPolicy::Uxtw4GiB | SfiVerifyPolicy::AndMaskPht => {}
        SfiVerifyPolicy::Slh => {
            if !matches!(decode(w0), Some(ArmInst::BtiC)) {
                return Err(SfiVerifyError::MissingEntryBtiC { word: w0 });
            }
        }
        SfiVerifyPolicy::Strict => {
            if !matches!(decode(w0), Some(ArmInst::BtiC)) {
                return Err(SfiVerifyError::MissingEntryBtiC { word: w0 });
            }
            let Some(&w1) = words.get(1) else {
                return Err(SfiVerifyError::MissingEntryMsrSsbs0 { word: 0 });
            };
            if !matches!(decode(w1), Some(ArmInst::MsrSsbs { val: false })) {
                return Err(SfiVerifyError::MissingEntryMsrSsbs0 { word: w1 });
            }
        }
    }

    let mut metering = if instruction_metered {
        let entry: usize = match policy {
            SfiVerifyPolicy::Basic | SfiVerifyPolicy::Uxtw4GiB | SfiVerifyPolicy::AndMaskPht => 0,
            SfiVerifyPolicy::Slh => 2,
            SfiVerifyPolicy::Strict => 3,
        };
        if let Some(index) = entry.checked_sub(1) {
            let word = words.get(index).copied().unwrap_or(0);
            if word != AARCH64_SB {
                return Err(SfiVerifyError::MissingEntrySb { index, word });
            }
        }
        if words.get(entry).is_none() {
            return Err(SfiVerifyError::MissingFuelCharge { index: entry, word: 0 });
        }
        Some(MeteredScan { entry, block: None })
    } else {
        None
    };

    // 2. Per-instruction verification (`checkAllIndices` / `checkInstAt`).
    let mut frame = FrameScan::new(words)?;
    let mut hostcall_count: u32 = 0;
    let mut fuel_check_count: u32 = 0;
    let mut tenant_mem_count: u32 = 0;

    for (i, &w) in words.iter().enumerate() {
        if is_svc_word(w) {
            return Err(SfiVerifyError::ForbiddenSvc { index: i, word: w });
        }
        if is_mrs_word(w) {
            return Err(SfiVerifyError::ForbiddenMrs { index: i, word: w });
        }
        let inst = decode(w).ok_or(SfiVerifyError::UnknownInstruction { index: i, word: w })?;
        if let ArmInst::MsrSsbs { val } = inst {
            let valid = if val {
                matches!(
                    words.get(i..),
                    Some([_, constants_gen::AARCH64_RET, ..] | [_, AARCH64_SB, constants_gen::AARCH64_RET, ..])
                )
            } else {
                i == 1 && w0 == AARCH64_BTI_C
            };
            if !valid {
                return Err(SfiVerifyError::UnknownInstruction { index: i, word: w });
            }
        }
        if matches!(inst, ArmInst::LdpPost64 { rt, rt2, .. } | ArmInst::LdpOff64 { rt, rt2, .. } if rt == rt2) {
            return Err(SfiVerifyError::UnknownInstruction { index: i, word: w });
        }
        if matches!(inst, ArmInst::Ldur { .. } | ArmInst::Stur { .. })
            && policy != SfiVerifyPolicy::Uxtw4GiB
        {
            return Err(SfiVerifyError::UnknownInstruction { index: i, word: w });
        }

        // Indirect/direct transfer check (`isForbiddenInstAt`).
        let verified_hc_blr = is_verified_hostcall_blr_at(words, i);
        if matches!(inst, ArmInst::Br | ArmInst::Bl)
            || matches!(inst, ArmInst::Ret { rn } if rn != LR_REG)
        {
            return Err(SfiVerifyError::ForbiddenIndirectTransfer { index: i, word: w });
        }
        if let ArmInst::Blr { rn } = inst {
            if rn != HOSTCALL_SCRATCH_REG || !verified_hc_blr {
                return Err(SfiVerifyError::UnverifiedHostcallTrampoline { index: i, word: w });
            }
            hostcall_count = hostcall_count.checked_add(1)
                .ok_or(SfiVerifyError::BlobTooLarge { len: words.len() })?;
        }

        frame.check(words, i, w, inst, instruction_metered)?;

        // Pinned ABI register preservation check (`x18, x23, x24, x25, x26, x30`).
        let writes = written_gprs(inst);
        for &r in &writes {
            if is_pinned_abi_reg(r) && !verified_hc_blr {
                return Err(SfiVerifyError::PinnedAbiRegModified { index: i, word: w, reg: r });
            }
        }

        let fuel_cost = fuel_check_cost(words, i, instruction_metered);
        if fuel_cost.is_some() {
            fuel_check_count = fuel_check_count.checked_add(1)
                .ok_or(SfiVerifyError::BlobTooLarge { len: words.len() })?;
        } else if writes.contains(&FUEL_REG) {
            return Err(SfiVerifyError::UncheckedFuelRegWrite { index: i, word: w });
        }

        // FrameScan established x26. Preserve the distinction between Lean's
        // canonical 64-bit form and narrow LSL even though both encode option 011.
        let canonical = tenant_mem_off_reg(inst);
        let register = if let ArmInst::LdrRegExt { rm, option, scaled, .. }
            | ArmInst::StrRegExt { rm, option, scaled, .. } = inst
        {
            Some((rm, option, scaled))
        } else {
            canonical.map(|rm| (rm, EXT_OPT_LSL, false))
        };
        if let Some((rm, option, scaled)) = register {
            let allowed = match policy {
                SfiVerifyPolicy::Basic | SfiVerifyPolicy::Slh | SfiVerifyPolicy::Strict => {
                    canonical.is_some()
                }
                SfiVerifyPolicy::Uxtw4GiB => option == EXT_OPT_UXTW,
                SfiVerifyPolicy::AndMaskPht => option == EXT_OPT_LSL,
            };
            if scaled || !allowed {
                return Err(SfiVerifyError::InvalidUxtwExtension { index: i, word: w, option, scaled });
            }
            let protected = match policy {
                SfiVerifyPolicy::Uxtw4GiB => true,
                SfiVerifyPolicy::AndMaskPht => rm != XZR_REG && is_mask_guarded_at(words, i, rm),
                SfiVerifyPolicy::Basic | SfiVerifyPolicy::Slh | SfiVerifyPolicy::Strict => {
                    rm != XZR_REG && (is_mask_guarded_at(words, i, rm) || is_slh_guarded_at(words, i, rm))
                }
            };
            if is_reserved_reg(rm) || !protected {
                return Err(SfiVerifyError::UnprotectedTenantMemory {
                    index: i, word: w, offset_reg: rm,
                });
            }
        } else if let ArmInst::Ldur { imm9, .. } | ArmInst::Stur { imm9, .. } = inst {
            if imm9 < 0 {
                return Err(SfiVerifyError::UnprotectedTenantMemory {
                    index: i, word: w, offset_reg: XZR_REG,
                });
            }
        }
        if register.is_some() || matches!(inst, ArmInst::Ldur { .. } | ArmInst::Stur { .. }) {
            tenant_mem_count = tenant_mem_count.checked_add(1)
                .ok_or(SfiVerifyError::BlobTooLarge { len: words.len() })?;
        }

        // Branch target bounds, guard-interior non-bypass, and backedge fuel metering.
        let target = if let Some(delta) = branch_delta(inst) {
            let tgt = checked_target(words, i, w, delta)?;
            if tgt < frame.prologue_end || is_guard_interior(words, tgt, policy, instruction_metered) {
                return Err(SfiVerifyError::BranchIntoGuardInterior { index: i, word: w, target: tgt });
            }
            if !instruction_metered && delta <= 0 {
                let metered = match i.checked_sub(2) {
                    Some(start) => fuel_check_cost(words, start, false).is_some(),
                    None => false,
                };
                if !metered {
                    return Err(SfiVerifyError::UnmeteredBackwardBranch { index: i, word: w });
                }
            }
            Some(tgt)
        } else {
            None
        };
        if let Some(metering) = &mut metering {
            metering.check(words, i, w, inst, fuel_cost, target)?;
        }
    }
    if let Some(MeteredScan { block: Some(_), .. }) = metering {
        let (&word, prefix) = words.split_last().ok_or(SfiVerifyError::EmptyBlob)?;
        let index = prefix.len();
        return Err(SfiVerifyError::UnterminatedMeteredBlock { index, word });
    }

    if frame.depth != frame.frame_bytes {
        let (&word, prefix) = words.split_last().ok_or(SfiVerifyError::EmptyBlob)?;
        let index = prefix.len();
        return Err(SfiVerifyError::InvalidSpUpdate { index, word });
    }
    if frame.frame_bytes > 0 {
        check_epilogue_targets(words)?;
    }
    check_trap_targets(words, instruction_metered)?;

    Ok(VerifiedAarch64Blob {
        words,
        policy,
        instruction_metered,
        hostcall_count,
        fuel_check_count,
        tenant_mem_count,
    })
}

#[cfg(test)]
mod tests {
    use super::constants_gen::{
        self, AARCH64_AND_REG_BITS, AARCH64_BCOND_BITS, AARCH64_BLR_BITS, AARCH64_BL_BITS,
        AARCH64_BRK_BITS, AARCH64_BR_BITS, AARCH64_BTI_C, AARCH64_CSDB, AARCH64_CSEL_BITS,
        AARCH64_HOSTCALL_BLR, AARCH64_LDR_IMM64_BITS, AARCH64_LDR_REG64_BITS, AARCH64_MRS_BITS,
        AARCH64_MSR_SSBS_0, AARCH64_MSR_SSBS_1, AARCH64_NOP, AARCH64_RET, AARCH64_RET_BITS,
        AARCH64_SB, AARCH64_STR_IMM64_BITS, AARCH64_STR_REG64_BITS, AARCH64_SUBS_IMM_BITS,
        AARCH64_SVC_BITS, FUEL_REG, HOSTCALL_SCRATCH_REG, HOSTCALL_TABLE_REG, LR_REG,
        SLICE_BASE_REG, SLICE_LEN_REG, SLICE_MASK_REG, SP_REG, XZR_REG,
    };
    use super::{
        AARCH64_LDR_REG_EXT_BITS, AARCH64_LDUR_BITS, AARCH64_STR_REG_EXT_BITS, AARCH64_STUR_BITS,
        COND_HS, COND_LE, COND_LO, EXT_OPT_LSL, EXT_OPT_UXTW, OUT_OF_FUEL_BRK, SfiVerifyError,
        SfiVerifyPolicy, bits_u8, bits_u16, branch_target, decode, verify_aarch64_blob,
        verify_aarch64_metered_blob,
    };

    #[track_caller]
    fn must_ok<T, E: core::fmt::Debug>(result: Result<T, E>) -> T {
        match result {
            Ok(value) => value,
            Err(error) => panic!("test conversion failed: {error:?}"),
        }
    }

    const POLICIES: [SfiVerifyPolicy; 5] = [
        SfiVerifyPolicy::Basic, SfiVerifyPolicy::Slh, SfiVerifyPolicy::Strict,
        SfiVerifyPolicy::Uxtw4GiB, SfiVerifyPolicy::AndMaskPht,
    ];

    /// Deterministic SplitMix64 PRNG (zero ambient randomness, zero external deps).
    struct Rng {
        state: u64,
    }

    impl Rng {
        const fn new(seed: u64) -> Self {
            Self { state: seed.wrapping_add(0x9E37_79B9_7F4A_7C15) }
        }

        fn next_u64(&mut self) -> u64 {
            self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = self.state;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        }

        fn next_u32(&mut self) -> u32 {
            let b = self.next_u64().to_le_bytes();
            u32::from_le_bytes([b[0], b[1], b[2], b[3]])
        }

        fn below(&mut self, bound: usize) -> usize {
            if bound <= 1 {
                return 0;
            }
            let b_u64 = u64::try_from(bound).unwrap_or(u64::MAX);
            usize::try_from(self.next_u64() % b_u64).unwrap_or(0)
        }
    }

    // Minimal exact encoders mirroring `tools/lean/BlazeAarch64/Encode.lean` for test fixtures.
    fn enc_cmp_reg(rn: u8, rm: u8) -> u32 {
        0xEB00_0000 | (u32::from(rm & 31) << 16) | (u32::from(rn & 31) << 5) | u32::from(XZR_REG)
    }

    fn enc_b_cond(cond: u8, imm19: i32) -> u32 {
        let bits = u32::from_le_bytes(imm19.to_le_bytes()) & 0x7_FFFF;
        AARCH64_BCOND_BITS | (bits << 5) | u32::from(cond & 15)
    }

    fn enc_b(imm26: i32) -> u32 {
        let bits = u32::from_le_bytes(imm26.to_le_bytes()) & 0x03FF_FFFF;
        0x1400_0000 | bits
    }

    fn enc_bl(imm26: i32) -> u32 {
        let bits = u32::from_le_bytes(imm26.to_le_bytes()) & 0x03FF_FFFF;
        AARCH64_BL_BITS | bits
    }

    fn enc_br(rn: u8) -> u32 {
        AARCH64_BR_BITS | (u32::from(rn & 31) << 5)
    }

    fn enc_blr(rn: u8) -> u32 {
        AARCH64_BLR_BITS | (u32::from(rn & 31) << 5)
    }

    fn enc_ret(rn: u8) -> u32 {
        AARCH64_RET_BITS | (u32::from(rn & 31) << 5)
    }

    fn enc_csel(rd: u8, rn: u8, rm: u8, cond: u8) -> u32 {
        AARCH64_CSEL_BITS
            | (u32::from(rm & 31) << 16)
            | (u32::from(cond & 15) << 12)
            | (u32::from(rn & 31) << 5)
            | u32::from(rd & 31)
    }

    fn enc_and_reg(rd: u8, rn: u8, rm: u8) -> u32 {
        AARCH64_AND_REG_BITS
            | (u32::from(rm & 31) << 16)
            | (u32::from(rn & 31) << 5)
            | u32::from(rd & 31)
    }

    fn enc_add_imm(rd: u8, rn: u8, imm12: u16) -> u32 {
        0x9100_0000
            | (u32::from(imm12 & 0xFFF) << 10)
            | (u32::from(rn & 31) << 5)
            | u32::from(rd & 31)
    }

    fn enc_subs_imm(rd: u8, rn: u8, imm12: u16) -> u32 {
        AARCH64_SUBS_IMM_BITS
            | (u32::from(imm12 & 0xFFF) << 10)
            | (u32::from(rn & 31) << 5)
            | u32::from(rd & 31)
    }

    fn enc_ldr_reg64(rt: u8, rn: u8, rm: u8) -> u32 {
        AARCH64_LDR_REG64_BITS
            | (u32::from(rm & 31) << 16)
            | (u32::from(rn & 31) << 5)
            | u32::from(rt & 31)
    }

    fn enc_str_reg64(rt: u8, rn: u8, rm: u8) -> u32 {
        AARCH64_STR_REG64_BITS
            | (u32::from(rm & 31) << 16)
            | (u32::from(rn & 31) << 5)
            | u32::from(rt & 31)
    }

    fn enc_ldr_imm64(rt: u8, rn: u8, imm12: u16) -> u32 {
        AARCH64_LDR_IMM64_BITS
            | (u32::from(imm12 & 0xFFF) << 10)
            | (u32::from(rn & 31) << 5)
            | u32::from(rt & 31)
    }

    fn enc_str_imm64(rt: u8, rn: u8, imm12: u16) -> u32 {
        AARCH64_STR_IMM64_BITS
            | (u32::from(imm12 & 0xFFF) << 10)
            | (u32::from(rn & 31) << 5)
            | u32::from(rt & 31)
    }

    fn enc_ldr_reg_ext(size: u8, rt: u8, rn: u8, rm: u8, option: u8, scaled: bool) -> u32 {
        let s_bit: u32 = if scaled { 1 << 12 } else { 0 };
        AARCH64_LDR_REG_EXT_BITS
            | (u32::from(size & 3) << 30)
            | (u32::from(rm & 31) << 16)
            | (u32::from(option & 7) << 13)
            | s_bit
            | (u32::from(rn & 31) << 5)
            | u32::from(rt & 31)
    }

    fn enc_str_reg_ext(size: u8, rt: u8, rn: u8, rm: u8, option: u8, scaled: bool) -> u32 {
        let s_bit: u32 = if scaled { 1 << 12 } else { 0 };
        AARCH64_STR_REG_EXT_BITS
            | (u32::from(size & 3) << 30)
            | (u32::from(rm & 31) << 16)
            | (u32::from(option & 7) << 13)
            | s_bit
            | (u32::from(rn & 31) << 5)
            | u32::from(rt & 31)
    }

    fn enc_ldur(size: u8, rt: u8, rn: u8, imm9: i32) -> u32 {
        let bits = u32::from_le_bytes(imm9.to_le_bytes()) & 0x1FF;
        AARCH64_LDUR_BITS
            | (u32::from(size & 3) << 30)
            | (bits << 12)
            | (u32::from(rn & 31) << 5)
            | u32::from(rt & 31)
    }

    fn enc_stur(size: u8, rt: u8, rn: u8, imm9: i32) -> u32 {
        let bits = u32::from_le_bytes(imm9.to_le_bytes()) & 0x1FF;
        AARCH64_STUR_BITS
            | (u32::from(size & 3) << 30)
            | (bits << 12)
            | (u32::from(rn & 31) << 5)
            | u32::from(rt & 31)
    }

    fn enc_brk(imm16: u16) -> u32 {
        AARCH64_BRK_BITS | (u32::from(imm16) << 5)
    }

    fn enc_svc(imm16: u16) -> u32 {
        AARCH64_SVC_BITS | (u32::from(imm16) << 5)
    }

    const SUB_SP_16: u32 = 0xD100_43FF;
    const ADD_SP_16: u32 = 0x9100_43FF;
    const PUSH_X0_X1: u32 = 0xA9BF_07E0;
    const POP_X0_X1: u32 = 0xA8C1_07E0;

    fn metered_prefix_len(policy: SfiVerifyPolicy) -> usize {
        match policy {
            SfiVerifyPolicy::Basic | SfiVerifyPolicy::Uxtw4GiB | SfiVerifyPolicy::AndMaskPht => 0,
            SfiVerifyPolicy::Slh => 2,
            SfiVerifyPolicy::Strict => 3,
        }
    }

    #[test]
    fn framed_blocks_enforce_unscaled_policy_and_reject_sp_rebasing() {
        for policy in POLICIES {
            let prefix = metered_prefix_len(policy);
            let mut charged = [
                AARCH64_BTI_C, AARCH64_MSR_SSBS_0, AARCH64_SB,
                enc_subs_imm(FUEL_REG, FUEL_REG, must_ok(u16::try_from(prefix + 4))),
                enc_b_cond(COND_LO, 5), SUB_SP_16, enc_ldr_imm64(1, SP_REG, 0),
                ADD_SP_16, AARCH64_RET, OUT_OF_FUEL_BRK,
            ];
            if prefix == 2 {
                charged[1] = AARCH64_BTI_C;
            }
            assert!(verify_aarch64_metered_blob(&charged[3 - prefix..], policy).is_ok());
            // The frame makes offsets 0 and 8 valid for ordinary SP accesses.
            // Even there LDUR/STUR must never be admitted as stack operations.
            for size in 0..=3 {
                for rn in [SP_REG, SLICE_BASE_REG, 5] {
                    for offset in [-256, -1, 0, 8, 255] {
                        for word in [enc_ldur(size, 1, rn, offset), enc_stur(size, 1, rn, offset)] {
                            let words = [
                                AARCH64_BTI_C, AARCH64_MSR_SSBS_0, SUB_SP_16, word,
                                ADD_SP_16, AARCH64_RET,
                            ];
                            charged[6] = word;
                            let plain = verify_aarch64_blob(&words, policy);
                            let metered = verify_aarch64_metered_blob(&charged[3 - prefix..], policy);
                            for (result, index) in [(plain, 3), (metered, prefix + 3)] {
                                let expected = if policy != SfiVerifyPolicy::Uxtw4GiB {
                                    Err(SfiVerifyError::UnknownInstruction { index, word })
                                } else if rn != SLICE_BASE_REG {
                                    Err(SfiVerifyError::DisallowedMemoryBase { index, word })
                                } else if offset < 0 {
                                    Err(SfiVerifyError::UnprotectedTenantMemory {
                                        index, word, offset_reg: XZR_REG,
                                    })
                                } else {
                                    Ok(1)
                                };
                                assert!(result.map(|proof| proof.tenant_mem_count()) == expected);
                            }
                        }
                    }
                }
            }
            for update in [0x9100_001F, 0xD100_001F] {
                for access in [enc_ldr_imm64(1, SP_REG, 0), enc_str_imm64(1, SP_REG, 0)] {
                    let words = [AARCH64_BTI_C, AARCH64_MSR_SSBS_0, update, access, AARCH64_RET];
                    assert!(matches!(
                        verify_aarch64_blob(&words, policy),
                        Err(SfiVerifyError::InvalidSpUpdate { index: 2, word }) if word == update
                    ));
                    charged[5] = update;
                    charged[6] = access;
                    assert!(matches!(
                        verify_aarch64_metered_blob(&charged[3 - prefix..], policy),
                        Err(SfiVerifyError::InvalidSpUpdate { index, word })
                            if index == prefix + 2 && word == update
                    ));
                }
            }
        }
    }

    #[test]
    fn charged_backedges_cannot_reenter_a_prologue() {
        let policy = SfiVerifyPolicy::Basic;
        for alloc in [SUB_SP_16, PUSH_X0_X1] {
            let mut words = [
                alloc, enc_subs_imm(FUEL_REG, FUEL_REG, 1), enc_b_cond(COND_LE, 2),
                enc_b(-3), OUT_OF_FUEL_BRK,
            ];
            assert!(verify_aarch64_blob(&words, policy).is_err());
            words[3] = enc_b(-2);
            assert!(verify_aarch64_blob(&words, policy).is_ok());

            let mut charged = [
                enc_subs_imm(FUEL_REG, FUEL_REG, 2), enc_b_cond(COND_LO, 3),
                alloc, enc_b(-3), OUT_OF_FUEL_BRK,
            ];
            assert!(verify_aarch64_metered_blob(&charged, policy).is_err());
            charged[2] = AARCH64_NOP;
            assert!(verify_aarch64_metered_blob(&charged, policy).is_ok());
        }
    }

    #[test]
    fn frame_growth_is_bounded_and_returns_restore_sp_atomically() {
        let policy = SfiVerifyPolicy::Basic;
        // SUB/ADD sp, sp, #16, lsl #12 is exactly the 64 KiB limit.
        let full = [0xD140_43FF, 0x9140_43FF, AARCH64_RET];
        assert!(verify_aarch64_blob(&full, policy).is_ok());
        assert!(matches!(
            verify_aarch64_blob(&[0xD140_47FF, 0x9140_47FF, AARCH64_RET], policy),
            Err(SfiVerifyError::FrameTooLarge { index: 0, .. })
        ));
        assert!(verify_aarch64_blob(&[full[0], SUB_SP_16, ADD_SP_16, full[1], AARCH64_RET], policy).is_err());
        assert!(verify_aarch64_blob(&[ADD_SP_16, AARCH64_RET], policy).is_err());
        assert!(verify_aarch64_blob(&[SUB_SP_16, AARCH64_RET], policy).is_err());
        assert!(verify_aarch64_blob(&[SUB_SP_16, ADD_SP_16], policy).is_err());
        assert!(verify_aarch64_blob(&[SUB_SP_16, ADD_SP_16, enc_b(1), AARCH64_RET], policy).is_err());
        assert!(verify_aarch64_blob(&[enc_b(2), SUB_SP_16, ADD_SP_16, AARCH64_RET], policy).is_err());
        let mut exits = [
            PUSH_X0_X1, SUB_SP_16, enc_b(1), ADD_SP_16, AARCH64_NOP, POP_X0_X1, AARCH64_RET,
        ];
        assert!(verify_aarch64_blob(&exits, policy).is_ok());
        for delta in 2..=4 {
            exits[2] = enc_b(delta);
            assert!(matches!(
                verify_aarch64_blob(&exits, policy),
                Err(SfiVerifyError::BranchIntoGuardInterior { index: 2, .. })
            ));
        }
    }

    #[test]
    fn epilogue_checkpoints_replay_releases_and_reset_after_ret() {
        // Just over one word per bit. The second word of a block must account
        // for the preceding release or RET even when the checkpoint says otherwise.
        let mut words = [AARCH64_NOP; 65_537];
        words[0] = SUB_SP_16;
        words[65_532..].copy_from_slice(&[
            ADD_SP_16, AARCH64_NOP, AARCH64_RET, ADD_SP_16, AARCH64_RET,
        ]);
        for target in [65_532, 65_533, 65_534, 65_535, 65_536] {
            words[1] = enc_b(target - 1);
            let result = verify_aarch64_blob(&words, SfiVerifyPolicy::Basic);
            if target == 65_532 || target == 65_535 {
                assert!(result.is_ok());
            } else {
                assert!(matches!(result, Err(SfiVerifyError::BranchIntoGuardInterior { index: 1, .. })));
            }
        }
    }

    #[test]
    fn stack_bounds_cover_entire_access_at_current_depth() {
        let policy = SfiVerifyPolicy::Basic;
        for (valid, invalid) in [
            (enc_ldr_imm64(1, SP_REG, 1), enc_ldr_imm64(1, SP_REG, 2)),
            (enc_str_imm64(1, SP_REG, 1), enc_str_imm64(1, SP_REG, 2)),
            (0x3940_3FE1, 0x3940_43E1), // LDRB [sp, #15/16]
            (0x3900_3FE1, 0x3900_43E1), // STRB
            (0xA900_07E0, 0xA900_87E0), // STP [sp, #0/8]
            (0xA940_07E0, 0xA940_87E0), // LDP
            (0xA900_07E0, 0xA93F_87E0), // STP [sp, #-8]
            (0xA940_07E0, 0xA97F_87E0), // LDP [sp, #-8]
        ] {
            let good = [SUB_SP_16, valid, ADD_SP_16, AARCH64_RET];
            assert!(verify_aarch64_blob(&good, policy).is_ok());
            let bad = [SUB_SP_16, invalid, ADD_SP_16, AARCH64_RET];
            assert!(matches!(
                verify_aarch64_blob(&bad, policy),
                Err(SfiVerifyError::StackAccessOutOfBounds { index: 1, .. })
            ));
        }
        let load = enc_ldr_imm64(1, SP_REG, 0);
        assert!(verify_aarch64_blob(&[load, AARCH64_RET], policy).is_err());
        assert!(verify_aarch64_blob(&[load, SUB_SP_16, ADD_SP_16, AARCH64_RET], policy).is_err());
        assert!(verify_aarch64_blob(&[SUB_SP_16, ADD_SP_16, load, AARCH64_RET], policy).is_err());
        // Pair writeback of eight bytes cannot justify a sixteen-byte access.
        assert!(verify_aarch64_blob(&[0xA9BF_87E0, 0xA8C0_87E0, AARCH64_RET], policy).is_err());
    }

    #[test]
    fn hostcall_slot_is_bounded_even_with_a_valid_blr() {
        for slot in [64, 65, 4095] {
            let load = enc_ldr_imm64(HOSTCALL_SCRATCH_REG, HOSTCALL_TABLE_REG, slot);
            let words = [load, AARCH64_HOSTCALL_BLR, AARCH64_RET];
            assert!(matches!(
                verify_aarch64_blob(&words, SfiVerifyPolicy::Basic),
                Err(SfiVerifyError::HostcallSlotOutOfBounds { index: 0, word, slot: actual })
                    if word == load && actual == slot
            ));
        }
    }

    const SP0: u64 = 0x40_0000;
    const SLICE: u64 = 0x10_0000;
    const TABLE: u64 = 0x20_0000;

    /// Independent decoder for the forward-only test programs. Memory starts
    /// zeroed except for the read-only table. Record one address per transfer,
    /// including both lanes of a pair, in the order of Lean's memAccessAddrs.
    /// Model the host as immediately returning to the continuation with LR restored.
    struct Reference {
        regs: [u64; 32], // index 31 is SP in address and ADD/SUB operands
        stores: [(u64, u8); 64],
        stored: usize,
        trace: [u64; 32],
        used: usize,
        hostcall: Option<u64>,
    }

    impl Reference {
        fn transfer(&mut self, addr: u64, rt: usize, load: bool, width: usize) {
            self.trace[self.used] = addr;
            self.used += 1;
            let mut bytes = if rt == 31 { [0; 8] } else { self.regs[rt].to_le_bytes() };
            if load {
                bytes = [0; 8];
            }
            for (i, byte) in bytes[..width].iter_mut().enumerate() {
                let a = addr.wrapping_add(must_ok(u64::try_from(i)));
                if load {
                    if (TABLE..TABLE + 512).contains(&a) {
                        let target = 0x80_0000 + (a - TABLE) / 8;
                        *byte = target.to_le_bytes()[must_ok(usize::try_from(a % 8))];
                    } else if let Some((_, value)) = self.stores[..self.stored].iter().rev().find(|s| s.0 == a) {
                        *byte = *value;
                    }
                } else {
                    self.stores[self.stored] = (a, *byte);
                    self.stored += 1;
                }
            }
            if load && rt != 31 {
                self.regs[rt] = u64::from_le_bytes(bytes);
            }
        }

        fn run(words: &[u32], x0: u64, x4: u64) -> Self {
            let mut cpu = Self {
                regs: [0; 32], stores: [(0, 0); 64], stored: 0,
                trace: [0; 32], used: 0, hostcall: None,
            };
            cpu.regs[0] = x0;
            cpu.regs[4] = x4;
            cpu.regs[23] = TABLE;
            cpu.regs[25] = 0xfff;
            cpu.regs[26] = SLICE;
            cpu.regs[31] = SP0;
            let mut pc = 0;
            while pc < words.len() {
                let w = words[pc];
                let rt = usize::from(bits_u8(w, 0, 5));
                let rn = usize::from(bits_u8(w, 5, 5));
                let rm = usize::from(bits_u8(w, 16, 5));
                let base = cpu.regs[rn];
                let imm = u64::from((w >> 10) & 4095);
                let load = w & (1 << 22) != 0;
                if w == AARCH64_RET {
                    return cpu;
                } else if w == AARCH64_HOSTCALL_BLR {
                    cpu.hostcall = Some(cpu.regs[16]);
                } else if w >> 24 == 0xB4 {
                    let delta = must_ok(usize::try_from((w >> 5) & 0x7ffff));
                    assert!((1..0x40000).contains(&delta));
                    if rt == 31 || cpu.regs[rt] == 0 {
                        pc += delta;
                        continue;
                    }
                } else if w & 0xBF80_0000 == 0x9100_0000 {
                    let n = imm << (12 * ((w >> 22) & 1));
                    cpu.regs[rt] = if w >> 30 == 3 { base.wrapping_sub(n) } else { base.wrapping_add(n) };
                } else if w & 0xFFE0_FC00 == 0x8A00_0000 {
                    assert!(rt != 31 && rn != 31 && rm != 31);
                    cpu.regs[rt] = base & cpu.regs[rm];
                } else if matches!(w >> 23, 0x1F2 | 0x72) {
                    let width = if w >> 30 == 3 { 8 } else { 1 };
                    cpu.transfer(base.wrapping_add(imm * width), rt, load, must_ok(usize::try_from(width)));
                } else if w & 0xFFA0_FC00 == 0xF820_6800 {
                    let offset = if rm == 31 { 0 } else { cpu.regs[rm] };
                    cpu.transfer(base.wrapping_add(offset), rt, load, 8);
                } else if matches!(w >> 22, 0x2A6 | 0x2A3 | 0x2A4 | 0x2A5) {
                    let off = i32::from_le_bytes((w << 10).to_le_bytes()) >> 25;
                    let adjusted = base.wrapping_add_signed(i64::from(off) * 8);
                    let addr = if w >> 22 == 0x2A3 { base } else { adjusted };
                    cpu.transfer(addr, rt, load, 8);
                    cpu.transfer(addr.wrapping_add(8), usize::from(bits_u8(w, 10, 5)), load, 8);
                    if w & (1 << 23) != 0 {
                        cpu.regs[rn] = adjusted;
                    }
                } else {
                    panic!("unsupported reference instruction");
                }
                pc += 1;
            }
            panic!("reference execution fell off end");
        }
    }

    #[test]
    fn unverified_sp_redirects_stack_access_to_x0() {
        for access in [enc_ldr_imm64(1, SP_REG, 0), enc_str_imm64(1, SP_REG, 0)] {
            let words = [0x9100_001F, access, AARCH64_RET];
            let cpu = Reference::run(&words, 0xDEAD_0000, 0);
            assert!(cpu.trace[..cpu.used] == [0xDEAD_0000]);
            assert!(verify_aarch64_blob(&words, SfiVerifyPolicy::Basic).is_err());
        }
    }

    #[test]
    fn framed_paths_trace_only_stack_slice_and_table_and_restore_sp() {
        let words = [
            PUSH_X0_X1, SUB_SP_16,
            enc_str_imm64(0, SP_REG, 1), enc_ldr_imm64(1, SP_REG, 1),
            enc_and_reg(2, SLICE_MASK_REG, 1), enc_str_reg64(1, SLICE_BASE_REG, 2),
            enc_ldr_imm64(HOSTCALL_SCRATCH_REG, HOSTCALL_TABLE_REG, 63), AARCH64_HOSTCALL_BLR,
            0xB400_0084, // cbz x4, +4
            ADD_SP_16, POP_X0_X1, AARCH64_RET,
            enc_and_reg(2, 1, SLICE_MASK_REG), enc_ldr_reg64(0, SLICE_BASE_REG, 2),
            0x3900_3FE1, 0x3940_3FE1, // strb/ldrb w1, [sp, #15]
            0xA900_07E0, 0xA940_07E0, // stp/ldp x0, x1, [sp]
            ADD_SP_16, POP_X0_X1, AARCH64_RET,
        ];
        for policy in [SfiVerifyPolicy::Basic, SfiVerifyPolicy::AndMaskPht] {
            assert!(verify_aarch64_blob(&words, policy).is_ok());
        }
        for x4 in [0, 1] {
            let cpu = Reference::run(&words, 0xDEAD_0120, x4);
            assert!(cpu.regs[31] == SP0 && cpu.regs[0] == 0xDEAD_0120);
            assert!(cpu.hostcall == Some(0x80_003F));
            let trace = &cpu.trace[..cpu.used];
            assert!(trace[..6] == [SP0 - 16, SP0 - 8, SP0 - 24, SP0 - 24, SLICE + 0x120, TABLE + 504]);
            assert!(trace[trace.len() - 2..] == [SP0 - 16, SP0 - 8]);
            if x4 == 0 {
                assert!(trace[6..trace.len() - 2] == [
                    SLICE + 0x120, SP0 - 17, SP0 - 17,
                    SP0 - 32, SP0 - 24, SP0 - 32, SP0 - 24,
                ]);
            } else {
                assert!(trace.len() == 8);
            }
            for addr in trace {
                assert!((SP0 - u64::from(constants_gen::MAX_SFI_FRAME_BYTES)..SP0).contains(addr)
                    || (SLICE..SLICE + 4096).contains(addr)
                    || (TABLE..TABLE + 8 * u64::from(constants_gen::HOSTCALL_TABLE_SLOTS)).contains(addr));
            }
        }
    }

    /// Privileged `MSR SPSel, #0` (`0xD500_40BF`) — MUST NEVER be accepted as `MSR SSBS, #0`!
    const MSR_SPSEL_0: u32 = 0xD500_40BF;
    /// Privileged `MRS x0, CNTVCT_EL0` (`0xD53B_E040`) — raw hardware timer read.
    const MRS_CNTVCT_EL0: u32 = 0xD53B_E040;

    /// Builds a valid 17-word Strict SFI blob exercising EVERY verified feature:
    /// entry `BTI c` + `MSR SSBS, #0` + `SB`, SLH-guarded load, mask-guarded store,
    /// verified `x23` hostcall trampoline, fuel-metered loop backedge, `RET`, `BRK`.
    fn build_valid_strict_blob(rng: &mut Rng) -> [u32; 17] {
        // Pick non-reserved working registers from x0..x15.
        let r_dst = u8::try_from(rng.below(8)).unwrap_or(0);
        let r_idx = u8::try_from(8 + rng.below(4)).unwrap_or(8);
        let r_off = u8::try_from(12 + rng.below(4)).unwrap_or(12);
        let hc_slot = u16::try_from(rng.below(64)).unwrap_or(0);
        let fuel_weight = u16::try_from(1 + rng.below(16)).unwrap_or(1);

        [
            AARCH64_BTI_C,                                          // 0: bti c
            AARCH64_MSR_SSBS_0,                                     // 1: msr ssbs, #0
            AARCH64_SB,                                             // 2: sb
            enc_cmp_reg(r_idx, SLICE_LEN_REG),                      // 3: cmp r_idx, x24
            enc_b_cond(COND_HS, 12),                                // 4: b.hs +12 -> 16 (brk)
            enc_csel(r_idx, r_idx, XZR_REG, COND_LO),               // 5: csel r_idx, r_idx, xzr, lo
            AARCH64_CSDB,                                           // 6: csdb
            enc_ldr_reg64(r_dst, SLICE_BASE_REG, r_idx),            // 7: ldr r_dst, [x26, r_idx]
            enc_and_reg(r_off, r_dst, SLICE_MASK_REG),              // 8: and r_off, r_dst, x25
            enc_str_reg64(r_dst, SLICE_BASE_REG, r_off),            // 9: str r_dst, [x26, r_off]
            enc_ldr_imm64(HOSTCALL_SCRATCH_REG, HOSTCALL_TABLE_REG, hc_slot), // 10: ldr x16, [x23, #slot*8]
            AARCH64_HOSTCALL_BLR,                                   // 11: blr x16
            enc_subs_imm(FUEL_REG, FUEL_REG, fuel_weight),          // 12: subs x27, x27, #w
            enc_b_cond(COND_LE, 3),                                 // 13: b.le +3 -> 16 (brk)
            enc_b_cond(0b0001 /* NE */, -11),                       // 14: b.ne -11 -> 3 (loop head)
            AARCH64_RET,                                            // 15: ret x30
            enc_brk(0xFE12),                                        // 16: brk #0xfe12
        ]
    }

    #[test]
    fn instruction_meter_accepts_a_charged_loop_and_rejects_an_uncharged_loop() {
        let loop_words = [
            enc_subs_imm(FUEL_REG, FUEL_REG, 1),
            enc_b_cond(COND_LO, 2),
            enc_b(-2),
            OUT_OF_FUEL_BRK,
        ];
        let policy = SfiVerifyPolicy::Basic;
        assert!(verify_aarch64_metered_blob(&loop_words, policy)
            .is_ok_and(|proof| proof.is_instruction_metered() && proof.fuel_check_count() == 1));
        assert!(matches!(
            verify_aarch64_metered_blob(&[enc_b(0)], policy),
            Err(SfiVerifyError::MissingFuelCharge { index: 0, .. })
        ));
    }

    #[test]
    fn instruction_meter_property_checks_cost_tampering_and_backedge_targets() {
        let policy = SfiVerifyPolicy::Basic;
        for payload_len in 1usize..=256 {
            let mut words = [AARCH64_NOP; 259];
            let words = &mut words[..payload_len + 3];
            let backedge = payload_len + 1;
            let cost = must_ok(u16::try_from(payload_len));
            words[0] = enc_subs_imm(FUEL_REG, FUEL_REG, cost);
            words[1] = enc_b_cond(COND_LO, i32::from(cost) + 1);
            words[backedge] = enc_b(-i32::from(cost) - 1);
            words[backedge + 1] = OUT_OF_FUEL_BRK;
            assert!(verify_aarch64_metered_blob(words, policy).is_ok());
            words[0] = enc_subs_imm(FUEL_REG, FUEL_REG, cost + 1);
            assert!(matches!(
                verify_aarch64_metered_blob(words, policy),
                Err(SfiVerifyError::WrongFuelCharge { .. })
            ));
            words[0] = enc_add_imm(FUEL_REG, FUEL_REG, cost);
            assert!(matches!(
                verify_aarch64_metered_blob(words, policy),
                Err(SfiVerifyError::UncheckedFuelRegWrite { .. })
            ));
            words[0] = enc_subs_imm(FUEL_REG, FUEL_REG, cost);
            words[backedge] = enc_b(1 - i32::from(cost));
            assert!(matches!(
                verify_aarch64_metered_blob(words, policy),
                Err(SfiVerifyError::BranchIntoMeteredPayload { .. })
            ));
        }
    }

    #[test]
    fn lean_witnesses_accept_and_match_constants() {
        // Exact mirror of `tenantVerifiedLoop` in `BinaryVerifier.lean`:
        let lean_loop: [u32; 14] = [
            AARCH64_BTI_C,
            AARCH64_MSR_SSBS_0,
            enc_cmp_reg(1, SLICE_LEN_REG),
            enc_b_cond(COND_HS, 10),
            enc_csel(1, 1, XZR_REG, COND_LO),
            AARCH64_CSDB,
            enc_ldr_reg64(0, SLICE_BASE_REG, 1),
            enc_and_reg(2, 0, SLICE_MASK_REG),
            enc_str_reg64(0, SLICE_BASE_REG, 2),
            enc_subs_imm(FUEL_REG, FUEL_REG, 1),
            enc_b_cond(COND_LE, 3),
            enc_b_cond(0b0001, -9),
            AARCH64_RET,
            enc_brk(0x0BAD),
        ];
        let proof = match verify_aarch64_blob(&lean_loop, SfiVerifyPolicy::Strict) {
            Ok(p) => p,
            Err(_) => panic!("Lean tenantVerifiedLoop rejected"),
        };
        assert!(proof.len() == 14);
        assert!(proof.policy() == SfiVerifyPolicy::Strict);
        assert!(proof.hostcall_count() == 0);
        assert!(proof.fuel_check_count() == 1);
        assert!(proof.tenant_mem_count() == 2);

        // Exact mirror of `tenantVerifiedHostcall` in `BinaryVerifier.lean`:
        let lean_hc: [u32; 7] = [
            AARCH64_BTI_C,
            AARCH64_MSR_SSBS_0,
            AARCH64_SB,
            enc_ldr_imm64(HOSTCALL_SCRATCH_REG, HOSTCALL_TABLE_REG, 1),
            AARCH64_HOSTCALL_BLR,
            AARCH64_MSR_SSBS_1,
            AARCH64_RET,
        ];
        let hc_proof = match verify_aarch64_blob(&lean_hc, SfiVerifyPolicy::Strict) {
            Ok(p) => p,
            Err(_) => panic!("Lean tenantVerifiedHostcall rejected"),
        };
        assert!(hc_proof.hostcall_count() == 1);
        assert!(hc_proof.fuel_check_count() == 0);
        assert!(hc_proof.tenant_mem_count() == 0);
    }

    /// The invariant (proved: tools/lean/BlazeAarch64/BinaryVerifier.lean): `verifyAarch64Blob_sound` —
    /// across 256 deterministic seeds, valid SFI blobs pass under all policies, and EVERY SINGLE
    /// adversarial mutation (SVC, MRS, MSR SPSel, unmasked LDR/STR, unguarded BLR, BR, BL, non-LR RET,
    /// missing BTI c, missing MSR SSBS #0, missing CSDB, guard-interior branch, unmetered loop,
    /// pinned ABI reg clobber, unchecked x27 write) is rejected loudly with the exact typed error!
    #[test]
    fn adversarial_dst_256_seeds_rejects_100_percent_of_attacks() {
        let mut total_attacks_checked: u32 = 0;

        for seed in 0u64..256u64 {
            let mut rng = Rng::new(seed);
            let base = build_valid_strict_blob(&mut rng);

            // Baseline must pass under Basic, Slh, and Strict.
            assert!(verify_aarch64_blob(&base, SfiVerifyPolicy::Basic).is_ok());
            assert!(verify_aarch64_blob(&base, SfiVerifyPolicy::Slh).is_ok());
            let proof = match verify_aarch64_blob(&base, SfiVerifyPolicy::Strict) {
                Ok(p) => p,
                Err(_) => panic!("seed failed baseline Strict verify"),
            };
            assert!(proof.hostcall_count() == 1);
            assert!(proof.fuel_check_count() == 1);
            assert!(proof.tenant_mem_count() == 2);

            // Attack 1: Inject random `SVC #imm16` at neutral slot 2 (exact error) and random slot 2..16.
            {
                let svc_imm = bits_u16(rng.next_u32(), 0, 16);
                let svc_word = enc_svc(svc_imm);
                let mut mutated_neutral = base;
                mutated_neutral[2] = svc_word;
                let res_neutral = verify_aarch64_blob(&mutated_neutral, SfiVerifyPolicy::Strict);
                assert!(matches!(
                    res_neutral,
                    Err(SfiVerifyError::ForbiddenSvc { index: 2, word }) if word == svc_word
                ));
                let mut mutated_rand = base;
                let pos = 2 + rng.below(14);
                mutated_rand[pos] = svc_word;
                assert!(verify_aarch64_blob(&mutated_rand, SfiVerifyPolicy::Strict).is_err());
                total_attacks_checked += 2;
            }

            // Attack 2: Inject `MRS` (`CNTVCT_EL0` or random sysreg) at neutral slot 2 and random slot 2..16.
            {
                let mrs_word = if seed % 2 == 0 {
                    MRS_CNTVCT_EL0 | u32::from(u8::try_from(rng.below(16)).unwrap_or(0))
                } else {
                    AARCH64_MRS_BITS | (rng.next_u32() & 0x000F_FFFF)
                };
                let mut mutated_neutral = base;
                mutated_neutral[2] = mrs_word;
                let res_neutral = verify_aarch64_blob(&mutated_neutral, SfiVerifyPolicy::Strict);
                assert!(matches!(
                    res_neutral,
                    Err(SfiVerifyError::ForbiddenMrs { index: 2, word }) if word == mrs_word
                ));
                let mut mutated_rand = base;
                let pos = 2 + rng.below(14);
                mutated_rand[pos] = mrs_word;
                assert!(verify_aarch64_blob(&mutated_rand, SfiVerifyPolicy::Strict).is_err());
                total_attacks_checked += 2;
            }

            // Attack 3: Corrupt entry word 1 (`MSR SSBS, #0`) into privileged `MSR SPSel, #0` (`0xD500_40BF`).
            {
                let mut mutated = base;
                mutated[1] = MSR_SPSEL_0;
                assert!(matches!(
                    verify_aarch64_blob(&mutated, SfiVerifyPolicy::Strict),
                    Err(SfiVerifyError::MissingEntryMsrSsbs0 { word: MSR_SPSEL_0 })
                ));
                // Even under Basic, `MSR SPSel, #0` is rejected as UnknownInstruction!
                assert!(matches!(
                    verify_aarch64_blob(&mutated, SfiVerifyPolicy::Basic),
                    Err(SfiVerifyError::UnknownInstruction { index: 1, word: MSR_SPSEL_0 })
                ));
                total_attacks_checked += 2;
            }

            // Attack 4: Missing entry `BTI c` under Slh and Strict.
            {
                let mut mutated = base;
                mutated[0] = AARCH64_NOP;
                assert!(matches!(
                    verify_aarch64_blob(&mutated, SfiVerifyPolicy::Slh),
                    Err(SfiVerifyError::MissingEntryBtiC { word: AARCH64_NOP })
                ));
                assert!(matches!(
                    verify_aarch64_blob(&mutated, SfiVerifyPolicy::Strict),
                    Err(SfiVerifyError::MissingEntryBtiC { word: AARCH64_NOP })
                ));
                total_attacks_checked += 2;
            }

            // Attack 5: Remove `CSDB` inside the 4-word SLH guard (replace word 6 with `NOP`).
            {
                let mut mutated = base;
                mutated[6] = AARCH64_NOP;
                assert!(matches!(
                    verify_aarch64_blob(&mutated, SfiVerifyPolicy::Strict),
                    Err(SfiVerifyError::UnprotectedTenantMemory { index: 7, .. })
                ));
                total_attacks_checked += 1;
            }

            // Attack 6: Remove mask `and r_off, _, x25` before `str [x26, r_off]` (replace word 8 with `NOP`).
            {
                let mut mutated = base;
                mutated[8] = AARCH64_NOP;
                assert!(matches!(
                    verify_aarch64_blob(&mutated, SfiVerifyPolicy::Strict),
                    Err(SfiVerifyError::UnprotectedTenantMemory { index: 9, .. })
                ));
                total_attacks_checked += 1;
            }

            // Attack 7: Unmasked raw base `ldr`/`str` using non-SP/non-x26 base register.
            {
                let mut mutated = base;
                let bad_base = u8::try_from(rng.below(16)).unwrap_or(0);
                mutated[2] = if seed % 2 == 0 {
                    enc_ldr_imm64(0, bad_base, 0)
                } else {
                    enc_str_imm64(0, bad_base, 0)
                };
                assert!(matches!(
                    verify_aarch64_blob(&mutated, SfiVerifyPolicy::Strict),
                    Err(SfiVerifyError::DisallowedMemoryBase { index: 2, .. })
                ));
                total_attacks_checked += 1;
            }

            // Attack 8: Unguarded `BLR` (corrupt preceding `ldr x16, [x23, #slot]` to `NOP`, or change `blr` reg).
            {
                let mut mutated = base;
                mutated[10] = AARCH64_NOP;
                assert!(matches!(
                    verify_aarch64_blob(&mutated, SfiVerifyPolicy::Strict),
                    Err(SfiVerifyError::UnverifiedHostcallTrampoline { index: 11, .. })
                ));

                let mut wrong_reg = base;
                let bad_reg = u8::try_from(rng.below(15)).unwrap_or(0);
                wrong_reg[11] = enc_blr(bad_reg);
                assert!(verify_aarch64_blob(&wrong_reg, SfiVerifyPolicy::Strict).is_err());

                let mut wrong_base = base;
                wrong_base[10] = enc_ldr_imm64(HOSTCALL_SCRATCH_REG, SP_REG, 0);
                assert!(matches!(
                    verify_aarch64_blob(&wrong_base, SfiVerifyPolicy::Strict),
                    Err(SfiVerifyError::StackAccessOutOfBounds { index: 10, .. })
                ));
                total_attacks_checked += 3;
            }

            // Attack 9: Arbitrary `BR`, `BL`, or non-`LR` `RET`.
            {
                let mut m_br = base;
                m_br[2] = enc_br(u8::try_from(rng.below(16)).unwrap_or(0));
                assert!(matches!(
                    verify_aarch64_blob(&m_br, SfiVerifyPolicy::Strict),
                    Err(SfiVerifyError::ForbiddenIndirectTransfer { index: 2, .. })
                ));

                let mut m_bl = base;
                m_bl[2] = enc_bl(1);
                assert!(matches!(
                    verify_aarch64_blob(&m_bl, SfiVerifyPolicy::Strict),
                    Err(SfiVerifyError::ForbiddenIndirectTransfer { index: 2, .. })
                ));

                let mut m_ret = base;
                let bad_lr = u8::try_from(rng.below(29)).unwrap_or(0);
                m_ret[15] = enc_ret(bad_lr);
                assert!(matches!(
                    verify_aarch64_blob(&m_ret, SfiVerifyPolicy::Strict),
                    Err(SfiVerifyError::ForbiddenIndirectTransfer { index: 15, .. })
                ));
                total_attacks_checked += 3;
            }

            // Attack 10: Branch jumping directly into a guard interior (`ldr [x26, r_idx]` at 7, `blr x16` at 11, `b.le` at 13, backedge at 14).
            {
                let interior_targets: [usize; 4] = [7, 11, 13, 14];
                let tgt = interior_targets[rng.below(interior_targets.len())];
                let mut mutated = base;
                let delta = i32::try_from(tgt).unwrap_or(7) - 2;
                mutated[2] = enc_b(delta);
                assert!(matches!(
                    verify_aarch64_blob(&mutated, SfiVerifyPolicy::Strict),
                    Err(SfiVerifyError::BranchIntoGuardInterior { index: 2, target, .. }) if target == tgt
                ));
                total_attacks_checked += 1;
            }

            // Attack 11: Unmetered backward branch (corrupt `subs x27` at 12 or `b.le` at 13).
            {
                let mut mutated = base;
                mutated[12] = AARCH64_NOP;
                assert!(matches!(
                    verify_aarch64_blob(&mutated, SfiVerifyPolicy::Strict),
                    Err(SfiVerifyError::UnmeteredBackwardBranch { index: 14, .. })
                ));
                total_attacks_checked += 1;
            }

            // Attack 12: Clobber any pinned ABI register (`x23, x24, x25, x26, x30`) or unchecked write to `x27`.
            {
                let pinned_regs: [u8; 5] = [
                    HOSTCALL_TABLE_REG,
                    SLICE_LEN_REG,
                    SLICE_MASK_REG,
                    SLICE_BASE_REG,
                    LR_REG,
                ];
                let target_reg = pinned_regs[rng.below(pinned_regs.len())];
                let mut mutated = base;
                mutated[2] = enc_add_imm(target_reg, 0, 1);
                assert!(matches!(
                    verify_aarch64_blob(&mutated, SfiVerifyPolicy::Strict),
                    Err(SfiVerifyError::PinnedAbiRegModified { index: 2, reg, .. }) if reg == target_reg
                ));

                let mut m_fuel = base;
                m_fuel[2] = enc_add_imm(FUEL_REG, FUEL_REG, 1);
                assert!(matches!(
                    verify_aarch64_blob(&m_fuel, SfiVerifyPolicy::Strict),
                    Err(SfiVerifyError::UncheckedFuelRegWrite { index: 2, .. })
                ));
                total_attacks_checked += 2;
            }
        }

        // 256 seeds * 21 attack mutations = 5,376 adversarial tests, 100% rejected.
        assert!(total_attacks_checked == 256 * 21);
    }

    #[test]
    fn the_oracle_catches_empty_and_out_of_bounds_blobs() {
        assert!(matches!(
            verify_aarch64_blob(&[], SfiVerifyPolicy::Basic),
            Err(SfiVerifyError::EmptyBlob)
        ));
        let oob = [enc_b(5)];
        assert!(matches!(
            verify_aarch64_blob(&oob, SfiVerifyPolicy::Basic),
            Err(SfiVerifyError::BranchOutOfBounds { index: 0, target: 5, .. })
        ));
    }

    #[test]
    fn forbidden_words_in_plain_and_charged_blocks() {
        for policy in POLICIES {
            let prefix = metered_prefix_len(policy);
            let cost = match policy {
                SfiVerifyPolicy::Basic | SfiVerifyPolicy::Uxtw4GiB | SfiVerifyPolicy::AndMaskPht => 3,
                SfiVerifyPolicy::Slh => 5,
                SfiVerifyPolicy::Strict => 6,
            };
            let mut charged = [
                AARCH64_BTI_C, AARCH64_MSR_SSBS_0, AARCH64_SB,
                enc_subs_imm(FUEL_REG, FUEL_REG, cost),
                enc_b_cond(COND_LO, 4), AARCH64_NOP, AARCH64_NOP, AARCH64_RET, OUT_OF_FUEL_BRK,
            ];
            if prefix == 2 {
                charged[1] = AARCH64_BTI_C;
            }
            assert!(verify_aarch64_metered_blob(&charged[3 - prefix..], policy).is_ok());
            for word in [
                enc_svc(0), 0xd400_0002, 0xd400_0003, // SVC, HVC, SMC
                enc_brk(0), 0xd440_0000, 0xd69f_03e0, // BRK, HLT, ERET
                0xd51b_4200, 0xd53b_4200, 0xd508_0000, // MSR, MRS, SYS
                AARCH64_MSR_SSBS_0, AARCH64_MSR_SSBS_1,
                enc_br(0), enc_bl(1), enc_ret(0), enc_blr(HOSTCALL_SCRATCH_REG),
                enc_ldr_reg64(0, SLICE_BASE_REG, 1), enc_str_reg64(0, SLICE_BASE_REG, 1),
                0xf840_8fe0, 0xf800_87e0, 0xc85f_7c00, 0xf820_0001, // writeback, LDXR, LDADD
                0x3dc0_0000, 0xfd00_0000, 0x4c40_7000, // vector, FP, LD1
                enc_add_imm(SP_REG, 0, 0), enc_b(0x01ff_ffff), enc_b(-0x0200_0000),
            ] {
                let plain = [AARCH64_BTI_C, AARCH64_MSR_SSBS_0, word, AARCH64_NOP, AARCH64_RET];
                assert!(verify_aarch64_blob(&plain, policy).is_err(), "{word:08x}");
                charged[5] = word;
                assert!(verify_aarch64_metered_blob(&charged[3 - prefix..], policy).is_err(), "{word:08x}");
            }
        }
    }

    #[test]
    fn zero_breakpoint_requires_a_guard_destination() {
        // A fuel target can use the launcher's zero immediate. An identical
        // instruction elsewhere has no associated guard.
        let mut words = [
            enc_subs_imm(FUEL_REG, FUEL_REG, 1), enc_b_cond(COND_LE, 2),
            enc_b(-2), enc_brk(0), AARCH64_NOP,
        ];
        assert!(verify_aarch64_blob(&words, SfiVerifyPolicy::Basic).is_ok());
        words[4] = enc_brk(0);
        assert!(matches!(verify_aarch64_blob(&words, SfiVerifyPolicy::Basic),
            Err(SfiVerifyError::UnknownInstruction { index: 4, .. })));
    }

    #[test]
    fn strict_barrier_follows_frame_release() {
        let strict_exit = [
            AARCH64_BTI_C, AARCH64_MSR_SSBS_0, AARCH64_SB, SUB_SP_16, ADD_SP_16,
            AARCH64_MSR_SSBS_1, AARCH64_SB, AARCH64_RET,
        ];
        assert!(verify_aarch64_blob(&strict_exit, SfiVerifyPolicy::Strict).is_ok());
    }

    #[test]
    fn compiler_traps_terminate_plain_and_charged_payloads() {
        let policy = SfiVerifyPolicy::Basic;
        for trap in [enc_brk(0xff00), enc_brk(0xff01), enc_brk(0xff02)] {
            assert!(verify_aarch64_blob(&[trap], policy).is_ok());
            let charged = [
                enc_subs_imm(FUEL_REG, FUEL_REG, 1), enc_b_cond(COND_LO, 2),
                trap, OUT_OF_FUEL_BRK,
            ];
            assert!(verify_aarch64_metered_blob(&charged, policy).is_ok());
            for terminal in [AARCH64_RET, enc_b(-2), enc_brk(0xff00)] {
                let stray = [
                    enc_subs_imm(FUEL_REG, FUEL_REG, 1), enc_b_cond(COND_LO, 3),
                    terminal, trap, OUT_OF_FUEL_BRK,
                ];
                assert!(verify_aarch64_metered_blob(&stray, policy).is_err());
            }
        }
        let bounds = [
            enc_subs_imm(FUEL_REG, FUEL_REG, 6), enc_b_cond(COND_LO, 8),
            enc_cmp_reg(1, SLICE_LEN_REG), enc_b_cond(COND_HS, 5),
            enc_csel(1, 1, XZR_REG, COND_LO), AARCH64_CSDB,
            enc_ldr_reg64(0, SLICE_BASE_REG, 1), AARCH64_RET, enc_brk(0xff02), OUT_OF_FUEL_BRK,
        ];
        assert!(verify_aarch64_metered_blob(&bounds, policy).is_ok());
    }

    #[test]
    fn pair_destinations_and_zero_register_aliases() {
        for reg in [18u8, 23, 24, 25, 26, 27, 30] {
            for field in [0, 10] {
                for base in [0xa940_03e0u32, 0xa8c1_03e0] {
                    let word = base | (u32::from(reg) << field);
                    let release = if base == 0xa940_03e0 { ADD_SP_16 } else { AARCH64_NOP };
                    let words = [SUB_SP_16, word, release, AARCH64_RET];
                    let error = verify_aarch64_blob(&words, SfiVerifyPolicy::Basic).err();
                    assert!(matches!(error, Some(SfiVerifyError::PinnedAbiRegModified { reg: r, .. }) if r == reg)
                        || (reg == FUEL_REG && matches!(error, Some(SfiVerifyError::UncheckedFuelRegWrite { .. }))));
                }
            }
        }
        let duplicate = [SUB_SP_16, 0xa940_03e0, ADD_SP_16, AARCH64_RET];
        assert!(verify_aarch64_blob(&duplicate, SfiVerifyPolicy::Basic).is_err());
        for word in [0xb100_041f, 0xf100_041f, 0x8b00_001f, 0xcb00_001f] {
            assert!(verify_aarch64_blob(&[word, AARCH64_RET], SfiVerifyPolicy::Basic).is_ok());
        }
        assert!(branch_target(1, i64::MAX).is_none());
    }

    #[test]
    fn slh_hostcall_and_fuel_interiors_reject_direct_entry() {
        let mut words = build_valid_strict_blob(&mut Rng::new(1));
        for target in [4, 5, 6, 7, 9, 11, 13, 14] {
            words[2] = enc_b(target - 2);
            assert!(matches!(verify_aarch64_blob(&words, SfiVerifyPolicy::Strict),
                Err(SfiVerifyError::BranchIntoGuardInterior { index: 2, target: t, .. })
                    if i32::try_from(t) == Ok(target)));
        }
    }

    #[test]
    fn decoder_rejects_unsupported_addressing_and_branch_forms() {
        for word in [
            0x5800_0020, // LDR literal
            0xF840_8FE0, 0xF800_87E0, // single pre/post-index
            0xA9C1_07E0, 0xA881_07E0, // LDP pre-index, STP post-index
            0xB940_03E0, 0x7900_03E0, // word load, halfword store
            0x8B01_0400, 0x8A19_0400, // ADD and AND with LSL #1
            0x3400_0020, 0x3500_0020, // 32-bit CBZ and CBNZ
            0x3600_0020, 0x3700_0020, // TBZ and TBNZ
        ] {
            assert!(decode(word).is_none());
            assert!(matches!(
                verify_aarch64_blob(&[word, AARCH64_RET], SfiVerifyPolicy::Basic),
                Err(SfiVerifyError::UnknownInstruction { index: 0, word: w }) if w == word
            ));
        }
        for word in [0xB400_0020, 0xB500_0020] {
            assert!(verify_aarch64_blob(&[word, AARCH64_RET], SfiVerifyPolicy::Basic).is_ok());
        }
    }

    #[test]
    fn metered_hostcall_resumes_at_a_new_charge() {
        // verifyMeteredAarch64Blob's hostcall example.
        let mut words = [
            enc_subs_imm(FUEL_REG, FUEL_REG, 2), enc_b_cond(COND_LO, 6),
            enc_ldr_imm64(HOSTCALL_SCRATCH_REG, HOSTCALL_TABLE_REG, 0), AARCH64_HOSTCALL_BLR,
            enc_subs_imm(FUEL_REG, FUEL_REG, 1), enc_b_cond(COND_LO, 2),
            AARCH64_RET, OUT_OF_FUEL_BRK,
        ];
        assert!(verify_aarch64_metered_blob(&words, SfiVerifyPolicy::Basic)
            .is_ok_and(|proof| proof.hostcall_count() == 1 && proof.fuel_check_count() == 2));
        words[4] = AARCH64_NOP;
        assert!(matches!(
            verify_aarch64_metered_blob(&words, SfiVerifyPolicy::Basic),
            Err(SfiVerifyError::MissingFuelCharge { index: 4, .. })
        ));
    }

    #[test]
    fn uxtw_4gib_accepts_zero_instruction_register_offset_and_ldur_all_widths() {
        // Minimal 0-extra-mask `ldr`/`str [x26, w0, uxtw]` (64-bit) + `ret`:
        let minimal = [
            enc_ldr_reg_ext(3, 1, SLICE_BASE_REG, 0, EXT_OPT_UXTW, false), // ldr x1, [x26, w0, uxtw]
            enc_str_reg_ext(3, 1, SLICE_BASE_REG, 2, EXT_OPT_UXTW, false), // str x1, [x26, w2, uxtw]
            AARCH64_RET,
        ];
        assert!(minimal[0] == 0xF860_4B41);
        assert!(minimal[1] == 0xF822_4B41);
        let proof = match verify_aarch64_blob(&minimal, SfiVerifyPolicy::Uxtw4GiB) {
            Ok(p) => p,
            Err(_) => panic!("valid Uxtw4GiB ldr/str rejected"),
        };
        assert!(proof.policy() == SfiVerifyPolicy::Uxtw4GiB);
        assert!(proof.tenant_mem_count() == 2);

        // All four widths (`ldrb`/`strb`, `ldrh`/`strh`, `ldr w`/`str w`, `ldr x`/`str x`) +
        // non-negative `ldur`/`stur [x26, #imm9]` + fuel-metered loop jumping straight to `ldr uxtw`:
        let all_widths = [
            enc_ldr_reg_ext(0, 1, SLICE_BASE_REG, 0, EXT_OPT_UXTW, false), // 0: ldrb w1, [x26, w0, uxtw]
            enc_str_reg_ext(0, 1, SLICE_BASE_REG, 0, EXT_OPT_UXTW, false), // 1: strb w1, [x26, w0, uxtw]
            enc_ldr_reg_ext(1, 2, SLICE_BASE_REG, 0, EXT_OPT_UXTW, false), // 2: ldrh w2, [x26, w0, uxtw]
            enc_str_reg_ext(1, 2, SLICE_BASE_REG, 0, EXT_OPT_UXTW, false), // 3: strh w2, [x26, w0, uxtw]
            enc_ldr_reg_ext(2, 3, SLICE_BASE_REG, 0, EXT_OPT_UXTW, false), // 4: ldr w3, [x26, w0, uxtw]
            enc_str_reg_ext(2, 3, SLICE_BASE_REG, 0, EXT_OPT_UXTW, false), // 5: str w3, [x26, w0, uxtw]
            enc_ldr_reg_ext(3, 4, SLICE_BASE_REG, 0, EXT_OPT_UXTW, false), // 6: ldr x4, [x26, w0, uxtw]
            enc_str_reg_ext(3, 4, SLICE_BASE_REG, 0, EXT_OPT_UXTW, false), // 7: str x4, [x26, w0, uxtw]
            enc_ldur(3, 5, SLICE_BASE_REG, 16),
            enc_stur(3, 5, SLICE_BASE_REG, 24),
            enc_subs_imm(FUEL_REG, FUEL_REG, 1),                           // 10: subs x27, x27, #1
            enc_b_cond(COND_LE, 3),                                        // 11: b.le +3 -> 14 (brk)
            enc_b_cond(0b0001 /* NE */, -12),                              // 12: b.ne -12 -> 0 (ldr uxtw)
            AARCH64_RET,                                                   // 13: ret x30
            enc_brk(0xFE12),                                               // 14: brk #0xfe12
        ];
        let full_proof = match verify_aarch64_blob(&all_widths, SfiVerifyPolicy::Uxtw4GiB) {
            Ok(p) => p,
            Err(_) => panic!("valid all-width Uxtw4GiB loop rejected"),
        };
        assert!(full_proof.tenant_mem_count() == 10);
        assert!(full_proof.fuel_check_count() == 1);
    }

    #[test]
    fn register_offset_width_extension_and_scale_follow_policy() {
        let mask = enc_and_reg(0, 0, SLICE_MASK_REG);
        for policy in POLICIES {
            let prefix = metered_prefix_len(policy);
            let mut charged = [
                AARCH64_BTI_C, AARCH64_MSR_SSBS_0, AARCH64_SB,
                enc_subs_imm(FUEL_REG, FUEL_REG, must_ok(u16::try_from(prefix + 3))),
                enc_b_cond(COND_LO, 4), mask, AARCH64_NOP, AARCH64_RET, OUT_OF_FUEL_BRK,
            ];
            if prefix == 2 {
                charged[1] = AARCH64_BTI_C;
            }
            for size in 0..=3 {
                for option in 0..=7 {
                    for scaled in [false, true] {
                        let accepted = !scaled && match policy {
                            SfiVerifyPolicy::Basic | SfiVerifyPolicy::Slh | SfiVerifyPolicy::Strict => {
                                size == 3 && option == EXT_OPT_LSL
                            }
                            SfiVerifyPolicy::AndMaskPht => option == EXT_OPT_LSL,
                            SfiVerifyPolicy::Uxtw4GiB => option == EXT_OPT_UXTW,
                        };
                        for word in [
                            enc_ldr_reg_ext(size, 1, SLICE_BASE_REG, 0, option, scaled),
                            enc_str_reg_ext(size, 1, SLICE_BASE_REG, 0, option, scaled),
                        ] {
                            let words = [AARCH64_BTI_C, AARCH64_MSR_SSBS_0, mask, word, AARCH64_RET];
                            charged[6] = word;
                            let plain = verify_aarch64_blob(&words, policy);
                            let metered = verify_aarch64_metered_blob(&charged[3 - prefix..], policy);
                            for (result, index) in [(plain, 3), (metered, prefix + 3)] {
                                let expected = if accepted {
                                    Ok(1)
                                } else {
                                    Err(SfiVerifyError::InvalidUxtwExtension {
                                        index, word, option, scaled,
                                    })
                                };
                                assert!(result.map(|proof| proof.tenant_mem_count()) == expected);
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn mask_is_required_and_cannot_be_skipped_at_any_width() {
        let policy = SfiVerifyPolicy::AndMaskPht;
        let mask = enc_and_reg(0, 1, SLICE_MASK_REG);
        for size in 0..=3 {
            for word in [
                enc_ldr_reg_ext(size, 1, SLICE_BASE_REG, 0, EXT_OPT_LSL, false),
                enc_str_reg_ext(size, 1, SLICE_BASE_REG, 0, EXT_OPT_LSL, false),
            ] {
                let unmasked = [mask, AARCH64_NOP, word, AARCH64_RET];
                assert!(verify_aarch64_blob(&unmasked, policy).err()
                    == Some(SfiVerifyError::UnprotectedTenantMemory { index: 2, word, offset_reg: 0 }));
                let bypass = [enc_b(2), mask, word, AARCH64_RET];
                assert!(verify_aarch64_blob(&bypass, policy).err()
                    == Some(SfiVerifyError::BranchIntoGuardInterior {
                        index: 0, word: bypass[0], target: 2,
                    }));
                assert!(verify_aarch64_blob(&[enc_b(1), mask, word, AARCH64_RET], policy).is_ok());
            }
        }
    }

    #[test]
    fn tenant_extensions_check_bases_offsets_and_load_destinations() {
        for (policy, option) in [
            (SfiVerifyPolicy::Uxtw4GiB, EXT_OPT_UXTW),
            (SfiVerifyPolicy::AndMaskPht, EXT_OPT_LSL),
        ] {
            for size in 0..=3 {
                for rn in [5, SP_REG] {
                    for word in [
                        enc_ldr_reg_ext(size, 1, rn, 0, option, false),
                        enc_str_reg_ext(size, 1, rn, 0, option, false),
                    ] {
                        assert!(verify_aarch64_blob(&[word, AARCH64_RET], policy).err()
                            == Some(SfiVerifyError::DisallowedMemoryBase { index: 0, word }));
                    }
                }
                for reg in [23, 24, 25, 26, 27, 30, XZR_REG] {
                    for word in [
                        enc_ldr_reg_ext(size, 1, SLICE_BASE_REG, reg, option, false),
                        enc_str_reg_ext(size, 1, SLICE_BASE_REG, reg, option, false),
                    ] {
                        let words = [word, AARCH64_RET];
                        let result = verify_aarch64_blob(&words, policy);
                        if reg == XZR_REG && option == EXT_OPT_UXTW {
                            assert!(result.is_ok());
                        } else {
                            assert!(result.err() == Some(SfiVerifyError::UnprotectedTenantMemory {
                                index: 0, word, offset_reg: reg,
                            }));
                        }
                    }
                    if reg != XZR_REG {
                        let mask = enc_and_reg(0, 0, SLICE_MASK_REG);
                        let load = enc_ldr_reg_ext(size, reg, SLICE_BASE_REG, 0, option, false);
                        let check = |word| {
                            let expected = if reg == FUEL_REG {
                                SfiVerifyError::UncheckedFuelRegWrite { index: 1, word }
                            } else {
                                SfiVerifyError::PinnedAbiRegModified { index: 1, word, reg }
                            };
                            assert!(verify_aarch64_blob(&[mask, word, AARCH64_RET], policy).err()
                                == Some(expected));
                        };
                        check(load);
                        if option == EXT_OPT_UXTW {
                            check(enc_ldur(size, reg, SLICE_BASE_REG, 0));
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn and_mask_pht_accepts_monocle_mask_and_rejects_unmasked_or_pinned_clobber() {
        // 1. Valid Monocle ASIA CCS '25 sequence: `and x0, x0, x25; ldr x1, [x26, x0]; ret` (no SLH!).
        let valid_load = [
            enc_and_reg(0, 0, SLICE_MASK_REG),
            enc_ldr_reg64(1, SLICE_BASE_REG, 0),
            AARCH64_RET,
        ];
        let proof = match verify_aarch64_blob(&valid_load, SfiVerifyPolicy::AndMaskPht) {
            Ok(p) => p,
            Err(_) => panic!("valid AndMaskPht load rejected"),
        };
        assert!(proof.policy() == SfiVerifyPolicy::AndMaskPht);
        assert!(proof.tenant_mem_count() == 1);

        // 2. Store + load with commutative `and rm, x25, rn`:
        let valid_store_and_load = [
            enc_and_reg(2, 3, SLICE_MASK_REG),
            enc_str_reg64(1, SLICE_BASE_REG, 2),
            enc_and_reg(4, SLICE_MASK_REG, 5),
            enc_ldr_reg64(6, SLICE_BASE_REG, 4),
            AARCH64_RET,
        ];
        let proof2 = match verify_aarch64_blob(&valid_store_and_load, SfiVerifyPolicy::AndMaskPht) {
            Ok(p) => p,
            Err(_) => panic!("valid AndMaskPht store+ldr rejected"),
        };
        assert!(proof2.tenant_mem_count() == 2);

        // 3. Unmasked `ldr x1, [x26, x0]` MUST be rejected loudly:
        let unmasked_load = [enc_ldr_reg64(1, SLICE_BASE_REG, 0), AARCH64_RET];
        assert!(matches!(
            verify_aarch64_blob(&unmasked_load, SfiVerifyPolicy::AndMaskPht),
            Err(SfiVerifyError::UnprotectedTenantMemory { index: 0, offset_reg: 0, .. })
        ));
        let unmasked_store = [enc_str_reg64(1, SLICE_BASE_REG, 0), AARCH64_RET];
        assert!(matches!(
            verify_aarch64_blob(&unmasked_store, SfiVerifyPolicy::AndMaskPht),
            Err(SfiVerifyError::UnprotectedTenantMemory { index: 0, offset_reg: 0, .. })
        ));

        // 4. Masking with wrong register (`x2` instead of `x25`) or wrong dest (`x2` before `[x26, x0]`):
        let wrong_mask_reg = [
            enc_and_reg(0, 0, 2),
            enc_ldr_reg64(1, SLICE_BASE_REG, 0),
            AARCH64_RET,
        ];
        assert!(matches!(
            verify_aarch64_blob(&wrong_mask_reg, SfiVerifyPolicy::AndMaskPht),
            Err(SfiVerifyError::UnprotectedTenantMemory { index: 1, offset_reg: 0, .. })
        ));
        let wrong_dst_reg = [
            enc_and_reg(2, 0, SLICE_MASK_REG),
            enc_ldr_reg64(1, SLICE_BASE_REG, 0),
            AARCH64_RET,
        ];
        assert!(matches!(
            verify_aarch64_blob(&wrong_dst_reg, SfiVerifyPolicy::AndMaskPht),
            Err(SfiVerifyError::UnprotectedTenantMemory { index: 1, offset_reg: 0, .. })
        ));

        // 5. Scaled `lsl #3` escapes power-of-2 mask `x25` even after `and` and MUST be rejected:
        let scaled_lsl = [
            enc_and_reg(0, 0, SLICE_MASK_REG),
            enc_ldr_reg_ext(3, 1, SLICE_BASE_REG, 0, EXT_OPT_LSL, true),
            AARCH64_RET,
        ];
        assert!(matches!(
            verify_aarch64_blob(&scaled_lsl, SfiVerifyPolicy::AndMaskPht),
            Err(SfiVerifyError::InvalidUxtwExtension {
                index: 1,
                option: EXT_OPT_LSL,
                scaled: true,
                ..
            })
        ));

        // 6. Branch jumping directly onto `ldr` (bypassing `and`) MUST be rejected:
        let bypass_and = [
            enc_b(2),
            enc_and_reg(0, 0, SLICE_MASK_REG),
            enc_ldr_reg64(1, SLICE_BASE_REG, 0),
            AARCH64_RET,
        ];
        assert!(matches!(
            verify_aarch64_blob(&bypass_and, SfiVerifyPolicy::AndMaskPht),
            Err(SfiVerifyError::BranchIntoGuardInterior { index: 0, target: 2, .. })
        ));

        // 7. Clobbering ANY pinned register (`x23..x26`, `x30`) or `x27` MUST be rejected:
        let pinned_regs: [u8; 5] = [
            HOSTCALL_TABLE_REG,
            SLICE_LEN_REG,
            SLICE_MASK_REG,
            SLICE_BASE_REG,
            LR_REG,
        ];
        for &reg in &pinned_regs {
            let clobber = [
                enc_and_reg(0, 0, SLICE_MASK_REG),
                enc_ldr_reg64(reg, SLICE_BASE_REG, 0),
                AARCH64_RET,
            ];
            assert!(matches!(
                verify_aarch64_blob(&clobber, SfiVerifyPolicy::AndMaskPht),
                Err(SfiVerifyError::PinnedAbiRegModified { index: 1, reg: r, .. }) if r == reg
            ));
        }
        let clobber_fuel = [
            enc_and_reg(0, 0, SLICE_MASK_REG),
            enc_ldr_reg64(FUEL_REG, SLICE_BASE_REG, 0),
            AARCH64_RET,
        ];
        assert!(matches!(
            verify_aarch64_blob(&clobber_fuel, SfiVerifyPolicy::AndMaskPht),
            Err(SfiVerifyError::UncheckedFuelRegWrite { index: 1, .. })
        ));
    }
}
