//! Zero-TCB Lean-4-verified AArch64 SFI binary verifier (`blaze-sfi-verify`).
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]` binary checker with:
//! - zero external dependencies,
//! - zero heap allocation,
//! - zero `core::fmt`,
//! - zero `as` casts,
//! - Rule-74 private-field proof token [`VerifiedAarch64Blob`] constructible only by the verifier.
//!
//! Mirrors `lean/BlazeAarch64/BinaryVerifier.lean` (`verifyAarch64Blob` and master soundness
//! theorem `verifyAarch64Blob_sound`) bit-for-bit over constants generated directly from
//! `lean/BlazeAarch64/ExportConstants.lean` ([`constants_gen`]).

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
    AARCH64_SVC_MASK, FUEL_REG, HOSTCALL_SCRATCH_REG, HOSTCALL_TABLE_REG, LR_REG, SLICE_BASE_REG,
    SLICE_LEN_REG, SLICE_MASK_REG, SP_REG, XZR_REG,
};

/// Verification hardening policy enforced on raw 32-bit AArch64 machine words.
///
/// Mirrors `BlazeAarch64.VerifyPolicy` in `lean/BlazeAarch64/BinaryVerifier.lean` plus SOTA
/// low-overhead SFI/Spectre-PHT profiles (`Uxtw4GiB`, `AndMaskPht`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SfiVerifyPolicy {
    /// Forbidden-instruction rejection + verified `x23` hostcalls + `x27` fuel-metered loops +
    /// `[x26, x26 + 2^k)` slice isolation.
    Basic,
    /// `Basic` + mandatory `BTI c` (`0xD503_245F`) at word 0.
    Slh,
    /// `Slh` + mandatory `MSR SSBS, #0` (`0xD503_403F`) at word 1.
    Strict,
    /// LFI zero-instruction `uxtw` 4 GiB SFI (ASPLOS '24 / LFI-XL):
    /// accepts zero-preceding-mask AArch64 register-offset `ldr`/`str`/`ldrb`/`strb`/`ldrh`/`strh`
    /// with `Rn = x26`, `option = 0b010` (`UXTW`), and `S = 0` (unscaled) — plus non-negative
    /// `ldur`/`stur [x26, #imm9]` (`0 <= imm9 <= 255`) — guaranteeing every tenant address
    /// `x26 + zero_extend_32(wN)` stays inside `[x26, x26 + 4 GiB)` with 0 extra mask
    /// instructions. Loudly rejects any `S = 1` scaled shift, non-`UXTW` extension (`sxtw`,
    /// `sxtx`, `lsl`), negative `ldur`/`stur` offset, or disallowed base register, while enforcing
    /// all `Basic` control-flow, hostcall, pinned-ABI, and fuel-metering invariants.
    Uxtw4GiB,
    /// Monocle `and`-mask Spectre-PHT policy (ASIA CCS '25):
    /// verifies power-of-2 tenant slice accesses `[x26, rm]` guarded directly by data-flow
    /// `and rm, rn, x25` immediately preceding the load/store — defeating Spectre-PHT without
    /// requiring the 4-word `cmp/b.hs/csel/csdb` SLH sequence — while refusing unmasked
    /// loads/stores, forbidding any clobber of `x23..x27`/`x30`, and enforcing all `Basic`
    /// control-flow, hostcall, and fuel-metering invariants.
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

    /// Number of verified SFI-guarded tenant slice memory accesses (`ldr`/`str [x26, xN]`).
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
    /// Machine-code blob exceeds Lean's `4 * words.len() < 2^64` (or `i64`) addressability bound.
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
    /// Non-stack, non-slice, non-verified-hostcall memory base register.
    DisallowedMemoryBase { index: usize, word: u32 },
    /// Instruction writes an immutable pinned sandbox ABI register (`x23, x24, x25, x26, x30`).
    PinnedAbiRegModified { index: usize, word: u32, reg: u8 },
    /// Instruction writes the pinned fuel counter `x27` outside a verified fuel decrement.
    UncheckedFuelRegWrite { index: usize, word: u32 },
    /// Tenant slice register-offset load/store on `x26` lacks an immediate `and rm, _, x25` or
    /// 4-word SLH (`cmp rm, x24; b.hs; csel rm, rm, xzr, lo; csdb`) guard, or uses a reserved offset reg.
    UnprotectedTenantMemory { index: usize, word: u32, offset_reg: u8 },
    /// Register-offset tenant slice access uses a disallowed extension or scaled shift (`S = 1`
    /// or non-`UXTW` under `Uxtw4GiB`; `S = 1` or non-`LSL` under `AndMaskPht`).
    InvalidUxtwExtension { index: usize, word: u32, option: u8, scaled: bool },
    /// Relative branch targets an index outside `0..words.len()`.
    BranchOutOfBounds { index: usize, word: u32, target: i64 },
    /// Relative branch jumps into the interior of a multi-word security, fuel, or hostcall guard.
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
            Self::BlobTooLarge { .. } => "AArch64 code blob exceeds addressability bound",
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
            Self::DisallowedMemoryBase { .. } => {
                "memory access must target SP, x26 slice base, or verified x23 hostcall slot"
            }
            Self::PinnedAbiRegModified { .. } => {
                "modification of immutable pinned ABI register (x23/x24/x25/x26/x30)"
            }
            Self::UncheckedFuelRegWrite { .. } => {
                "modification of fuel register x27 outside a verified decrement and trap guard"
            }
            Self::UnprotectedTenantMemory { .. } => {
                "tenant slice memory access lacks mask (and x25) or SLH (cmp+b.hs+csel+csdb) guard"
            }
            Self::InvalidUxtwExtension { .. } => {
                "tenant register-offset memory access uses forbidden scale (S=1) or extension mode"
            }
            Self::BranchOutOfBounds { .. } => "branch target lies outside code blob",
            Self::BranchIntoGuardInterior { .. } => {
                "branch jumps into interior of security/fuel/hostcall guard"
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
    let mask = (1u32 << width) - 1;
    ((w >> lsb) & mask).to_le_bytes()[0]
}

#[inline]
const fn bits_u16(w: u32, lsb: u32, width: u32) -> u16 {
    let mask = (1u32 << width) - 1;
    let b = ((w >> lsb) & mask).to_le_bytes();
    u16::from_le_bytes([b[0], b[1]])
}

#[inline]
const fn bits_u32(w: u32, lsb: u32, width: u32) -> u32 {
    let mask = (1u32 << width) - 1;
    (w >> lsb) & mask
}

#[inline]
const fn sign_extend_i64(val: u32, width: u32) -> i64 {
    let shift = 64 - width;
    let b = val.to_le_bytes();
    let v = u64::from_le_bytes([b[0], b[1], b[2], b[3], 0, 0, 0, 0]);
    ((v << shift).cast_signed()) >> shift
}

// -----------------------------------------------------------------------------
// Exact Lean-4 `Armv8Isa.decode` Mirror
// -----------------------------------------------------------------------------

/// AArch64 condition codes (exact 4-bit Armv8-A encodings).
const COND_HS: u8 = 0b0010;
const COND_LO: u8 = 0b0011;
const COND_LE: u8 = 0b1101;

const OUT_OF_FUEL_BRK: u32 = AARCH64_BRK_BITS | (0xfe12 << 5);
const SFI_BOUNDS_BRK: u32 = AARCH64_BRK_BITS | (0xff02 << 5);

/// AArch64 register-offset load/store extension `option` field (bits `15:13`).
const EXT_OPT_UXTW: u8 = 0b010;
const EXT_OPT_LSL: u8 = 0b011;
const EXT_OPT_SXTW: u8 = 0b110;
const EXT_OPT_SXTX: u8 = 0b111;

/// Load/Store Register (register offset, integer GPR `VR=0`, all 4 widths `size=00..11`).
///
/// Format: `size[31:30] | 111 | 0 | 00 | opc[23:22] | 1 | Rm[20:16] | option[15:13] | S[12] | 10 | Rn[9:5] | Rt[4:0]`.
const AARCH64_MEM_REG_EXT_MASK: u32 = 0x3FE0_0C00;
const AARCH64_LDR_REG_EXT_BITS: u32 = 0x3860_0800;
const AARCH64_STR_REG_EXT_BITS: u32 = 0x3820_0800;

/// Load/Store Register (unscaled signed 9-bit immediate `LDUR`/`STUR`, integer GPR `VR=0`, all 4 widths).
///
/// Format: `size[31:30] | 111 | 0 | 00 | opc[23:22] | 0 | imm9[20:12] | 00 | Rn[9:5] | Rt[4:0]`.
const AARCH64_MEM_UNSCALED_MASK: u32 = 0x3FE0_0C00;
const AARCH64_LDUR_BITS: u32 = 0x3840_0000;
const AARCH64_STUR_BITS: u32 = 0x3800_0000;

#[inline]
const fn is_valid_mem_ext_option(option: u8) -> bool {
    option == EXT_OPT_UXTW
        || option == EXT_OPT_LSL
        || option == EXT_OPT_SXTW
        || option == EXT_OPT_SXTX
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ArmInst {
    AddImm { rd: u8 },
    AddsImm { rd: u8 },
    SubImm { rd: u8 },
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
    LdrImm64 { rt: u8, rn: u8 },
    StrImm64 { rn: u8 },
    LdrReg64 { rt: u8, rn: u8, rm: u8 },
    StrReg64 { rn: u8, rm: u8 },
    LdrRegExt { rt: u8, rn: u8, rm: u8, option: u8, scaled: bool },
    StrRegExt { rn: u8, rm: u8, option: u8, scaled: bool },
    Ldur { rt: u8, rn: u8, imm9: i64 },
    Stur { rn: u8, imm9: i64 },
    LdrbImm { rt: u8, rn: u8 },
    StrbImm { rn: u8 },
    StpPre64 { rn: u8 },
    LdpPost64 { rt: u8, rt2: u8, rn: u8 },
    StpOff64 { rn: u8 },
    LdpOff64 { rt: u8, rt2: u8, rn: u8 },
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

/// Exact 1-to-1 mirror of `BlazeAarch64.decode` in `lean/BlazeAarch64/Armv8Isa.lean`.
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
        Some(ArmInst::AddImm { rd: bits_u8(w, 0, 5) })
    } else if bits_u32(w, 23, 9) == 0b1_0110_0010 {
        Some(ArmInst::AddsImm { rd: bits_u8(w, 0, 5) })
    } else if bits_u32(w, 23, 9) == 0b1_1010_0010 {
        Some(ArmInst::SubImm { rd: bits_u8(w, 0, 5) })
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
        Some(ArmInst::LdrImm64 { rt: bits_u8(w, 0, 5), rn: bits_u8(w, 5, 5) })
    } else if (w & AARCH64_STR_IMM64_MASK) == AARCH64_STR_IMM64_BITS {
        Some(ArmInst::StrImm64 { rn: bits_u8(w, 5, 5) })
    } else if bits_u32(w, 22, 10) == 0b00_1110_0101 {
        Some(ArmInst::LdrbImm { rt: bits_u8(w, 0, 5), rn: bits_u8(w, 5, 5) })
    } else if bits_u32(w, 22, 10) == 0b00_1110_0100 {
        Some(ArmInst::StrbImm { rn: bits_u8(w, 5, 5) })
    } else if (w & AARCH64_LDR_REG64_MASK) == AARCH64_LDR_REG64_BITS {
        Some(ArmInst::LdrReg64 {
            rt: bits_u8(w, 0, 5),
            rn: bits_u8(w, 5, 5),
            rm: bits_u8(w, 16, 5),
        })
    } else if (w & AARCH64_STR_REG64_MASK) == AARCH64_STR_REG64_BITS {
        Some(ArmInst::StrReg64 { rn: bits_u8(w, 5, 5), rm: bits_u8(w, 16, 5) })
    } else if (w & AARCH64_MEM_REG_EXT_MASK) == AARCH64_LDR_REG_EXT_BITS
        && is_valid_mem_ext_option(bits_u8(w, 13, 3))
    {
        Some(ArmInst::LdrRegExt {
            rt: bits_u8(w, 0, 5),
            rn: bits_u8(w, 5, 5),
            rm: bits_u8(w, 16, 5),
            option: bits_u8(w, 13, 3),
            scaled: bits_u8(w, 12, 1) == 1,
        })
    } else if (w & AARCH64_MEM_REG_EXT_MASK) == AARCH64_STR_REG_EXT_BITS
        && is_valid_mem_ext_option(bits_u8(w, 13, 3))
    {
        Some(ArmInst::StrRegExt {
            rn: bits_u8(w, 5, 5),
            rm: bits_u8(w, 16, 5),
            option: bits_u8(w, 13, 3),
            scaled: bits_u8(w, 12, 1) == 1,
        })
    } else if (w & AARCH64_MEM_UNSCALED_MASK) == AARCH64_LDUR_BITS {
        Some(ArmInst::Ldur {
            rt: bits_u8(w, 0, 5),
            rn: bits_u8(w, 5, 5),
            imm9: sign_extend_i64(bits_u32(w, 12, 9), 9),
        })
    } else if (w & AARCH64_MEM_UNSCALED_MASK) == AARCH64_STUR_BITS {
        Some(ArmInst::Stur {
            rn: bits_u8(w, 5, 5),
            imm9: sign_extend_i64(bits_u32(w, 12, 9), 9),
        })
    } else if bits_u32(w, 22, 10) == 0b10_1010_0110 {
        Some(ArmInst::StpPre64 { rn: bits_u8(w, 5, 5) })
    } else if bits_u32(w, 22, 10) == 0b10_1010_0011 {
        Some(ArmInst::LdpPost64 {
            rt: bits_u8(w, 0, 5),
            rt2: bits_u8(w, 10, 5),
            rn: bits_u8(w, 5, 5),
        })
    } else if bits_u32(w, 22, 10) == 0b10_1010_0100 {
        Some(ArmInst::StpOff64 { rn: bits_u8(w, 5, 5) })
    } else if bits_u32(w, 22, 10) == 0b10_1010_0101 {
        Some(ArmInst::LdpOff64 {
            rt: bits_u8(w, 0, 5),
            rt2: bits_u8(w, 10, 5),
            rn: bits_u8(w, 5, 5),
        })
    } else {
        None
    }
}

// -----------------------------------------------------------------------------
// Exact Lean-4 `BinaryVerifier.lean` Predicates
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
    r == HOSTCALL_TABLE_REG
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
}

#[inline]
fn is_hostcall_trampoline_start(words: &[u32], i: usize) -> bool {
    match (words.get(i), words.get(i.wrapping_add(1))) {
        (Some(&w0), Some(&w1)) => is_hostcall_load_word(w0) && w1 == AARCH64_HOSTCALL_BLR,
        _ => false,
    }
}

#[inline]
fn is_verified_hostcall_blr_at(words: &[u32], i: usize) -> bool {
    match i.checked_sub(1) {
        Some(prev) => is_hostcall_trampoline_start(words, prev),
        None => false,
    }
}

#[inline]
const fn is_stack_only_mem(inst: ArmInst, policy: SfiVerifyPolicy) -> bool {
    match inst {
        ArmInst::LdrImm64 { rn, .. }
        | ArmInst::StrImm64 { rn }
        | ArmInst::LdrbImm { rn, .. }
        | ArmInst::StrbImm { rn }
        | ArmInst::StpPre64 { rn }
        | ArmInst::LdpPost64 { rn, .. }
        | ArmInst::StpOff64 { rn }
        | ArmInst::LdpOff64 { rn, .. } => rn == SP_REG,
        ArmInst::Ldur { rn, .. } | ArmInst::Stur { rn, .. } => {
            rn == SP_REG || (matches!(policy, SfiVerifyPolicy::Uxtw4GiB) && rn == SLICE_BASE_REG)
        }
        ArmInst::LdrReg64 { rn, .. }
        | ArmInst::StrReg64 { rn, .. }
        | ArmInst::LdrRegExt { rn, .. }
        | ArmInst::StrRegExt { rn, .. } => rn == SLICE_BASE_REG,
        _ => true,
    }
}

#[inline]
const fn is_hostcall_load_inst(inst: ArmInst) -> bool {
    matches!(inst, ArmInst::LdrImm64 { rt, rn } if rt == HOSTCALL_SCRATCH_REG && rn == HOSTCALL_TABLE_REG)
}

#[inline]
fn is_allowed_mem_at(words: &[u32], i: usize, inst: ArmInst, policy: SfiVerifyPolicy) -> bool {
    is_stack_only_mem(inst, policy)
        || (is_hostcall_load_inst(inst) && is_hostcall_trampoline_start(words, i))
}

#[inline]
const fn branch_delta(inst: ArmInst) -> Option<i64> {
    match inst {
        ArmInst::B { delta }
        | ArmInst::BCond { delta, .. }
        | ArmInst::Cbz { delta }
        | ArmInst::Cbnz { delta } => Some(delta),
        _ => None,
    }
}

#[inline]
const fn fuel_decrement(inst: ArmInst) -> Option<u16> {
    match inst {
        ArmInst::SubsImm { rd: FUEL_REG, rn: FUEL_REG, imm12, lsl12: false } if imm12 != 0 => {
            Some(imm12)
        }
        _ => None,
    }
}

fn branch_target(i: usize, delta: i64) -> Option<i64> {
    i64::try_from(i).ok()?.checked_add(delta)
}

fn fuel_check_cost(words: &[u32], i: usize, instruction_metered: bool) -> Option<u16> {
    let cost = fuel_decrement(decode(*words.get(i)?)?)?;
    let next = i.checked_add(1)?;
    let ArmInst::BCond { cond, delta } = decode(*words.get(next)?)? else {
        return None;
    };
    let target = usize::try_from(branch_target(next, delta)?).ok()?;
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
    match inst {
        ArmInst::LdrReg64 { rn, rm, .. } | ArmInst::StrReg64 { rn, rm } if rn == SLICE_BASE_REG => {
            Some(rm)
        }
        _ => None,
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
    let (Some(&w0), Some(&w1), Some(&w2), Some(&w3)) =
        (words.get(i0), words.get(i0 + 1), words.get(i0 + 2), words.get(i0 + 3))
    else {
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

#[inline]
const fn is_guarded_tenant_mem(inst: ArmInst, policy: SfiVerifyPolicy) -> bool {
    match policy {
        // Under `Uxtw4GiB`, `[x26, wN, uxtw]` and non-negative `ldur`/`stur [x26, #imm9]` are
        // single-instruction self-contained accesses with zero preceding guard words.
        SfiVerifyPolicy::Uxtw4GiB => false,
        SfiVerifyPolicy::AndMaskPht => match inst {
            ArmInst::LdrReg64 { rn, .. } | ArmInst::StrReg64 { rn, .. } => rn == SLICE_BASE_REG,
            ArmInst::LdrRegExt { rn, option, scaled, .. }
            | ArmInst::StrRegExt { rn, option, scaled, .. } => {
                rn == SLICE_BASE_REG && option == EXT_OPT_LSL && !scaled
            }
            _ => false,
        },
        SfiVerifyPolicy::Basic | SfiVerifyPolicy::Slh | SfiVerifyPolicy::Strict => {
            tenant_mem_off_reg(inst).is_some()
        }
    }
}

fn is_guard_interior(words: &[u32], j: usize, policy: SfiVerifyPolicy, instruction_metered: bool) -> bool {
    if let Some(prev) = j.checked_sub(1)
        && fuel_check_cost(words, prev, instruction_metered).is_some()
    {
        return true;
    }
    if !instruction_metered && is_backward_branch_at(words, j) {
        return true;
    }
    if is_verified_hostcall_blr_at(words, j) {
        return true;
    }
    if let Some(&w) = words.get(j)
        && let Some(inst) = decode(w)
        && is_guarded_tenant_mem(inst, policy)
    {
        return true;
    }
    if matches!(policy, SfiVerifyPolicy::Basic | SfiVerifyPolicy::Slh | SfiVerifyPolicy::Strict) {
        if let Some(j1) = j.checked_add(1)
            && is_slh_tenant_mem_at(words, j1)
        {
            return true;
        }
        if let Some(j2) = j.checked_add(2)
            && is_slh_tenant_mem_at(words, j2)
        {
            return true;
        }
        if let Some(j3) = j.checked_add(3)
            && is_slh_tenant_mem_at(words, j3)
        {
            return true;
        }
    }
    false
}

/// Up to 3 architectural GPRs written by `inst` (exact mirror of Lean's `writtenGprs`).
struct WrittenGprs {
    regs: [u8; 3],
    len: usize,
}

impl WrittenGprs {
    const fn empty() -> Self {
        Self { regs: [0; 3], len: 0 }
    }

    const fn one(r0: u8) -> Self {
        Self { regs: [r0, 0, 0], len: 1 }
    }

    const fn two(r0: u8, r1: u8) -> Self {
        Self { regs: [r0, r1, 0], len: 2 }
    }

    const fn three(r0: u8, r1: u8, r2: u8) -> Self {
        Self { regs: [r0, r1, r2], len: 3 }
    }

    #[inline]
    fn as_slice(&self) -> &[u8] {
        self.regs.get(..self.len).unwrap_or(&[])
    }
}

const fn written_gprs(inst: ArmInst) -> WrittenGprs {
    match inst {
        ArmInst::AddImm { rd }
        | ArmInst::AddsImm { rd }
        | ArmInst::SubImm { rd }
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
        | ArmInst::Csel { rd, .. } => WrittenGprs::one(rd),
        ArmInst::LdrImm64 { rt, .. }
        | ArmInst::LdrReg64 { rt, .. }
        | ArmInst::LdrRegExt { rt, .. }
        | ArmInst::Ldur { rt, .. }
        | ArmInst::LdrbImm { rt, .. } => WrittenGprs::one(rt),
        ArmInst::StpPre64 { rn } => {
            if rn == SP_REG {
                WrittenGprs::empty()
            } else {
                WrittenGprs::one(rn)
            }
        }
        ArmInst::LdpPost64 { rt, rt2, rn } => {
            if rn == SP_REG {
                WrittenGprs::two(rt, rt2)
            } else {
                WrittenGprs::three(rt, rt2, rn)
            }
        }
        ArmInst::LdpOff64 { rt, rt2, .. } => WrittenGprs::two(rt, rt2),
        ArmInst::Bl | ArmInst::Blr { .. } => WrittenGprs::one(LR_REG),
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
        | ArmInst::Brk => WrittenGprs::empty(),
    }
}

struct MeteredBlock {
    start: usize,
    charged: usize,
    actual: usize,
}

impl MeteredBlock {
    fn check_cost(&self, words: &[u32]) -> Result<(), SfiVerifyError> {
        if self.actual != self.charged {
            return Err(SfiVerifyError::WrongFuelCharge {
                index: self.start,
                word: words[self.start],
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
        inst: ArmInst,
        cost: Option<u16>,
        target: Option<usize>,
    ) -> Result<(), SfiVerifyError> {
        if i < self.entry {
            return Ok(());
        }
        let word = words[i];
        if let Some(cost) = cost {
            if let Some(prev) = i.checked_sub(2)
                && fuel_check_cost(words, prev, true).is_some()
                && let Some(block) = &mut self.block
            {
                block.charged = block.charged.saturating_add(usize::from(cost));
                return Ok(());
            }
            if let Some(block) = &self.block {
                block.check_cost(words)?;
            }
            self.block = Some(MeteredBlock {
                start: i,
                charged: usize::from(cost),
                actual: if i == self.entry { self.entry } else { 0 },
            });
            return Ok(());
        }
        if let Some(prev) = i.checked_sub(1)
            && fuel_check_cost(words, prev, true).is_some()
        {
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
        block.actual += 1;
        if block.actual > block.charged {
            return block.check_cost(words);
        }

        if let Some(target) = target {
            // The SLH branch can only leave the prepaid block by trapping. Its fallthrough
            // consumes the comparison flags, so no fuel guard may intervene before CSEL.
            if words[target] == SFI_BOUNDS_BRK && is_slh_tenant_mem_at(words, i + 3) {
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

        if matches!(inst, ArmInst::BCond { .. } | ArmInst::Cbz { .. } | ArmInst::Cbnz { .. } | ArmInst::Blr { .. })
            && fuel_check_cost(words, i + 1, true).is_none()
        {
            let index = i + 1;
            return Err(SfiVerifyError::MissingFuelCharge { index, word: words.get(index).copied().unwrap_or(0) });
        }
        if target.is_some() || matches!(inst, ArmInst::Ret { .. } | ArmInst::Brk | ArmInst::Blr { .. }) {
            block.check_cost(words)?;
            self.block = None;
        }
        Ok(())
    }
}

/// Zero-TCB Lean-4-verified AArch64 binary verifier.
///
/// Inspects raw 32-bit AArch64 instruction words directly (trusting zero compiler metadata!) and
/// returns a Rule-74 proof token [`VerifiedAarch64Blob`] if and only if EVERY Lean-4 invariant
/// proved in `BlazeAarch64.verifyAarch64Blob_sound` holds:
/// 1. Entry hardening (`BTI c` under `Slh`/`Strict`, plus `MSR SSBS, #0` under `Strict`).
/// 2. Zero `SVC`, zero `MRS`, zero unknown instructions, zero `BR`/`BL`/non-`LR` `RET`.
/// 3. Every `BLR` is a verified `x23` hostcall trampoline (`ldr x16, [x23, #imm]; blr x16`).
/// 4. Every non-`SP`/non-hostcall memory access targets `x26` with an immediate `and rm, _, x25`
///    or 4-word Spectre v1 SLH (`cmp rm, x24; b.hs; csel rm, rm, xzr, lo; csdb`) guard.
/// 5. Immutable pinned ABI registers (`x23, x24, x25, x26, x30`) are never clobbered.
/// 6. Every `x27` fuel write and every backward branch is guarded by `subs x27, x27, #w; b.le brk`.
/// 7. Zero branches target out-of-bounds or any multi-word guard interior.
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
    if words.is_empty() {
        return Err(SfiVerifyError::EmptyBlob);
    }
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
            let w0 = words[0];
            if !matches!(decode(w0), Some(ArmInst::BtiC)) {
                return Err(SfiVerifyError::MissingEntryBtiC { word: w0 });
            }
        }
        SfiVerifyPolicy::Strict => {
            let w0 = words[0];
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
    let len_i64 = i64::try_from(words.len()).unwrap_or(i64::MAX);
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
        let Some(inst) = decode(w) else {
            return Err(SfiVerifyError::UnknownInstruction { index: i, word: w });
        };

        // Indirect/direct transfer check (`isForbiddenInstAt`).
        let verified_hc_blr = is_verified_hostcall_blr_at(words, i);
        match inst {
            ArmInst::Br | ArmInst::Bl => {
                return Err(SfiVerifyError::ForbiddenIndirectTransfer { index: i, word: w });
            }
            ArmInst::Ret { rn } if rn != LR_REG => {
                return Err(SfiVerifyError::ForbiddenIndirectTransfer { index: i, word: w });
            }
            ArmInst::Blr { rn } => {
                if rn != HOSTCALL_SCRATCH_REG || !verified_hc_blr {
                    return Err(SfiVerifyError::UnverifiedHostcallTrampoline { index: i, word: w });
                }
                hostcall_count = hostcall_count.saturating_add(1);
            }
            _ => {}
        }

        // Memory base check (`isAllowedMemAt`).
        if !is_allowed_mem_at(words, i, inst, policy) {
            return Err(SfiVerifyError::DisallowedMemoryBase { index: i, word: w });
        }

        // Pinned ABI register preservation check (`x23, x24, x25, x26, x30`).
        let writes = written_gprs(inst);
        if !verified_hc_blr {
            for &r in writes.as_slice() {
                if is_pinned_abi_reg(r) {
                    return Err(SfiVerifyError::PinnedAbiRegModified { index: i, word: w, reg: r });
                }
            }
        }

        // Fuel register (`x27`) write check.
        let fuel_cost = fuel_check_cost(words, i, instruction_metered);
        if fuel_cost.is_some() {
            fuel_check_count = fuel_check_count.saturating_add(1);
        }
        for &r in writes.as_slice() {
            if r == FUEL_REG && fuel_cost.is_none() {
                return Err(SfiVerifyError::UncheckedFuelRegWrite { index: i, word: w });
            }
        }

        // Tenant slice memory containment check (`isVerifiedTenantMemAt`, plus `Uxtw4GiB` and `AndMaskPht`).
        match inst {
            ArmInst::LdrReg64 { rn: SLICE_BASE_REG, rm, .. }
            | ArmInst::StrReg64 { rn: SLICE_BASE_REG, rm } => match policy {
                SfiVerifyPolicy::Uxtw4GiB => {
                    return Err(SfiVerifyError::InvalidUxtwExtension {
                        index: i,
                        word: w,
                        option: EXT_OPT_LSL,
                        scaled: false,
                    });
                }
                SfiVerifyPolicy::AndMaskPht => {
                    if rm == XZR_REG || is_reserved_reg(rm) || !is_mask_guarded_at(words, i, rm) {
                        return Err(SfiVerifyError::UnprotectedTenantMemory {
                            index: i,
                            word: w,
                            offset_reg: rm,
                        });
                    }
                    tenant_mem_count = tenant_mem_count.saturating_add(1);
                }
                SfiVerifyPolicy::Basic | SfiVerifyPolicy::Slh | SfiVerifyPolicy::Strict => {
                    if rm == XZR_REG
                        || is_reserved_reg(rm)
                        || (!is_mask_guarded_at(words, i, rm) && !is_slh_guarded_at(words, i, rm))
                    {
                        return Err(SfiVerifyError::UnprotectedTenantMemory {
                            index: i,
                            word: w,
                            offset_reg: rm,
                        });
                    }
                    tenant_mem_count = tenant_mem_count.saturating_add(1);
                }
            },
            ArmInst::LdrRegExt { rn: SLICE_BASE_REG, rm, option, scaled, .. }
            | ArmInst::StrRegExt { rn: SLICE_BASE_REG, rm, option, scaled } => match policy {
                SfiVerifyPolicy::Uxtw4GiB => {
                    if option != EXT_OPT_UXTW || scaled {
                        return Err(SfiVerifyError::InvalidUxtwExtension {
                            index: i,
                            word: w,
                            option,
                            scaled,
                        });
                    }
                    if is_reserved_reg(rm) {
                        return Err(SfiVerifyError::UnprotectedTenantMemory {
                            index: i,
                            word: w,
                            offset_reg: rm,
                        });
                    }
                    tenant_mem_count = tenant_mem_count.saturating_add(1);
                }
                SfiVerifyPolicy::AndMaskPht => {
                    if option != EXT_OPT_LSL || scaled {
                        return Err(SfiVerifyError::InvalidUxtwExtension {
                            index: i,
                            word: w,
                            option,
                            scaled,
                        });
                    }
                    if rm == XZR_REG || is_reserved_reg(rm) || !is_mask_guarded_at(words, i, rm) {
                        return Err(SfiVerifyError::UnprotectedTenantMemory {
                            index: i,
                            word: w,
                            offset_reg: rm,
                        });
                    }
                    tenant_mem_count = tenant_mem_count.saturating_add(1);
                }
                SfiVerifyPolicy::Basic | SfiVerifyPolicy::Slh | SfiVerifyPolicy::Strict => {
                    return Err(SfiVerifyError::InvalidUxtwExtension {
                        index: i,
                        word: w,
                        option,
                        scaled,
                    });
                }
            },
            ArmInst::Ldur { rn: SLICE_BASE_REG, imm9, .. }
            | ArmInst::Stur { rn: SLICE_BASE_REG, imm9 } => {
                if imm9 < 0 {
                    return Err(SfiVerifyError::UnprotectedTenantMemory {
                        index: i,
                        word: w,
                        offset_reg: XZR_REG,
                    });
                }
                tenant_mem_count = tenant_mem_count.saturating_add(1);
            }
            _ => {}
        }

        // Branch target bounds, guard-interior non-bypass, and backedge fuel metering.
        let target = if let Some(delta) = branch_delta(inst) {
            let Some(tgt_i64) = branch_target(i, delta) else {
                return Err(SfiVerifyError::BranchOutOfBounds { index: i, word: w, target: i64::MAX });
            };
            if tgt_i64 < 0 || tgt_i64 >= len_i64 {
                return Err(SfiVerifyError::BranchOutOfBounds { index: i, word: w, target: tgt_i64 });
            }
            let Ok(tgt) = usize::try_from(tgt_i64) else {
                return Err(SfiVerifyError::BranchOutOfBounds { index: i, word: w, target: tgt_i64 });
            };
            if is_guard_interior(words, tgt, policy, instruction_metered) {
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
            metering.check(words, i, inst, fuel_cost, target)?;
        }
    }
    if let Some(MeteredScan { block: Some(_), .. }) = metering {
        let index = words.len() - 1;
        return Err(SfiVerifyError::UnterminatedMeteredBlock { index, word: words[index] });
    }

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
    use super::*;
    use constants_gen::AARCH64_RET;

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

    // Minimal exact encoders mirroring `lean/BlazeAarch64/Encode.lean` for test fixtures.
    fn enc_cmp_reg(rn: u8, rm: u8) -> u32 {
        0xEB00_0000 | (u32::from(rm & 31) << 16) | (u32::from(rn & 31) << 5) | u32::from(XZR_REG)
    }

    fn enc_b_cond(cond: u8, imm19: i32) -> u32 {
        let bits = imm19.cast_unsigned() & 0x7_FFFF;
        AARCH64_BCOND_BITS | (bits << 5) | u32::from(cond & 15)
    }

    fn enc_b(imm26: i32) -> u32 {
        let bits = imm26.cast_unsigned() & 0x03FF_FFFF;
        0x1400_0000 | bits
    }

    fn enc_bl(imm26: i32) -> u32 {
        let bits = imm26.cast_unsigned() & 0x03FF_FFFF;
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
        let bits = imm9.cast_unsigned() & 0x1FF;
        AARCH64_LDUR_BITS
            | (u32::from(size & 3) << 30)
            | (bits << 12)
            | (u32::from(rn & 31) << 5)
            | u32::from(rt & 31)
    }

    fn enc_stur(size: u8, rt: u8, rn: u8, imm9: i32) -> u32 {
        let bits = imm9.cast_unsigned() & 0x1FF;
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

    /// Privileged `MSR SPSel, #0` (`0xD500_40BF`) — MUST NEVER be accepted as `MSR SSBS, #0`!
    const MSR_SPSEL_0: u32 = 0xD500_40BF;
    /// Privileged `MRS x0, CNTVCT_EL0` (`0xD53B_E040`) — raw hardware timer read.
    const MRS_CNTVCT_EL0: u32 = 0xD53B_E040;

    /// Builds a valid 17-word Strict SFI blob exercising EVERY verified feature:
    /// entry `BTI c` + `MSR SSBS, #0` + `SB`, SLH-guarded load, mask-guarded store,
    /// verified `x23` hostcall trampoline, fuel-metered loop backedge, `MSR SSBS, #1`, `RET`, `BRK`.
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
            let cost = u16::try_from(payload_len).unwrap();
            words[0] = enc_subs_imm(FUEL_REG, FUEL_REG, cost);
            words[1] = enc_b_cond(COND_LO, i32::from(cost) + 1);
            words[backedge] = enc_b(-i32::from(cost) - 1);
            words[backedge + 1] = OUT_OF_FUEL_BRK;
            assert!(verify_aarch64_metered_blob(words, policy).is_ok(), "cost {cost}");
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
            Err(e) => panic!("Lean tenantVerifiedLoop rejected: {}", e.reason()),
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
            Err(e) => panic!("Lean tenantVerifiedHostcall rejected: {}", e.reason()),
        };
        assert!(hc_proof.hostcall_count() == 1);
        assert!(hc_proof.fuel_check_count() == 0);
        assert!(hc_proof.tenant_mem_count() == 0);
    }

    /// The invariant (proved: lean/BlazeAarch64/BinaryVerifier.lean): `verifyAarch64Blob_sound` —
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
                Err(e) => panic!("seed failed baseline Strict verify: {}", e.reason()),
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
                    Err(SfiVerifyError::UnverifiedHostcallTrampoline { index: 11, .. })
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
            Err(e) => panic!("valid Uxtw4GiB ldr/str rejected: {}", e.reason()),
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
            enc_ldur(3, 5, SLICE_BASE_REG, 24),                            // 8: ldur x5, [x26, #24]
            enc_stur(3, 5, SLICE_BASE_REG, 32),                            // 9: stur x5, [x26, #32]
            enc_subs_imm(FUEL_REG, FUEL_REG, 1),                           // 10: subs x27, x27, #1
            enc_b_cond(COND_LE, 3),                                        // 11: b.le +3 -> 14 (brk)
            enc_b_cond(0b0001 /* NE */, -12),                              // 12: b.ne -12 -> 0 (ldr uxtw)
            AARCH64_RET,                                                   // 13: ret x30
            enc_brk(0xFE12),                                               // 14: brk #0xfe12
        ];
        let full_proof = match verify_aarch64_blob(&all_widths, SfiVerifyPolicy::Uxtw4GiB) {
            Ok(p) => p,
            Err(e) => panic!("valid all-width Uxtw4GiB loop rejected: {}", e.reason()),
        };
        assert!(full_proof.tenant_mem_count() == 10);
        assert!(full_proof.fuel_check_count() == 1);
    }

    #[test]
    fn uxtw_4gib_rejects_scaled_sxtw_wrong_base_and_cross_policy_escapes() {
        // 1. Scaled `ldr x1, [x26, w0, uxtw #3]` (`S = 1`) MUST be rejected loudly:
        let scaled_ldr = [
            enc_ldr_reg_ext(3, 1, SLICE_BASE_REG, 0, EXT_OPT_UXTW, true),
            AARCH64_RET,
        ];
        assert!(matches!(
            verify_aarch64_blob(&scaled_ldr, SfiVerifyPolicy::Uxtw4GiB),
            Err(SfiVerifyError::InvalidUxtwExtension {
                index: 0,
                option: EXT_OPT_UXTW,
                scaled: true,
                ..
            })
        ));

        // 2. Scaled `str x1, [x26, w0, uxtw #3]` (`S = 1`) MUST be rejected loudly:
        let scaled_str = [
            enc_str_reg_ext(3, 1, SLICE_BASE_REG, 0, EXT_OPT_UXTW, true),
            AARCH64_RET,
        ];
        assert!(matches!(
            verify_aarch64_blob(&scaled_str, SfiVerifyPolicy::Uxtw4GiB),
            Err(SfiVerifyError::InvalidUxtwExtension {
                index: 0,
                option: EXT_OPT_UXTW,
                scaled: true,
                ..
            })
        ));

        // 3. Sign-extending `ldr/str [x26, w0, sxtw]` (`option = 0b110`) MUST be rejected loudly:
        let sxtw_ldr = [
            enc_ldr_reg_ext(3, 1, SLICE_BASE_REG, 0, EXT_OPT_SXTW, false),
            AARCH64_RET,
        ];
        assert!(matches!(
            verify_aarch64_blob(&sxtw_ldr, SfiVerifyPolicy::Uxtw4GiB),
            Err(SfiVerifyError::InvalidUxtwExtension {
                index: 0,
                option: EXT_OPT_SXTW,
                scaled: false,
                ..
            })
        ));
        let sxtw_str = [
            enc_str_reg_ext(3, 1, SLICE_BASE_REG, 0, EXT_OPT_SXTW, false),
            AARCH64_RET,
        ];
        assert!(matches!(
            verify_aarch64_blob(&sxtw_str, SfiVerifyPolicy::Uxtw4GiB),
            Err(SfiVerifyError::InvalidUxtwExtension {
                index: 0,
                option: EXT_OPT_SXTW,
                scaled: false,
                ..
            })
        ));

        // 4. Sign-extending `sxtx` (`0b111`) and 64-bit `lsl` (`0b011`) MUST be rejected under `Uxtw4GiB`:
        let sxtx_ldr = [
            enc_ldr_reg_ext(3, 1, SLICE_BASE_REG, 0, EXT_OPT_SXTX, false),
            AARCH64_RET,
        ];
        assert!(matches!(
            verify_aarch64_blob(&sxtx_ldr, SfiVerifyPolicy::Uxtw4GiB),
            Err(SfiVerifyError::InvalidUxtwExtension {
                index: 0,
                option: EXT_OPT_SXTX,
                scaled: false,
                ..
            })
        ));
        let lsl64_ldr = [enc_ldr_reg64(1, SLICE_BASE_REG, 0), AARCH64_RET];
        assert!(matches!(
            verify_aarch64_blob(&lsl64_ldr, SfiVerifyPolicy::Uxtw4GiB),
            Err(SfiVerifyError::InvalidUxtwExtension {
                index: 0,
                option: EXT_OPT_LSL,
                scaled: false,
                ..
            })
        ));

        // 5. Wrong base register (`x5` or `sp`) with `uxtw` MUST be rejected as `DisallowedMemoryBase`:
        let wrong_base = [
            enc_ldr_reg_ext(3, 1, 5, 0, EXT_OPT_UXTW, false),
            AARCH64_RET,
        ];
        assert!(matches!(
            verify_aarch64_blob(&wrong_base, SfiVerifyPolicy::Uxtw4GiB),
            Err(SfiVerifyError::DisallowedMemoryBase { index: 0, .. })
        ));
        let sp_base = [
            enc_str_reg_ext(3, 1, SP_REG, 0, EXT_OPT_UXTW, false),
            AARCH64_RET,
        ];
        assert!(matches!(
            verify_aarch64_blob(&sp_base, SfiVerifyPolicy::Uxtw4GiB),
            Err(SfiVerifyError::DisallowedMemoryBase { index: 0, .. })
        ));

        // 6. Negative `ldur [x26, #-8]` escapes below slice base `x26` and MUST be rejected:
        let neg_ldur = [enc_ldur(3, 1, SLICE_BASE_REG, -8), AARCH64_RET];
        assert!(matches!(
            verify_aarch64_blob(&neg_ldur, SfiVerifyPolicy::Uxtw4GiB),
            Err(SfiVerifyError::UnprotectedTenantMemory { index: 0, .. })
        ));

        // 7. Clobbering pinned `x26` or leaking pinned `x23` as offset MUST be rejected:
        let clobber_base = [
            enc_ldr_reg_ext(3, SLICE_BASE_REG, SLICE_BASE_REG, 0, EXT_OPT_UXTW, false),
            AARCH64_RET,
        ];
        assert!(matches!(
            verify_aarch64_blob(&clobber_base, SfiVerifyPolicy::Uxtw4GiB),
            Err(SfiVerifyError::PinnedAbiRegModified { index: 0, reg: SLICE_BASE_REG, .. })
        ));
        let reserved_offset = [
            enc_ldr_reg_ext(3, 1, SLICE_BASE_REG, HOSTCALL_TABLE_REG, EXT_OPT_UXTW, false),
            AARCH64_RET,
        ];
        assert!(matches!(
            verify_aarch64_blob(&reserved_offset, SfiVerifyPolicy::Uxtw4GiB),
            Err(SfiVerifyError::UnprotectedTenantMemory {
                index: 0,
                offset_reg: HOSTCALL_TABLE_REG,
                ..
            })
        ));

        // 8. Cross-policy isolation: unmasked `uxtw` MUST NOT pass under `Basic` or `AndMaskPht`!
        let valid_uxtw = [
            enc_ldr_reg_ext(3, 1, SLICE_BASE_REG, 0, EXT_OPT_UXTW, false),
            AARCH64_RET,
        ];
        assert!(matches!(
            verify_aarch64_blob(&valid_uxtw, SfiVerifyPolicy::Basic),
            Err(SfiVerifyError::InvalidUxtwExtension { index: 0, option: EXT_OPT_UXTW, .. })
        ));
        assert!(matches!(
            verify_aarch64_blob(&valid_uxtw, SfiVerifyPolicy::AndMaskPht),
            Err(SfiVerifyError::InvalidUxtwExtension { index: 0, option: EXT_OPT_UXTW, .. })
        ));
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
            Err(e) => panic!("valid AndMaskPht load rejected: {}", e.reason()),
        };
        assert!(proof.policy() == SfiVerifyPolicy::AndMaskPht);
        assert!(proof.tenant_mem_count() == 1);

        // 2. Store + narrow byte load with commutative `and rm, x25, rn`:
        let valid_store_and_byte = [
            enc_and_reg(2, 3, SLICE_MASK_REG),
            enc_str_reg64(1, SLICE_BASE_REG, 2),
            enc_and_reg(4, SLICE_MASK_REG, 5),
            enc_ldr_reg_ext(0, 6, SLICE_BASE_REG, 4, EXT_OPT_LSL, false),
            AARCH64_RET,
        ];
        let proof2 = match verify_aarch64_blob(&valid_store_and_byte, SfiVerifyPolicy::AndMaskPht) {
            Ok(p) => p,
            Err(e) => panic!("valid AndMaskPht store+ldrb rejected: {}", e.reason()),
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
