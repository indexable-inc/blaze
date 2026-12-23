//! The AArch64 instructions a layout completes at a site, in one home: the segment's
//! [`crate::image::lay_out`] and blaze-export's whole-program layout both patch through these.
//!
//! Each encoder takes the instruction the record holds (its registers stand) and returns it
//! completed, or [`ImageError::A64Reach`] naming the function, site and target. Encodings: the
//! Arm Architecture Reference Manual (ADRP, LDR (immediate, unsigned offset), ADD (immediate),
//! BL, BLR, NOP).

use blaze_own::blaze_int::Cast;

use crate::image::ImageError;
use crate::record::Symbol;

/// `nop`.
pub const NOP: u32 = 0xD503_201F;
/// `adrp`: bit 31 and bits 28..24 fixed.
pub const ADRP: (u32, u32) = (0x9F00_0000, 0x9000_0000);
/// `ldr Xt, [Xn, #imm12 * 8]` (64-bit, unsigned offset).
pub const LDR64: (u32, u32) = (0xFFC0_0000, 0xF940_0000);
/// `add Xd, Xn, #imm12` (64-bit, no shift).
pub const ADD64: (u32, u32) = (0xFFC0_0000, 0x9100_0000);
/// `blr Xn`.
pub const BLR: (u32, u32) = (0xFFFF_FC1F, 0xD63F_0000);
/// `bl imm26`.
pub const BL: (u32, u32) = (0xFC00_0000, 0x9400_0000);

/// `n` rounded up to a multiple of `to`, a power of two.
pub fn up(n: u64, to: u64) -> u64 {
    assert!(to.is_power_of_two(), "alignment must be a power of two");
    let mask = to.strict_sub(1);
    assert!(n.checked_add(mask).is_some(), "aligned offset exceeds u64");
    n.strict_add(mask) & !mask
}

/// The little-endian word at `at`; the caller checked `at + 4 <= code.len()`.
pub fn read32(code: &[u8], at: u64) -> u32 {
    let a = Cast::<u64, usize>::narrow_or_stop(at);
    u32::from_le_bytes(crate::field(code, a))
}

/// Writes `value` little-endian at `at`; the caller checked `at + 4 <= code.len()`.
pub fn write32(code: &mut [u8], at: u64, value: u32) {
    let a = Cast::<u64, usize>::narrow_or_stop(at);
    crate::put_field(code, a, value.to_le_bytes());
}

/// The instruction at `at`, refused unless it is the `want` the site says.
/// A generic `LDR64` relocation must be relaxable to ADD. Polls use a
/// separate, exact form because they deliberately load into XZR.
pub fn expect(code: &[u8], at: u64, (mask, value): (u32, u32), symbol: Symbol, want: &'static str) -> Result<u32, ImageError> {
    let invalid = ImageError::NotInstruction { symbol, at, want };
    if at & 3 != 0 || Cast::<usize, u64>::widen(code.len()).saturating_sub(at) < 4 {
        return Err(invalid);
    }
    let inst = read32(code, at);
    if inst & mask != value {
        return Err(invalid);
    }
    if (mask, value) == LDR64 && inst & 31 == 31 {
        return Err(ImageError::NotInstruction { symbol, at, want: "a GOT load into a register other than xzr" });
    }
    Ok(inst)
}

/// An instruction field that cannot hold its target: the instruction at `from` (`what`: which
/// instruction and its reach) asked to reach `to`. Every encoder here that can miss says so with
/// it; its caller names the function or slot the instruction is in (rule 19).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OutOfReach {
    pub what: &'static str,
    pub from: u64,
    pub to: u64,
}

impl core::fmt::Display for OutOfReach {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let OutOfReach { what, from, to } = *self;
        write!(f, "{what}: {to:#x} is out of reach of {from:#x}")
    }
}

impl core::error::Error for OutOfReach {}

/// What [`adrp_to`] says when the page is past its reach.
pub const ADRP_REACH: &str = "adrp (4 GiB of pages)";

const fn low_u32(value: u64) -> u32 {
    let [a, b, c, d, ..] = value.to_le_bytes();
    u32::from_le_bytes([a, b, c, d])
}

const fn low_u16(value: u64) -> u16 {
    let [a, b, ..] = value.to_le_bytes();
    u16::from_le_bytes([a, b])
}

const fn widen_u16(value: u16) -> u32 {
    let [a, b] = value.to_le_bytes();
    u32::from_le_bytes([a, b, 0, 0])
}

const fn sign_extend(value: u32, bits: u32) -> i64 {
    let [a, b, c, d] = value.to_le_bytes();
    let wide = i64::from_le_bytes([a, b, c, d, 0, 0, 0, 0]);
    let shift = i64::BITS.strict_sub(bits);
    wide.strict_shl(shift).strict_shr(shift)
}

/// The one `adrp` encoder (every layout and the launcher's thunks call it): `inst` (an `adrp`:
/// its opcode bits and register stand, its immediate is replaced) at `pc`, made to reach the
/// 4 KiB page of `to` (A64 "ADRP": `Xd = (PC & ~0xFFF) + (imm21 << 12)`), or [`OutOfReach`] when
/// the pages are not within the signed 21-bit field (plus or minus 4 GiB).
pub const fn adrp_to(inst: u32, pc: u64, to: u64) -> Result<u32, OutOfReach> {
    if inst & ADRP.0 != ADRP.1 {
        return Err(OutOfReach { what: "expected adrp instruction", from: pc, to });
    }
    // The difference of two 52-bit page numbers fits in a signed 64-bit word.
    let pages = (to >> 12).cast_signed().strict_sub((pc >> 12).cast_signed());
    if pc & 3 != 0 || pages < -(1i64 << 20) || pages >= (1i64 << 20) {
        return Err(OutOfReach { what: ADRP_REACH, from: pc, to });
    }
    let imm = low_u32(pages.cast_unsigned()) & 0x1F_FFFF;
    Ok((inst & 0x9F00_001F) | ((imm & 3) << 29) | (((imm >> 2) & 0x7_FFFF) << 5))
}

/// The low 12 bits of `to`, scaled by the access size `1 << scale_log2`, into imm12 (bits
/// 10..21) of an `add` (scale 0) or an `ldr`/`str` (unsigned offset) `inst`; `None` when the low
/// bits are not a multiple of the access size or the relocation disagrees with the opcode.
pub const fn lo12(inst: u32, to: u64, scale_log2: u8) -> Option<u32> {
    let scale = if inst & 0x1FC0_0000 == 0x1100_0000 {
        // ADD/SUB immediate, either width, with or without flags. The shift must be zero.
        0
    } else if inst & LDST_UIMM.0 == LDST_UIMM.1 {
        let size = (inst >> 30).to_le_bytes()[0];
        let opc = (inst >> 22) & 3;
        if inst & (1 << 26) != 0 && opc >= 2 {
            // SIMD Q uses size=00. For integer loads opc[1] instead selects sign extension.
            if size != 0 {
                return None;
            }
            4
        } else {
            if opc == 3 && size >= 2 {
                return None;
            }
            size
        }
    } else {
        return None;
    };
    let low = low_u32(to) & 0xFFF;
    let shift = Cast::<u8, u32>::widen(scale);
    if scale_log2 != scale || low.trailing_zeros() < shift {
        return None;
    }
    Some((inst & !(0xFFF << 10)) | (low.strict_shr(shift) << 10))
}

/// [`adrp_to`] in a placed function `symbol`: its refusal names the function and the site.
pub fn adrp(inst: u32, pc: u64, to: u64, symbol: Symbol) -> Result<u32, ImageError> {
    adrp_to(inst, pc, to).map_err(|cause| ImageError::A64Reach { symbol, cause })
}

/// `ldr Xt, [Xn, #lo12(to)]`; `to` is 8-aligned (an import word).
pub fn ldr_lo12(inst: u32, to: u64) -> u32 {
    assert!(inst & LDR64.0 == LDR64.1, "expected 64-bit ldr");
    match lo12(inst, to, 3) {
        Some(load) => load,
        None => panic!("64-bit import word must be 8-aligned, got {to:#x}"),
    }
}

/// `add Xd, Xn, #lo12(to)`, from an `add` or from the `ldr` it replaces (same registers).
pub fn add_lo12(inst: u32, to: u64) -> u32 {
    if inst & ADD64.0 != ADD64.1 {
        assert!(inst & LDR64.0 == LDR64.1, "expected unshifted 64-bit add or ldr");
        assert!(inst & 31 != 31, "relaxing ldr xzr to add would overwrite sp");
    }
    ADD64.1 | ((low_u32(to) & 0xFFF) << 10) | (inst & 0x3FF)
}

/// `bl to` at `pc`.
pub fn bl(pc: u64, to: u64, symbol: Symbol) -> Result<u32, ImageError> {
    let imm = words(pc, to, 26, "bl (128 MiB)")
        .map_err(|cause| ImageError::A64Reach { symbol, cause })?;
    Ok(BL.1 | imm)
}

/// Where the `bl` at `pc` goes, or `None` when `inst` is not a `bl`.
pub fn bl_target(inst: u32, pc: u64) -> Option<u64> {
    if inst & BL.0 != BL.1 {
        return None;
    }
    branch_target(inst, pc)
}

/// Where the `adrp` at `pc` plus the `add` after it point, or `None` when they are not that pair.
pub fn adrp_add_target(first: u32, second: u32, pc: u64) -> Option<u64> {
    adrp_pair_target(first, second, pc, ADD64, 1)
}

/// Where the `adrp` at `pc` plus the `ldr` after it load from, or `None` for an unrelated pair.
pub fn adrp_ldr_target(first: u32, second: u32, pc: u64) -> Option<u64> {
    adrp_pair_target(first, second, pc, LDR64, 8)
}

fn adrp_pair_target(first: u32, second: u32, pc: u64, form: (u32, u32), scale: u64) -> Option<u64> {
    let rd = first & 31;
    // ADRP discards writes to XZR, whereas register 31 as a base denotes SP.
    if pc & 3 != 0 || first & ADRP.0 != ADRP.1 || second & form.0 != form.1 || rd == 31 || rd != ((second >> 5) & 31) {
        return None;
    }
    let imm = (((first >> 5) & 0x7_FFFF) << 2) | ((first >> 29) & 3);
    let page = plus(pc & !0xFFF, sign_extend(imm, 21) << 12)?;
    page.checked_add(u64::from((second >> 10) & 0xFFF).checked_mul(scale)?)
}

// The words every stub, thunk, terminator scan and fault reader writes or recognises, in one
// home (`tools/homes.txt`): the private constant blocks in blaze-export, blaze-launch-rt,
// blaze-cli, blaze-ladder, blaze-native, blaze-tier and blaze-inproc port onto
// these. Encodings: the Arm ARM, section C6.2, each form's page named at it. blaze-emit's
// `enc.rs` keeps the codegen's full instruction set over its own register type; the forms
// both need (`movz`, `b`, `brk`, `ret`, ...) move here and `enc.rs` calls them.

/// A general register `x0`..`x30`, or 31: `sp` or `xzr` by the instruction's reading.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Reg(u8);

impl Reg {
    /// Register `n`; a number past 31 is no register (a compile error in a constant).
    pub const fn new(n: u8) -> Reg {
        assert!(n < 32, "an AArch64 general register is 0..=31");
        Reg(n)
    }

    pub const fn number(self) -> u32 {
        u32::from_le_bytes([self.0, 0, 0, 0])
    }

    /// `x16`, `ip0`: the register a veneer or PLT stub branches through.
    pub const X16: Reg = Reg(16);
    /// `x17`, `ip1`.
    pub const X17: Reg = Reg(17);
    /// `x29`, the frame pointer.
    pub const FP: Reg = Reg(29);
    /// `x30`, the link register.
    pub const LR: Reg = Reg(30);
    /// 31 read as the stack pointer (`add`, a load's base, `stp`'s base).
    pub const SP: Reg = Reg(31);
    /// 31 read as the zero register (`orr`, `movz`'s absent source, `cbz`).
    pub const ZR: Reg = Reg(31);
}

/// `ret` (C6.2.254): `ret x30`.
pub const RET: u32 = 0xD65F_03C0;
/// `ret xN`.
pub const RET_REG: (u32, u32) = (0xFFFF_FC1F, 0xD65F_0000);
/// `retaa` (C6.2.255): `ret` authenticating `x30` with key A.
pub const RETAA: u32 = 0xD65F_0BFF;
/// `retab`: with key B.
pub const RETAB: u32 = 0xD65F_0FFF;
/// `br xN` (C6.2.37).
pub const BR: (u32, u32) = (0xFFFF_FC1F, 0xD61F_0000);
/// `br x16`: a veneer's or stub's jump.
pub const BR_X16: u32 = 0xD61F_0200;
/// `blr x16`.
pub const BLR_X16: u32 = 0xD63F_0200;
/// `brk #imm16` (C6.2.40).
pub const BRK: (u32, u32) = (0xFFE0_001F, 0xD420_0000);
/// `udf #imm16` (C6.2.387): permanently undefined.
pub const UDF: (u32, u32) = (0xFFFF_0000, 0x0000_0000);
/// `b imm26` (C6.2.26).
pub const B: (u32, u32) = (0xFC00_0000, 0x1400_0000);
/// `b` or `bl`: bit 31 is the link.
pub const B_OR_BL: (u32, u32) = (0x7C00_0000, 0x1400_0000);
/// `b.cond imm19` (C6.2.27).
pub const B_COND: (u32, u32) = (0xFF00_0010, 0x5400_0000);
/// `cbz`/`cbnz` either width (C6.2.47, 46): bit 31 the width, bit 24 the sense.
pub const CB: (u32, u32) = (0x7E00_0000, 0x3400_0000);
/// `adr` (C6.2.10).
pub const ADR: (u32, u32) = (0x9F00_0000, 0x1000_0000);
/// `ldr xT, <literal>` (C6.2.167, 64-bit).
pub const LDR64_LITERAL: (u32, u32) = (0xFF00_0000, 0x5800_0000);
/// `movz xD` (C6.2.226, 64-bit); [`MOVK64`], [`MOVN64`] and the `w` forms by the opcode bits.
pub const MOVZ64: (u32, u32) = (0xFF80_0000, 0xD280_0000);
/// `movk xD` (C6.2.225).
pub const MOVK64: (u32, u32) = (0xFF80_0000, 0xF280_0000);
/// `movn xD` (C6.2.227).
pub const MOVN64: (u32, u32) = (0xFF80_0000, 0x9280_0000);
/// `stp xT, xT2, [xN, #off]!` (C6.2.288, 64-bit pre-index).
pub const STP64_PRE: (u32, u32) = (0xFFC0_0000, 0xA980_0000);
/// `ldp xT, xT2, [xN], #off` (C6.2.164, 64-bit post-index).
pub const LDP64_POST: (u32, u32) = (0xFFC0_0000, 0xA8C0_0000);
/// A load or store of a register, unsigned offset, any size (C4.1.4's class).
pub const LDST_UIMM: (u32, u32) = (0x3B00_0000, 0x3900_0000);

/// `stp x29, x30, [sp, #-16]!`: a frame's first word.
pub const STP_FP_LR: u32 = 0xA9BF_7BFD;
/// `mov x29, sp`.
pub const MOV_FP_SP: u32 = 0x9100_03FD;
/// `ldp x29, x30, [sp], #16`.
pub const LDP_FP_LR: u32 = 0xA8C1_7BFD;

/// Check the linear image distance before narrowing. The negative limit is inclusive.
const fn delta(pc: u64, to: u64, half: u64) -> Option<i64> {
    let distance = pc.abs_diff(to);
    if pc & 3 != 0 || distance > half || (to >= pc && distance == half) {
        return None;
    }
    Some(to.wrapping_sub(pc).cast_signed())
}

/// `pc + delta` for a field's sign-extended offset.
const fn plus(pc: u64, delta: i64) -> Option<u64> {
    if pc & 3 != 0 {
        return None;
    }
    pc.checked_add_signed(delta)
}

/// A pc-relative word offset `to - pc` in a signed `bits`-bit field of words, or `what`'s reach.
const fn words(pc: u64, to: u64, bits: u32, what: &'static str) -> Result<u32, OutOfReach> {
    let Some(delta) = delta(pc, to, 2u64.strict_shl(bits)) else {
        return Err(OutOfReach { what, from: pc, to });
    };
    if to & 3 != 0 {
        return Err(OutOfReach { what, from: pc, to });
    }
    Ok(low_u32((delta >> 2).cast_unsigned()) & 1u32.strict_shl(bits).strict_sub(1))
}

/// The field of `bits` bits at `shift` of `inst`, sign-extended, as a byte offset of words.
const fn field_words(inst: u32, shift: u32, bits: u32) -> i64 {
    sign_extend(inst.strict_shr(shift), bits) << 2
}

/// `ret xN`.
pub const fn ret(rn: Reg) -> u32 {
    RET_REG.1 | (rn.number() << 5)
}

/// Whether `inst` returns: `ret xN`, `retaa` or `retab`.
pub const fn is_ret(inst: u32) -> bool {
    inst & RET_REG.0 == RET_REG.1 || inst == RETAA || inst == RETAB
}

/// `br xN`.
pub const fn br(rn: Reg) -> u32 {
    BR.1 | (rn.number() << 5)
}

/// `blr xN`.
pub const fn blr(rn: Reg) -> u32 {
    BLR.1 | (rn.number() << 5)
}

/// `brk #imm16`: a trap whose immediate says why ([`crate::trap`]).
pub const fn brk(imm16: u16) -> u32 {
    BRK.1 | (widen_u16(imm16) << 5)
}

/// The immediate of `brk #imm16`, when `inst` is one.
pub const fn brk_code(inst: u32) -> Option<u16> {
    match inst & BRK.0 == BRK.1 {
        true => {
            let [a, b, ..] = (inst >> 5).to_le_bytes();
            Some(u16::from_le_bytes([a, b]))
        }
        false => None,
    }
}

/// Whether control never falls through `inst`: `b`, `br`, a return, `brk` or `udf` (what a
/// layout scan or an unwinder takes as the end of a run of code).
pub const fn is_terminator(inst: u32) -> bool {
    inst & B.0 == B.1 || inst & BR.0 == BR.1 || is_ret(inst) || inst & BRK.0 == BRK.1 || inst & UDF.0 == UDF.1
}

/// `b to` at `pc` (plus or minus 128 MiB).
pub const fn b(pc: u64, to: u64) -> Result<u32, OutOfReach> {
    match words(pc, to, 26, "b (128 MiB)") {
        Ok(imm) => Ok(B.1 | imm),
        Err(e) => Err(e),
    }
}

/// Where the `b` or `bl` at `pc` goes, or `None` when `inst` is neither.
pub const fn branch_target(inst: u32, pc: u64) -> Option<u64> {
    match inst & B_OR_BL.0 == B_OR_BL.1 {
        true => plus(pc, field_words(inst, 0, 26)),
        false => None,
    }
}

/// `cbz xT, to` at `pc` (plus or minus 1 MiB).
pub const fn cbz(rt: Reg, pc: u64, to: u64) -> Result<u32, OutOfReach> {
    match words(pc, to, 19, "cbz (1 MiB)") {
        Ok(imm) => Ok(0xB400_0000 | (imm << 5) | rt.number()),
        Err(e) => Err(e),
    }
}

/// `cbnz xT, to` at `pc` (plus or minus 1 MiB).
pub const fn cbnz(rt: Reg, pc: u64, to: u64) -> Result<u32, OutOfReach> {
    match words(pc, to, 19, "cbnz (1 MiB)") {
        Ok(imm) => Ok(0xB500_0000 | (imm << 5) | rt.number()),
        Err(e) => Err(e),
    }
}

/// Where the `cbz`/`cbnz` (either width) or `b.cond` at `pc` goes, or `None` when it is none.
pub const fn cond_target(inst: u32, pc: u64) -> Option<u64> {
    match inst & CB.0 == CB.1 || inst & B_COND.0 == B_COND.1 {
        true => plus(pc, field_words(inst, 5, 19)),
        false => None,
    }
}

/// `ldr xT, to` (a literal load) at `pc`: `to` 4-aligned within plus or minus 1 MiB.
pub const fn ldr_literal(rt: Reg, pc: u64, to: u64) -> Result<u32, OutOfReach> {
    match words(pc, to, 19, "ldr literal (1 MiB)") {
        Ok(imm) => Ok(LDR64_LITERAL.1 | (imm << 5) | rt.number()),
        Err(e) => Err(e),
    }
}

/// `adr xD, to` at `pc`: any byte within plus or minus 1 MiB.
pub const fn adr(rd: Reg, pc: u64, to: u64) -> Result<u32, OutOfReach> {
    let Some(delta) = delta(pc, to, 1u64 << 20) else {
        return Err(OutOfReach { what: "adr (1 MiB)", from: pc, to });
    };
    let imm = low_u32(delta.cast_unsigned()) & 0x1F_FFFF;
    Ok(ADR.1 | ((imm & 3) << 29) | ((imm >> 2) << 5) | rd.number())
}

/// Where the `adr` at `pc` points, or `None` when `inst` is no `adr`.
pub const fn adr_target(inst: u32, pc: u64) -> Option<u64> {
    if inst & ADR.0 != ADR.1 {
        return None;
    }
    let imm = (((inst >> 5) & 0x7_FFFF) << 2) | ((inst >> 29) & 3);
    plus(pc, sign_extend(imm, 21))
}

const fn halfword(hw: u8, count: u8) -> u32 {
    assert!(hw < count, "move halfword exceeds register width");
    u32::from_le_bytes([hw, 0, 0, 0]) << 21
}

/// `movz xD, #imm16, lsl #(16 * hw)`, `hw` 0..=3.
pub const fn movz(rd: Reg, imm16: u16, hw: u8) -> u32 {
    MOVZ64.1 | halfword(hw, 4) | (widen_u16(imm16) << 5) | rd.number()
}

/// `movk xD, #imm16, lsl #(16 * hw)`: the other 48 bits kept.
pub const fn movk(rd: Reg, imm16: u16, hw: u8) -> u32 {
    MOVK64.1 | halfword(hw, 4) | (widen_u16(imm16) << 5) | rd.number()
}

/// `movn xD, #imm16, lsl #(16 * hw)`: `!(imm16 << 16 * hw)`.
pub const fn movn(rd: Reg, imm16: u16, hw: u8) -> u32 {
    MOVN64.1 | halfword(hw, 4) | (widen_u16(imm16) << 5) | rd.number()
}

/// `movz wD, #imm16, lsl #(16 * hw)`, `hw` 0..=1 (`mov w0, #n`).
pub const fn movz_w(rd: Reg, imm16: u16, hw: u8) -> u32 {
    0x5280_0000 | halfword(hw, 2) | (widen_u16(imm16) << 5) | rd.number()
}

/// `movk wD, #imm16, lsl #(16 * hw)`, `hw` 0..=1.
pub const fn movk_w(rd: Reg, imm16: u16, hw: u8) -> u32 {
    0x7280_0000 | halfword(hw, 2) | (widen_u16(imm16) << 5) | rd.number()
}

/// `movn wD, #imm16, lsl #(16 * hw)`, `hw` 0..=1.
pub const fn movn_w(rd: Reg, imm16: u16, hw: u8) -> u32 {
    0x1280_0000 | halfword(hw, 2) | (widen_u16(imm16) << 5) | rd.number()
}

/// `value` into `xD` in the fixed four-word form (`movz` then three `movk`), the one a stub or a
/// patched site keeps so a later value fits the same bytes. The shortest form is the
/// codegen's (blaze-emit picks `movn`, `orr` or fewer words).
pub const fn mov_u64_fixed(rd: Reg, value: u64) -> [u32; 4] {
    [
        movz(rd, low_u16(value), 0),
        movk(rd, low_u16(value >> 16), 1),
        movk(rd, low_u16(value >> 32), 2),
        movk(rd, low_u16(value >> 48), 3),
    ]
}

/// The value a [`mov_u64_fixed`] sequence writes, or `None` when the words are not that form
/// into one register.
pub const fn mov_u64_fixed_value(words: [u32; 4]) -> Option<u64> {
    let rd = words[0] & 0x1F;
    let mut value = 0u64;
    let mut at = 0usize;
    while at < 4 {
        let form = if at == 0 { MOVZ64 } else { MOVK64 };
        let inst = words[at];
        if inst & form.0 != form.1 || inst & 0x1F != rd || ((inst >> 21).to_le_bytes()[0] & 3) != at.to_le_bytes()[0] {
            return None;
        }
        let [a, b, ..] = (inst >> 5).to_le_bytes();
        value |= u64::from_le_bytes([a, b, 0, 0, 0, 0, 0, 0]) << (16 * at);
        at += 1;
    }
    Some(value)
}

/// `mov xD, xM` (`orr xD, xzr, xM`, C6.2.224); not for `sp` ([`mov_sp`]).
pub const fn mov(rd: Reg, rm: Reg) -> u32 {
    0xAA00_03E0 | (rm.number() << 16) | rd.number()
}

/// `mov xD, xN` where either is `sp` (`add xD, xN, #0`).
pub const fn mov_sp(rd: Reg, rn: Reg) -> u32 {
    ADD64.1 | (rn.number() << 5) | rd.number()
}

/// The scaled 7-bit field of a pair's byte offset, or `None` when it is no multiple of 8 in
/// -512..=504.
const fn pair_offset(off: i32) -> Option<u32> {
    match off % 8 == 0 && off >= -512 && off <= 504 {
        true => Some((off / 8).cast_unsigned() & 0x7F),
        false => None,
    }
}

/// `stp xT, xT2, [xN, #off]!` (pre-index), `off` a multiple of 8 in -512..=504.
pub const fn stp_pre(rt: Reg, rt2: Reg, rn: Reg, off: i32) -> Option<u32> {
    if rn.0 != 31 && (rn.0 == rt.0 || rn.0 == rt2.0) {
        return None;
    }
    match pair_offset(off) {
        Some(imm) => Some(STP64_PRE.1 | (imm << 15) | (rt2.number() << 10) | (rn.number() << 5) | rt.number()),
        None => None,
    }
}

/// `ldp xT, xT2, [xN], #off` (post-index), as [`stp_pre`].
pub const fn ldp_post(rt: Reg, rt2: Reg, rn: Reg, off: i32) -> Option<u32> {
    if rt.0 == rt2.0 || (rn.0 != 31 && (rn.0 == rt.0 || rn.0 == rt2.0)) {
        return None;
    }
    match pair_offset(off) {
        Some(imm) => Some(LDP64_POST.1 | (imm << 15) | (rt2.number() << 10) | (rn.number() << 5) | rt.number()),
        None => None,
    }
}

/// `stp xT, xT2, [xN, #off]` (signed offset), as [`stp_pre`].
pub const fn stp(rt: Reg, rt2: Reg, rn: Reg, off: i32) -> Option<u32> {
    match pair_offset(off) {
        Some(imm) => Some(0xA900_0000 | (imm << 15) | (rt2.number() << 10) | (rn.number() << 5) | rt.number()),
        None => None,
    }
}

/// `ldp xT, xT2, [xN, #off]` (signed offset), as [`stp_pre`].
pub const fn ldp(rt: Reg, rt2: Reg, rn: Reg, off: i32) -> Option<u32> {
    if rt.0 == rt2.0 {
        return None;
    }
    match pair_offset(off) {
        Some(imm) => Some(0xA940_0000 | (imm << 15) | (rt2.number() << 10) | (rn.number() << 5) | rt.number()),
        None => None,
    }
}

#[cfg(test)]
#[path = "a64_tests.rs"]
mod tests;
