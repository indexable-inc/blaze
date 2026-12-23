//! Pure `#![no_std]` x86-64 System V AMD64 machine-code encoder for `TierName::Optimizer`.
//!
//! Hardware register numbers match `blaze_tier::regs::x86_64` (and Intel/AMD SDM Vol. 2):
//! `RAX=0, RCX=1, RDX=2, RBX=3, RSP=4, RBP=5, RSI=6, RDI=7, R8..R15=8..15`; `XMM0..XMM15=0..15`.

use blaze_code::ByteSink;
use blaze_own::{Alloc, cap};

pub type XReg = u8;

pub const RAX: XReg = 0;
pub const RCX: XReg = 1;
pub const RDX: XReg = 2;
pub const RBX: XReg = 3;
pub const RSP: XReg = 4;
pub const RBP: XReg = 5;
pub const RSI: XReg = 6;
pub const RDI: XReg = 7;
pub const R8: XReg = 8;
pub const R9: XReg = 9;
pub const R10: XReg = 10;
pub const R11: XReg = 11;
pub const R12: XReg = 12;
pub const R13: XReg = 13;
pub const R14: XReg = 14;
pub const R15: XReg = 15;

/// x86-64 condition codes (`cc` low nibble of `0F 8x` / `0F 4x` / `0F 9x`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Cc {
    O = 0x0,
    No = 0x1,
    B = 0x2,  // unsigned < (CF=1)
    Ae = 0x3, // unsigned >= (CF=0)
    E = 0x4,  // == (ZF=1)
    Ne = 0x5, // != (ZF=0)
    Be = 0x6, // unsigned <= (CF=1 || ZF=1)
    A = 0x7,  // unsigned > (CF=0 && ZF=0)
    S = 0x8,  // sign (SF=1, negative)
    Ns = 0x9, // not sign (SF=0, non-negative)
    P = 0xa,  // parity (unordered FP)
    Np = 0xb, // not parity (ordered FP)
    L = 0xc,  // signed <
    Ge = 0xd, // signed >=
    Le = 0xe, // signed <=
    G = 0xf,  // signed >
}

impl Cc {
    #[inline]
    pub const fn code(self) -> u8 {
        match self {
            Cc::O => 0x0,
            Cc::No => 0x1,
            Cc::B => 0x2,
            Cc::Ae => 0x3,
            Cc::E => 0x4,
            Cc::Ne => 0x5,
            Cc::Be => 0x6,
            Cc::A => 0x7,
            Cc::S => 0x8,
            Cc::Ns => 0x9,
            Cc::P => 0xa,
            Cc::Np => 0xb,
            Cc::L => 0xc,
            Cc::Ge => 0xd,
            Cc::Le => 0xe,
            Cc::G => 0xf,
        }
    }

    #[inline]
    pub const fn invert(self) -> Self {
        match self {
            Cc::O => Cc::No,
            Cc::No => Cc::O,
            Cc::B => Cc::Ae,
            Cc::Ae => Cc::B,
            Cc::E => Cc::Ne,
            Cc::Ne => Cc::E,
            Cc::Be => Cc::A,
            Cc::A => Cc::Be,
            Cc::S => Cc::Ns,
            Cc::Ns => Cc::S,
            Cc::P => Cc::Np,
            Cc::Np => Cc::P,
            Cc::L => Cc::Ge,
            Cc::Ge => Cc::L,
            Cc::Le => Cc::G,
            Cc::G => Cc::Le,
        }
    }
}

#[inline]
fn rex(w: bool, r: XReg, x: XReg, b: XReg) -> u8 {
    assert!((r | x | b) < 16, "REX register outside 0..16");
    0x40 | (u8::from(w) << 3) | ((r >> 3) << 2) | ((x >> 3) << 1) | (b >> 3)
}

#[inline]
fn emit_rex(buf: &mut impl ByteSink, w: bool, r: XReg, x: XReg, b: XReg) {
    let byte = rex(w, r, x, b);
    if byte != 0x40 {
        buf.push(byte);
    }
}

#[inline]
fn modrm(md: u8, reg: XReg, rm: XReg) -> u8 {
    (md << 6) | ((reg & 7) << 3) | (rm & 7)
}

#[inline]
fn sib(scale_log2: u8, idx: XReg, base: XReg) -> u8 {
    (scale_log2 << 6) | ((idx & 7) << 3) | (base & 7)
}

/// Emits ModRM + optional SIB + displacement for `[base + disp]`.
fn emit_mem_base_disp(buf: &mut impl ByteSink, reg: XReg, base: XReg, disp: i32) {
    emit_mem_scaled_disp(buf, reg, base, disp, 1);
}

/// Only disp8 is scaled. An EVEX offset that is not a whole number of tuples
/// must use disp32 even when its unscaled byte offset would fit in i8.
#[inline]
fn emit_mem_scaled_disp(buf: &mut impl ByteSink, reg: XReg, base: XReg, disp: i32, scale: i32) {
    let b_lo = base & 7;
    if disp == 0 && b_lo != 5 {
        buf.push(modrm(0, reg, base));
        if b_lo == 4 {
            buf.push(sib(0, 4, 4)); // RSP/R12 requires SIB
        }
    } else if let (0, Ok(d8)) = (disp.strict_rem(scale), i8::try_from(disp.strict_div(scale))) {
        buf.push(modrm(1, reg, base));
        if b_lo == 4 {
            buf.push(sib(0, 4, 4));
        }
        buf.push(u8::from_le_bytes(d8.to_le_bytes()));
    } else {
        buf.push(modrm(2, reg, base));
        if b_lo == 4 {
            buf.push(sib(0, 4, 4));
        }
        buf.extend_from_slice(&disp.to_le_bytes());
    }
}

/// Emits ModRM + SIB + displacement for `[base + idx*(1<<scale_log2) + disp]`.
/// `idx` MUST NOT be `RSP` (4).
fn emit_mem_sib(buf: &mut impl ByteSink, reg: XReg, base: XReg, idx: XReg, scale_log2: u8, disp: i32) {
    assert_ne!(idx, RSP, "RSP cannot be SIB index register");
    assert!(scale_log2 < 4, "SIB scale exponent outside 0..4");
    let b_lo = base & 7;
    if disp == 0 && b_lo != 5 {
        buf.push(modrm(0, reg, 4));
        buf.push(sib(scale_log2, idx, base));
    } else if let Ok(d8) = i8::try_from(disp) {
        buf.push(modrm(1, reg, 4));
        buf.push(sib(scale_log2, idx, base));
        buf.push(u8::from_le_bytes(d8.to_le_bytes()));
    } else {
        buf.push(modrm(2, reg, 4));
        buf.push(sib(scale_log2, idx, base));
        buf.extend_from_slice(&disp.to_le_bytes());
    }
}

// --- Stack & Moves ---

pub fn push_r64(buf: &mut impl ByteSink, r: XReg) {
    emit_rex(buf, false, 0, 0, r);
    buf.push(0x50 | (r & 7));
}

pub fn pop_r64(buf: &mut impl ByteSink, r: XReg) {
    emit_rex(buf, false, 0, 0, r);
    buf.push(0x58 | (r & 7));
}

pub fn mov_rr(buf: &mut impl ByteSink, w64: bool, dst: XReg, src: XReg) {
    emit_rex(buf, w64, src, 0, dst);
    buf.push(0x89);
    buf.push(modrm(3, src, dst));
}

/// Optimal immediate materialization: `xor r32, r32` for 0, `mov r32, imm32` for u32,
/// sign-extended `mov r64, imm32` for i32, or `movabs r64, imm64`.
pub fn mov_imm64(buf: &mut cap::Vec<u8>, dst: XReg, val: u64) using alloc: Alloc<'_> {
    if val == 0 {
        // `xor dst32, dst32` (2-3 bytes, zero-extends to 64-bit, breaks dependency chain!).
        emit_rex(&mut (&mut *buf, alloc), false, dst, 0, dst);
        buf.push(0x31);
        buf.push(modrm(3, dst, dst));
    } else if let Ok(v32) = u32::try_from(val) {
        // `mov dst32, imm32` (5-6 bytes, zero-extends to 64-bit!).
        emit_rex(&mut (&mut *buf, alloc), false, 0, 0, dst);
        buf.push(0xb8 | (dst & 7));
        buf.extend_from_slice(&v32.to_le_bytes());
    } else if let Ok(s32) = i32::try_from(i64::from_le_bytes(val.to_le_bytes())) {
        // `mov dst64, sign_ext(imm32)` (7 bytes).
        buf.push(rex(true, 0, 0, dst));
        buf.push(0xc7);
        buf.push(modrm(3, 0, dst));
        buf.extend_from_slice(&s32.to_le_bytes());
    } else {
        // `movabs dst64, imm64` (10 bytes).
        buf.push(rex(true, 0, 0, dst));
        buf.push(0xb8 | (dst & 7));
        buf.extend_from_slice(&val.to_le_bytes());
    }
}

/// 3-operand `lea dst, [base + disp]` (`w64` = 64-bit or 32-bit zero-extending).
pub fn lea_base_disp(buf: &mut impl ByteSink, w64: bool, dst: XReg, base: XReg, disp: i32) {
    emit_rex(buf, w64, dst, 0, base);
    buf.push(0x8d);
    emit_mem_base_disp(buf, dst, base, disp);
}

/// 3-operand `lea dst, [base + idx*(1<<scale_log2) + disp]`: single-cycle `a + b*{1,2,4,8} + c`!
pub fn lea_sib(
    buf: &mut cap::Vec<u8>,
    w64: bool,
    dst: XReg,
    base: XReg,
    idx: XReg,
    scale_log2: u8,
    disp: i32,
) using alloc: Alloc<'_> {
    emit_rex(&mut (&mut *buf, alloc), w64, dst, idx, base);
    buf.push(0x8d);
    emit_mem_sib(&mut (&mut *buf, alloc), dst, base, idx, scale_log2, disp);
}

// --- ALU (Register-Register, Register-Imm, Unary, Shifts, Mul/Div) ---

/// Binary ALU reg-reg (`dst op= src`): `add=0x01, or=0x09, and=0x21, sub=0x29, xor=0x31, cmp=0x39`.
pub fn alu_rr(buf: &mut impl ByteSink, w64: bool, op: u8, dst: XReg, src: XReg) {
    emit_rex(buf, w64, src, 0, dst);
    buf.push(op);
    buf.push(modrm(3, src, dst));
}

/// Integer operand widths shared by the ALU, CRC32 and AVX2 broadcasts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OperandWidth {
    B8,
    B16,
    B32,
    B64,
}

/// Register operations whose byte and wider encodings differ only in bit zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SizedAlu {
    Add,
    Sub,
    Cmp,
}

/// Set `CF`/`OF`/`SF`/`ZF` at the requested operand width.
pub fn alu_rr_sized(
    buf: &mut cap::Vec<u8>,
    width: OperandWidth,
    op: SizedAlu,
    dst: XReg,
    src: XReg,
) using alloc: Alloc<'_> {
    let op_byte = match op {
        SizedAlu::Add => 0x00,
        SizedAlu::Sub => 0x28,
        SizedAlu::Cmp => 0x38,
    };
    let op_word = op_byte | 1;
    match width {
        OperandWidth::B8 => {
            if dst >= 4 || src >= 4 {
                buf.push(rex(false, src, 0, dst));
            }
            buf.push(op_byte);
            buf.push(modrm(3, src, dst));
        }
        OperandWidth::B16 => {
            buf.push(0x66);
            emit_rex(&mut (&mut *buf, alloc), false, src, 0, dst);
            buf.push(op_word);
            buf.push(modrm(3, src, dst));
        }
        OperandWidth::B32 => alu_rr(&mut (&mut *buf, alloc), false, op_word, dst, src),
        OperandWidth::B64 => alu_rr(&mut (&mut *buf, alloc), true, op_word, dst, src),
    }
}

/// Binary ALU reg-imm (`dst op= imm32`): `ext`: `add=0, or=1, and=4, sub=5, xor=6, cmp=7`.
pub fn alu_ri(buf: &mut impl ByteSink, w64: bool, ext: u8, dst: XReg, imm: i32) {
    assert!(ext < 8, "ALU opcode extension exceeds three bits");
    emit_rex(buf, w64, 0, 0, dst);
    if let Ok(d8) = i8::try_from(imm) {
        buf.push(0x83);
        buf.push(modrm(3, ext, dst));
        buf.push(u8::from_le_bytes(d8.to_le_bytes()));
    } else {
        buf.push(0x81);
        buf.push(modrm(3, ext, dst));
        buf.extend_from_slice(&imm.to_le_bytes());
    }
}

pub fn test_rr(buf: &mut impl ByteSink, w64: bool, a: XReg, b: XReg) {
    emit_rex(buf, w64, b, 0, a);
    buf.push(0x85);
    buf.push(modrm(3, b, a));
}

pub fn test_ri(buf: &mut cap::Vec<u8>, w64: bool, a: XReg, imm: u32) using alloc: Alloc<'_> {
    emit_rex(&mut (&mut *buf, alloc), w64, 0, 0, a);
    buf.push(0xf7);
    buf.push(modrm(3, 0, a));
    buf.extend_from_slice(&imm.to_le_bytes());
}

pub fn neg_r(buf: &mut cap::Vec<u8>, w64: bool, dst: XReg) using alloc: Alloc<'_> {
    emit_rex(&mut (&mut *buf, alloc), w64, 0, 0, dst);
    buf.push(0xf7);
    buf.push(modrm(3, 3, dst));
}

pub fn not_r(buf: &mut cap::Vec<u8>, w64: bool, dst: XReg) using alloc: Alloc<'_> {
    emit_rex(&mut (&mut *buf, alloc), w64, 0, 0, dst);
    buf.push(0xf7);
    buf.push(modrm(3, 2, dst));
}

/// `imul dst, src` (2-operand signed/unsigned low-bits multiply).
pub fn imul_rr(buf: &mut cap::Vec<u8>, w64: bool, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    emit_rex(&mut (&mut *buf, alloc), w64, dst, 0, src);
    buf.push(0x0f);
    buf.push(0xaf);
    buf.push(modrm(3, dst, src));
}

/// 3-operand `imul dst, src, imm32`!
pub fn imul_rri(buf: &mut cap::Vec<u8>, w64: bool, dst: XReg, src: XReg, imm: i32) using alloc: Alloc<'_> {
    emit_rex(&mut (&mut *buf, alloc), w64, dst, 0, src);
    if let Ok(d8) = i8::try_from(imm) {
        buf.push(0x6b);
        buf.push(modrm(3, dst, src));
        buf.push(u8::from_le_bytes(d8.to_le_bytes()));
    } else {
        buf.push(0x69);
        buf.push(modrm(3, dst, src));
        buf.extend_from_slice(&imm.to_le_bytes());
    }
}

/// `mul r64` (`RDX:RAX = RAX * src`, unsigned 128-bit product — powers magic-multiply `udiv` & `umulhi`!).
pub fn mul_r64(buf: &mut cap::Vec<u8>, src: XReg) using alloc: Alloc<'_> {
    buf.push(rex(true, 0, 0, src));
    buf.push(0xf7);
    buf.push(modrm(3, 4, src));
}

/// `imul r64` (`RDX:RAX = RAX * src`, signed 128-bit product — powers `smulhi`!).
pub fn imul_1op_r64(buf: &mut cap::Vec<u8>, src: XReg) using alloc: Alloc<'_> {
    buf.push(rex(true, 0, 0, src));
    buf.push(0xf7);
    buf.push(modrm(3, 5, src));
}

/// `div r64` (`RAX = RDX:RAX / src`, `RDX = RDX:RAX % src`, unsigned).
pub fn div_r64(buf: &mut cap::Vec<u8>, src: XReg) using alloc: Alloc<'_> {
    buf.push(rex(true, 0, 0, src));
    buf.push(0xf7);
    buf.push(modrm(3, 6, src));
}

/// `idiv r64` (`RAX = RDX:RAX / src`, `RDX = RDX:RAX % src`, signed).
pub fn idiv_r64(buf: &mut cap::Vec<u8>, src: XReg) using alloc: Alloc<'_> {
    buf.push(rex(true, 0, 0, src));
    buf.push(0xf7);
    buf.push(modrm(3, 7, src));
}

/// `cqo` (`RDX:RAX = sign_extend(RAX)`).
pub fn cqo(buf: &mut cap::Vec<u8>) using alloc: Alloc<'_> {
    buf.push(0x48);
    buf.push(0x99);
}

/// Shift/rotate by immediate `imm8`: `ext`: `rol=0, ror=1, shl=4, shr=5, sar=7`.
pub fn shift_ri(buf: &mut cap::Vec<u8>, w64: bool, ext: u8, dst: XReg, imm: u8) using alloc: Alloc<'_> {
    assert!(ext < 8, "shift opcode extension exceeds three bits");
    emit_rex(&mut (&mut *buf, alloc), w64, 0, 0, dst);
    if imm == 1 {
        buf.push(0xd1);
        buf.push(modrm(3, ext, dst));
    } else {
        buf.push(0xc1);
        buf.push(modrm(3, ext, dst));
        buf.push(imm);
    }
}

/// Shift/rotate by `CL`: `ext`: `rol=0, ror=1, shl=4, shr=5, sar=7`.
pub fn shift_cl(buf: &mut cap::Vec<u8>, w64: bool, ext: u8, dst: XReg) using alloc: Alloc<'_> {
    assert!(ext < 8, "shift opcode extension exceeds three bits");
    emit_rex(&mut (&mut *buf, alloc), w64, 0, 0, dst);
    buf.push(0xd3);
    buf.push(modrm(3, ext, dst));
}

/// `cmovcc dst, src` (conditional move: `if cc { dst = src }`).
pub fn cmovcc(buf: &mut cap::Vec<u8>, w64: bool, cc: Cc, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    emit_rex(&mut (&mut *buf, alloc), w64, dst, 0, src);
    buf.push(0x0f);
    buf.push(0x40 | cc.code());
    buf.push(modrm(3, dst, src));
}

/// `setcc dst8` followed by zero-extending `movzx dst32, dst8`.
pub fn setcc_zext(buf: &mut cap::Vec<u8>, cc: Cc, dst: XReg) using alloc: Alloc<'_> {
    if dst >= 4 {
        buf.push(rex(false, 0, 0, dst));
    }
    buf.push(0x0f);
    buf.push(0x90 | cc.code());
    buf.push(modrm(3, 0, dst));
    movzx_b(buf, dst, dst);
}

pub fn movzx_b(buf: &mut cap::Vec<u8>, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    if dst >= 8 || src >= 4 {
        buf.push(rex(false, dst, 0, src));
    }
    buf.push(0x0f);
    buf.push(0xb6);
    buf.push(modrm(3, dst, src));
}

pub fn movzx_w(buf: &mut cap::Vec<u8>, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    emit_rex(&mut (&mut *buf, alloc), false, dst, 0, src);
    buf.push(0x0f);
    buf.push(0xb7);
    buf.push(modrm(3, dst, src));
}

pub fn movsx_b(buf: &mut cap::Vec<u8>, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    buf.push(rex(true, dst, 0, src));
    buf.push(0x0f);
    buf.push(0xbe);
    buf.push(modrm(3, dst, src));
}

pub fn movsx_w(buf: &mut cap::Vec<u8>, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    buf.push(rex(true, dst, 0, src));
    buf.push(0x0f);
    buf.push(0xbf);
    buf.push(modrm(3, dst, src));
}

pub fn movsxd(buf: &mut cap::Vec<u8>, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    buf.push(rex(true, dst, 0, src));
    buf.push(0x63);
    buf.push(modrm(3, dst, src));
}

/// `movsxd dst, dword ptr [base + idx*(1<<scale_log2)]` (PIC jump-table load).
pub fn movsxd_sib(buf: &mut cap::Vec<u8>, dst: XReg, base: XReg, idx: XReg, scale_log2: u8) using alloc: Alloc<'_> {
    buf.push(rex(true, dst, idx, base));
    buf.push(0x63);
    emit_mem_sib(&mut (&mut *buf, alloc), dst, base, idx, scale_log2, 0);
}

pub fn bswap(buf: &mut cap::Vec<u8>, w64: bool, dst: XReg) using alloc: Alloc<'_> {
    emit_rex(&mut (&mut *buf, alloc), w64, 0, 0, dst);
    buf.push(0x0f);
    buf.push(0xc8 | (dst & 7));
}

/// `bsr dst, src` (baseline x86-64 bit scan reverse: index of most significant set bit).
pub fn bsr(buf: &mut cap::Vec<u8>, w64: bool, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    emit_rex(&mut (&mut *buf, alloc), w64, dst, 0, src);
    buf.extend_from_slice(&[0x0f, 0xbd, modrm(3, dst, src)]);
}

/// `bsf dst, src` (baseline x86-64 bit scan forward: index of least significant set bit).
pub fn bsf(buf: &mut cap::Vec<u8>, w64: bool, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    emit_rex(&mut (&mut *buf, alloc), w64, dst, 0, src);
    buf.extend_from_slice(&[0x0f, 0xbc, modrm(3, dst, src)]);
}

/// `popcnt dst, src` (SSE4.2 / base on modern x86-64).
pub fn popcnt(buf: &mut cap::Vec<u8>, w64: bool, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    buf.push(0xf3);
    emit_rex(&mut (&mut *buf, alloc), w64, dst, 0, src);
    buf.push(0x0f);
    buf.push(0xb8);
    buf.push(modrm(3, dst, src));
}

/// `lzcnt dst, src` (ABM / BMI1 / x86-64-v3).
pub fn lzcnt(buf: &mut cap::Vec<u8>, w64: bool, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    buf.push(0xf3);
    emit_rex(&mut (&mut *buf, alloc), w64, dst, 0, src);
    buf.push(0x0f);
    buf.push(0xbd);
    buf.push(modrm(3, dst, src));
}

/// `tzcnt dst, src` (BMI1 / x86-64-v3).
pub fn tzcnt(buf: &mut cap::Vec<u8>, w64: bool, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    buf.push(0xf3);
    emit_rex(&mut (&mut *buf, alloc), w64, dst, 0, src);
    buf.push(0x0f);
    buf.push(0xbc);
    buf.push(modrm(3, dst, src));
}

// --- Memory Loads & Stores ---

/// Memory operations on the SSE and x87 floating-point control registers.
pub enum FpControlMem {
    StoreMxcsr,
    LoadMxcsr,
    StoreX87Control,
    LoadX87Control,
}

pub fn fp_control_mem(
    buf: &mut impl ByteSink,
    op: FpControlMem,
    base: XReg,
    disp: i32,
) {
    let (opcode, extension): (&[u8], u8) = match op {
        FpControlMem::StoreMxcsr => (&[0x0f, 0xae], 3),
        FpControlMem::LoadMxcsr => (&[0x0f, 0xae], 2),
        FpControlMem::StoreX87Control => (&[0xd9], 7),
        FpControlMem::LoadX87Control => (&[0xd9], 5),
    };
    emit_rex(buf, false, 0, 0, base);
    buf.extend_from_slice(opcode);
    emit_mem_base_disp(buf, extension, base, disp);
}

#[derive(Clone, Copy)]
enum GprMemOp {
    Load,
    Store,
    Xchg,
    LockXadd,
    LockCmpxchg,
}

#[inline]
fn emit_gpr_mem(
    buf: &mut impl ByteSink,
    op: GprMemOp,
    bytes: u8,
    reg: XReg,
    base: XReg,
    index: Option<(XReg, u8)>,
    disp: i32,
) {
    assert!(matches!(bytes, 1 | 2 | 4 | 8), "invalid x86 memory operand width");
    let idx = match index {
        Some((idx, _)) => idx,
        None => 0,
    };
    if matches!(op, GprMemOp::LockXadd | GprMemOp::LockCmpxchg) {
        buf.push(0xf0);
    }
    // Narrow loads use MOVZX into a 32-bit register. Other byte operations
    // need even the bare REX prefix to select SPL..DIL instead of AH..BH.
    let load = matches!(op, GprMemOp::Load);
    if bytes == 2 && !load {
        buf.push(0x66);
    }
    if bytes == 1 && !load && (reg >= 4 || base >= 8 || idx >= 8) {
        buf.push(rex(false, reg, idx, base));
    } else {
        emit_rex(buf, bytes == 8, reg, idx, base);
    }
    let byte = bytes == 1;
    match op {
        GprMemOp::Load => {
            if byte || bytes == 2 {
                buf.extend_from_slice(&[0x0f, if byte { 0xb6 } else { 0xb7 }]);
            } else {
                buf.push(0x8b);
            }
        }
        GprMemOp::Store => buf.push(if byte { 0x88 } else { 0x89 }),
        GprMemOp::Xchg => buf.push(if byte { 0x86 } else { 0x87 }),
        GprMemOp::LockXadd => buf.extend_from_slice(&[0x0f, if byte { 0xc0 } else { 0xc1 }]),
        GprMemOp::LockCmpxchg => buf.extend_from_slice(&[0x0f, if byte { 0xb0 } else { 0xb1 }]),
    }
    match index {
        Some((idx, scale)) => emit_mem_sib(buf, reg, base, idx, scale, disp),
        None => emit_mem_base_disp(buf, reg, base, disp),
    }
}

/// Load `[base + disp]` into `dst` (bytes: 1, 2, 4, or 8; zero-extended to 64-bit).
pub fn load_disp(buf: &mut impl ByteSink, bytes: u8, dst: XReg, base: XReg, disp: i32) {
    emit_gpr_mem(buf, GprMemOp::Load, bytes, dst, base, None, disp);
}

/// Store `src` into `[base + disp]` (bytes: 1, 2, 4, or 8).
pub fn store_disp(buf: &mut impl ByteSink, bytes: u8, src: XReg, base: XReg, disp: i32) {
    emit_gpr_mem(buf, GprMemOp::Store, bytes, src, base, None, disp);
}

/// Load `[base + idx*(1<<scale_log2)]` into `dst` (SIB scaled addressing!).
pub fn load_sib(
    buf: &mut cap::Vec<u8>,
    bytes: u8,
    dst: XReg,
    base: XReg,
    idx: XReg,
    scale_log2: u8,
) using alloc: Alloc<'_> {
    load_sib_disp(buf, bytes, dst, base, idx, scale_log2, 0);
}

/// Load `[base + idx*(1<<scale_log2) + disp]` into `dst` (SIB scaled + displacement addressing).
pub fn load_sib_disp(
    buf: &mut cap::Vec<u8>,
    bytes: u8,
    dst: XReg,
    base: XReg,
    idx: XReg,
    scale_log2: u8,
    disp: i32,
) using alloc: Alloc<'_> {
    emit_gpr_mem(&mut (&mut *buf, alloc), GprMemOp::Load, bytes, dst, base, Some((idx, scale_log2)), disp);
}

/// `mov dst, qword ptr fs:[0]` (reads System V AMD64 ELF thread pointer `TP`).
pub fn mov_fs_zero(buf: &mut impl ByteSink, dst: XReg) {
    buf.push(0x64);
    buf.push(rex(true, dst, 0, 0));
    buf.push(0x8b);
    buf.push(modrm(0, dst, 4));
    buf.push(0x25);
    buf.extend_from_slice(&0i32.to_le_bytes());
}

/// Store `src` into `[base + idx*(1<<scale_log2)]`.
pub fn store_sib(
    buf: &mut cap::Vec<u8>,
    bytes: u8,
    src: XReg,
    base: XReg,
    idx: XReg,
    scale_log2: u8,
) using alloc: Alloc<'_> {
    emit_gpr_mem(&mut (&mut *buf, alloc), GprMemOp::Store, bytes, src, base, Some((idx, scale_log2)), 0);
}

/// `mfence` (SeqCst full memory barrier).
pub fn mfence(buf: &mut cap::Vec<u8>) using alloc: Alloc<'_> {
    buf.extend_from_slice(&[0x0f, 0xae, 0xf0]);
}

/// `lock xadd [ptr], val` across 1, 2, 4, or 8 bytes (returns old value in `val`).
pub fn lock_xadd(buf: &mut cap::Vec<u8>, bytes: u8, ptr: XReg, val: XReg) using alloc: Alloc<'_> {
    emit_gpr_mem(&mut (&mut *buf, alloc), GprMemOp::LockXadd, bytes, val, ptr, None, 0);
}

/// `xchg [ptr], val` across 1, 2, 4, or 8 bytes (implicit LOCK on x86-64; returns old value in `val`).
pub fn xchg_mem(buf: &mut cap::Vec<u8>, bytes: u8, ptr: XReg, val: XReg) using alloc: Alloc<'_> {
    emit_gpr_mem(&mut (&mut *buf, alloc), GprMemOp::Xchg, bytes, val, ptr, None, 0);
}

/// `lock cmpxchg [ptr], new_val` across 1, 2, 4, or 8 bytes (compares against `RAX`, sets `ZF=1` on swap).
pub fn lock_cmpxchg(buf: &mut cap::Vec<u8>, bytes: u8, ptr: XReg, new_val: XReg) using alloc: Alloc<'_> {
    emit_gpr_mem(&mut (&mut *buf, alloc), GprMemOp::LockCmpxchg, bytes, new_val, ptr, None, 0);
}

// --- Scalar SSE2 Floating-Point (`f32`/`f64`) ---

pub fn movfp_rr(buf: &mut cap::Vec<u8>, double: bool, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    buf.push(if double { 0xf2 } else { 0xf3 });
    emit_rex(&mut (&mut *buf, alloc), false, dst, 0, src);
    buf.push(0x0f);
    buf.push(0x10);
    buf.push(modrm(3, dst, src));
}

pub fn load_fp_disp(buf: &mut cap::Vec<u8>, double: bool, dst: XReg, base: XReg, disp: i32) using alloc: Alloc<'_> {
    buf.push(if double { 0xf2 } else { 0xf3 });
    emit_rex(&mut (&mut *buf, alloc), false, dst, 0, base);
    buf.push(0x0f);
    buf.push(0x10);
    emit_mem_base_disp(&mut (&mut *buf, alloc), dst, base, disp);
}

pub fn store_fp_disp(buf: &mut cap::Vec<u8>, double: bool, src: XReg, base: XReg, disp: i32) using alloc: Alloc<'_> {
    buf.push(if double { 0xf2 } else { 0xf3 });
    emit_rex(&mut (&mut *buf, alloc), false, src, 0, base);
    buf.push(0x0f);
    buf.push(0x11);
    emit_mem_base_disp(&mut (&mut *buf, alloc), src, base, disp);
}

/// Scalar SSE2 binary op: `add=0x58, mul=0x59, sub=0x5c, min=0x5d, div=0x5e, max=0x5f`.
pub fn fp_bin(buf: &mut cap::Vec<u8>, double: bool, op: u8, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    buf.push(if double { 0xf2 } else { 0xf3 });
    emit_rex(&mut (&mut *buf, alloc), false, dst, 0, src);
    buf.push(0x0f);
    buf.push(op);
    buf.push(modrm(3, dst, src));
}

/// Scalar SSE/SSE2 `sqrtss`/`sqrtsd dst, src`.
pub fn sqrts(buf: &mut cap::Vec<u8>, double: bool, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    buf.push(if double { 0xf2 } else { 0xf3 });
    emit_rex(&mut (&mut *buf, alloc), false, dst, 0, src);
    buf.extend_from_slice(&[0x0f, 0x51, modrm(3, dst, src)]);
}

/// Bitwise SSE/SSE2 FP op: `and=0x54, andn=0x55, or=0x56, xor=0x57`.
pub fn fp_bitwise(buf: &mut cap::Vec<u8>, double: bool, opc: u8, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    if double {
        buf.push(0x66);
    }
    emit_rex(&mut (&mut *buf, alloc), false, dst, 0, src);
    buf.extend_from_slice(&[0x0f, opc, modrm(3, dst, src)]);
}

/// `cvtss2sd dst, src` (`f32 -> f64`).
pub fn cvtss2sd(buf: &mut cap::Vec<u8>, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    buf.push(0xf3);
    emit_rex(&mut (&mut *buf, alloc), false, dst, 0, src);
    buf.extend_from_slice(&[0x0f, 0x5a, modrm(3, dst, src)]);
}

/// `cvtsd2ss dst, src` (`f64 -> f32`).
pub fn cvtsd2ss(buf: &mut cap::Vec<u8>, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    buf.push(0xf2);
    emit_rex(&mut (&mut *buf, alloc), false, dst, 0, src);
    buf.extend_from_slice(&[0x0f, 0x5a, modrm(3, dst, src)]);
}

/// `cvtsi2ss`/`cvtsi2sd dst_xmm, src_gpr` (signed `i32`/`i64 -> f32`/`f64`).
pub fn cvtsi2s(buf: &mut cap::Vec<u8>, double: bool, w64: bool, dst_xmm: XReg, src_gpr: XReg) using alloc: Alloc<'_> {
    buf.push(if double { 0xf2 } else { 0xf3 });
    emit_rex(&mut (&mut *buf, alloc), w64, dst_xmm, 0, src_gpr);
    buf.extend_from_slice(&[0x0f, 0x2a, modrm(3, dst_xmm, src_gpr)]);
}

/// `cvttss2si`/`cvttsd2si dst_gpr, src_xmm` (truncating `f32`/`f64 -> i32`/`i64`).
pub fn cvtts2si(buf: &mut cap::Vec<u8>, double: bool, w64: bool, dst_gpr: XReg, src_xmm: XReg) using alloc: Alloc<'_> {
    buf.push(if double { 0xf2 } else { 0xf3 });
    emit_rex(&mut (&mut *buf, alloc), w64, dst_gpr, 0, src_xmm);
    buf.extend_from_slice(&[0x0f, 0x2c, modrm(3, dst_gpr, src_xmm)]);
}

/// `cvtss2si`/`cvtsd2si dst_gpr, src_xmm` (round according to MXCSR).
#[cfg(test)]
fn cvts2si(buf: &mut cap::Vec<u8>, double: bool, w64: bool, dst_gpr: XReg, src_xmm: XReg) using alloc: Alloc<'_> {
    buf.push(if double { 0xf2 } else { 0xf3 });
    emit_rex(&mut (&mut *buf, alloc), w64, dst_gpr, 0, src_xmm);
    buf.extend_from_slice(&[0x0f, 0x2d, modrm(3, dst_gpr, src_xmm)]);
}

/// SSE4.1 `roundss`/`roundsd dst, src, imm8` (`0x08=nearest, 0x09=floor, 0x0a=ceil, 0x0b=trunc`).
pub fn rounds(buf: &mut impl ByteSink, double: bool, dst: XReg, src: XReg, imm8: u8) {
    buf.push(0x66);
    emit_rex(buf, false, dst, 0, src);
    buf.extend_from_slice(&[0x0f, 0x3a, if double { 0x0b } else { 0x0a }, modrm(3, dst, src), imm8]);
}

pub fn ucomis(buf: &mut cap::Vec<u8>, double: bool, a: XReg, b: XReg) using alloc: Alloc<'_> {
    if double {
        buf.push(0x66);
    }
    emit_rex(&mut (&mut *buf, alloc), false, a, 0, b);
    buf.push(0x0f);
    buf.push(0x2e);
    buf.push(modrm(3, a, b));
}

/// `movq xmm, gpr` (or `movd` for `f32`).
pub fn mov_gpr_to_xmm(buf: &mut cap::Vec<u8>, double: bool, dst_xmm: XReg, src_gpr: XReg) using alloc: Alloc<'_> {
    buf.push(0x66);
    emit_rex(&mut (&mut *buf, alloc), double, dst_xmm, 0, src_gpr);
    buf.push(0x0f);
    buf.push(0x6e);
    buf.push(modrm(3, dst_xmm, src_gpr));
}

/// `movq gpr, xmm` (or `movd` for `f32`).
pub fn mov_xmm_to_gpr(buf: &mut cap::Vec<u8>, double: bool, dst_gpr: XReg, src_xmm: XReg) using alloc: Alloc<'_> {
    buf.push(0x66);
    emit_rex(&mut (&mut *buf, alloc), double, src_xmm, 0, dst_gpr);
    buf.push(0x0f);
    buf.push(0x7e);
    buf.push(modrm(3, src_xmm, dst_gpr));
}

// --- Control Flow, Calls, Relocations, Traps ---

/// `jcc rel8` (2-byte short conditional jump).
pub fn jcc_rel8(buf: &mut cap::Vec<u8>, cc: Cc, disp8: i8) using alloc: Alloc<'_> {
    buf.extend_from_slice(&[0x70 | cc.code(), u8::from_le_bytes(disp8.to_le_bytes())]);
}

/// `jmp rel32` (returns byte offset of the 4-byte displacement to patch).
pub fn jmp_rel32(buf: &mut impl ByteSink) -> usize {
    buf.push(0xe9);
    let at = buf.bytes_mut().len();
    buf.extend_from_slice(&0i32.to_le_bytes());
    at
}

/// `jcc rel32` (returns byte offset of the 4-byte displacement to patch).
pub fn jcc_rel32(buf: &mut impl ByteSink, cc: Cc) -> usize {
    buf.push(0x0f);
    buf.push(0x80 | cc.code());
    let at = buf.bytes_mut().len();
    buf.extend_from_slice(&0i32.to_le_bytes());
    at
}

/// `call rel32` (direct PC-relative call for release export; returns byte offset of disp32 for `RelocKind::Pc32`).
pub fn call_rel32(buf: &mut impl ByteSink) -> usize {
    buf.push(0xe8);
    let at = buf.bytes_mut().len();
    buf.extend_from_slice(&0i32.to_le_bytes());
    at
}

/// `call [rip + disp32]` (GOT slot call for JIT; returns byte offset of disp32 for `RelocKind::GotPc32`).
pub fn call_rip_got(buf: &mut impl ByteSink) -> usize {
    buf.push(0xff);
    buf.push(0x15);
    let at = buf.bytes_mut().len();
    buf.extend_from_slice(&0i32.to_le_bytes());
    at
}

/// `jmp [rip + disp32]` (GOT slot tail jump for JIT; returns byte offset of disp32 for `RelocKind::GotPc32`).
pub fn jmp_rip_got(buf: &mut impl ByteSink) -> usize {
    buf.push(0xff);
    buf.push(0x25);
    let at = buf.bytes_mut().len();
    buf.extend_from_slice(&0i32.to_le_bytes());
    at
}

/// `mov dst, [rip + disp32]` (GOT load; returns byte offset of disp32 for `RelocKind::GotPc32`).
pub fn mov_rip_got(buf: &mut cap::Vec<u8>, dst: XReg) -> usize using alloc: Alloc<'_> {
    buf.push(rex(true, dst, 0, 0));
    buf.push(0x8b);
    buf.push(modrm(0, dst, 5));
    let at = buf.len();
    buf.extend_from_slice(&0i32.to_le_bytes());
    at
}

/// `lea dst, [rip + disp32]` (PC-relative address; returns byte offset of disp32 for `RelocKind::Pc32`).
pub fn lea_rip_rel(buf: &mut cap::Vec<u8>, dst: XReg) -> usize using alloc: Alloc<'_> {
    buf.push(rex(true, dst, 0, 0));
    buf.push(0x8d);
    buf.push(modrm(0, dst, 5));
    let at = buf.len();
    buf.extend_from_slice(&0i32.to_le_bytes());
    at
}

pub fn call_r64(buf: &mut impl ByteSink, r: XReg) {
    emit_rex(buf, false, 0, 0, r);
    buf.push(0xff);
    buf.push(modrm(3, 2, r));
}

pub fn jmp_r64(buf: &mut impl ByteSink, r: XReg) {
    emit_rex(buf, false, 0, 0, r);
    buf.push(0xff);
    buf.push(modrm(3, 4, r));
}

pub fn ret(buf: &mut impl ByteSink) {
    buf.push(0xc3);
}

pub fn ud2(buf: &mut impl ByteSink) {
    buf.extend_from_slice(&[0x0f, 0x0b]);
}

/// Emits optimal multi-byte Intel/AMD NOP padding up to `n` bytes (for 16-byte loop header alignment).
pub fn emit_nops(buf: &mut cap::Vec<u8>, mut n: usize) using alloc: Alloc<'_> {
    const NOPS: [&[u8]; 9] = [
        &[],
        &[0x90],
        &[0x66, 0x90],
        &[0x0f, 0x1f, 0x00],
        &[0x0f, 0x1f, 0x40, 0x00],
        &[0x0f, 0x1f, 0x44, 0x00, 0x00],
        &[0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00],
        &[0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00],
        &[0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
    ];
    while n > 0 {
        let k = n.min(8);
        if let Some(seq) = NOPS.get(k) {
            buf.extend_from_slice(seq);
        }
        n = n.strict_sub(k);
    }
}

// -----------------------------------------------------------------------------
// 128-bit SSE2 Vector Encoders for `TierName::Optimizer` x86-64 Auto-Vectorization
// -----------------------------------------------------------------------------

/// `movdqu xmm, [base + disp]` (unaligned 128-bit vector load: `F3 [REX] 0F 6F /r`).
pub fn movdqu_load(buf: &mut impl ByteSink, dst: XReg, base: XReg, disp: i32) {
    buf.push(0xf3);
    emit_rex(buf, false, dst, 0, base);
    buf.extend_from_slice(&[0x0f, 0x6f]);
    emit_mem_base_disp(buf, dst, base, disp);
}

/// `movdqu [base + disp], xmm` (unaligned 128-bit vector store: `F3 [REX] 0F 7F /r`).
pub fn movdqu_store(buf: &mut impl ByteSink, src: XReg, base: XReg, disp: i32) {
    buf.push(0xf3);
    emit_rex(buf, false, src, 0, base);
    buf.extend_from_slice(&[0x0f, 0x7f]);
    emit_mem_base_disp(buf, src, base, disp);
}

/// `movdqa dst, src` (128-bit XMM register-to-register copy: `66 [REX] 0F 6F /r`).
pub fn movdqa_rr(buf: &mut cap::Vec<u8>, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    buf.push(0x66);
    emit_rex(&mut (&mut *buf, alloc), false, dst, 0, src);
    buf.extend_from_slice(&[0x0f, 0x6f, modrm(3, dst, src)]);
}

/// `66 [REX] 0F <opc> /r`: packed integer SSE2 ALU (`paddb=FC`, `paddw=FD`, `paddd=FE`, `paddq=D4`,
/// `psubb=F8`, `psubw=F9`, `psubd=FA`, `psubq=FB`, `pand=DB`, `por=EB`, `pxor=EF`, `pmullw=D5`).
pub fn vec_int_bin(buf: &mut cap::Vec<u8>, opc: u8, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    buf.push(0x66);
    emit_rex(&mut (&mut *buf, alloc), false, dst, 0, src);
    buf.extend_from_slice(&[0x0f, opc, modrm(3, dst, src)]);
}

/// Packed FP SSE/SSE2 ALU: `addps/pd=0x58`, `mulps/pd=0x59`, `subps/pd=0x5C`.
pub fn vec_fp_bin(buf: &mut cap::Vec<u8>, double: bool, opc: u8, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    if double {
        buf.push(0x66);
    }
    emit_rex(&mut (&mut *buf, alloc), false, dst, 0, src);
    buf.extend_from_slice(&[0x0f, opc, modrm(3, dst, src)]);
}

/// MOVMSK has no 16-bit form. Pack those lanes to bytes first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MovmskWidth {
    B8,
    B32,
    B64,
}

/// A lane's top bit into `dst`'s bit per lane, the rest zero: `pmovmskb` (`66 0F D7`, byte lanes),
/// `movmskps` (`0F 50`, 32-bit lanes) or `movmskpd` (`66 0F 50`, 64-bit lanes);
/// the VEX.256 form of each (`vpmovmskb ymm` and kin) when `l256`.
pub fn movmsk(buf: &mut cap::Vec<u8>, l256: bool, width: MovmskWidth, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    let (prefix66, opc) = match width {
        MovmskWidth::B8 => (true, 0xd7),
        MovmskWidth::B32 => (false, 0x50),
        MovmskWidth::B64 => (true, 0x50),
    };
    if l256 {
        emit_vex3(buf, false, dst, 0, src, 1, 0, true, u8::from(prefix66));
        buf.extend_from_slice(&[opc, modrm(3, dst, src)]);
        return;
    }
    if prefix66 {
        buf.push(0x66);
    }
    emit_rex(&mut (&mut *buf, alloc), false, dst, 0, src);
    buf.extend_from_slice(&[0x0f, opc, modrm(3, dst, src)]);
}

/// `packsswb dst, src` (`66 [REX] 0F 63 /r`): `dst`'s then `src`'s 16-bit lanes saturated to bytes.
pub fn packsswb(buf: &mut cap::Vec<u8>, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    vec_int_bin(buf, 0x63, dst, src);
}

/// `pshufd dst, src, imm8` (`66 [REX] 0F 70 /r ib`).
pub fn pshufd(buf: &mut cap::Vec<u8>, dst: XReg, src: XReg, imm8: u8) using alloc: Alloc<'_> {
    buf.push(0x66);
    emit_rex(&mut (&mut *buf, alloc), false, dst, 0, src);
    buf.extend_from_slice(&[0x0f, 0x70, modrm(3, dst, src), imm8]);
}

/// `punpcklqdq dst, src` (`66 [REX] 0F 6C /r`): duplicates low 64-bit lane into both halves.
pub fn punpcklqdq(buf: &mut cap::Vec<u8>, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    buf.push(0x66);
    emit_rex(&mut (&mut *buf, alloc), false, dst, 0, src);
    buf.extend_from_slice(&[0x0f, 0x6c, modrm(3, dst, src)]);
}

/// `psrldq xmm, imm8` (`66 [REX] 0F 73 /3 ib`): logical right shift of 128-bit vector by `imm8` bytes.
pub fn psrldq(buf: &mut cap::Vec<u8>, dst: XReg, imm8: u8) using alloc: Alloc<'_> {
    buf.push(0x66);
    emit_rex(&mut (&mut *buf, alloc), false, 0, 0, dst);
    buf.extend_from_slice(&[0x0f, 0x73, modrm(3, 3, dst), imm8]);
}

// -----------------------------------------------------------------------------
// x86-64 Native Target-CPU Intrinsics: VEX3, BMI2 (`mulx`/`shlx`/`shrx`/`sarx`),
// FMA3 (`vfmadd213sd`/`ss`/`pd`/`ps`), and AVX2 3-operand non-destructive SIMD!
// -----------------------------------------------------------------------------

#[inline]
fn emit_vex3(
    buf: &mut cap::Vec<u8>,
    w: bool,
    r: XReg,
    x: XReg,
    b: XReg,
    mmmmm: u8,
    vvvv: XReg,
    l256: bool,
    pp: u8,
) using alloc: Alloc<'_> {
    assert!((r | x | b | vvvv) < 16, "VEX register outside 0..16");
    assert!(matches!(mmmmm, 1..=3) && pp < 4, "invalid VEX map or prefix");
    let b1 = (u8::from((r >> 3) == 0) << 7)
        | (u8::from((x >> 3) == 0) << 6)
        | (u8::from((b >> 3) == 0) << 5)
        | (mmmmm & 0x1f);
    let b2 = (u8::from(w) << 7) | (((!vvvv) & 0x0f) << 3) | (u8::from(l256) << 2) | (pp & 3);
    buf.extend_from_slice(&[0xc4, b1, b2]);
}

/// BMI2 `mulx hi, lo, src`: computes `(hi:lo) = rdx * src` without touching `rax` or `rflags`!
pub fn bmi2_mulx(buf: &mut cap::Vec<u8>, hi: XReg, lo: XReg, src: XReg) using alloc: Alloc<'_> {
    emit_vex3(buf, true, hi, 0, src, 2, lo, false, 3); // VEX.LZ.F2.0F38.W1 F6 /r
    buf.extend_from_slice(&[0xf6, modrm(3, hi, src)]);
}

/// VEX.0F38 F7 with pp=0 encodes BEXTR, which also writes flags.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bmi2Shift {
    Shl,
    Ashr,
    Lshr,
}

/// BMI2 three-operand variable shift preserving flags and accepting any count register.
pub fn bmi2_shiftx(
    buf: &mut cap::Vec<u8>,
    w64: bool,
    op: Bmi2Shift,
    dst: XReg,
    src: XReg,
    cnt: XReg,
) using alloc: Alloc<'_> {
    let pp = match op {
        Bmi2Shift::Shl => 1,
        Bmi2Shift::Ashr => 2,
        Bmi2Shift::Lshr => 3,
    };
    emit_vex3(buf, w64, dst, 0, src, 2, cnt, false, pp); // VEX.LZ.{66,F2,F3}.0F38.W{0,1} F7 /r
    buf.extend_from_slice(&[0xf7, modrm(3, dst, src)]);
}

/// FMA3 `vfmadd213{sd,ss,pd,ps} dst, src1, src2`: `dst = dst * src1 + src2`!
pub fn fma3_vfmadd213(
    buf: &mut cap::Vec<u8>,
    double: bool,
    packed: bool,
    dst: XReg,
    src1: XReg,
    src2: XReg,
) using alloc: Alloc<'_> {
    fma3_vfmadd213_w(buf, false, double, packed, dst, src1, src2);
}

/// FMA3 `vfmadd213` supporting both 128-bit (`l256=false`) and 256-bit YMM (`l256=true`).
pub fn fma3_vfmadd213_w(
    buf: &mut cap::Vec<u8>,
    l256: bool,
    double: bool,
    packed: bool,
    dst: XReg,
    src1: XReg,
    src2: XReg,
) using alloc: Alloc<'_> {
    emit_vex3(buf, double, dst, 0, src2, 2, src1, l256, 1); // VEX.{128,256}.66.0F38.W{0,1} A8/A9 /r
    buf.extend_from_slice(&[if packed { 0xa8 } else { 0xa9 }, modrm(3, dst, src2)]);
}

/// FMA3 `vfmadd231{sd,ss,pd,ps} dst, src1, src2`: `dst = src1 * src2 + dst` (zero-copy accumulator)!
pub fn fma3_vfmadd231(
    buf: &mut cap::Vec<u8>,
    double: bool,
    packed: bool,
    dst: XReg,
    src1: XReg,
    src2: XReg,
) using alloc: Alloc<'_> {
    fma3_vfmadd231_w(buf, false, double, packed, dst, src1, src2);
}

/// FMA3 `vfmadd231` supporting both 128-bit (`l256=false`) and 256-bit YMM (`l256=true`).
pub fn fma3_vfmadd231_w(
    buf: &mut cap::Vec<u8>,
    l256: bool,
    double: bool,
    packed: bool,
    dst: XReg,
    src1: XReg,
    src2: XReg,
) using alloc: Alloc<'_> {
    emit_vex3(buf, double, dst, 0, src2, 2, src1, l256, 1); // VEX.{128,256}.66.0F38.W{0,1} B8/B9 /r
    buf.extend_from_slice(&[if packed { 0xb8 } else { 0xb9 }, modrm(3, dst, src2)]);
}

/// FMA3 `vfmadd231{sd,ss,pd,ps} dst, src1, [base + disp]`: `dst = src1 * mem + dst`!
pub fn fma3_vfmadd231_mem(
    buf: &mut cap::Vec<u8>,
    double: bool,
    packed: bool,
    dst: XReg,
    src1: XReg,
    base: XReg,
    disp: i32,
) using alloc: Alloc<'_> {
    fma3_vfmadd231_mem_w(buf, false, double, packed, dst, src1, base, disp);
}

/// FMA3 `vfmadd231` memory form supporting both 128-bit and 256-bit YMM.
pub fn fma3_vfmadd231_mem_w(
    buf: &mut cap::Vec<u8>,
    l256: bool,
    double: bool,
    packed: bool,
    dst: XReg,
    src1: XReg,
    base: XReg,
    disp: i32,
) using alloc: Alloc<'_> {
    emit_vex3(buf, double, dst, 0, base, 2, src1, l256, 1);
    buf.push(if packed { 0xb8 } else { 0xb9 });
    emit_mem_base_disp(&mut (&mut *buf, alloc), dst, base, disp);
}

/// AVX2 3-operand non-destructive 128-bit or 256-bit integer SIMD (`vpaddq`, `vpxor`, `vpcmpeqd`, `vpcmpgtd`, ...).
pub fn avx_vec_int_bin_w(
    buf: &mut cap::Vec<u8>,
    l256: bool,
    opc: u8,
    dst: XReg,
    src1: XReg,
    src2: XReg,
) using alloc: Alloc<'_> {
    emit_vex3(buf, false, dst, 0, src2, 1, src1, l256, 1); // VEX.{128,256}.66.0F.WIG <opc> /r
    buf.extend_from_slice(&[opc, modrm(3, dst, src2)]);
}

/// AVX2 3-operand `0F38` integer SIMD (`vpcmpeqq=0x29`, `vpcmpgtq=0x37`, `vpmulld=0x40`).
/// AVX2 3-operand `0F 38` integer SIMD with explicit `VEX.W` (`vpsllvd/vq=0x47`,
/// `vpsrlvd/vq=0x45`, `vpsravd=0x46`).
pub fn avx_vec_int_0f38_w(
    buf: &mut cap::Vec<u8>,
    l256: bool,
    w64: bool,
    opc: u8,
    dst: XReg,
    src1: XReg,
    src2: XReg,
) using alloc: Alloc<'_> {
    emit_vex3(buf, w64, dst, 0, src2, 2, src1, l256, 1); // VEX.{128,256}.66.0F38.W{0,1} <opc> /r
    buf.extend_from_slice(&[opc, modrm(3, dst, src2)]);
}

pub fn avx_vec_int_0f38(
    buf: &mut cap::Vec<u8>,
    l256: bool,
    opc: u8,
    dst: XReg,
    src1: XReg,
    src2: XReg,
) using alloc: Alloc<'_> {
    avx_vec_int_0f38_w(buf, l256, false, opc, dst, src1, src2);
}

/// AVX 3-operand non-destructive 128-bit or 256-bit FP SIMD (`vaddpd/ps`, `vmulpd/ps`, `vsubpd/ps`).
pub fn avx_vec_fp_bin_w(
    buf: &mut cap::Vec<u8>,
    l256: bool,
    double: bool,
    opc: u8,
    dst: XReg,
    src1: XReg,
    src2: XReg,
) using alloc: Alloc<'_> {
    emit_vex3(buf, false, dst, 0, src2, 1, src1, l256, u8::from(double));
    buf.extend_from_slice(&[opc, modrm(3, dst, src2)]);
}

/// AVX `vmovdqu xmm/ymm, [base + disp]` (`VEX.{128,256}.F3.0F.WIG 6F /r`).
pub fn vmovdqu_load(buf: &mut cap::Vec<u8>, l256: bool, dst: XReg, base: XReg, disp: i32) using alloc: Alloc<'_> {
    emit_vex3(buf, false, dst, 0, base, 1, 0, l256, 2);
    buf.push(0x6f);
    emit_mem_base_disp(&mut (&mut *buf, alloc), dst, base, disp);
}

/// AVX `vmovdqu [base + disp], xmm/ymm` (`VEX.{128,256}.F3.0F.WIG 7F /r`).
pub fn vmovdqu_store(buf: &mut cap::Vec<u8>, l256: bool, src: XReg, base: XReg, disp: i32) using alloc: Alloc<'_> {
    emit_vex3(buf, false, src, 0, base, 1, 0, l256, 2);
    buf.push(0x7f);
    emit_mem_base_disp(&mut (&mut *buf, alloc), src, base, disp);
}

/// AVX `vmovdqa dst, src` (`VEX.{128,256}.66.0F.WIG 6F /r`).
pub fn vmovdqa_rr(buf: &mut cap::Vec<u8>, l256: bool, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    emit_vex3(buf, false, dst, 0, src, 1, 0, l256, 1);
    buf.extend_from_slice(&[0x6f, modrm(3, dst, src)]);
}

/// AVX2 `vpbroadcast{b,w,d,q} dst, src_xmm`.
pub fn avx2_vpbroadcast(
    buf: &mut cap::Vec<u8>,
    l256: bool,
    width: OperandWidth,
    dst: XReg,
    src_xmm: XReg,
) using alloc: Alloc<'_> {
    let opc = match width {
        OperandWidth::B8 => 0x78u8,
        OperandWidth::B16 => 0x79,
        OperandWidth::B32 => 0x58,
        OperandWidth::B64 => 0x59,
    };
    emit_vex3(buf, false, dst, 0, src_xmm, 2, 0, l256, 1); // VEX.{128,256}.66.0F38.W0 <opc> /r
    buf.extend_from_slice(&[opc, modrm(3, dst, src_xmm)]);
}

/// AVX2 `vextracti128 dst_xmm, src_ymm, imm8` (`VEX.256.66.0F3A.W0 39 /r ib`).
pub fn avx2_vextracti128(buf: &mut cap::Vec<u8>, dst_xmm: XReg, src_ymm: XReg, imm8: u8) using alloc: Alloc<'_> {
    assert!(imm8 < 2, "invalid 128-bit half of a YMM register");
    emit_vex3(buf, false, src_ymm, 0, dst_xmm, 3, 0, true, 1);
    buf.extend_from_slice(&[0x39, modrm(3, src_ymm, dst_xmm), imm8]);
}

/// AVX2 4-operand non-destructive masked vector select `vpblendvb dst, src_false, src_true, mask`
/// (`VEX.{128,256}.66.0F3A.W0 4C /r /is4`).
pub fn avx2_vpblendvb(
    buf: &mut cap::Vec<u8>,
    l256: bool,
    dst: XReg,
    src_false: XReg,
    src_true: XReg,
    mask: XReg,
) using alloc: Alloc<'_> {
    assert!(mask < 16, "VPBLENDVB mask register outside 0..16");
    emit_vex3(buf, false, dst, 0, src_true, 3, src_false, l256, 1);
    buf.extend_from_slice(&[0x4c, modrm(3, dst, src_true), mask << 4]);
}

/// AVX `vzeroupper` (`C5 F8 77`): clears upper YMM halves before returning/calling into SSE code.
pub fn vzeroupper(buf: &mut cap::Vec<u8>) using alloc: Alloc<'_> {
    buf.extend_from_slice(&[0xc5, 0xf8, 0x77]);
}

// -----------------------------------------------------------------------------
// x86-64 Carry-Chain (`adc`/`sbb`/`adcx`/`adox`/`mulx`), SSSE3/AVX2 `vpshufb` LUT,
// and 512-bit EVEX AVX-512 (`zmm`, 64 bytes/instruction = 256 B/iter 4x unrolled!)
// -----------------------------------------------------------------------------

/// `adc dst, src` (64-bit add with carry flag: `REX.W 11 /r`, `rm = dst, reg = src`).
pub fn adc_rr(buf: &mut cap::Vec<u8>, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    buf.push(rex(true, src, 0, dst));
    buf.extend_from_slice(&[0x11, modrm(3, src, dst)]);
}

/// `adc dst, [base + disp]` (64-bit add with carry from memory: `REX.W 13 /r`).
pub fn adc_rm(buf: &mut cap::Vec<u8>, dst: XReg, base: XReg, disp: i32) using alloc: Alloc<'_> {
    buf.push(rex(true, dst, 0, base));
    buf.push(0x13);
    emit_mem_base_disp(&mut (&mut *buf, alloc), dst, base, disp);
}

/// `adc dst, imm` (64-bit add with carry immediate: `REX.W 83 /2 ib` or `81 /2 id`).
pub fn adc_ri(buf: &mut cap::Vec<u8>, dst: XReg, imm: i32) using alloc: Alloc<'_> {
    alu_ri(&mut (&mut *buf, alloc), true, 2, dst, imm);
}

/// `sbb dst, src` (64-bit subtract with borrow flag: `REX.W 19 /r`, `rm = dst, reg = src`).
pub fn sbb_rr(buf: &mut cap::Vec<u8>, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    buf.push(rex(true, src, 0, dst));
    buf.extend_from_slice(&[0x19, modrm(3, src, dst)]);
}

/// `sbb dst, [base + disp]` (64-bit subtract with borrow from memory: `REX.W 1B /r`).
pub fn sbb_rm(buf: &mut cap::Vec<u8>, dst: XReg, base: XReg, disp: i32) using alloc: Alloc<'_> {
    buf.push(rex(true, dst, 0, base));
    buf.push(0x1b);
    emit_mem_base_disp(&mut (&mut *buf, alloc), dst, base, disp);
}

/// `shld dst, src, cl` (64-bit double-precision left shift: `REX.W 0F A5 /r`).
pub fn shld_cl(buf: &mut cap::Vec<u8>, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    buf.push(rex(true, src, 0, dst));
    buf.extend_from_slice(&[0x0f, 0xa5, modrm(3, src, dst)]);
}

/// `shld dst, src, imm8` (64-bit double-precision left shift by imm: `REX.W 0F A4 /r ib`).
pub fn shld_ri(buf: &mut cap::Vec<u8>, dst: XReg, src: XReg, imm: u8) using alloc: Alloc<'_> {
    buf.push(rex(true, src, 0, dst));
    buf.extend_from_slice(&[0x0f, 0xa4, modrm(3, src, dst), imm]);
}

/// `shrd dst, src, cl` (64-bit double-precision right shift: `REX.W 0F AD /r`).
pub fn shrd_cl(buf: &mut cap::Vec<u8>, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    buf.push(rex(true, src, 0, dst));
    buf.extend_from_slice(&[0x0f, 0xad, modrm(3, src, dst)]);
}

/// `shrd dst, src, imm8` (64-bit double-precision right shift by imm: `REX.W 0F AC /r ib`).
pub fn shrd_ri(buf: &mut cap::Vec<u8>, dst: XReg, src: XReg, imm: u8) using alloc: Alloc<'_> {
    buf.push(rex(true, src, 0, dst));
    buf.extend_from_slice(&[0x0f, 0xac, modrm(3, src, dst), imm]);
}

/// SSSE3 `pshufb dst_xmm, idx_xmm` (16-byte vectorized LUT lookup: `66 [REX] 0F 38 00 /r`).
pub fn pshufb_xmm(buf: &mut cap::Vec<u8>, dst: XReg, idx: XReg) using alloc: Alloc<'_> {
    buf.push(0x66);
    emit_rex(&mut (&mut *buf, alloc), false, dst, 0, idx);
    buf.extend_from_slice(&[0x0f, 0x38, 0x00, modrm(3, dst, idx)]);
}

/// SSE4.2 `crc32 dst, src` (Castagnoli polynomial `0x82F6_3B78`).
/// - `1`: `F2 [REX] 0F 38 F0 /r` (`crc32 r32, r8`; forces REX when `src >= 4` for `spl/bpl/sil/dil`).
/// - `2`: `66 F2 [REX] 0F 38 F1 /r` (`crc32 r32, r16`).
/// - `4`: `F2 [REX] 0F 38 F1 /r` (`crc32 r32, r32`).
/// - `8`: `F2 REX.W 0F 38 F1 /r` (`crc32 r64, r64`; zero-extends 32-bit CRC result to 64 bits).
pub fn crc32_rr(buf: &mut cap::Vec<u8>, width: OperandWidth, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    match width {
        OperandWidth::B8 => {
            buf.push(0xf2);
            if dst >= 8 || src >= 4 {
                buf.push(rex(false, dst, 0, src));
            }
            buf.extend_from_slice(&[0x0f, 0x38, 0xf0, modrm(3, dst, src)]);
        }
        OperandWidth::B16 => {
            buf.extend_from_slice(&[0x66, 0xf2]);
            emit_rex(&mut (&mut *buf, alloc), false, dst, 0, src);
            buf.extend_from_slice(&[0x0f, 0x38, 0xf1, modrm(3, dst, src)]);
        }
        OperandWidth::B32 => {
            buf.push(0xf2);
            emit_rex(&mut (&mut *buf, alloc), false, dst, 0, src);
            buf.extend_from_slice(&[0x0f, 0x38, 0xf1, modrm(3, dst, src)]);
        }
        OperandWidth::B64 => {
            buf.push(0xf2);
            buf.push(rex(true, dst, 0, src));
            buf.extend_from_slice(&[0x0f, 0x38, 0xf1, modrm(3, dst, src)]);
        }
    }
}

/// AVX2 `vpshufb dst, tbl, idx` (16B/32B non-destructive vectorized LUT: `VEX.{128,256}.66.0F38.W0 00 /r`).
pub fn avx2_vpshufb(buf: &mut cap::Vec<u8>, l256: bool, dst: XReg, tbl: XReg, idx: XReg) using alloc: Alloc<'_> {
    emit_vex3(buf, false, dst, 0, idx, 2, tbl, l256, 1);
    buf.extend_from_slice(&[0x00, modrm(3, dst, idx)]);
}

/// `prefetcht0 [base + disp]` (`[REX] 0F 18 /1`): L1 temporal cache prefetch.
pub fn prefetcht0(buf: &mut cap::Vec<u8>, base: XReg, disp: i32) using alloc: Alloc<'_> {
    emit_rex(&mut (&mut *buf, alloc), false, 0, 0, base);
    buf.extend_from_slice(&[0x0f, 0x18]);
    emit_mem_base_disp(&mut (&mut *buf, alloc), 1, base, disp);
}

/// AVX2 `vpshufb xmm_dst, xmm_src, xmm_mask` (`VEX.128.66.0F38.WIG 00 /r`): 16-byte parallel LUT.
pub fn vpshufb_xmm(buf: &mut cap::Vec<u8>, dst: XReg, src: XReg, mask: XReg) using alloc: Alloc<'_> {
    avx2_vpshufb(buf, false, dst, src, mask);
}

/// AVX2 `vpshufb ymm_dst, ymm_src, ymm_mask` (`VEX.256.66.0F38.WIG 00 /r`): 32-byte parallel LUT.
pub fn vpshufb_ymm(buf: &mut cap::Vec<u8>, dst: XReg, src: XReg, mask: XReg) using alloc: Alloc<'_> {
    avx2_vpshufb(buf, true, dst, src, mask);
}

/// FMA3 `vfmadd231ps xmm_dst, xmm_src1, xmm_src2` (`VEX.128.66.0F38.W0 B8 /r`).
pub fn vfmadd231ps_xmm(buf: &mut cap::Vec<u8>, dst: XReg, src1: XReg, src2: XReg) using alloc: Alloc<'_> {
    fma3_vfmadd231_w(buf, false, false, true, dst, src1, src2);
}

/// FMA3 `vfmadd231pd xmm_dst, xmm_src1, xmm_src2` (`VEX.128.66.0F38.W1 B8 /r`).
pub fn vfmadd231pd_xmm(buf: &mut cap::Vec<u8>, dst: XReg, src1: XReg, src2: XReg) using alloc: Alloc<'_> {
    fma3_vfmadd231_w(buf, false, true, true, dst, src1, src2);
}

/// FMA3 `vfmadd231ps ymm_dst, ymm_src1, ymm_src2` (`VEX.256.66.0F38.W0 B8 /r`).
pub fn vfmadd231ps_ymm(buf: &mut cap::Vec<u8>, dst: XReg, src1: XReg, src2: XReg) using alloc: Alloc<'_> {
    fma3_vfmadd231_w(buf, true, false, true, dst, src1, src2);
}

/// FMA3 `vfmadd231pd ymm_dst, ymm_src1, ymm_src2` (`VEX.256.66.0F38.W1 B8 /r`).
pub fn vfmadd231pd_ymm(buf: &mut cap::Vec<u8>, dst: XReg, src1: XReg, src2: XReg) using alloc: Alloc<'_> {
    fma3_vfmadd231_w(buf, true, true, true, dst, src1, src2);
}

/// AVX2 `vpminsd dst, src1, src2` (`VEX.{128,256}.66.0F38.WIG 39 /r`).
pub fn vpminsd(buf: &mut cap::Vec<u8>, l256: bool, dst: XReg, src1: XReg, src2: XReg) using alloc: Alloc<'_> {
    avx_vec_int_0f38(buf, l256, 0x39, dst, src1, src2);
}

/// AVX2 `vpmaxsd dst, src1, src2` (`VEX.{128,256}.66.0F38.WIG 3D /r`).
pub fn vpmaxsd(buf: &mut cap::Vec<u8>, l256: bool, dst: XReg, src1: XReg, src2: XReg) using alloc: Alloc<'_> {
    avx_vec_int_0f38(buf, l256, 0x3d, dst, src1, src2);
}

/// AVX2 `vpminud dst, src1, src2` (`VEX.{128,256}.66.0F38.WIG 3B /r`).
pub fn vpminud(buf: &mut cap::Vec<u8>, l256: bool, dst: XReg, src1: XReg, src2: XReg) using alloc: Alloc<'_> {
    avx_vec_int_0f38(buf, l256, 0x3b, dst, src1, src2);
}

/// AVX2 `vpmaxud dst, src1, src2` (`VEX.{128,256}.66.0F38.WIG 3F /r`).
pub fn vpmaxud(buf: &mut cap::Vec<u8>, l256: bool, dst: XReg, src1: XReg, src2: XReg) using alloc: Alloc<'_> {
    avx_vec_int_0f38(buf, l256, 0x3f, dst, src1, src2);
}

/// AVX2 `vpmaddubsw xmm_dst, xmm_src1_u8, xmm_src2_i8` (`VEX.128.66.0F38.WIG 04 /r`).
#[cfg(test)]
fn vpmaddubsw_xmm(buf: &mut cap::Vec<u8>, dst: XReg, src1: XReg, src2: XReg) using alloc: Alloc<'_> {
    avx_vec_int_0f38(buf, false, 0x04, dst, src1, src2);
}

/// AVX2 `vpmaddwd xmm_dst, xmm_src1, xmm_src2` (`VEX.128.66.0F.WIG F5 /r`).
#[cfg(test)]
fn vpmaddwd_xmm(buf: &mut cap::Vec<u8>, dst: XReg, src1: XReg, src2: XReg) using alloc: Alloc<'_> {
    avx_vec_int_bin_w(buf, false, 0xf5, dst, src1, src2);
}

/// AVX2 `vpmaddwd ymm_dst, ymm_src1, ymm_src2` (`VEX.256.66.0F.WIG F5 /r`).
pub fn vpmaddwd_ymm(buf: &mut cap::Vec<u8>, dst: XReg, src1: XReg, src2: XReg) using alloc: Alloc<'_> {
    avx_vec_int_bin_w(buf, true, 0xf5, dst, src1, src2);
}

/// AVX2 `vpsignb xmm_dst, xmm_src1, xmm_src2` (`VEX.128.66.0F38.WIG 08 /r`).
#[cfg(test)]
fn vpsignb_xmm(buf: &mut cap::Vec<u8>, dst: XReg, src1: XReg, src2: XReg) using alloc: Alloc<'_> {
    avx_vec_int_0f38(buf, false, 0x08, dst, src1, src2);
}

/// AVX2 `vpabsb xmm_dst, xmm_src` (`VEX.128.66.0F38.WIG 1C /r`).
#[cfg(test)]
fn vpabsb_xmm(buf: &mut cap::Vec<u8>, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    emit_vex3(buf, false, dst, 0, src, 2, 0, false, 1);
    buf.extend_from_slice(&[0x1c, modrm(3, dst, src)]);
}

/// AVX2 `vpmov[sz]x*` (`VEX.{128,256}.66.0F38.WIG opc /r`):
/// - `0x20..=0x25`: sign-extend (`bw`, `bd`, `bq`, `wd`, `wq`, `dq`)
/// - `0x30..=0x35`: zero-extend (`bw`, `bd`, `bq`, `wd`, `wq`, `dq`)
pub fn vpmovx_rr(buf: &mut cap::Vec<u8>, l256: bool, opc: u8, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    emit_vex3(buf, false, dst, 0, src, 2, 0, l256, 1);
    buf.extend_from_slice(&[opc, modrm(3, dst, src)]);
}

/// AVX2 `vpmovsxbw ymm_dst, xmm_src` (`VEX.256.66.0F38.WIG 20 /r`): sign-extends 16x `i8` -> 16x `i16`.
pub fn vpmovsxbw_ymm(buf: &mut cap::Vec<u8>, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    vpmovx_rr(buf, true, 0x20, dst, src);
}

/// AVX2 `vpmovzxbw ymm_dst, xmm_src` (`VEX.256.66.0F38.WIG 30 /r`): zero-extends 16x `u8` -> 16x `i16`.
pub fn vpmovzxbw_ymm(buf: &mut cap::Vec<u8>, dst: XReg, src: XReg) using alloc: Alloc<'_> {
    vpmovx_rr(buf, true, 0x30, dst, src);
}

/// AVX2 `vphaddd xmm_dst, xmm_src1, xmm_src2` (`VEX.128.66.0F38.WIG 02 /r`): horizontal `i32` pair sum.
pub fn vphaddd_xmm(buf: &mut cap::Vec<u8>, dst: XReg, src1: XReg, src2: XReg) using alloc: Alloc<'_> {
    avx_vec_int_0f38(buf, false, 0x02, dst, src1, src2);
}

/// Emits a 4-byte EVEX prefix for 512-bit AVX-512 (`zmm0..zmm15`, `L'L = 10` = 512-bit, `opmask = 0`).
/// `mm`: `1 = 0F`, `2 = 0F38`, `3 = 0F3A`; `pp`: `0 = None`, `1 = 66`, `2 = F3`, `3 = F2`.
pub fn emit_evex512(
    buf: &mut cap::Vec<u8>,
    w: bool,
    reg: XReg,
    idx: XReg,
    rm: XReg,
    mm: u8,
    vvvv: XReg,
    pp: u8,
) using alloc: Alloc<'_> {
    assert!((reg | idx | rm | vvvv) < 16, "EVEX encoder supports registers 0..16");
    assert!(matches!(mm, 1..=3) && pp < 4, "invalid EVEX map or prefix");
    let r = u8::from(reg < 8) << 7;
    let x = u8::from(idx < 8) << 6;
    let b = u8::from(rm < 8) << 5;
    let r_prime = 1u8 << 4; // reg < 16 => R' = 1
    let p0 = r | x | b | r_prime | (mm & 0x03);
    let p1 = (u8::from(w) << 7) | (((!vvvv) & 0x0f) << 3) | 0x04 | (pp & 0x03);
    // z=0, L'L=10 (512-bit = 0x40), b=0, V'=1 (0x08, vvvv < 16), aaa=0 (unmasked)
    let p2 = 0x48u8;
    buf.extend_from_slice(&[0x62, p0, p1, p2]);
}

/// AVX-512 `vmovdqu64 zmm, [base + disp]` (`EVEX.512.F3.0F.W1 6F /r`, 64-byte load!).
/// Note: EVEX disp8 is compressed (`disp8 * 64`), so `disp` scaled by 64 fits in 1 byte!
pub fn avx512_vmovdqu64_load(buf: &mut cap::Vec<u8>, dst: XReg, base: XReg, disp: i32) using alloc: Alloc<'_> {
    emit_evex512(buf, true, dst, 0, base, 1, 0, 2);
    buf.push(0x6f);
    emit_mem_scaled_disp(&mut (&mut *buf, alloc), dst, base, disp, 64);
}

/// AVX-512 `vmovdqu64 [base + disp], zmm` (`EVEX.512.F3.0F.W1 7F /r`, 64-byte store!).
pub fn avx512_vmovdqu64_store(buf: &mut cap::Vec<u8>, src: XReg, base: XReg, disp: i32) using alloc: Alloc<'_> {
    emit_evex512(buf, true, src, 0, base, 1, 0, 2);
    buf.push(0x7f);
    emit_mem_scaled_disp(&mut (&mut *buf, alloc), src, base, disp, 64);
}

/// AVX-512 512-bit integer ALU (`vpaddq`: `W=1, opc=0xD4`; `vpaddd`: `W=0, opc=0xFE`;
/// `vpxord`: `W=0, opc=0xEF`; `vpord`: `W=0, opc=0xEB`; `vpandd`: `W=0, opc=0xDB`).
pub fn avx512_int_bin(
    buf: &mut cap::Vec<u8>,
    w64: bool,
    opc: u8,
    dst: XReg,
    src1: XReg,
    src2: XReg,
) using alloc: Alloc<'_> {
    emit_evex512(buf, w64, dst, 0, src2, 1, src1, 1);
    buf.extend_from_slice(&[opc, modrm(3, dst, src2)]);
}

/// AVX-512 `vextracti64x4 ymm_dst, zmm_src, imm8` (`EVEX.512.66.0F3A.W1 3B /r ib`).
pub fn avx512_vextracti64x4(buf: &mut cap::Vec<u8>, dst_ymm: XReg, src_zmm: XReg, imm8: u8) using alloc: Alloc<'_> {
    assert!(imm8 < 2, "invalid 256-bit half of a ZMM register");
    emit_evex512(buf, true, src_zmm, 0, dst_ymm, 3, 0, 1);
    buf.extend_from_slice(&[0x3b, modrm(3, src_zmm, dst_ymm), imm8]);
}

/// `xchg a, b` of two registers, 64-bit (`w64`) or 32-bit (`87 /r`; the 32-bit form zeroes
/// both upper halves, unlike the one-byte `90` form, which is `nop` for `eax`).
pub fn xchg_rr(buf: &mut impl ByteSink, w64: bool, a: XReg, b: XReg) {
    emit_rex(buf, w64, b, 0, a);
    buf.push(0x87);
    buf.push(modrm(3, b, a));
}

/// `cpuid`: `eax`/`ecx` in, `eax`/`ebx`/`ecx`/`edx` out.
pub fn cpuid(buf: &mut impl ByteSink) {
    buf.extend_from_slice(&[0x0f, 0xa2]);
}

/// `syscall`: the Linux system call (`rax` the number and result; `rcx`, `r11` clobbered).
pub fn syscall(buf: &mut impl ByteSink) {
    buf.extend_from_slice(&[0x0f, 0x05]);
}

/// `rdtsc`: reads the 64-bit time-stamp counter into `edx:eax`.
pub fn rdtsc(buf: &mut impl ByteSink) {
    buf.extend_from_slice(&[0x0f, 0x31]);
}

/// Read the timestamp into EDX:EAX and IA32_TSC_AUX into ECX.
pub fn rdtscp(buf: &mut impl ByteSink) {
    buf.extend_from_slice(&[0x0f, 0x01, 0xf9]);
}

/// RDRAND (0F C7 /6) or RDSEED (0F C7 /7), register form only.
pub fn random_gpr(buf: &mut impl ByteSink, seed: bool, dst: XReg, bits: u32) -> Result<(), &'static str> {
    if !matches!(bits, 16 | 32 | 64) {
        return Err("rdrand/rdseed requires a 16-, 32- or 64-bit general register");
    }
    if bits == 16 {
        buf.push(0x66);
    }
    emit_rex(buf, bits == 64, 0, 0, dst);
    buf.extend_from_slice(&[0x0f, 0xc7, modrm(3, if seed { 7 } else { 6 }, dst)]);
    Ok(())
}

/// Single-byte `nop` (`90`).
pub fn nop(buf: &mut impl ByteSink) {
    buf.push(0x90);
}

/// Spin-wait `pause` (`F3 90`).
pub fn pause(buf: &mut impl ByteSink) {
    buf.extend_from_slice(&[0xf3, 0x90]);
}

/// Exact `mov dst, imm` that NEVER substitutes `xor` (preserving flags in inline `asm!`).
pub fn mov_imm_exact(buf: &mut impl ByteSink, w64: bool, dst: XReg, val: i128) -> Result<(), &'static str> {
    if !w64 {
        let v32 = if let Ok(u) = u32::try_from(val) {
            u
        } else if let Ok(s) = i32::try_from(val) {
            u32::from_le_bytes(s.to_le_bytes())
        } else {
            return Err("a 32-bit `mov` immediate outside 32-bit range in an x86-64 `asm!` template");
        };
        emit_rex(buf, false, 0, 0, dst);
        buf.push(0xb8 | (dst & 7));
        buf.extend_from_slice(&v32.to_le_bytes());
        return Ok(());
    }
    if let Ok(s32) = i32::try_from(val) {
        buf.push(rex(true, 0, 0, dst));
        buf.push(0xc7);
        buf.push(modrm(3, 0, dst));
        buf.extend_from_slice(&s32.to_le_bytes());
        return Ok(());
    }
    let v64 = if let Ok(u) = u64::try_from(val) {
        u
    } else if let Ok(s) = i64::try_from(val) {
        u64::from_le_bytes(s.to_le_bytes())
    } else {
        return Err("a 64-bit `mov` immediate outside 64-bit range in an x86-64 `asm!` template");
    };
    buf.push(rex(true, 0, 0, dst));
    buf.push(0xb8 | (dst & 7));
    buf.extend_from_slice(&v64.to_le_bytes());
    Ok(())
}

/// Indirect `call qword ptr [base + disp]` (`[REX.B] FF /2`).
pub fn call_mem_disp(buf: &mut impl ByteSink, base: XReg, disp: i32) {
    emit_rex(buf, false, 0, 0, base);
    buf.push(0xff);
    emit_mem_base_disp(buf, 2, base, disp);
}

/// Indirect `jmp qword ptr [base + disp]` (`[REX.B] FF /4`).
pub fn jmp_mem_disp(buf: &mut impl ByteSink, base: XReg, disp: i32) {
    emit_rex(buf, false, 0, 0, base);
    buf.push(0xff);
    emit_mem_base_disp(buf, 4, base, disp);
}

/// `movups xmm, xmmword ptr [base + disp]` (unaligned 128-bit load: `[REX] 0F 10 /r`).
pub fn movups_load(buf: &mut impl ByteSink, dst: XReg, base: XReg, disp: i32) {
    emit_rex(buf, false, dst, 0, base);
    buf.extend_from_slice(&[0x0f, 0x10]);
    emit_mem_base_disp(buf, dst, base, disp);
}

/// `movups xmmword ptr [base + disp], xmm` (unaligned 128-bit store: `[REX] 0F 11 /r`).
pub fn movups_store(buf: &mut impl ByteSink, src: XReg, base: XReg, disp: i32) {
    emit_rex(buf, false, src, 0, base);
    buf.extend_from_slice(&[0x0f, 0x11]);
    emit_mem_base_disp(buf, src, base, disp);
}

#[cfg(test)]
mod tests {
    use blaze_own::{Alloc, DropWith, LinearGuard, cap};

    use super::{
        Cc, R8, R10, R11, RAX, RBP, RCX, RDI, RDX, RSI, RSP, adc_ri, adc_rm, adc_rr, alu_rr_sized, bsf, bsr, crc32_rr,
        cvts2si,
        cvtsd2ss, cvtsi2s, cvtss2sd, cvtts2si, fp_bitwise, jcc_rel8, load_sib_disp, lock_cmpxchg, lock_xadd,
        mov_fs_zero, movsxd_sib, prefetcht0, rounds, sbb_rm, sbb_rr, shld_cl, shld_ri, shrd_cl, shrd_ri, sqrts,
        vfmadd231pd_xmm, vfmadd231pd_ymm, vfmadd231ps_xmm, vfmadd231ps_ymm, vpabsb_xmm, vphaddd_xmm, vpmaddubsw_xmm,
        vpmaddwd_xmm, vpmaddwd_ymm, vpmaxsd, vpmaxud, vpminsd, vpminud, vpmovsxbw_ymm, vpmovzxbw_ymm, vpshufb_xmm,
        vpshufb_ymm, vpsignb_xmm, xchg_mem,
    };

    fn test_alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    #[test]
    fn bmi2_shifts_select_distinct_prefixes_with_extended_operands() {
        use super::Bmi2Shift;
        let alloc = test_alloc();
        with alloc = alloc {
            let mut buf = LinearGuard::new(cap::Vec::<u8>::new(), |v| v.drop_with(alloc));
            for (op, vex) in [(Bmi2Shift::Shl, 0xb1), (Bmi2Shift::Ashr, 0xb2), (Bmi2Shift::Lshr, 0xb3)] {
                super::bmi2_shiftx(&mut buf, true, op, R10, R11, super::R9);
                assert_eq!(buf.as_slice(), &[0xc4, 0x42, vex, 0xf7, 0xd3]);
                buf.clear();
            }
        }
    }

    #[test]
    fn sized_alu_selects_byte_and_word_encodings_with_low_byte_rex() {
        use super::{OperandWidth, SizedAlu};
        let alloc = test_alloc();
        with alloc = alloc {
            let mut buf = LinearGuard::new(cap::Vec::<u8>::new(), |v| v.drop_with(alloc));
            for (op, byte, word) in [
                (SizedAlu::Add, 0x00, 0x01),
                (SizedAlu::Sub, 0x28, 0x29),
                (SizedAlu::Cmp, 0x38, 0x39),
            ] {
                alu_rr_sized(&mut buf, OperandWidth::B8, op, RBP, RSP);
                alu_rr_sized(&mut buf, OperandWidth::B16, op, R11, R10);
                assert_eq!(buf.as_slice(), &[0x40, byte, 0xe5, 0x66, 0x45, word, 0xd3]);
                buf.clear();
            }
        }
    }

    #[test]
    fn extended_sib_and_rip_relative_offsets_have_distinct_encodings() {
        use super::{R12, R13};
        let alloc = test_alloc();
        with alloc = alloc {
            let mut buf = LinearGuard::new(cap::Vec::<u8>::new(), |v| v.drop_with(alloc));
            // R12 is an index when REX.X is set. R13 needs disp8 even at offset zero.
            load_sib_disp(&mut buf, 8, R10, R13, R12, 3, 0);
            assert_eq!(buf.as_slice(), &[0x4f, 0x8b, 0x54, 0xe5, 0]);
            assert_eq!(super::mov_rip_got(&mut buf, R10), 8);
            assert_eq!(buf.as_slice(), &[0x4f, 0x8b, 0x54, 0xe5, 0, 0x4c, 0x8b, 0x15, 0, 0, 0, 0]);
            buf.clear();
            super::load_disp(&mut (&mut *buf, alloc), 8, R10, R12, -128);
            assert_eq!(buf.as_slice(), &[0x4d, 0x8b, 0x54, 0x24, 0x80]);
            buf.clear();
            super::load_disp(&mut (&mut *buf, alloc), 8, R10, R12, -129);
            assert_eq!(buf.as_slice(), &[0x4d, 0x8b, 0x94, 0x24, 0x7f, 0xff, 0xff, 0xff]);
        }
    }

    #[test]
    fn exact_move_rejects_immediate_overflow_before_writing() {
        let alloc = test_alloc();
        let mut buf = LinearGuard::new(cap::Vec::<u8>::new(), |v| v.drop_with(alloc));
        for (wide, value) in [
            (false, i128::from(i32::MIN) - 1),
            (false, i128::from(u32::MAX) + 1),
            (true, i128::from(i64::MIN) - 1),
            (true, i128::from(u64::MAX) + 1),
        ] {
            assert!(super::mov_imm_exact(&mut (&mut *buf, alloc), wide, R10, value).is_err());
            assert!(buf.is_empty());
        }
    }

    #[test]
    fn evex_disp8_requires_an_exact_multiple_of_the_tuple_size() {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut buf = LinearGuard::new(cap::Vec::<u8>::new(), |v| v.drop_with(alloc));
            super::avx512_vmovdqu64_load(&mut buf, 0, RSP, 1);
            assert_eq!(buf.as_slice(), &[0x62, 0xf1, 0xfe, 0x48, 0x6f, 0x84, 0x24, 1, 0, 0, 0]);
            buf.clear();
            super::avx512_vmovdqu64_store(&mut buf, 0, RBP, -64);
            assert_eq!(buf.as_slice(), &[0x62, 0xf1, 0xfe, 0x48, 0x7f, 0x45, 0xff]);
            buf.clear();
            super::avx512_vmovdqu64_load(&mut buf, 15, super::R12, -128 * 64);
            assert_eq!(buf.as_slice(), &[0x62, 0x51, 0xfe, 0x48, 0x6f, 0x7c, 0x24, 0x80]);
            buf.clear();
            super::avx512_vmovdqu64_store(&mut buf, 8, super::R13, 128 * 64);
            assert_eq!(buf.as_slice(), &[0x62, 0x51, 0xfe, 0x48, 0x7f, 0x85, 0, 0x20, 0, 0]);
        }
    }

    #[test]
    fn encodes_prefetcht0_addressing_modes() {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut buf = LinearGuard::new(cap::Vec::<u8>::new(), |v| v.drop_with(alloc));

            prefetcht0(&mut buf, RDI, 0);
            assert_eq!(buf.as_slice(), &[0x0f, 0x18, 0x0f]);

            buf.clear();
            prefetcht0(&mut buf, RDI, 64);
            assert_eq!(buf.as_slice(), &[0x0f, 0x18, 0x4f, 0x40]);

            buf.clear();
            prefetcht0(&mut buf, R8, 0);
            assert_eq!(buf.as_slice(), &[0x41, 0x0f, 0x18, 0x08]);

            buf.clear();
            prefetcht0(&mut buf, RSP, 0);
            assert_eq!(buf.as_slice(), &[0x0f, 0x18, 0x0c, 0x24]);

            buf.clear();
            prefetcht0(&mut buf, RBP, 0);
            assert_eq!(buf.as_slice(), &[0x0f, 0x18, 0x4d, 0x00]);

            buf.clear();
            prefetcht0(&mut buf, RAX, 0x1234);
            assert_eq!(buf.as_slice(), &[0x0f, 0x18, 0x88, 0x34, 0x12, 0x00, 0x00]);
        }
    }

    #[test]
    fn encodes_vpshufb_xmm_and_ymm() {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut buf = LinearGuard::new(cap::Vec::<u8>::new(), |v| v.drop_with(alloc));

            vpshufb_xmm(&mut buf, 0, 1, 2);
            assert_eq!(buf.as_slice(), &[0xc4, 0xe2, 0x71, 0x00, 0xc2]);

            buf.clear();
            vpshufb_ymm(&mut buf, 0, 1, 2);
            assert_eq!(buf.as_slice(), &[0xc4, 0xe2, 0x75, 0x00, 0xc2]);

            buf.clear();
            vpshufb_xmm(&mut buf, 8, 9, 10);
            assert_eq!(buf.as_slice(), &[0xc4, 0x42, 0x31, 0x00, 0xc2]);
        }
    }

    #[test]
    fn encodes_sse42_crc32_all_widths() {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut buf = LinearGuard::new(cap::Vec::<u8>::new(), |v| v.drop_with(alloc));

            crc32_rr(&mut buf, super::OperandWidth::B8, RAX, RCX);
            assert_eq!(buf.as_slice(), &[0xf2, 0x0f, 0x38, 0xf0, 0xc1]);

            buf.clear();
            crc32_rr(&mut buf, super::OperandWidth::B8, RAX, RSI);
            assert_eq!(buf.as_slice(), &[0xf2, 0x40, 0x0f, 0x38, 0xf0, 0xc6]);

            buf.clear();
            crc32_rr(&mut buf, super::OperandWidth::B8, R10, R11);
            assert_eq!(buf.as_slice(), &[0xf2, 0x45, 0x0f, 0x38, 0xf0, 0xd3]);

            buf.clear();
            crc32_rr(&mut buf, super::OperandWidth::B16, RAX, RCX);
            assert_eq!(buf.as_slice(), &[0x66, 0xf2, 0x0f, 0x38, 0xf1, 0xc1]);

            buf.clear();
            crc32_rr(&mut buf, super::OperandWidth::B32, RAX, RCX);
            assert_eq!(buf.as_slice(), &[0xf2, 0x0f, 0x38, 0xf1, 0xc1]);

            buf.clear();
            crc32_rr(&mut buf, super::OperandWidth::B64, RAX, RCX);
            assert_eq!(buf.as_slice(), &[0xf2, 0x48, 0x0f, 0x38, 0xf1, 0xc1]);

            buf.clear();
            crc32_rr(&mut buf, super::OperandWidth::B64, R10, R11);
            assert_eq!(buf.as_slice(), &[0xf2, 0x4d, 0x0f, 0x38, 0xf1, 0xd3]);
        }
    }

    #[test]
    fn encodes_fma3_vfmadd231_128_and_256() {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut buf = LinearGuard::new(cap::Vec::<u8>::new(), |v| v.drop_with(alloc));

            vfmadd231ps_xmm(&mut buf, 0, 1, 2);
            assert_eq!(buf.as_slice(), &[0xc4, 0xe2, 0x71, 0xb8, 0xc2]);

            buf.clear();
            vfmadd231pd_xmm(&mut buf, 0, 1, 2);
            assert_eq!(buf.as_slice(), &[0xc4, 0xe2, 0xf1, 0xb8, 0xc2]);

            buf.clear();
            vfmadd231ps_ymm(&mut buf, 0, 1, 2);
            assert_eq!(buf.as_slice(), &[0xc4, 0xe2, 0x75, 0xb8, 0xc2]);

            buf.clear();
            vfmadd231pd_ymm(&mut buf, 0, 1, 2);
            assert_eq!(buf.as_slice(), &[0xc4, 0xe2, 0xf5, 0xb8, 0xc2]);

            buf.clear();
            vfmadd231pd_ymm(&mut buf, 11, 8, 9);
            assert_eq!(buf.as_slice(), &[0xc4, 0x42, 0xbd, 0xb8, 0xd9]);
        }
    }

    #[test]
    fn encodes_vpmin_vpmax_i32_and_u32_128_and_256() {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut buf = LinearGuard::new(cap::Vec::<u8>::new(), |v| v.drop_with(alloc));

            vpminsd(&mut buf, false, 0, 1, 2);
            assert_eq!(buf.as_slice(), &[0xc4, 0xe2, 0x71, 0x39, 0xc2]);
            buf.clear();
            vpminsd(&mut buf, true, 0, 1, 2);
            assert_eq!(buf.as_slice(), &[0xc4, 0xe2, 0x75, 0x39, 0xc2]);

            buf.clear();
            vpmaxsd(&mut buf, false, 0, 1, 2);
            assert_eq!(buf.as_slice(), &[0xc4, 0xe2, 0x71, 0x3d, 0xc2]);
            buf.clear();
            vpmaxsd(&mut buf, true, 0, 1, 2);
            assert_eq!(buf.as_slice(), &[0xc4, 0xe2, 0x75, 0x3d, 0xc2]);

            buf.clear();
            vpminud(&mut buf, false, 0, 1, 2);
            assert_eq!(buf.as_slice(), &[0xc4, 0xe2, 0x71, 0x3b, 0xc2]);
            buf.clear();
            vpminud(&mut buf, true, 0, 1, 2);
            assert_eq!(buf.as_slice(), &[0xc4, 0xe2, 0x75, 0x3b, 0xc2]);

            buf.clear();
            vpmaxud(&mut buf, false, 0, 1, 2);
            assert_eq!(buf.as_slice(), &[0xc4, 0xe2, 0x71, 0x3f, 0xc2]);
            buf.clear();
            vpmaxud(&mut buf, true, 0, 1, 2);
            assert_eq!(buf.as_slice(), &[0xc4, 0xe2, 0x75, 0x3f, 0xc2]);
        }
    }

    #[test]
    fn encodes_dotprod_helpers() {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut buf = LinearGuard::new(cap::Vec::<u8>::new(), |v| v.drop_with(alloc));

            vpmaddubsw_xmm(&mut buf, 0, 1, 2);
            assert_eq!(buf.as_slice(), &[0xc4, 0xe2, 0x71, 0x04, 0xc2]);

            buf.clear();
            vpmaddwd_xmm(&mut buf, 0, 1, 2);
            assert_eq!(buf.as_slice(), &[0xc4, 0xe1, 0x71, 0xf5, 0xc2]);

            buf.clear();
            vpmaddwd_ymm(&mut buf, 0, 1, 2);
            assert_eq!(buf.as_slice(), &[0xc4, 0xe1, 0x75, 0xf5, 0xc2]);

            buf.clear();
            vpsignb_xmm(&mut buf, 0, 1, 2);
            assert_eq!(buf.as_slice(), &[0xc4, 0xe2, 0x71, 0x08, 0xc2]);

            buf.clear();
            vpabsb_xmm(&mut buf, 0, 1);
            assert_eq!(buf.as_slice(), &[0xc4, 0xe2, 0x79, 0x1c, 0xc1]);

            buf.clear();
            vpmovsxbw_ymm(&mut buf, 0, 1);
            assert_eq!(buf.as_slice(), &[0xc4, 0xe2, 0x7d, 0x20, 0xc1]);

            buf.clear();
            vpmovzxbw_ymm(&mut buf, 0, 1);
            assert_eq!(buf.as_slice(), &[0xc4, 0xe2, 0x7d, 0x30, 0xc1]);

            buf.clear();
            vphaddd_xmm(&mut buf, 0, 1, 2);
            assert_eq!(buf.as_slice(), &[0xc4, 0xe2, 0x71, 0x02, 0xc2]);
        }
    }

    #[test]
    fn encodes_fp_conversions_sqrt_bitwise_and_sse41_round() {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut buf = LinearGuard::new(cap::Vec::<u8>::new(), |v| v.drop_with(alloc));

            // cvtss2sd xmm0, xmm1 => F3 0F 5A C1
            cvtss2sd(&mut buf, 0, 1);
            assert_eq!(buf.as_slice(), &[0xf3, 0x0f, 0x5a, 0xc1]);

            // cvtsd2ss xmm0, xmm1 => F2 0F 5A C1
            buf.clear();
            cvtsd2ss(&mut buf, 0, 1);
            assert_eq!(buf.as_slice(), &[0xf2, 0x0f, 0x5a, 0xc1]);

            // cvtsi2ss xmm0, eax => F3 0F 2A C0; cvtsi2sd xmm0, rax => F2 48 0F 2A C0
            buf.clear();
            cvtsi2s(&mut buf, false, false, 0, RAX);
            assert_eq!(buf.as_slice(), &[0xf3, 0x0f, 0x2a, 0xc0]);
            buf.clear();
            cvtsi2s(&mut buf, true, true, 0, RAX);
            assert_eq!(buf.as_slice(), &[0xf2, 0x48, 0x0f, 0x2a, 0xc0]);

            // cvttss2si eax, xmm0 => F3 0F 2C C0; cvttsd2si rax, xmm0 => F2 48 0F 2C C0
            buf.clear();
            cvtts2si(&mut buf, false, false, RAX, 0);
            assert_eq!(buf.as_slice(), &[0xf3, 0x0f, 0x2c, 0xc0]);
            buf.clear();
            cvtts2si(&mut buf, true, true, RAX, 0);
            assert_eq!(buf.as_slice(), &[0xf2, 0x48, 0x0f, 0x2c, 0xc0]);

            // cvtsd2si rax, xmm0 => F2 48 0F 2D C0
            buf.clear();
            cvts2si(&mut buf, true, true, RAX, 0);
            assert_eq!(buf.as_slice(), &[0xf2, 0x48, 0x0f, 0x2d, 0xc0]);

            // sqrtss xmm0, xmm1 => F3 0F 51 C1; sqrtsd xmm0, xmm1 => F2 0F 51 C1
            buf.clear();
            sqrts(&mut buf, false, 0, 1);
            assert_eq!(buf.as_slice(), &[0xf3, 0x0f, 0x51, 0xc1]);
            buf.clear();
            sqrts(&mut buf, true, 0, 1);
            assert_eq!(buf.as_slice(), &[0xf2, 0x0f, 0x51, 0xc1]);

            // xorps xmm0, xmm1 => 0F 57 C1; andpd xmm0, xmm1 => 66 0F 54 C1
            buf.clear();
            fp_bitwise(&mut buf, false, 0x57, 0, 1);
            assert_eq!(buf.as_slice(), &[0x0f, 0x57, 0xc1]);
            buf.clear();
            fp_bitwise(&mut buf, true, 0x54, 0, 1);
            assert_eq!(buf.as_slice(), &[0x66, 0x0f, 0x54, 0xc1]);

            // roundss xmm0, xmm1, 0x09 (floor) => 66 0F 3A 0A C1 09
            // roundsd xmm0, xmm1, 0x0a (ceil)  => 66 0F 3A 0B C1 0A
            buf.clear();
            rounds(&mut (&mut *buf, alloc), false, 0, 1, 0x09);
            assert_eq!(buf.as_slice(), &[0x66, 0x0f, 0x3a, 0x0a, 0xc1, 0x09]);
            buf.clear();
            rounds(&mut (&mut *buf, alloc), true, 0, 1, 0x0a);
            assert_eq!(buf.as_slice(), &[0x66, 0x0f, 0x3a, 0x0b, 0xc1, 0x0a]);
        }
    }

    #[test]
    fn encodes_sized_atomics_bsr_bsf_alu_and_jump_table_movsxd() {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut buf = LinearGuard::new(cap::Vec::<u8>::new(), |v| v.drop_with(alloc));

            // bsr rax, rdi => 48 0F BD C7; bsf eax, edi => 0F BC C7
            bsr(&mut buf, true, RAX, RDI);
            assert_eq!(buf.as_slice(), &[0x48, 0x0f, 0xbd, 0xc7]);
            buf.clear();
            bsf(&mut buf, false, RAX, RDI);
            assert_eq!(buf.as_slice(), &[0x0f, 0xbc, 0xc7]);

            // jnz +2 => 75 02
            buf.clear();
            jcc_rel8(&mut buf, Cc::Ne, 2);
            assert_eq!(buf.as_slice(), &[0x75, 0x02]);

            // movsxd r10, dword ptr [r11 + r10*4] => 4F 63 14 93
            buf.clear();
            movsxd_sib(&mut buf, R10, R11, R10, 2);
            assert_eq!(buf.as_slice(), &[0x4f, 0x63, 0x14, 0x93]);

            // add sil, dil => 40 00 FE; add ax, cx => 66 01 C8
            buf.clear();
            alu_rr_sized(&mut buf, super::OperandWidth::B8, super::SizedAlu::Add, RSI, RDI);
            assert_eq!(buf.as_slice(), &[0x40, 0x00, 0xfe]);
            buf.clear();
            alu_rr_sized(&mut buf, super::OperandWidth::B16, super::SizedAlu::Add, RAX, RCX);
            assert_eq!(buf.as_slice(), &[0x66, 0x01, 0xc8]);

            // lock cmpxchg byte/word/dword/qword [rdi], rcx/sil
            buf.clear();
            lock_cmpxchg(&mut buf, 1, RDI, RCX);
            assert_eq!(buf.as_slice(), &[0xf0, 0x0f, 0xb0, 0x0f]);
            buf.clear();
            lock_cmpxchg(&mut buf, 1, RDI, RSI);
            assert_eq!(buf.as_slice(), &[0xf0, 0x40, 0x0f, 0xb0, 0x37]);
            buf.clear();
            lock_cmpxchg(&mut buf, 2, RDI, RCX);
            assert_eq!(buf.as_slice(), &[0xf0, 0x66, 0x0f, 0xb1, 0x0f]);
            buf.clear();
            lock_cmpxchg(&mut buf, 4, RDI, RCX);
            assert_eq!(buf.as_slice(), &[0xf0, 0x0f, 0xb1, 0x0f]);
            buf.clear();
            lock_cmpxchg(&mut buf, 8, RDI, RCX);
            assert_eq!(buf.as_slice(), &[0xf0, 0x48, 0x0f, 0xb1, 0x0f]);

            // lock xadd byte/word/dword/qword [rdi], rcx
            buf.clear();
            lock_xadd(&mut buf, 1, RDI, RCX);
            assert_eq!(buf.as_slice(), &[0xf0, 0x0f, 0xc0, 0x0f]);
            buf.clear();
            lock_xadd(&mut buf, 2, RDI, RCX);
            assert_eq!(buf.as_slice(), &[0xf0, 0x66, 0x0f, 0xc1, 0x0f]);
            buf.clear();
            lock_xadd(&mut buf, 4, RDI, RCX);
            assert_eq!(buf.as_slice(), &[0xf0, 0x0f, 0xc1, 0x0f]);
            buf.clear();
            lock_xadd(&mut buf, 8, RDI, RCX);
            assert_eq!(buf.as_slice(), &[0xf0, 0x48, 0x0f, 0xc1, 0x0f]);

            // xchg byte/word/dword/qword [rdi], rcx
            buf.clear();
            xchg_mem(&mut buf, 1, RDI, RCX);
            assert_eq!(buf.as_slice(), &[0x86, 0x0f]);
            buf.clear();
            xchg_mem(&mut buf, 2, RDI, RCX);
            assert_eq!(buf.as_slice(), &[0x66, 0x87, 0x0f]);
            buf.clear();
            xchg_mem(&mut buf, 4, RDI, RCX);
            assert_eq!(buf.as_slice(), &[0x87, 0x0f]);
            buf.clear();
            xchg_mem(&mut buf, 8, RDI, RCX);
            assert_eq!(buf.as_slice(), &[0x48, 0x87, 0x0f]);
        }
    }

    #[test]
    fn encodes_i128_carry_shift_and_fs_tls_ops() {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut buf = LinearGuard::new(cap::Vec::<u8>::new(), |v| v.drop_with(alloc));

            // adc r11, rsi => 49 11 F3; sbb r11, rsi => 49 19 F3; adc r11, 0 => 49 83 D3 00
            adc_rr(&mut buf, R11, RSI);
            assert_eq!(buf.as_slice(), &[0x49, 0x11, 0xf3]);
            buf.clear();
            sbb_rr(&mut buf, R11, RSI);
            assert_eq!(buf.as_slice(), &[0x49, 0x19, 0xf3]);
            buf.clear();
            adc_ri(&mut buf, R11, 0);
            assert_eq!(buf.as_slice(), &[0x49, 0x83, 0xd3, 0x00]);

            // adc r11, [rsp + 16] => 4C 13 5C 24 10; sbb r11, [rsp + 16] => 4C 1B 5C 24 10
            buf.clear();
            adc_rm(&mut buf, R11, RSP, 16);
            assert_eq!(buf.as_slice(), &[0x4c, 0x13, 0x5c, 0x24, 0x10]);
            buf.clear();
            sbb_rm(&mut buf, R11, RSP, 16);
            assert_eq!(buf.as_slice(), &[0x4c, 0x1b, 0x5c, 0x24, 0x10]);

            // shld r11, r10, cl => 4D 0F A5 D3; shld r11, r10, 5 => 4D 0F A4 D3 05
            buf.clear();
            shld_cl(&mut buf, R11, R10);
            assert_eq!(buf.as_slice(), &[0x4d, 0x0f, 0xa5, 0xd3]);
            buf.clear();
            shld_ri(&mut buf, R11, R10, 5);
            assert_eq!(buf.as_slice(), &[0x4d, 0x0f, 0xa4, 0xd3, 0x05]);

            // shrd r10, r11, cl => 4D 0F AD DA; shrd r10, r11, 7 => 4D 0F AC DA 07
            buf.clear();
            shrd_cl(&mut buf, R10, R11);
            assert_eq!(buf.as_slice(), &[0x4d, 0x0f, 0xad, 0xda]);
            buf.clear();
            shrd_ri(&mut buf, R10, R11, 7);
            assert_eq!(buf.as_slice(), &[0x4d, 0x0f, 0xac, 0xda, 0x07]);

            // mov rdx, qword ptr fs:[0] => 64 48 8B 14 25 00 00 00 00
            buf.clear();
            mov_fs_zero(&mut (&mut *buf, alloc), RDX);
            assert_eq!(buf.as_slice(), &[0x64, 0x48, 0x8b, 0x14, 0x25, 0x00, 0x00, 0x00, 0x00]);

            // mov r8, qword ptr fs:[0] => 64 4C 8B 04 25 00 00 00 00
            buf.clear();
            mov_fs_zero(&mut (&mut *buf, alloc), R8);
            assert_eq!(buf.as_slice(), &[0x64, 0x4c, 0x8b, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00]);

            // mov rax, [r11 + rsi*8 + 32] => 49 8B 44 F3 20
            buf.clear();
            load_sib_disp(&mut buf, 8, RAX, R11, RSI, 3, 32);
            assert_eq!(buf.as_slice(), &[0x49, 0x8b, 0x44, 0xf3, 0x20]);
        }
    }
}
