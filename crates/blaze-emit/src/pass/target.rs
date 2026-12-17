//! `target_intrinsic`: the aarch64 barriers and hints the library reaches by `link_name`
//! (THREADS.md D1; the set's home is blaze-build `intrinsics::target::Target`).
//!
//! Encodings (Arm ARM, A64 "System instructions", the CRm field at bits 8..12 for the
//! barriers and CRm:op2 at bits 5..12 for `hint`):
//!
//! - `isb #imm` = `0xd50330df | imm << 8`, imm 0..=15 (`SY` = 15: `isb sy` = `0xd5033fdf`);
//! - `dmb #imm` = `0xd50330bf | imm << 8`, imm 0..=15;
//! - `dsb #imm` = `0xd503309f | imm << 8`, imm 0..=15;
//! - `hint #imm` = `0xd503201f | imm << 5`, imm 0..=127 (`yield` = `hint #1` = `0xd503203f`).
//!
//! The immediate must be a constant (an `iconst`): it is a field of the instruction. A name
//! outside the four, a non-constant immediate or one past its field is refused by name.

use core::alloc::Allocator;

use blaze_lir::Op;

use super::{EmitError, Pass, VaStart, unsupported};
use crate::enc::{self, FP, Reg, SP, Size, X9, X10, X11};

/// The base word of each target intrinsic and the most its immediate may be, with its shift.
struct Encoding {
    base: u32,
    most: u64,
    shift: u32,
}

/// The encoding of link name `name`, if blaze has one.
fn encoding(name: &[u8]) -> Option<Encoding> {
    Some(match name {
        b"llvm.aarch64.isb" => Encoding { base: 0xd503_30df, most: 15, shift: 8 },
        b"llvm.aarch64.dmb" => Encoding { base: 0xd503_30bf, most: 15, shift: 8 },
        b"llvm.aarch64.dsb" => Encoding { base: 0xd503_309f, most: 15, shift: 8 },
        b"llvm.aarch64.hint" => Encoding { base: 0xd503_201f, most: 127, shift: 5 },
        _ => return None,
    })
}

/// The word of the target intrinsic named `name` with immediate `imm`.
fn word(name: &[u8], imm: u64) -> Result<u32, &'static str> {
    let Some(e) = encoding(name) else { return Err("a target intrinsic blaze has no encoding for") };
    if imm > e.most {
        return Err("a target intrinsic's immediate past its field (4 bits for `isb`, `dmb`, `dsb`; 7 for `hint`)");
    }
    let Ok(field) = u32::try_from(imm) else {
        return Err("a target immediate wider than the instruction word");
    };
    Ok(e.base | field << e.shift)
}

impl<A: Allocator> Pass<'_, '_, A> {
    /// Emits `rd = base + off` for any 24-bit unsigned offset `off` (`base` may be `FP` or `SP`).
    fn emit_add_off(&mut self, rd: Reg, base: Reg, off: u32) {
        let (hi, lo) = (off >> 12, off & 0xfff);
        match hi {
            0 => self.put(enc::add_imm(rd, base, lo, false)),
            _ => {
                self.put(enc::add_imm(rd, base, hi, true));
                if lo != 0 {
                    self.put(enc::add_imm(rd, rd, lo, false));
                }
            }
        }
    }

    /// Emits a non-positive 32-bit immediate (`-128..=0`) into `rd`.
    fn emit_va_offs(&mut self, rd: Reg, offs: i32) {
        if offs == 0 {
            self.put(enc::movz(rd, 0, 0));
        } else {
            self.put(enc::movn(rd, (!offs).cast_unsigned() & 0xffff, 0));
        }
    }

    /// Target intrinsic `inst`: `blaze.va_start` returns the address of the first stacked
    /// variadic argument (`fp + stack_off` on Apple and Windows ARM64). `blaze.va_start_aapcs64(dst)`
    /// initializes the 32-byte Linux AAPCS64 `VaListInner` at `dst`; every other entry takes one
    /// `iconst` immediate encoded into the instruction.
    pub(super) fn target_intrinsic(&mut self, inst: usize, op: Op) -> Result<(), EmitError> {
        let mut o = self.view.operands(inst);
        let name = self.view.intrinsic_name(o.intrinsic());
        let args = o.values();
        if name == b"blaze.va_start" {
            if !args.is_empty() {
                return Err(unsupported(inst, op, "`blaze.va_start` with arguments"));
            }
            let Some(VaStart::Ptr { stack_off }) = self.va_start else {
                return Err(unsupported(inst, op, "`blaze.va_start` outside an Apple or Windows ARM64 C-variadic function"));
            };
            self.emit_add_off(X9, FP, stack_off);
            self.st(X9, inst);
            return Ok(());
        }
        if name == b"blaze.va_start_aapcs64" {
            if args.len() != 1 {
                return Err(unsupported(inst, op, "`blaze.va_start_aapcs64` without one pointer argument"));
            }
            let Some(VaStart::Aapcs64 { stack_off, save_at, gr_offs, vr_offs }) = self.va_start else {
                return Err(unsupported(inst, op, "`blaze.va_start_aapcs64` outside a Linux AAPCS64 C-variadic function"));
            };
            self.ld(X11, args.get(0));
            self.emit_add_off(X9, FP, stack_off);
            self.emit_add_off(X10, SP, save_at + 64);
            self.put(enc::stp_off(X9, X10, X11, 0));
            self.emit_add_off(X9, SP, save_at + 192);
            self.put(enc::stur(Size::X, X9, X11, 16));
            self.emit_va_offs(X9, gr_offs);
            self.emit_va_offs(X10, vr_offs);
            self.put(enc::stp_w_off(X9, X10, X11, 24));
            return Ok(());
        }
        let crc_spec = match name {
            b"llvm.aarch64.crc32b" | b"blaze.a64.crc32b" => Some((false, 0u32)),
            b"llvm.aarch64.crc32h" | b"blaze.a64.crc32h" => Some((false, 1u32)),
            b"llvm.aarch64.crc32w" | b"blaze.a64.crc32w" => Some((false, 2u32)),
            b"llvm.aarch64.crc32x" | b"blaze.a64.crc32x" => Some((false, 3u32)),
            b"llvm.aarch64.crc32cb" | b"blaze.a64.crc32cb" => Some((true, 0u32)),
            b"llvm.aarch64.crc32ch" | b"blaze.a64.crc32ch" => Some((true, 1u32)),
            b"llvm.aarch64.crc32cw" | b"blaze.a64.crc32cw" => Some((true, 2u32)),
            b"llvm.aarch64.crc32cx" | b"blaze.a64.crc32cx" => Some((true, 3u32)),
            _ => None,
        };
        if let Some((castagnoli, sz)) = crc_spec {
            if args.len() != 2 {
                return Err(unsupported(inst, op, "a CRC32 target intrinsic without two operands"));
            }
            self.ld(X9, args.get(0));
            self.ld(X10, args.get(1));
            self.put(enc::crc32(castagnoli, sz, X9, X9, X10));
            // `crc32{,c}{b,h,w,x}` writes `w9`, zero-extending bits 32..63 (the `i32` cell invariant).
            self.st(X9, inst);
            return Ok(());
        }
        if args.len() != 1 {
            return Err(unsupported(inst, op, "a target intrinsic of other than one immediate operand"));
        }
        let Some(imm) = self.constant_of(args.get(0)) else {
            return Err(unsupported(inst, op, "an immediate that is not a constant"));
        };
        let word = word(name, imm).map_err(|why| unsupported(inst, op, why))?;
        self.put(word);
        Ok(())
    }
}
