//! The integer operations past the plain arithmetic: rotations, high multiplies, minimum and
//! maximum, saturating arithmetic, the overflow operations (a pair: lib.rs, "Pairs") and the
//! bit operations. Each loads its operands (zero-extended, the cell invariant), computes in
//! whole 64-bit registers and stores a result zero-extended to its width.

use core::alloc::Allocator;

use blaze_lir::{Op, Value};

use super::{BitOp, EmitError, IntBinary, OverflowOp, Pass, mask, unsupported};
use crate::enc::{self, Cond, X9, X10, X11, X12, ZR};

impl<A: Allocator> Pass<'_, '_, A> {
    /// `rotl`, `rotr`, `umulhi`, `smulhi`, `umin`, `umax`, `smin`, `smax` and the saturating
    /// adds and subtracts.
    pub(super) fn int_binary(&mut self, inst: usize, kind: IntBinary) -> Result<(), EmitError> {
        let op = self.view.op(inst);
        let width = self.result_width(inst, op)?;
        let mut o = self.view.operands(inst);
        let (a, b) = (o.value(), o.value());
        self.ld(X9, a);
        self.ld(X10, b);
        let signed = matches!(op, Op::Smulhi | Op::Smin | Op::Smax | Op::SaddSat | Op::SsubSat);
        if signed {
            self.widen_signed(X9, width);
            self.widen_signed(X10, width);
        }
        match kind {
            IntBinary::Rotl | IntBinary::Rotr => self.rotate(op, width),
            IntBinary::Umulhi | IntBinary::Smulhi => match width {
                64 => self.put(if signed { enc::smulh(X9, X9, X10) } else { enc::umulh(X9, X9, X10) }),
                // The whole product fits 64 bits; its high half is a shift away.
                _ => {
                    self.put(enc::mul(X9, X9, X10));
                    self.put(if signed { enc::asr_imm(X9, X9, width) } else { enc::lsr_imm(X9, X9, width) });
                }
            },
            IntBinary::MinMax(cond) => {
                self.put(enc::cmp(X9, X10));
                self.put(enc::csel(X9, X9, X10, cond));
            }
            IntBinary::UsubSat => {
                self.put(enc::subs(X9, X9, X10));
                self.put(enc::csel(X9, ZR, X9, Cond::Lo));
            }
            IntBinary::UaddSat => match width {
                64 => {
                    self.put(enc::adds(X9, X9, X10));
                    self.put(enc::movn(X11, 0, 0));
                    self.put(enc::csel(X9, X11, X9, Cond::Hs));
                }
                _ => {
                    self.put(enc::add(X9, X9, X10));
                    self.mov_imm(X11, mask(width));
                    self.put(enc::cmp(X9, X11));
                    self.put(enc::csel(X9, X11, X9, Cond::Hi));
                }
            },
            IntBinary::SaddSat | IntBinary::SsubSat => match width {
                // On a signed overflow the wrapped sum's sign is the true one's opposite: the
                // bound is MAX when it reads negative, MIN when positive.
                64 => {
                    self.put(if op == Op::SaddSat { enc::adds(X9, X9, X10) } else { enc::subs(X9, X9, X10) });
                    self.put(enc::asr_imm(X11, X9, 63));
                    self.mov_imm(X12, 1 << 63);
                    self.put(enc::eor(X11, X11, X12));
                    self.put(enc::csel(X9, X11, X9, Cond::Vs));
                }
                // The exact result fits 64 bits: clamp it to the width's range.
                _ => {
                    self.put(if op == Op::SaddSat { enc::add(X9, X9, X10) } else { enc::sub(X9, X9, X10) });
                    let max = (1u64 << (width - 1)) - 1;
                    self.mov_imm(X11, max);
                    self.put(enc::cmp(X9, X11));
                    self.put(enc::csel(X9, X11, X9, Cond::Gt));
                    self.mov_imm(X11, !max);
                    self.put(enc::cmp(X9, X11));
                    self.put(enc::csel(X9, X11, X9, Cond::Lt));
                }
            },
        }
        self.narrow(X9, width);
        self.st(X9, inst);
        Ok(())
    }

    /// `x9 = rotl/rotr(x9, x10)` at `width`, the amount taken modulo the width.
    fn rotate(&mut self, op: Op, width: u32) {
        match width {
            // A rotation of one bit is the bit.
            1 => {}
            32 | 64 => {
                // `rotl` by n is `rotr` by -n: `rorv` takes the amount modulo the width, and the
                // low 5 bits of the 64-bit negation are those of the 32-bit one.
                if op == Op::Rotl {
                    self.put(enc::neg(X10, X10));
                }
                self.put(match width {
                    32 => enc::rorv_w(X9, X9, X10),
                    _ => enc::rorv(X9, X9, X10),
                });
            }
            // 8 and 16: `(a << n) | (a >> (width - n))`, n masked; at n = 0 the second shift is
            // by the width, which leaves nothing of a value narrower than 64 bits.
            _ => {
                self.put(enc::zext(X10, X10, width.trailing_zeros()));
                self.mov_imm(X12, u64::from(width));
                self.put(enc::sub(X12, X12, X10));
                if op == Op::Rotl {
                    self.put(enc::lslv(X11, X9, X10));
                    self.put(enc::lsrv(X12, X9, X12));
                } else {
                    self.put(enc::lsrv(X11, X9, X10));
                    self.put(enc::lslv(X12, X9, X12));
                }
                self.put(enc::orr(X9, X11, X12));
            }
        }
    }

    /// An overflow operation: the wrapped result at cell +0, whether it overflowed (Rust's
    /// `overflowing_*`) at cell +8.
    pub(super) fn overflow(&mut self, inst: usize, kind: OverflowOp) -> Result<(), EmitError> {
        let op = self.view.op(inst);
        let mut o = self.view.operands(inst);
        let (a, b) = (o.value(), o.value());
        if Self::is_wide(self.view.ty(a)) {
            return self.wide_overflow(inst, kind);
        }
        let width = self.width_of(inst, op, a)?;
        if !self.is_pair(self.view.ty(Value(inst as u32))) {
            return Err(unsupported(inst, op, "an overflow operation whose result is not a pair"));
        }
        self.ld(X9, a);
        self.ld(X10, b);
        let signed = matches!(op, Op::SaddOverflow | Op::SsubOverflow | Op::SmulOverflow);
        if signed {
            self.widen_signed(X9, width);
            self.widen_signed(X10, width);
        }
        // x11: the result's 64 bits; x12: the flag.
        match (kind, width) {
            (OverflowOp::Uadd, 64) => {
                self.put(enc::adds(X11, X9, X10));
                self.put(enc::cset(X12, Cond::Hs));
            }
            (OverflowOp::Sadd, 64) => {
                self.put(enc::adds(X11, X9, X10));
                self.put(enc::cset(X12, Cond::Vs));
            }
            (OverflowOp::Usub, _) => {
                self.put(enc::subs(X11, X9, X10));
                self.put(enc::cset(X12, Cond::Lo));
            }
            (OverflowOp::Ssub, 64) => {
                self.put(enc::subs(X11, X9, X10));
                self.put(enc::cset(X12, Cond::Vs));
            }
            (OverflowOp::Umul, 64) => {
                self.put(enc::mul(X11, X9, X10));
                self.put(enc::umulh(X12, X9, X10));
                self.put(enc::cmp_imm(X12, 0));
                self.put(enc::cset(X12, Cond::Ne));
            }
            (OverflowOp::Smul, 64) => {
                // Overflowed unless the high half is the low half's sign.
                self.put(enc::mul(X11, X9, X10));
                self.put(enc::smulh(X12, X9, X10));
                self.put(enc::asr_imm(X10, X11, 63));
                self.put(enc::cmp(X12, X10));
                self.put(enc::cset(X12, Cond::Ne));
            }
            // Below 64 bits the exact result fits 64 (a product of two 32-bit values too): it
            // overflowed when it differs from itself extended back from the width.
            (OverflowOp::Uadd | OverflowOp::Sadd | OverflowOp::Ssub
                | OverflowOp::Umul | OverflowOp::Smul, _) => {
                self.put(match kind {
                    OverflowOp::Uadd | OverflowOp::Sadd => enc::add(X11, X9, X10),
                    OverflowOp::Usub | OverflowOp::Ssub => enc::sub(X11, X9, X10),
                    OverflowOp::Umul | OverflowOp::Smul => enc::mul(X11, X9, X10),
                });
                match signed {
                    true => self.put(enc::sext(X12, X11, width)),
                    false => self.put(enc::zext(X12, X11, width)),
                }
                self.put(enc::cmp(X11, X12));
                self.put(enc::cset(X12, Cond::Ne));
            }
        }
        self.narrow(X11, width);
        self.st(X11, inst);
        self.st_sp(X12, self.cell_of(inst) + 8);
        Ok(())
    }

    /// `clz`, `ctz`, `popcnt`, `bswap`, `bitrev`.
    pub(super) fn bits(&mut self, inst: usize, kind: BitOp) -> Result<(), EmitError> {
        let op = self.view.op(inst);
        let width = self.result_width(inst, op)?;
        let a = self.view.operands(inst).value();
        self.ld(X9, a);
        match kind {
            // The 64-bit count over a zero-extended value counts 64 - width zeros too many.
            BitOp::Clz => {
                self.put(enc::clz(X9, X9));
                if width < 64 {
                    self.put(enc::sub_imm(X9, X9, 64 - width, false));
                }
            }
            // Bit `width` set first, so a zero input counts `width`.
            BitOp::Ctz => {
                if width < 64 {
                    self.put(enc::orr_bit(X9, X9, width));
                }
                self.put(enc::rbit(X9, X9));
                self.put(enc::clz(X9, X9));
            }
            BitOp::Popcnt => {
                self.put(enc::fmov_to_d(0, X9));
                self.put(enc::cnt_8b(0, 0));
                self.put(enc::addv_8b(0, 0));
                self.put(enc::fmov_from_d(X9, 0));
            }
            BitOp::Bswap => match width {
                // A value of one byte or less is its own byte swap.
                1 | 8 => {}
                16 => self.put(enc::rev16_w(X9, X9)),
                32 => self.put(enc::rev_w(X9, X9)),
                _ => self.put(enc::rev(X9, X9)),
            },
            BitOp::Bitrev => {
                self.put(enc::rbit(X9, X9));
                if width < 64 {
                    self.put(enc::lsr_imm(X9, X9, 64 - width));
                }
            }
        }
        self.st(X9, inst);
        Ok(())
    }
}
