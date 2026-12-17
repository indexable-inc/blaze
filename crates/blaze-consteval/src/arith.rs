//! The integer and float rules of a constant context, on bits.
//! Each function is a pure function of its arguments; `soft::Format` (binary16 and binary128,
//! which the host has not) stays private behind them.

use core::cmp::Ordering;

use blaze_ty::{PtrBytes, TargetLayout};
use blaze_typeck::{BinOp, FloatTy, IntTy, PNode, UintTy};

use crate::error::{Op as Arith, Refusal};
use crate::soft::Format;

/// Integer narrowing has just one failure, with no payload. Name the range
/// that failed in the evaluator's vocabulary at each conversion.
pub(crate) fn integer_overflow(reason: Refusal<'static>) -> impl FnOnce(core::num::TryFromIntError) -> Refusal<'static> {
    move |_| reason
}

/// Bits, signedness of an integer type (`bool` and `char` as unsigned 8 and 32).
pub fn int_info(n: PNode) -> Option<(u32, bool)> {
    int_info_for_layout(n, TargetLayout::new(PtrBytes::B8))
}

/// Integer width and signedness on the compilation target.
pub fn int_info_for_layout(n: PNode, layout: TargetLayout) -> Option<(u32, bool)> {
    let info = match n {
        PNode::Int(i) => (int_bits(i, layout), true),
        PNode::Uint(u) => (uint_bits(u, layout), false),
        PNode::Bool => (8, false),
        PNode::Char => (32, false),
        PNode::Float(_) | PNode::Str | PNode::Never | PNode::Tuple(_) | PNode::Record(..)
        | PNode::Union(_) | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..)
        | PNode::Array(..) | PNode::Slice(_) | PNode::Pat(..) | PNode::Adt(..)
        | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
        | PNode::Coroutine { .. } | PNode::Param(_) | PNode::Alias { .. } | PNode::Opaque(..)
        | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(_)
        | PNode::Dynamic(_) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_)
        | PNode::Foreign(_) => return None,
    };
    // A malformed portable table can construct Bits directly with any NonZeroU8.
    (info.0 <= 128).then_some(info)
}

fn int_bits(i: IntTy, layout: TargetLayout) -> u32 {
    match i {
        IntTy::I8 => 8,
        IntTy::I16 => 16,
        IntTy::I32 => 32,
        IntTy::I64 => 64,
        IntTy::Isize => layout.ptr_bits(),
        IntTy::I128 => 128,
        IntTy::Bits(w) => u32::from(w.get()),
    }
}

fn uint_bits(u: UintTy, layout: TargetLayout) -> u32 {
    match u {
        UintTy::U8 => 8,
        UintTy::U16 => 16,
        UintTy::U32 => 32,
        UintTy::U64 => 64,
        UintTy::Usize => layout.ptr_bits(),
        UintTy::U128 => 128,
        UintTy::Bits(w) => u32::from(w.get()),
    }
}

/// `v` cut to its low `bits` bits.
pub fn mask(v: u128, bits: u32) -> u128 {
    if bits >= 128 { v } else { v & ((1u128 << bits) - 1) }
}

/// The low `bits` bits of `v` read as a signed integer of that width.
pub fn sext(v: u128, bits: u32) -> i128 {
    if bits == 0 {
        0
    } else if bits >= 128 {
        i128::from_ne_bytes(v.to_ne_bytes())
    } else {
        let s = 128 - bits;
        i128::from_ne_bytes((v << s).to_ne_bytes()) >> s
    }
}

pub(crate) fn smin(bits: u32) -> i128 {
    if bits == 0 { 0 } else if bits >= 128 { i128::MIN } else { -(1i128 << (bits - 1)) }
}

pub(crate) fn smax(bits: u32) -> i128 {
    if bits == 0 { 0 } else if bits >= 128 { i128::MAX } else { (1i128 << (bits - 1)) - 1 }
}

pub(crate) fn umax(bits: u32) -> u128 {
    mask(u128::MAX, bits)
}

/// Integer arithmetic as a constant context defines it (the Reference, "Arithmetic and Logical
/// Binary Operators" and "Constant evaluation"): overflow, division by zero and a shift past
/// the width are errors, not wraps. `plant` is the tests' control ([`Plant`]); `Plant::None`
/// outside them.
pub fn int_binop<'a>(op: BinOp, a: u128, b: u128, bits: u32, signed: bool, rhs: (u32, bool), plant: Plant) -> Result<u128, Refusal<'a>> {
    if !(1..=128).contains(&bits) || !(1..=128).contains(&rhs.0) {
        return Err(Refusal::Malformed { what: "an integer width outside 1..=128" });
    }
    let fit_s = |op, r: Option<i128>| -> Result<u128, Refusal<'a>> {
        match r {
            Some(r) if plant == Plant::WrapOnOverflow || (r >= smin(bits) && r <= smax(bits)) => {
                Ok(mask(u128::from_ne_bytes(r.to_ne_bytes()), bits))
            }
            Some(_) | None => Err(Refusal::Overflow { op }),
        }
    };
    let fit_u = |op, r: Option<u128>| -> Result<u128, Refusal<'a>> {
        match r {
            Some(r) if r <= umax(bits) => Ok(r),
            Some(r) if plant == Plant::WrapOnOverflow => Ok(mask(r, bits)),
            Some(_) | None => Err(Refusal::Overflow { op }),
        }
    };
    // Padding is outside the value for unsigned operations and bitwise equality too.
    // Only a shift count can have a different width from its left operand.
    let a = mask(a, bits);
    let b = mask(b, if matches!(op, BinOp::Shl | BinOp::Shr) { rhs.0 } else { bits });
    let (x, y) = (sext(a, bits), sext(b, bits));
    Ok(match op {
        BinOp::Add if signed => fit_s(Arith::Add, x.checked_add(y))?,
        BinOp::Add => fit_u(Arith::Add, a.checked_add(b))?,
        BinOp::Sub if signed => fit_s(Arith::Sub, x.checked_sub(y))?,
        BinOp::Sub => fit_u(Arith::Sub, a.checked_sub(b).or(if plant == Plant::WrapOnOverflow { Some(a.wrapping_sub(b)) } else { None }))?,
        BinOp::Mul if signed => fit_s(Arith::Mul, x.checked_mul(y))?,
        BinOp::Mul => fit_u(Arith::Mul, a.checked_mul(b))?,
        BinOp::Div | BinOp::Rem => {
            if b == 0 {
                return Err(if op == BinOp::Div { Refusal::DivByZero } else { Refusal::RemByZero });
            }
            if signed {
                if x == smin(bits) && y == -1 {
                    return Err(Refusal::Overflow { op: if op == BinOp::Div { Arith::Div } else { Arith::Rem } });
                }
                let r = if op == BinOp::Div { x / y } else { x % y };
                mask(u128::from_ne_bytes(r.to_ne_bytes()), bits)
            } else if op == BinOp::Div {
                a / b
            } else {
                a % b
            }
        }
        BinOp::Shl | BinOp::Shr => {
            let (rbits, rsigned) = rhs;
            let amount = if rsigned {
                sext(b, rbits)
            } else {
                // Saturate only the diagnostic for a count beyond signed i128.
                i128::from_ne_bytes(b.min(i128::MAX.unsigned_abs()).to_ne_bytes())
            };
            if !(0..i128::from(bits)).contains(&amount) {
                return Err(Refusal::ShiftTooFar { amount, bits });
            }
            if op == BinOp::Shl {
                mask(a << amount, bits)
            } else if signed {
                mask(u128::from_ne_bytes((x >> amount).to_ne_bytes()), bits)
            } else {
                a >> amount
            }
        }
        BinOp::BitAnd => a & b,
        BinOp::BitOr => a | b,
        BinOp::BitXor => a ^ b,
        BinOp::Eq => u128::from(a == b),
        BinOp::Ne => u128::from(a != b),
        BinOp::Lt => u128::from(if signed { x < y } else { a < b }),
        BinOp::Le => u128::from(if signed { x <= y } else { a <= b }),
        BinOp::Gt => u128::from(if signed { x > y } else { a > b }),
        BinOp::Ge => u128::from(if signed { x >= y } else { a >= b }),
        BinOp::And | BinOp::Or => return Err(Refusal::Malformed { what: "a short-circuit operator as arithmetic" }),
    })
}

/// Planted bugs, for the tests' controls (rule 23); `None` outside tests.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Plant {
    None,
    /// Arithmetic overflow wraps instead of refusing.
    WrapOnOverflow,
    /// Pointers of two allocations compare by offset instead of being refused.
    ComparePointers,
    /// A discriminant is taken from the variant before the one asked.
    DiscriminantOffByOne,
    /// The old behaviour: a pending refusal met while compiling is kept as if final, so its
    /// code stays complete (machine/late.rs `Late::makes_incomplete`).
    KeepPendingCode,
}

/// How two floats of type `ty` (as bits) order: IEEE 754's comparison, `None` when either is
/// a NaN (unordered); `-0` equals `+0`.
pub fn float_cmp(ty: FloatTy, a: u128, b: u128) -> Option<Ordering> {
    Format::of(ty).compare(a, b)
}

/// Float arithmetic: IEEE 754 with round-to-nearest, as the host's are and as run time's are
/// (the Reference: floats follow IEEE 754-2008); `f32`/`f64` on the host's, `f16`/`f128` on
/// their bits. A comparison gives `0` or `1` ([`float_cmp`]: a NaN compares unequal to all).
pub fn float_binop(op: BinOp, ty: FloatTy, a: u128, b: u128) -> Result<u128, Refusal<'static>> {
    let width = Format::of(ty).width();
    if mask(a | b, width) != (a | b) {
        return Err(Refusal::Malformed { what: "an oversized float operand" });
    }
    let holds = |want: fn(Option<Ordering>) -> bool| Ok(u128::from(want(float_cmp(ty, a, b))));
    let apply = |single: fn(f32, f32) -> f32, double: fn(f64, f64) -> f64, soft: fn(Format, u128, u128) -> u128| {
        // Native operations can choose different NaN signs and payloads on
        // different hosts. Use the same preferred NaN as the software formats.
        Ok(match ty {
            FloatTy::F32 => {
                // The width check above proved all higher bytes zero.
                let operand = |bits: u128| {
                    let [a, b, c, d, ..] = bits.to_le_bytes();
                    f32::from_le_bytes([a, b, c, d])
                };
                let result = single(operand(a), operand(b));
                if result.is_nan() { Format::of(ty).nan() } else { u128::from(result.to_bits()) }
            }
            FloatTy::F64 => {
                let operand = |bits: u128| {
                    let [a, b, c, d, e, f, g, h, ..] = bits.to_le_bytes();
                    f64::from_le_bytes([a, b, c, d, e, f, g, h])
                };
                let result = double(operand(a), operand(b));
                if result.is_nan() { Format::of(ty).nan() } else { u128::from(result.to_bits()) }
            }
            FloatTy::F16 | FloatTy::F128 => soft(Format::of(ty), a, b),
        })
    };
    match op {
        BinOp::Eq => holds(|o| o == Some(Ordering::Equal)),
        BinOp::Ne => holds(|o| o != Some(Ordering::Equal)),
        BinOp::Lt => holds(|o| o == Some(Ordering::Less)),
        BinOp::Le => holds(|o| matches!(o, Some(Ordering::Less | Ordering::Equal))),
        BinOp::Gt => holds(|o| o == Some(Ordering::Greater)),
        BinOp::Ge => holds(|o| matches!(o, Some(Ordering::Greater | Ordering::Equal))),
        BinOp::Add => apply(|x, y| x + y, |x, y| x + y, Format::add),
        BinOp::Sub => apply(|x, y| x - y, |x, y| x - y, Format::sub),
        BinOp::Mul => apply(|x, y| x * y, |x, y| x * y, Format::mul),
        BinOp::Div => apply(|x, y| x / y, |x, y| x / y, Format::div),
        BinOp::Rem => apply(|x, y| x % y, |x, y| x % y, Format::rem),
        BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr | BinOp::And | BinOp::Or => {
            Err(Refusal::Malformed { what: "a bit operator on a float" })
        }
    }
}

/// `as` between scalar types (the Reference, "Type cast expressions"), on bits: integers
/// (sign-extended or cut), floats (a float to an integer saturates, NaN to 0), `u8` to `char`,
/// and an integer to a raw pointer (as through `usize`). `bits` is the value of type `from`; the result
/// is of type `to`. A pointer, reference or enum source is the caller's (it is no number).
pub fn num_cast(from: PNode, to: PNode, bits: u128) -> Result<u128, Refusal<'static>> {
    num_cast_for_layout(from, to, bits, TargetLayout::new(PtrBytes::B8))
}

/// Cast scalar bits using the target width for both word integers and raw pointers.
pub fn num_cast_for_layout(from: PNode, to: PNode, value: u128, layout: TargetLayout) -> Result<u128, Refusal<'static>> {
    let malformed = |what: &'static str| Refusal::Malformed { what };
    let a = value;
    if from != to && (to == PNode::Bool || (to == PNode::Char && from != PNode::Uint(UintTy::U8))) {
        return Err(malformed("an invalid cast to bool or char"));
    }
    if let PNode::Float(ff) = from {
        if mask(a, Format::of(ff).width()) != a {
            return Err(malformed("an oversized float operand"));
        }
        // A same-type cast must preserve even the payload of a signaling NaN.
        if from == to {
            return Ok(a);
        }
        if let PNode::Float(tf) = to {
            return Ok(Format::of(ff).convert(Format::of(tf), a));
        }
        let (width, signed) = int_info_for_layout(to, layout).ok_or(malformed("a float cast to this type"))?;
        return Ok(Format::of(ff).to_int(a, width, signed));
    }
    if matches!(from, PNode::Bool | PNode::Char) && matches!(to, PNode::Float(_) | PNode::Ptr(..)) {
        return Err(malformed("a bool or char cast to a float or pointer"));
    }
    let (width, signed) = int_info_for_layout(from, layout).ok_or(malformed("a cast from this type"))?;
    let wide = if signed { u128::from_ne_bytes(sext(a, width).to_ne_bytes()) } else { mask(a, width) };
    if let PNode::Float(tf) = to {
        let negative = signed && wide >> 127 != 0;
        let magnitude = if negative { wide.wrapping_neg() } else { wide };
        return Ok(Format::of(tf).from_int(negative, magnitude));
    }
    if matches!(to, PNode::Ptr(..)) {
        return Ok(mask(wide, layout.ptr_bits()));
    }
    let (target, _) = int_info_for_layout(to, layout).ok_or(malformed("a cast to this type"))?;
    Ok(mask(wide, target))
}

#[cfg(test)]
mod tests {
    use blaze_ty::{PtrBytes, TargetLayout};
    use blaze_typeck::{FloatTy, IntTy, Mutbl, PNode, PTy, UintTy};

    use super::{int_info, int_info_for_layout, num_cast, num_cast_for_layout};

    const SIGNED: PNode = PNode::Int(IntTy::Isize);
    const UNSIGNED: PNode = PNode::Uint(UintTy::Usize);

    #[test]
    fn word_widths_follow_the_target() {
        for (width, bits) in [(PtrBytes::B4, 32), (PtrBytes::B8, 64)] {
            let layout = TargetLayout::new(width);
            assert_eq!(int_info_for_layout(SIGNED, layout), Some((bits, true)));
            assert_eq!(int_info_for_layout(UNSIGNED, layout), Some((bits, false)));
            assert_eq!(int_info_for_layout(PNode::Uint(UintTy::U64), layout), Some((64, false)));
            assert_eq!(int_info_for_layout(PNode::Str, layout), None);
        }
        assert_eq!(int_info(SIGNED), Some((64, true)));
    }

    #[test]
    fn casts_resolve_both_source_and_destination_widths() {
        let narrow = TargetLayout::new(PtrBytes::B4);
        let wide = TargetLayout::new(PtrBytes::B8);
        let int = PNode::Int(IntTy::I128);
        let low = u128::from(u32::MAX);
        assert_eq!(num_cast_for_layout(SIGNED, int, low, narrow), Ok(u128::MAX));
        assert_eq!(num_cast_for_layout(SIGNED, int, low, wide), Ok(low));
        assert_eq!(num_cast(SIGNED, int, low), Ok(low));
        let ptr = PNode::Ptr(Mutbl::Not, PTy(0));
        let float = PNode::Float(FloatTy::F64);
        let infinity = u128::from(f64::INFINITY.to_bits());
        for (layout, max) in [(narrow, low), (wide, u128::from(u64::MAX))] {
            assert_eq!(num_cast_for_layout(int, UNSIGNED, u128::MAX, layout), Ok(max));
            assert_eq!(num_cast_for_layout(int, ptr, u128::MAX, layout), Ok(max));
            assert_eq!(num_cast_for_layout(float, UNSIGNED, infinity, layout), Ok(max));
            assert!(num_cast_for_layout(PNode::Bool, ptr, 1, layout).is_err());
        }
    }
}
