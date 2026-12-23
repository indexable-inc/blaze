//! Checked integer constants, affine offsets and bounded boolean wrapper recognition.

use super::{idx_or_zero, to_idx};
use crate::{
    IntCond, Op, Ty, View,
    arith::{iconst_value, sext, wide_value},
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum IntMode {
    /// Require a scalar integer type no wider than 64 bits.
    Narrow,
    /// Same width limit, with zero as the pass's index conversion sentinel.
    ZeroIndex,
    /// Hoisting may only reason about flagless narrow constants.
    Unflagged,
    /// Decode all integer widths. Only the requested result type limits the value.
    Fitting,
}

impl IntMode {
    #[inline]
    fn index(self, word: u32) -> usize {
        if self == Self::ZeroIndex { idx_or_zero(word) } else { to_idx(word) }
    }

    #[inline]
    fn integer(self, view: &View<'_>, inst: usize) -> Option<(u128, u32)> {
        let ty = Ty(*view.tys.get(inst)?);
        if !ty.is_scalar() || !ty.is_int() {
            return None;
        }
        // Scalar integers have fixed widths, independent of pointer size.
        let width = ty.bits(view.head.ptr_bits);
        if (self != Self::Fitting && width > 64) || (self == Self::Unflagged && *view.flags.get(inst)? != 0) {
            return None;
        }
        let op = Op::from_byte(*view.ops.get(inst)?)?;
        let word = *view.data.get(inst)?;
        let value = if op == Op::Iconst {
            iconst_value(word, width)
        } else if op == Op::IconstWide {
            let start = self.index(word);
            let end = start.checked_add(self.index(ty.const_words()))?;
            wide_value(view.extra.get(start..end)?, width)
        } else {
            return None;
        };
        Some((value, width))
    }

    #[inline]
    pub(super) fn const_u64(self, view: &View<'_>, inst: usize) -> Option<u64> {
        let (value, _) = self.integer(view, inst)?;
        u64::try_from(value).ok()
    }
}

#[inline]
pub(super) fn const_int(view: &View<'_>, inst: usize) -> Option<(u128, u32)> {
    IntMode::Fitting.integer(view, inst)
}

#[inline]
pub(super) fn const_i64(view: &View<'_>, inst: usize) -> Option<i64> {
    let (value, width) = IntMode::Narrow.integer(view, inst)?;
    i64::try_from(sext(value, width)).ok()
}

/// The low `trailing_zeros(stride)` bits of `i * stride + offset` equal those of
/// `offset` even after wrapping. OR is addition only if every mask bit is known zero.
#[inline]
pub(super) fn disjoint_field(stride: u64, offset: u64, mask: u64) -> bool {
    mask & offset == 0 && u64::BITS - mask.leading_zeros() <= stride.trailing_zeros()
}

/// Recognize `(i << k) | field`, `(i * stride) | field` or `(i & bits) | field`
/// in either operand order. Inspect just the immediate producer, without walking the DAG.
pub(super) fn disjoint_or_const(view: &View<'_>, inst: usize) -> Option<(u32, u64)> {
    let pair = |i: usize| {
        let args = view.extra.get(to_idx(*view.data.get(i)?)..)?;
        Some((*args.first()?, *args.get(1)?))
    };
    let constant = |v| IntMode::Unflagged.const_u64(view, to_idx(v));
    if view.op(inst) != Op::Or || *view.flags.get(inst)? != 0 {
        return None;
    }
    let (l, r) = pair(inst)?;
    let (base, field) = if let Some(c) = constant(r) { (l, c) } else { (r, constant(l)?) };
    let bi = to_idx(base);
    let op = view.op(bi);
    if !matches!(op, Op::Shl | Op::Mul | Op::And) || *view.flags.get(bi)? != 0 {
        return None;
    }
    let (a, b) = pair(bi)?;
    let disjoint = if op == Op::Shl {
        let shift = u32::try_from(constant(b)?).ok()?;
        shift < Ty(*view.tys.get(bi)?).bits(view.head.ptr_bits) && disjoint_field(1u64.checked_shl(shift)?, 0, field)
    } else {
        let k = constant(b).or_else(|| constant(a))?;
        if op == Op::And { k & field == 0 } else { disjoint_field(k, 0, field) }
    };
    disjoint.then_some((base, field))
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum BoolMode {
    /// Not, xor with one, and comparisons of i1 or zero-extended i1 to zero or one.
    Basic,
    /// Require i1 for not, xor and trunc, and accept wide comparison constants.
    StrictI1,
    /// Also recognize truncation of a zero extension or a zero/one select to i1.
    Vector,
    /// Permit freeze and truncation of a zero extension, for up to six steps.
    Freeze,
    /// Same wrappers as Freeze, but reject flagged constants in xor and comparisons.
    FreezeUnflagged,
}

impl BoolMode {
    /// Return the inner condition and the parity of all inversions peeled.
    pub(super) fn unwrap_bool_cond(self, view: &View<'_>, mut cond: u32) -> (u32, bool) {
        let (limit, ints) = match self {
            Self::Basic => (4, IntMode::Narrow),
            Self::StrictI1 => (4, IntMode::Fitting),
            Self::Vector => (4, IntMode::ZeroIndex),
            Self::Freeze => (6, IntMode::Narrow),
            Self::FreezeUnflagged => (6, IntMode::Unflagged),
        };
        let mut flipped = false;
        for _ in 0..limit {
            let Some((inner, invert)) = self.peel(view, cond, ints) else {
                break;
            };
            cond = inner;
            flipped ^= invert;
        }
        (cond, flipped)
    }

    fn peel(self, view: &View<'_>, cond: u32, ints: IntMode) -> Option<(u32, bool)> {
        let ci = ints.index(cond);
        let op = Op::from_byte(*view.ops.get(ci)?)?;
        let word = *view.data.get(ci)?;
        let freeze = matches!(self, Self::Freeze | Self::FreezeUnflagged);
        if freeze && op == Op::Freeze {
            return Some((word, false));
        }
        if op == Op::Not || op == Op::Xor {
            if self == Self::StrictI1 && Ty(*view.tys.get(ci)?) != Ty::I1 {
                return None;
            }
            if op == Op::Not {
                return Some((word, true));
            }
            let pair = view.extra.get(ints.index(word)..)?;
            let (l, r) = (*pair.first()?, *pair.get(1)?);
            if ints.const_u64(view, ints.index(r)) == Some(1) {
                return Some((l, true));
            }
            if ints.const_u64(view, ints.index(l)) == Some(1) {
                return Some((r, true));
            }
        } else if op == Op::Icmp {
            let args = view.extra.get(ints.index(word)..)?;
            let ic = IntCond::from_word(*args.first()?)?;
            if ic != IntCond::Eq && ic != IntCond::Ne {
                return None;
            }
            let (l, r) = (*args.get(1)?, *args.get(2)?);
            let (val, k) = if let Some(k) = ints.const_u64(view, ints.index(r)).filter(|&k| k <= 1) {
                (l, k)
            } else {
                (r, ints.const_u64(view, ints.index(l)).filter(|&k| k <= 1)?)
            };
            let vi = ints.index(val);
            if vi >= view.len() {
                return None;
            }
            let inner = if Ty(*view.tys.get(vi)?) == Ty::I1 {
                val
            } else {
                zext_i1(view, vi, ints)?
            };
            let invert = (k == 0 && ic == IntCond::Eq) || (k == 1 && ic == IntCond::Ne);
            return Some((inner, invert));
        } else if op == Op::Trunc && self != Self::Basic {
            if !freeze && Ty(*view.tys.get(ci)?) != Ty::I1 {
                return None;
            }
            let src = ints.index(word);
            if let Some(inner) = zext_i1(view, src, ints) {
                return Some((inner, false));
            }
            if self == Self::Vector && Op::from_byte(*view.ops.get(src)?)? == Op::Select {
                let args = view.extra.get(ints.index(*view.data.get(src)?)..)?;
                let t = ints.const_u64(view, ints.index(*args.get(1)?))?;
                let f = ints.const_u64(view, ints.index(*args.get(2)?))?;
                if (t == 1 && f == 0) || (t == 0 && f == 1) {
                    return Some((*args.first()?, t == 0));
                }
            }
        }
        None
    }
}

fn zext_i1(view: &View<'_>, inst: usize, ints: IntMode) -> Option<u32> {
    if Op::from_byte(*view.ops.get(inst)?)? != Op::Zext {
        return None;
    }
    let inner = *view.data.get(inst)?;
    let index = ints.index(inner);
    (index < view.len() && Ty(*view.tys.get(index)?) == Ty::I1).then_some(inner)
}
