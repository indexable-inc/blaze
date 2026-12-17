//! A shared representation for `const` and `comptime` arguments after evaluation.
//! Symbolic integer arithmetic is normalized separately, within one parameter scope.

use blaze_own::{Alloc, AllocFailure, Vec};

use crate::{ArgKind, ConstKind, Ty, TyCx};

/// The type distinguishes equal bit patterns with different interpretations.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ComptimeValue {
    pub ty: Ty,
    pub bits: u128,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ComptimeArg {
    Type(Ty),
    Value(ComptimeValue),
}

impl ComptimeArg {
    /// Preserve type arguments verbatim. Only evaluated scalar constants have bits.
    pub fn from_arg_kind(cx: &TyCx<'_>, arg: ArgKind) -> Option<Self> {
        match arg {
            ArgKind::Ty(ty) => Some(Self::Type(ty)),
            ArgKind::Region(_) => None,
            ArgKind::Const(c) => match cx.tys.const_kind(c) {
                ConstKind::Value(ty, bits) => Some(Self::Value(ComptimeValue { ty, bits })),
                ConstKind::Param(_)
                | ConstKind::Var(_)
                | ConstKind::Bound(_, _)
                | ConstKind::Placeholder(_, _)
                | ConstKind::Unevaluated(_, _)
                | ConstKind::Error
                | ConstKind::Canonical(_) => None,
            },
        }
    }

    /// Intern the scalar in the arena that owns its type.
    pub fn to_arg_kind(self, cx: &mut TyCx<'_>) -> ArgKind {
        match self {
            Self::Type(ty) => ArgKind::Ty(ty),
            Self::Value(value) => ArgKind::Const(cx.tys.const_value(value.ty, value.bits)),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LinearConstTerm {
    pub param: u32,
    pub coeff: i128,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LinearConstError {
    Overflow,
    Alloc(AllocFailure),
}

/// An offset plus one nonzero coefficient per parameter, in increasing parameter order.
/// Arithmetic is exact within i128. Callers must check target bounds separately.
#[derive(Debug, PartialEq, Eq, Hash)]
pub struct LinearConstExpr<'a> {
    offset: i128,
    terms: Vec<LinearConstTerm, Alloc<'a>>,
}

impl<'a> LinearConstExpr<'a> {
    pub const fn constant(offset: i128, alloc: Alloc<'a>) -> Self {
        Self { offset, terms: Vec::new_in(alloc) }
    }

    pub fn param(param: u32, alloc: Alloc<'a>) -> Result<Self, LinearConstError> {
        let mut expr = Self::constant(0, alloc);
        expr.push(param, 1)?;
        Ok(expr)
    }

    pub const fn offset(&self) -> i128 {
        self.offset
    }

    pub fn terms(&self) -> &[LinearConstTerm] {
        self.terms.as_slice()
    }

    fn push(&mut self, param: u32, coeff: i128) -> Result<(), LinearConstError> {
        if coeff != 0 {
            self.terms
                .try_push(LinearConstTerm { param, coeff })
                .map_err(|err| LinearConstError::Alloc(err.why))?;
        }
        Ok(())
    }

    pub fn add(&self, rhs: &LinearConstExpr<'_>) -> Result<Self, LinearConstError> {
        self.merge(rhs, i128::checked_add)
    }

    pub fn sub(&self, rhs: &LinearConstExpr<'_>) -> Result<Self, LinearConstError> {
        self.merge(rhs, i128::checked_sub)
    }

    // Merge in one pass. Subtract overlapping terms directly so MIN - MIN cancels.
    fn merge(
        &self,
        rhs: &LinearConstExpr<'_>,
        combine: impl Fn(i128, i128) -> Option<i128>,
    ) -> Result<Self, LinearConstError> {
        let offset = combine(self.offset, rhs.offset).ok_or(LinearConstError::Overflow)?;
        let mut out = Self::constant(offset, *self.terms.allocator());
        let (mut left, mut right) = (self.terms(), rhs.terms());
        loop {
            let (param, a, b) = match (left, right) {
                ([], []) => break,
                ([x, xs @ ..], [y, ys @ ..]) if x.param == y.param => {
                    left = xs;
                    right = ys;
                    (x.param, x.coeff, y.coeff)
                }
                ([x, xs @ ..], [y, ..]) if x.param < y.param => {
                    left = xs;
                    (x.param, x.coeff, 0)
                }
                (_, [y, ys @ ..]) => {
                    right = ys;
                    (y.param, 0, y.coeff)
                }
                ([x, xs @ ..], []) => {
                    left = xs;
                    (x.param, x.coeff, 0)
                }
            };
            out.push(param, combine(a, b).ok_or(LinearConstError::Overflow)?)?;
        }
        Ok(out)
    }

    pub fn scale(&self, factor: i128) -> Result<Self, LinearConstError> {
        let offset = self.offset.checked_mul(factor).ok_or(LinearConstError::Overflow)?;
        let mut out = Self::constant(offset, *self.terms.allocator());
        if factor != 0 {
            for term in self.terms() {
                let coeff = term.coeff.checked_mul(factor).ok_or(LinearConstError::Overflow)?;
                out.push(term.param, coeff)?;
            }
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use blaze_id::{ContentId, ItemKey};
    use blaze_own::testing::heap;

    use super::{ComptimeArg, ComptimeValue, LinearConstError, LinearConstExpr, LinearConstTerm};
    use crate::{ArgKind, Const, List, Region, Ty, TyCx, UintTy};

    #[test]
    fn type_and_evaluated_const_round_trip() {
        let mut cx = TyCx::new_in(heap().alloc());
        let ty = Ty::uint(UintTy::U128);
        let scalar = cx.tys.const_value(ty, u128::MAX);
        let value = ComptimeValue { ty, bits: u128::MAX };
        for (arg, canonical) in [
            (ArgKind::Ty(ty), ComptimeArg::Type(ty)),
            (ArgKind::Const(scalar), ComptimeArg::Value(value)),
        ] {
            assert_eq!(ComptimeArg::from_arg_kind(&cx, arg), Some(canonical));
            assert_eq!(canonical.to_arg_kind(&mut cx), arg);
        }
        let def = cx.tys.def(ItemKey(ContentId([7; 32])));
        let pending = cx.tys.const_unevaluated(def, List::EMPTY);
        for c in [cx.tys.const_param(0), cx.next_const_var(), pending, Const::ERROR] {
            assert_eq!(ComptimeArg::from_arg_kind(&cx, ArgKind::Const(c)), None);
        }
        assert_eq!(ComptimeArg::from_arg_kind(&cx, ArgKind::Region(Region::STATIC)), None);
    }

    #[test]
    fn normalized_array_lengths() -> Result<(), LinearConstError> {
        let alloc = heap().alloc();
        let n = LinearConstExpr::param(1, alloc)?;
        let m = LinearConstExpr::param(0, alloc)?;
        let c = |offset| LinearConstExpr::constant(offset, alloc);
        let sum = n.add(&m)?;
        assert_eq!(sum, m.add(&n)?);
        assert_eq!(
            sum.terms(),
            &[LinearConstTerm { param: 0, coeff: 1 }, LinearConstTerm { param: 1, coeff: 1 }]
        );
        assert_eq!(n.add(&c(1))?.add(&c(2))?, n.add(&c(3))?);
        assert_eq!(sum.sub(&m)?, n);
        assert_eq!(n.add(&n)?, n.scale(2)?);
        assert_eq!(sum.scale(0)?, c(0));
        let min = n.scale(i128::MIN)?;
        assert_eq!(min.sub(&min)?, c(0));
        assert_eq!(c(0).sub(&min), Err(LinearConstError::Overflow));
        assert_eq!(c(i128::MAX).add(&c(1)), Err(LinearConstError::Overflow));
        assert_eq!(min.scale(-1), Err(LinearConstError::Overflow));
        Ok(())
    }
}
