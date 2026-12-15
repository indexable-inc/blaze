//! Octagon Abstract Domain (Miné 2006) over `2n` signed integer variables (`±v_i ± v_j <= c`),
//! Galois connections (`alpha`/`gamma`), tight integer closure with strengthening, exact transfer
//! functions, standard & threshold widening (`nabla`), narrowing (`Delta`), and Rule-74
//! [`BoundsCheckElidedProof`] discharge.
//!
//! Zero stored allocators: every DBM buffer is a `CompactVec<Bound>` paired with
//! [`DropWith<&BrandedAlloc<'id, A>>`].

#![blaze::sans_io]

use core::alloc::Allocator;
use core::cmp::Ordering;

use blaze_blake3::Hasher;
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{Brand, BrandedAlloc, DropWith, Erased, LinearGuard, cap::CompactVec};
use blaze_text::{Put, Show, Writes};

use crate::error::{FormalError, ProofDigest, alloc_vec};
use crate::plant::FormalPlant;

const DOMAIN_BOUNDS_PROOF: &str = "blaze-formal v1 bounds-check-elided";
const DOMAIN_OCTAGON_STATE: &str = "blaze-formal v1 octagon-state";

/// Identifier of an integer variable inside an [`Octagon`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct VarId(pub u16);

impl VarId {
    /// Positive DBM index `2 * i` representing `+v_i`.
    #[inline]
    pub fn pos_idx(self) -> usize {
        usize::from(self.0) * 2
    }

    /// Negative DBM index `2 * i + 1` representing `-v_i`.
    #[inline]
    pub fn neg_idx(self) -> usize {
        usize::from(self.0) * 2 + 1
    }
}

/// Bar involution on signed DBM indices: `bar(2i) = 2i + 1`, `bar(2i + 1) = 2i`.
#[inline]
pub const fn bar(idx: usize) -> usize {
    idx ^ 1
}

/// Upper bound entry in a Difference-Bound Matrix: `x_c - x_r <= bound`.
///
/// Overflow on upper-bound arithmetic saturates cleanly to [`Bound::PosInf`] (sound
/// over-approximation). Intermediate tightening and strengthening compute in `i128` so
/// `m[r, bar(r)] + m[bar(c), c]` never overflows `i64`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Bound {
    /// Finite signed integer bound.
    Finite(i64),
    /// Unconstrained (`+infinity`).
    PosInf,
}

impl Bound {
    /// Zero bound (`0`).
    pub const ZERO: Bound = Bound::Finite(0);

    /// Returns `true` if the bound is finite and strictly negative.
    #[inline]
    pub const fn is_negative(self) -> bool {
        match self {
            Bound::Finite(v) => v < 0,
            Bound::PosInf => false,
        }
    }

    /// Returns the finite value if present.
    #[inline]
    pub const fn finite(self) -> Option<i64> {
        match self {
            Bound::Finite(v) => Some(v),
            Bound::PosInf => None,
        }
    }

    /// Minimum of two bounds (`+inf` is identity).
    #[inline]
    pub const fn min(self, other: Bound) -> Bound {
        match (self, other) {
            (Bound::PosInf, b) | (b, Bound::PosInf) => b,
            (Bound::Finite(a), Bound::Finite(b)) => {
                if a <= b {
                    Bound::Finite(a)
                } else {
                    Bound::Finite(b)
                }
            }
        }
    }

    /// Maximum of two bounds (`+inf` absorbs).
    #[inline]
    pub const fn max(self, other: Bound) -> Bound {
        match (self, other) {
            (Bound::PosInf, _) | (_, Bound::PosInf) => Bound::PosInf,
            (Bound::Finite(a), Bound::Finite(b)) => {
                if a >= b {
                    Bound::Finite(a)
                } else {
                    Bound::Finite(b)
                }
            }
        }
    }

    /// Checked addition of two bounds.
    ///
    /// Positive overflow widens soundly to [`Bound::PosInf`]; negative underflow clamps to
    /// `i64::MIN` so negative cycles are still detected.
    #[inline]
    pub fn add(self, other: Bound) -> Bound {
        match (self, other) {
            (Bound::PosInf, _) | (_, Bound::PosInf) => Bound::PosInf,
            (Bound::Finite(a), Bound::Finite(b)) => {
                let sum = i128::from(a) + i128::from(b);
                if sum > i128::from(i64::MAX) {
                    Bound::PosInf
                } else if sum < i128::from(i64::MIN) {
                    Bound::Finite(i64::MIN)
                } else {
                    match i64::try_from(sum) {
                        Ok(v) => Bound::Finite(v),
                        Err(_) => Bound::PosInf,
                    }
                }
            }
        }
    }

    /// Computes `floor((a + b) / 2)` for strengthening, widening to `PosInf` on `+inf` or positive
    /// `i64` overflow.
    #[inline]
    pub fn half_sum_floor(self, other: Bound) -> Bound {
        match (self, other) {
            (Bound::PosInf, _) | (_, Bound::PosInf) => Bound::PosInf,
            (Bound::Finite(a), Bound::Finite(b)) => {
                let sum = i128::from(a) + i128::from(b);
                let half = sum.div_euclid(2);
                if half > i128::from(i64::MAX) {
                    Bound::PosInf
                } else if half < i128::from(i64::MIN) {
                    Bound::Finite(i64::MIN)
                } else {
                    match i64::try_from(half) {
                        Ok(v) => Bound::Finite(v),
                        Err(_) => Bound::PosInf,
                    }
                }
            }
        }
    }

    /// Rounds a finite anti-diagonal bound `2 * x <= d` down to an even integer `2 * floor(d / 2)`.
    #[inline]
    pub fn floor_even(self) -> Bound {
        match self {
            Bound::PosInf => Bound::PosInf,
            Bound::Finite(v) => {
                let even = i128::from(v).div_euclid(2) * 2;
                match i64::try_from(even) {
                    Ok(e) => Bound::Finite(e),
                    Err(_) => Bound::Finite(i64::MIN),
                }
            }
        }
    }

    /// Converts an `i128` bound safely to [`Bound`], widening `> i64::MAX` to `PosInf`.
    #[inline]
    pub fn from_i128_upper(v: i128) -> Bound {
        if v > i128::from(i64::MAX) {
            Bound::PosInf
        } else if v < i128::from(i64::MIN) {
            Bound::Finite(i64::MIN)
        } else {
            match i64::try_from(v) {
                Ok(n) => Bound::Finite(n),
                Err(_) => Bound::PosInf,
            }
        }
    }
}

impl Ord for Bound {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        match (*self, *other) {
            (Bound::PosInf, Bound::PosInf) => Ordering::Equal,
            (Bound::PosInf, Bound::Finite(_)) => Ordering::Greater,
            (Bound::Finite(_), Bound::PosInf) => Ordering::Less,
            (Bound::Finite(a), Bound::Finite(b)) => a.cmp(&b),
        }
    }
}

impl PartialOrd for Bound {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Show for Bound {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            Bound::Finite(v) => {
                out.int(v);
            }
            Bound::PosInf => {
                out.str("+inf");
            }
        }
    }
}

/// Atomic octagonal constraint over integer variables.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum OctConstraint {
    /// `var <= bound`
    Upper { var: VarId, bound: i64 },
    /// `var >= bound`
    Lower { var: VarId, bound: i64 },
    /// `lhs - rhs <= bound`
    Diff { lhs: VarId, rhs: VarId, bound: i64 },
    /// `lhs + rhs <= bound`
    SumUpper { lhs: VarId, rhs: VarId, bound: i64 },
    /// `-lhs - rhs <= bound` (equivalently `lhs + rhs >= -bound`)
    SumLower { lhs: VarId, rhs: VarId, bound: i64 },
    /// `var == value`
    EqConst { var: VarId, value: i64 },
    /// `lhs == rhs + offset`
    EqOffset { lhs: VarId, rhs: VarId, offset: i64 },
}

impl OctConstraint {
    /// Exact integer negation of a single inequality constraint (`!(a <= c)` <=> `a >= c + 1`).
    ///
    /// Returns `None` for equality constraints (which decompose into two inequalities) or when
    /// negating the bound would overflow `i64`.
    #[inline]
    pub fn negate(self) -> Option<OctConstraint> {
        match self {
            OctConstraint::Upper { var, bound } => {
                let next = bound.checked_add(1)?;
                Some(OctConstraint::Lower { var, bound: next })
            }
            OctConstraint::Lower { var, bound } => {
                let prev = bound.checked_sub(1)?;
                Some(OctConstraint::Upper { var, bound: prev })
            }
            OctConstraint::Diff { lhs, rhs, bound } => {
                let neg = bound.checked_neg()?.checked_sub(1)?;
                Some(OctConstraint::Diff { lhs: rhs, rhs: lhs, bound: neg })
            }
            OctConstraint::SumUpper { lhs, rhs, bound } => {
                let neg = bound.checked_neg()?.checked_sub(1)?;
                Some(OctConstraint::SumLower { lhs, rhs, bound: neg })
            }
            OctConstraint::SumLower { lhs, rhs, bound } => {
                let neg = bound.checked_neg()?.checked_sub(1)?;
                Some(OctConstraint::SumUpper { lhs, rhs, bound: neg })
            }
            OctConstraint::EqConst { .. } | OctConstraint::EqOffset { .. } => None,
        }
    }

    /// Evaluates whether concrete integer assignment `vals` satisfies this constraint.
    pub fn holds_on(self, vals: &[i64]) -> bool {
        match self {
            OctConstraint::Upper { var, bound } => match vals.get(usize::from(var.0)) {
                Some(&v) => i128::from(v) <= i128::from(bound),
                None => false,
            },
            OctConstraint::Lower { var, bound } => match vals.get(usize::from(var.0)) {
                Some(&v) => i128::from(v) >= i128::from(bound),
                None => false,
            },
            OctConstraint::Diff { lhs, rhs, bound } => {
                match (vals.get(usize::from(lhs.0)), vals.get(usize::from(rhs.0))) {
                    (Some(&a), Some(&b)) => i128::from(a) - i128::from(b) <= i128::from(bound),
                    _ => false,
                }
            }
            OctConstraint::SumUpper { lhs, rhs, bound } => {
                match (vals.get(usize::from(lhs.0)), vals.get(usize::from(rhs.0))) {
                    (Some(&a), Some(&b)) => i128::from(a) + i128::from(b) <= i128::from(bound),
                    _ => false,
                }
            }
            OctConstraint::SumLower { lhs, rhs, bound } => {
                match (vals.get(usize::from(lhs.0)), vals.get(usize::from(rhs.0))) {
                    (Some(&a), Some(&b)) => -i128::from(a) - i128::from(b) <= i128::from(bound),
                    _ => false,
                }
            }
            OctConstraint::EqConst { var, value } => match vals.get(usize::from(var.0)) {
                Some(&v) => v == value,
                None => false,
            },
            OctConstraint::EqOffset { lhs, rhs, offset } => {
                match (vals.get(usize::from(lhs.0)), vals.get(usize::from(rhs.0))) {
                    (Some(&a), Some(&b)) => i128::from(a) == i128::from(b) + i128::from(offset),
                    _ => false,
                }
            }
        }
    }
}

/// Exact transfer assignment over octagonal variables.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum OctAssign {
    /// `dst = value`
    Const { dst: VarId, value: i64 },
    /// `dst = src + delta` (supports in-place `dst == src`)
    AddConst { dst: VarId, src: VarId, delta: i64 },
    /// `dst = -src + delta` (supports in-place `dst == src`)
    NegAddConst { dst: VarId, src: VarId, delta: i64 },
    /// Havoc / forget `dst` (`dst = *`)
    Unknown { dst: VarId },
}

impl OctAssign {
    /// Executes this assignment on a concrete integer state `vals`.
    ///
    /// Returns `false` if the variable is out of range, arithmetic overflows `i64`, or the
    /// assignment is [`OctAssign::Unknown`].
    pub fn eval_concrete(self, vals: &mut [i64]) -> bool {
        match self {
            OctAssign::Const { dst, value } => {
                if let Some(slot) = vals.get_mut(usize::from(dst.0)) {
                    *slot = value;
                    true
                } else {
                    false
                }
            }
            OctAssign::AddConst { dst, src, delta } => {
                let Some(&src_val) = vals.get(usize::from(src.0)) else {
                    return false;
                };
                let Some(next) = src_val.checked_add(delta) else {
                    return false;
                };
                if let Some(slot) = vals.get_mut(usize::from(dst.0)) {
                    *slot = next;
                    true
                } else {
                    false
                }
            }
            OctAssign::NegAddConst { dst, src, delta } => {
                let Some(&src_val) = vals.get(usize::from(src.0)) else {
                    return false;
                };
                let Some(neg) = src_val.checked_neg() else {
                    return false;
                };
                let Some(next) = neg.checked_add(delta) else {
                    return false;
                };
                if let Some(slot) = vals.get_mut(usize::from(dst.0)) {
                    *slot = next;
                    true
                } else {
                    false
                }
            }
            OctAssign::Unknown { .. } => false,
        }
    }
}

/// Rule-74 proof token witnessing that `0 <= idx && idx + width <= len` is mathematically entailed
/// by a tightly closed [`Octagon`], authorizing codegen to elide the runtime bounds check.
///
/// Private fields prevent forging outside [`Octagon::prove_bounds_check`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct BoundsCheckElidedProof {
    idx: VarId,
    width: i64,
    len: VarId,
    vacuous: bool,
    digest: ProofDigest,
}

impl BoundsCheckElidedProof {
    /// Index variable proved non-negative and within bounds.
    #[inline]
    pub const fn idx(self) -> VarId {
        self.idx
    }

    /// Access width proved to satisfy `idx + width <= len`.
    #[inline]
    pub const fn width(self) -> i64 {
        self.width
    }

    /// Length variable proved to dominate `idx + width`.
    #[inline]
    pub const fn len(self) -> VarId {
        self.len
    }

    /// `true` if the proof holds vacuously because the abstract state is unreachable (`bottom`).
    #[inline]
    pub const fn is_vacuous(self) -> bool {
        self.vacuous
    }

    /// Content-addressed BLAKE3 seal of this proof.
    #[inline]
    pub const fn digest(self) -> ProofDigest {
        self.digest
    }
}

/// Why [`Octagon::prove_bounds_check`] refused to emit a [`BoundsCheckElidedProof`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BoundsProofError {
    /// Access width was negative.
    NegativeWidth { width: i64 },
    /// Variable index out of range for this octagon.
    VarOutOfRange { var: VarId, count: u16 },
    /// Could not prove `idx >= 0`.
    LowerBoundNotProved { idx: VarId, best_lower: Option<i64> },
    /// Could not prove `idx + width <= len` (i.e. `idx - len <= -width`).
    UpperBoundNotProved { idx: VarId, len: VarId, width: i64, best_diff: Bound },
    /// Computing `-width` overflowed `i64`.
    WidthOverflow { width: i64 },
}

impl Show for BoundsProofError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            BoundsProofError::NegativeWidth { width } => {
                out.str("negative access width ").int(width);
            }
            BoundsProofError::VarOutOfRange { var, count } => {
                out.str("variable v").int(var.0).str(" out of range (count=").int(count).byte(b')');
            }
            BoundsProofError::LowerBoundNotProved { idx, best_lower } => {
                out.str("cannot prove v").int(idx.0).str(" >= 0 (best lower=");
                match best_lower {
                    Some(v) => {
                        out.int(v);
                    }
                    None => {
                        out.str("-inf");
                    }
                }
                out.byte(b')');
            }
            BoundsProofError::UpperBoundNotProved { idx, len, width, best_diff } => {
                out.str("cannot prove v")
                    .int(idx.0)
                    .str(" + ")
                    .int(width)
                    .str(" <= v")
                    .int(len.0)
                    .str(" (best v_idx - v_len <= ")
                    .show(&best_diff)
                    .byte(b')');
            }
            BoundsProofError::WidthOverflow { width } => {
                out.str("width negation overflow: ").int(width);
            }
        }
    }
}

/// Octagon abstract element over `var_count` signed integer variables (`2 * var_count` DBM dims).
///
/// Stores zero allocators; release with [`DropWith::drop_with`] passing `&BrandedAlloc<'id, A>`.
#[blaze::linear]
pub struct Octagon<'id> {
    var_count: u16,
    bottom: bool,
    closed: bool,
    /// Flat row-major `(2n) x (2n)` matrix: `matrix[r * 2n + c]` bounds `x_c - x_r`.
    matrix: CompactVec<Bound>,
    // Preserve the allocator identity at the public type-checker boundary.
    _brand: Brand<'id>,
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for Octagon<'id> {
    #[inline]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.matrix.drop_with(Erased::new(alloc.alloc()).handle());
    }
}

fn dbm_len(var_count: u16) -> Result<(usize, usize), FormalError> {
    let dim = usize::from(var_count).checked_mul(2).ok_or(FormalError::SizeOverflow)?;
    let cells = dim.checked_mul(dim).ok_or(FormalError::SizeOverflow)?;
    Ok((dim, cells))
}

impl<'id> Octagon<'id> {
    /// Creates the unconstrained (`top`) octagon over `var_count` variables.
    pub fn top<A: Allocator>(
        var_count: u16,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Octagon<'id>, FormalError> {
        let (dim, cells) = dbm_len(var_count)?;
        let erased = Erased::new(alloc.alloc());
        let handle = erased.handle();
        let mut matrix = LinearGuard::new(
            with alloc = handle { alloc_vec(cells) }?,
            move |v: CompactVec<Bound>| v.drop_with(handle),
        );
        let mut r = 0usize;
        while r < dim {
            let mut c = 0usize;
            while c < dim {
                let entry = if r == c { Bound::ZERO } else { Bound::PosInf };
                with alloc = handle { matrix.try_push(entry) }
                    .map_err(|_| FormalError::AllocFailure)?;
                c += 1;
            }
            r += 1;
        }
        Ok(Octagon {
            var_count,
            bottom: false,
            closed: true,
            matrix: LinearGuard::dismiss(matrix),
            _brand: alloc.brand(),
        })
    }

    /// Creates the empty (`bottom`) octagon over `var_count` variables.
    pub fn bottom<A: Allocator>(
        var_count: u16,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Octagon<'id>, FormalError> {
        let _ = dbm_len(var_count)?;
        Ok(Octagon {
            var_count,
            bottom: true,
            closed: true,
            matrix: CompactVec::new(),
            _brand: alloc.brand(),
        })
    }

    /// Clones this octagon into `alloc`.
    pub fn clone_in<'dst, A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'dst, A>,
    ) -> Result<Octagon<'dst>, FormalError> {
        let erased = Erased::new(alloc.alloc());
        let matrix = with alloc = erased.handle() { self.matrix.try_clone_in() }
            .map_err(|_| FormalError::AllocFailure)?;
        Ok(Octagon {
            var_count: self.var_count,
            bottom: self.bottom,
            closed: self.closed,
            matrix,
            _brand: alloc.brand(),
        })
    }

    /// Number of integer variables tracked.
    #[inline]
    pub const fn var_count(&self) -> u16 {
        self.var_count
    }

    /// DBM dimension `2 * var_count`.
    #[inline]
    pub fn dim(&self) -> usize {
        usize::from(self.var_count) * 2
    }

    /// Returns `true` if this octagon represents the empty set (`bottom`).
    #[inline]
    pub const fn is_bottom(&self) -> bool {
        self.bottom
    }

    /// Returns `true` if the DBM is currently in tightly-closed canonical form.
    #[inline]
    pub const fn is_closed(&self) -> bool {
        self.closed
    }

    /// Marks this octagon as `bottom` (unreachable / empty).
    #[inline]
    pub fn set_bottom(&mut self) {
        self.bottom = true;
        self.closed = true;
    }

    /// Reads DBM entry `m[r, c]`, representing `x_c - x_r <= m[r, c]`.
    #[inline]
    pub fn entry(&self, r: usize, c: usize) -> Bound {
        if self.bottom {
            return Bound::ZERO;
        }
        let dim = self.dim();
        match self.matrix.as_slice().get(r * dim + c) {
            Some(&b) => b,
            None => Bound::PosInf,
        }
    }

    #[inline]
    fn entry_mut(&mut self, r: usize, c: usize) -> Option<&mut Bound> {
        let dim = self.dim();
        self.matrix.as_mut_slice().get_mut(r * dim + c)
    }

    #[inline]
    fn tighten_cell(&mut self, r: usize, c: usize, bound: Bound) {
        if let Some(cell) = self.entry_mut(r, c) {
            *cell = (*cell).min(bound);
        }
    }

    /// Checks whether every variable in `constraint` is within `0..self.var_count`.
    #[inline]
    fn check_var(&self, var: VarId) -> Result<(), FormalError> {
        if var.0 < self.var_count {
            Ok(())
        } else {
            Err(FormalError::VarOutOfRange { var: var.0, count: self.var_count })
        }
    }

    /// Adds a single octagonal constraint (marking the DBM unclosed unless already `bottom`).
    pub fn add_constraint(&mut self, constraint: OctConstraint) -> Result<(), FormalError> {
        match constraint {
            OctConstraint::Upper { var, bound } => {
                self.check_var(var)?;
                if self.bottom {
                    return Ok(());
                }
                let two = Bound::from_i128_upper(i128::from(bound) * 2);
                self.tighten_cell(var.neg_idx(), var.pos_idx(), two);
                self.closed = false;
                Ok(())
            }
            OctConstraint::Lower { var, bound } => {
                self.check_var(var)?;
                if self.bottom {
                    return Ok(());
                }
                let neg_two = Bound::from_i128_upper(-i128::from(bound) * 2);
                self.tighten_cell(var.pos_idx(), var.neg_idx(), neg_two);
                self.closed = false;
                Ok(())
            }
            OctConstraint::Diff { lhs, rhs, bound } => {
                self.check_var(lhs)?;
                self.check_var(rhs)?;
                if self.bottom {
                    return Ok(());
                }
                if lhs == rhs {
                    if bound < 0 {
                        self.set_bottom();
                    }
                    return Ok(());
                }
                let b = Bound::Finite(bound);
                self.tighten_cell(rhs.pos_idx(), lhs.pos_idx(), b);
                self.tighten_cell(lhs.neg_idx(), rhs.neg_idx(), b);
                self.closed = false;
                Ok(())
            }
            OctConstraint::SumUpper { lhs, rhs, bound } => {
                self.check_var(lhs)?;
                self.check_var(rhs)?;
                if self.bottom {
                    return Ok(());
                }
                let b = Bound::Finite(bound);
                self.tighten_cell(rhs.neg_idx(), lhs.pos_idx(), b);
                self.tighten_cell(lhs.neg_idx(), rhs.pos_idx(), b);
                self.closed = false;
                Ok(())
            }
            OctConstraint::SumLower { lhs, rhs, bound } => {
                self.check_var(lhs)?;
                self.check_var(rhs)?;
                if self.bottom {
                    return Ok(());
                }
                let b = Bound::Finite(bound);
                self.tighten_cell(rhs.pos_idx(), lhs.neg_idx(), b);
                self.tighten_cell(lhs.pos_idx(), rhs.neg_idx(), b);
                self.closed = false;
                Ok(())
            }
            OctConstraint::EqConst { var, value } => {
                self.add_constraint(OctConstraint::Upper { var, bound: value })?;
                self.add_constraint(OctConstraint::Lower { var, bound: value })
            }
            OctConstraint::EqOffset { lhs, rhs, offset } => {
                self.check_var(lhs)?;
                self.check_var(rhs)?;
                if self.bottom {
                    return Ok(());
                }
                self.add_constraint(OctConstraint::Diff { lhs, rhs, bound: offset })?;
                if let Some(neg_off) = offset.checked_neg() {
                    self.add_constraint(OctConstraint::Diff {
                        lhs: rhs,
                        rhs: lhs,
                        bound: neg_off,
                    })?;
                }
                Ok(())
            }
        }
    }

    /// Computes exact **tight integer closure** (Miné 2006 + Bagnara-Hill-Zaffanella 2008):
    /// coherence + Floyd-Warshall shortest paths + integer anti-diagonal tightening + strengthening.
    #[inline]
    pub fn close(&mut self) {
        self.close_planted(NoPlant);
    }

    /// Tight integer closure with planted-bug seam for `blaze-sim` negative controls.
    pub fn close_planted(&mut self, plant: impl Planted<FormalPlant>) {
        if self.bottom || self.closed {
            return;
        }
        let dim = self.dim();
        if dim == 0 {
            self.closed = true;
            return;
        }

        // At most two passes: the first closes shortest paths & tightens odd anti-diagonal bounds
        // (e.g. `2v <= 1` -> `2v <= 0`); if tightening improved any bound, a second pass propagates
        // transitive integer consequences to fixpoint.
        let mut pass = 0u8;
        while pass < 2 {
            // 1. Coherence: m[r, c] = min(m[r, c], m[bar(c), bar(r)]).
            let mut r = 0usize;
            while r < dim {
                let mut c = 0usize;
                while c < dim {
                    let direct = self.entry(r, c);
                    let dual = self.entry(bar(c), bar(r));
                    let best = direct.min(dual);
                    if let Some(cell) = self.entry_mut(r, c) {
                        *cell = best;
                    }
                    c += 1;
                }
                r += 1;
            }

            // 2. Floyd-Warshall shortest paths over `2n` signed variables.
            let mut k = 0usize;
            while k < dim {
                let mut i = 0usize;
                while i < dim {
                    let ik = self.entry(i, k);
                    if ik != Bound::PosInf {
                        let mut j = 0usize;
                        while j < dim {
                            let kj = self.entry(k, j);
                            if kj != Bound::PosInf {
                                let cand = ik.add(kj);
                                self.tighten_cell(i, j, cand);
                            }
                            j += 1;
                        }
                    }
                    i += 1;
                }
                k += 1;
            }

            // 3. Negative diagonal check -> empty (bottom).
            let mut d = 0usize;
            while d < dim {
                if self.entry(d, d).is_negative() {
                    self.set_bottom();
                    return;
                }
                if let Some(cell) = self.entry_mut(d, d) {
                    *cell = Bound::ZERO;
                }
                d += 1;
            }

            // 4. Integer tightening on anti-diagonal: `2v <= odd` => `2v <= odd - 1`.
            let mut tightened = false;
            let mut i = 0usize;
            while i < dim {
                let bi = bar(i);
                let cur = self.entry(i, bi);
                let even = cur.floor_even();
                if even < cur {
                    if let Some(cell) = self.entry_mut(i, bi) {
                        *cell = even;
                    }
                    tightened = true;
                }
                i += 1;
            }

            // 5. Check anti-diagonal consistency: `m[i, bar(i)] + m[bar(i), i] < 0` => `bottom`.
            let mut i = 0usize;
            while i < dim {
                let sum = self.entry(i, bar(i)).add(self.entry(bar(i), i));
                if sum.is_negative() {
                    self.set_bottom();
                    return;
                }
                i += 1;
            }

            // 6. Strengthening: `m[r, c] = min(m[r, c], floor((m[r, bar(r)] + m[bar(c), c]) / 2))`.
            if !plant.has(FormalPlant::SkipOctagonStrengthening) {
                let mut r = 0usize;
                while r < dim {
                    let r_bar = self.entry(r, bar(r));
                    if r_bar != Bound::PosInf {
                        let mut c = 0usize;
                        while c < dim {
                            let c_bar = self.entry(bar(c), c);
                            if c_bar != Bound::PosInf {
                                let strengthened = r_bar.half_sum_floor(c_bar);
                                let cur = self.entry(r, c);
                                if strengthened < cur {
                                    if let Some(cell) = self.entry_mut(r, c) {
                                        *cell = strengthened;
                                    }
                                    tightened = true;
                                }
                            }
                            c += 1;
                        }
                    }
                    r += 1;
                }
            }

            if !tightened {
                break;
            }
            pass += 1;
        }

        // Final diagonal sanity check.
        let mut d = 0usize;
        while d < dim {
            if self.entry(d, d).is_negative() {
                self.set_bottom();
                return;
            }
            if let Some(cell) = self.entry_mut(d, d) {
                *cell = Bound::ZERO;
            }
            d += 1;
        }
        self.closed = true;
    }

    /// Verifies that every entry in a non-bottom closed DBM satisfies the tight-closure
    /// strengthening inequality `m[r, c] <= floor((m[r, bar(r)] + m[bar(c), c]) / 2)`.
    pub fn is_tightly_strengthened(&self) -> bool {
        if self.bottom {
            return true;
        }
        let dim = self.dim();
        let mut r = 0usize;
        while r < dim {
            let r_bar = self.entry(r, bar(r));
            let mut c = 0usize;
            while c < dim {
                let c_bar = self.entry(bar(c), c);
                let lim = r_bar.half_sum_floor(c_bar);
                if self.entry(r, c) > lim {
                    return false;
                }
                c += 1;
            }
            r += 1;
        }
        true
    }

    /// Forgets all constraints involving `var` (exact projection / havoc).
    pub fn forget(&mut self, var: VarId) -> Result<(), FormalError> {
        self.check_var(var)?;
        if self.bottom {
            return Ok(());
        }
        self.close();
        if self.bottom {
            return Ok(());
        }
        let dim = self.dim();
        let p = var.pos_idx();
        let n = var.neg_idx();
        let mut k = 0usize;
        while k < dim {
            if k != p {
                if let Some(cell) = self.entry_mut(p, k) {
                    *cell = Bound::PosInf;
                }
                if let Some(cell) = self.entry_mut(k, p) {
                    *cell = Bound::PosInf;
                }
            }
            if k != n {
                if let Some(cell) = self.entry_mut(n, k) {
                    *cell = Bound::PosInf;
                }
                if let Some(cell) = self.entry_mut(k, n) {
                    *cell = Bound::PosInf;
                }
            }
            k += 1;
        }
        if let Some(cell) = self.entry_mut(p, p) {
            *cell = Bound::ZERO;
        }
        if let Some(cell) = self.entry_mut(n, n) {
            *cell = Bound::ZERO;
        }
        self.closed = true;
        Ok(())
    }

    /// Exact in-place shift `var = var + delta`.
    fn shift_in_place(&mut self, var: VarId, delta: i64) {
        if delta == 0 || self.bottom {
            return;
        }
        let dim = self.dim();
        let p = var.pos_idx();
        let n = var.neg_idx();
        let delta128 = i128::from(delta);
        let mut r = 0usize;
        while r < dim {
            let sr = if r == p {
                delta128
            } else if r == n {
                -delta128
            } else {
                0
            };
            let mut c = 0usize;
            while c < dim {
                let sc = if c == p {
                    delta128
                } else if c == n {
                    -delta128
                } else {
                    0
                };
                let net = sc - sr;
                if net != 0
                    && let Bound::Finite(cur) = self.entry(r, c)
                    && let Some(cell) = self.entry_mut(r, c)
                {
                    *cell = Bound::from_i128_upper(i128::from(cur) + net);
                }
                c += 1;
            }
            r += 1;
        }
        self.closed = false;
    }

    /// Exact in-place negation `var = -var` by swapping rows and columns `pos(var) <-> neg(var)`.
    fn negate_in_place(&mut self, var: VarId) {
        if self.bottom {
            return;
        }
        let dim = self.dim();
        let p = var.pos_idx();
        let n = var.neg_idx();
        // Swap rows p and n.
        let mut c = 0usize;
        while c < dim {
            let vp = self.entry(p, c);
            let vn = self.entry(n, c);
            if let Some(cell) = self.entry_mut(p, c) {
                *cell = vn;
            }
            if let Some(cell) = self.entry_mut(n, c) {
                *cell = vp;
            }
            c += 1;
        }
        // Swap columns p and n.
        let mut r = 0usize;
        while r < dim {
            let vp = self.entry(r, p);
            let vn = self.entry(r, n);
            if let Some(cell) = self.entry_mut(r, p) {
                *cell = vn;
            }
            if let Some(cell) = self.entry_mut(r, n) {
                *cell = vp;
            }
            r += 1;
        }
        self.closed = false;
    }

    /// Applies an exact octagonal assignment transfer function (`v = c`, `v = w + c`,
    /// `v = -w + c`, or havoc `v = *`).
    pub fn assign(&mut self, op: OctAssign) -> Result<(), FormalError> {
        match op {
            OctAssign::Unknown { dst } => self.forget(dst),
            OctAssign::Const { dst, value } => {
                self.forget(dst)?;
                if !self.bottom {
                    self.add_constraint(OctConstraint::EqConst { var: dst, value })?;
                    self.close();
                }
                Ok(())
            }
            OctAssign::AddConst { dst, src, delta } => {
                self.check_var(dst)?;
                self.check_var(src)?;
                if self.bottom {
                    return Ok(());
                }
                self.close();
                if self.bottom {
                    return Ok(());
                }
                if dst == src {
                    self.shift_in_place(dst, delta);
                    self.close();
                } else {
                    self.forget(dst)?;
                    self.add_constraint(OctConstraint::EqOffset { lhs: dst, rhs: src, offset: delta })?;
                    self.close();
                }
                Ok(())
            }
            OctAssign::NegAddConst { dst, src, delta } => {
                self.check_var(dst)?;
                self.check_var(src)?;
                if self.bottom {
                    return Ok(());
                }
                self.close();
                if self.bottom {
                    return Ok(());
                }
                if dst == src {
                    self.negate_in_place(dst);
                    self.shift_in_place(dst, delta);
                    self.close();
                } else {
                    self.forget(dst)?;
                    self.add_constraint(OctConstraint::SumUpper { lhs: dst, rhs: src, bound: delta })?;
                    if let Some(neg_d) = delta.checked_neg() {
                        self.add_constraint(OctConstraint::SumLower {
                            lhs: dst,
                            rhs: src,
                            bound: neg_d,
                        })?;
                    }
                    self.close();
                }
                Ok(())
            }
        }
    }

    /// Returns the tightest known interval `[lower, upper]` for `var` (closed octagon required).
    pub fn interval(&self, var: VarId) -> Result<(Option<i64>, Option<i64>), FormalError> {
        self.check_var(var)?;
        if self.bottom {
            return Ok((None, None));
        }
        let lo = match self.entry(var.pos_idx(), var.neg_idx()) {
            Bound::Finite(d) => {
                let half = i128::from(d).div_euclid(2);
                i64::try_from(-half).ok()
            }
            Bound::PosInf => None,
        };
        let hi = match self.entry(var.neg_idx(), var.pos_idx()) {
            Bound::Finite(d) => {
                let half = i128::from(d).div_euclid(2);
                i64::try_from(half).ok()
            }
            Bound::PosInf => None,
        };
        Ok((lo, hi))
    }

    /// Returns `true` iff this (tightly closed) octagon mathematically entails `constraint`.
    pub fn entails(&self, constraint: OctConstraint) -> Result<bool, FormalError> {
        match constraint {
            OctConstraint::Upper { var, bound } => {
                self.check_var(var)?;
                if self.bottom {
                    return Ok(true);
                }
                let need = Bound::from_i128_upper(i128::from(bound) * 2);
                Ok(self.entry(var.neg_idx(), var.pos_idx()) <= need)
            }
            OctConstraint::Lower { var, bound } => {
                self.check_var(var)?;
                if self.bottom {
                    return Ok(true);
                }
                let need = Bound::from_i128_upper(-i128::from(bound) * 2);
                Ok(self.entry(var.pos_idx(), var.neg_idx()) <= need)
            }
            OctConstraint::Diff { lhs, rhs, bound } => {
                self.check_var(lhs)?;
                self.check_var(rhs)?;
                if self.bottom {
                    return Ok(true);
                }
                if lhs == rhs {
                    return Ok(bound >= 0);
                }
                Ok(self.entry(rhs.pos_idx(), lhs.pos_idx()) <= Bound::Finite(bound))
            }
            OctConstraint::SumUpper { lhs, rhs, bound } => {
                self.check_var(lhs)?;
                self.check_var(rhs)?;
                if self.bottom {
                    return Ok(true);
                }
                Ok(self.entry(rhs.neg_idx(), lhs.pos_idx()) <= Bound::Finite(bound))
            }
            OctConstraint::SumLower { lhs, rhs, bound } => {
                self.check_var(lhs)?;
                self.check_var(rhs)?;
                if self.bottom {
                    return Ok(true);
                }
                Ok(self.entry(rhs.pos_idx(), lhs.neg_idx()) <= Bound::Finite(bound))
            }
            OctConstraint::EqConst { var, value } => {
                Ok(self.entails(OctConstraint::Upper { var, bound: value })?
                    && self.entails(OctConstraint::Lower { var, bound: value })?)
            }
            OctConstraint::EqOffset { lhs, rhs, offset } => {
                let first = self.entails(OctConstraint::Diff { lhs, rhs, bound: offset })?;
                let Some(neg_off) = offset.checked_neg() else {
                    return Ok(false);
                };
                let second = self.entails(OctConstraint::Diff {
                    lhs: rhs,
                    rhs: lhs,
                    bound: neg_off,
                })?;
                Ok(first && second)
            }
        }
    }

    /// Partial order `self <= other` (`gamma(self) <= gamma(other)`) on closed octagons.
    pub fn leq(&self, other: &Octagon<'_>) -> Result<bool, FormalError> {
        if self.var_count != other.var_count {
            return Err(FormalError::DimensionMismatch {
                lhs: self.var_count,
                rhs: other.var_count,
            });
        }
        if self.bottom {
            return Ok(true);
        }
        if other.bottom {
            return Ok(false);
        }
        let lhs = self.matrix.as_slice();
        let rhs = other.matrix.as_slice();
        let mut i = 0usize;
        while i < lhs.len() {
            if let (Some(&a), Some(&b)) = (lhs.get(i), rhs.get(i))
                && a > b
            {
                return Ok(false);
            }
            i += 1;
        }
        Ok(true)
    }

    /// Lattice join (`self ⊔ other`), returning the least closed octagon containing both inputs.
    pub fn join<A: Allocator>(
        &self,
        other: &Octagon<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Octagon<'id>, FormalError> {
        if self.var_count != other.var_count {
            return Err(FormalError::DimensionMismatch {
                lhs: self.var_count,
                rhs: other.var_count,
            });
        }
        if self.bottom {
            return other.clone_in(alloc);
        }
        if other.bottom {
            return self.clone_in(alloc);
        }
        let (_, cells) = dbm_len(self.var_count)?;
        let erased = Erased::new(alloc.alloc());
        let handle = erased.handle();
        let mut matrix = LinearGuard::new(
            with alloc = handle { alloc_vec(cells) }?,
            move |v: CompactVec<Bound>| v.drop_with(handle),
        );
        let a_slice = self.matrix.as_slice();
        let b_slice = other.matrix.as_slice();
        let mut i = 0usize;
        while i < cells {
            let a = match a_slice.get(i) {
                Some(&v) => v,
                None => Bound::PosInf,
            };
            let b = match b_slice.get(i) {
                Some(&v) => v,
                None => Bound::PosInf,
            };
            with alloc = handle { matrix.try_push(a.max(b)) }
                .map_err(|_| FormalError::AllocFailure)?;
            i += 1;
        }
        let mut out = Octagon {
            var_count: self.var_count,
            bottom: false,
            closed: false,
            matrix: LinearGuard::dismiss(matrix),
            _brand: alloc.brand(),
        };
        out.close();
        Ok(out)
    }

    /// Lattice meet (`self ⊓ other`), returning the closed intersection of both octagons.
    pub fn meet<A: Allocator>(
        &self,
        other: &Octagon<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Octagon<'id>, FormalError> {
        self.meet_planted(other, alloc, NoPlant)
    }

    /// Lattice meet with planted-bug seam.
    pub fn meet_planted<A: Allocator>(
        &self,
        other: &Octagon<'_>,
        alloc: &BrandedAlloc<'id, A>,
        plant: impl Planted<FormalPlant>,
    ) -> Result<Octagon<'id>, FormalError> {
        if self.var_count != other.var_count {
            return Err(FormalError::DimensionMismatch {
                lhs: self.var_count,
                rhs: other.var_count,
            });
        }
        if self.bottom || other.bottom {
            return Octagon::bottom(self.var_count, alloc);
        }
        let (_, cells) = dbm_len(self.var_count)?;
        let erased = Erased::new(alloc.alloc());
        let handle = erased.handle();
        let mut matrix = LinearGuard::new(
            with alloc = handle { alloc_vec(cells) }?,
            move |v: CompactVec<Bound>| v.drop_with(handle),
        );
        let a_slice = self.matrix.as_slice();
        let b_slice = other.matrix.as_slice();
        let mut i = 0usize;
        while i < cells {
            let a = match a_slice.get(i) {
                Some(&v) => v,
                None => Bound::PosInf,
            };
            let b = match b_slice.get(i) {
                Some(&v) => v,
                None => Bound::PosInf,
            };
            with alloc = handle { matrix.try_push(a.min(b)) }
                .map_err(|_| FormalError::AllocFailure)?;
            i += 1;
        }
        let mut out = Octagon {
            var_count: self.var_count,
            bottom: false,
            closed: false,
            matrix: LinearGuard::dismiss(matrix),
            _brand: alloc.brand(),
        };
        out.close_planted(plant);
        Ok(out)
    }

    /// Standard widening (`self ∇ next`): keeps stable constraints (`next[r, c] <= self[r, c]`)
    /// and sends strictly growing bounds to `+inf`, guaranteeing finite-step loop convergence.
    ///
    /// Note: per Miné 2006 §4.4, the widened matrix is intentionally NOT re-closed during iteration
    /// so ascending chains stabilize in at most `4n^2` steps.
    pub fn widen<A: Allocator>(
        &self,
        next: &Octagon<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Octagon<'id>, FormalError> {
        self.widen_thresholds(next, &[], alloc)
    }

    /// Threshold widening (`self ∇_T next`): when `next[r, c] > self[r, c]`, snaps to the smallest
    /// threshold in `thresholds` (doubled for unary anti-diagonal entries) that bounds `next[r, c]`,
    /// or `+inf` if none suffices. Guarantees finite-step convergence while retaining loop bounds.
    pub fn widen_thresholds<A: Allocator>(
        &self,
        next: &Octagon<'_>,
        thresholds: &[i64],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Octagon<'id>, FormalError> {
        if self.var_count != next.var_count {
            return Err(FormalError::DimensionMismatch {
                lhs: self.var_count,
                rhs: next.var_count,
            });
        }
        if self.bottom {
            return next.clone_in(alloc);
        }
        if next.bottom {
            return self.clone_in(alloc);
        }
        let (dim, cells) = dbm_len(self.var_count)?;
        let erased = Erased::new(alloc.alloc());
        let handle = erased.handle();
        let mut matrix = LinearGuard::new(
            with alloc = handle { alloc_vec(cells) }?,
            move |v: CompactVec<Bound>| v.drop_with(handle),
        );
        let mut r = 0usize;
        while r < dim {
            let mut c = 0usize;
            while c < dim {
                let prev_b = self.entry(r, c);
                let next_b = next.entry(r, c);
                let out_b = if next_b <= prev_b {
                    prev_b
                } else {
                    match next_b {
                        Bound::PosInf => Bound::PosInf,
                        Bound::Finite(val) => {
                            let is_unary = c == bar(r);
                            let mut chosen = Bound::PosInf;
                            for &t in thresholds {
                                let cand_pos = if is_unary {
                                    Bound::from_i128_upper(i128::from(t) * 2)
                                } else {
                                    Bound::Finite(t)
                                };
                                if cand_pos >= Bound::Finite(val) && cand_pos < chosen {
                                    chosen = cand_pos;
                                }
                                let cand_neg = if is_unary {
                                    Bound::from_i128_upper(-i128::from(t) * 2)
                                } else if let Some(nt) = t.checked_neg() {
                                    Bound::Finite(nt)
                                } else {
                                    Bound::PosInf
                                };
                                if cand_neg >= Bound::Finite(val) && cand_neg < chosen {
                                    chosen = cand_neg;
                                }
                            }
                            chosen
                        }
                    }
                };
                with alloc = handle { matrix.try_push(out_b) }
                    .map_err(|_| FormalError::AllocFailure)?;
                c += 1;
            }
            r += 1;
        }
        Ok(Octagon {
            var_count: self.var_count,
            bottom: false,
            closed: false,
            matrix: LinearGuard::dismiss(matrix),
            _brand: alloc.brand(),
        })
    }

    /// Narrowing (`self Δ next`): recovers precision lost by widening by replacing `+inf` entries
    /// in `self` with finite bounds from `next`, then tightly closing.
    pub fn narrow<A: Allocator>(
        &self,
        next: &Octagon<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Octagon<'id>, FormalError> {
        if self.var_count != next.var_count {
            return Err(FormalError::DimensionMismatch {
                lhs: self.var_count,
                rhs: next.var_count,
            });
        }
        if self.bottom || next.bottom {
            return Octagon::bottom(self.var_count, alloc);
        }
        let (_, cells) = dbm_len(self.var_count)?;
        let erased = Erased::new(alloc.alloc());
        let handle = erased.handle();
        let mut matrix = LinearGuard::new(
            with alloc = handle { alloc_vec(cells) }?,
            move |v: CompactVec<Bound>| v.drop_with(handle),
        );
        let a_slice = self.matrix.as_slice();
        let b_slice = next.matrix.as_slice();
        let mut i = 0usize;
        while i < cells {
            let a = match a_slice.get(i) {
                Some(&v) => v,
                None => Bound::PosInf,
            };
            let b = match b_slice.get(i) {
                Some(&v) => v,
                None => Bound::PosInf,
            };
            let chosen = if a == Bound::PosInf { b } else { a.min(b) };
            with alloc = handle { matrix.try_push(chosen) }
                .map_err(|_| FormalError::AllocFailure)?;
            i += 1;
        }
        let mut out = Octagon {
            var_count: self.var_count,
            bottom: false,
            closed: false,
            matrix: LinearGuard::dismiss(matrix),
            _brand: alloc.brand(),
        };
        out.close();
        Ok(out)
    }

    /// Galois concretization membership (`vals in gamma(self)`): checks whether concrete integer
    /// vector `vals` satisfies every constraint encoded in this DBM.
    pub fn contains_point(&self, vals: &[i64]) -> bool {
        if self.bottom || vals.len() != usize::from(self.var_count) {
            return false;
        }
        let dim = self.dim();
        let mut r = 0usize;
        while r < dim {
            let xr = signed_val(vals, r);
            let mut c = 0usize;
            while c < dim {
                if let Bound::Finite(bound) = self.entry(r, c) {
                    let xc = signed_val(vals, c);
                    if xc - xr > i128::from(bound) {
                        return false;
                    }
                }
                c += 1;
            }
            r += 1;
        }
        true
    }

    /// Galois abstraction (`alpha(points)`): returns the tightest closed octagon enclosing every
    /// concrete state in `points`.
    pub fn abstract_points<A: Allocator>(
        var_count: u16,
        points: &[&[i64]],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Octagon<'id>, FormalError> {
        if points.is_empty() {
            return Octagon::bottom(var_count, alloc);
        }
        let (dim, cells) = dbm_len(var_count)?;
        let expected = usize::from(var_count);
        for pt in points {
            if pt.len() != expected {
                return Err(FormalError::DimensionMismatch {
                    lhs: var_count,
                    rhs: u16::try_from(pt.len()).unwrap_or(u16::MAX),
                });
            }
        }
        let erased = Erased::new(alloc.alloc());
        let handle = erased.handle();
        let mut matrix = LinearGuard::new(
            with alloc = handle { alloc_vec(cells) }?,
            move |v: CompactVec<Bound>| v.drop_with(handle),
        );
        let mut r = 0usize;
        while r < dim {
            let mut c = 0usize;
            while c < dim {
                let mut max_diff: Option<i128> = None;
                for pt in points {
                    let diff = signed_val(pt, c) - signed_val(pt, r);
                    max_diff = Some(match max_diff {
                        Some(cur) => {
                            if diff > cur {
                                diff
                            } else {
                                cur
                            }
                        }
                        None => diff,
                    });
                }
                let entry = match max_diff {
                    Some(d) => Bound::from_i128_upper(d),
                    None => Bound::PosInf,
                };
                with alloc = handle { matrix.try_push(entry) }
                    .map_err(|_| FormalError::AllocFailure)?;
                c += 1;
            }
            r += 1;
        }
        let mut out = Octagon {
            var_count,
            bottom: false,
            closed: false,
            matrix: LinearGuard::dismiss(matrix),
            _brand: alloc.brand(),
        };
        out.close();
        Ok(out)
    }

    /// Extracts a deterministic concrete integer witness `x in gamma(self)` from a tightly-closed
    /// non-bottom octagon, returning `Ok(None)` if `self` is `bottom`.
    pub fn sample_point<A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Option<CompactVec<i64>>, FormalError> {
        if self.bottom {
            return Ok(None);
        }
        let mut work = LinearGuard::new(self.clone_in(alloc)?, move |o: Octagon<'id>| {
            o.drop_with(alloc);
        });
        work.close();
        if work.is_bottom() {
            return Ok(None);
        }
        let n = usize::from(self.var_count);
        let erased = Erased::new(alloc.alloc());
        let handle = erased.handle();
        let mut out = LinearGuard::new(
            with alloc = handle { alloc_vec(n) }?,
            move |v: CompactVec<i64>| v.drop_with(handle),
        );
        let mut i = 0u16;
        while i < self.var_count {
            let (lo, hi) = work.interval(VarId(i))?;
            let chosen = match (lo, hi) {
                (Some(l), Some(h)) => {
                    if l > h {
                        return Ok(None);
                    } else if l <= 0 && 0 <= h {
                        0
                    } else if l > 0 {
                        l
                    } else {
                        h
                    }
                }
                (Some(l), None) => {
                    if l > 0 {
                        l
                    } else {
                        0
                    }
                }
                (None, Some(h)) => {
                    if h < 0 {
                        h
                    } else {
                        0
                    }
                }
                (None, None) => 0,
            };
            with alloc = handle { out.try_push(chosen) }
                .map_err(|_| FormalError::AllocFailure)?;
            work.add_constraint(OctConstraint::EqConst { var: VarId(i), value: chosen })?;
            work.close();
            if work.is_bottom() {
                return Ok(None);
            }
            i += 1;
        }
        Ok(Some(LinearGuard::dismiss(out)))
    }

    /// Computes a deterministic BLAKE3 digest of this octagon's canonical DBM state.
    pub fn state_digest(&self) -> ProofDigest {
        let mut h = Hasher::new_derive_key(DOMAIN_OCTAGON_STATE);
        h.update(&self.var_count.to_le_bytes());
        h.update(&[u8::from(self.bottom)]);
        if !self.bottom {
            for &b in self.matrix.as_slice() {
                match b {
                    Bound::Finite(v) => {
                        h.update(&[1u8]);
                        h.update(&v.to_le_bytes());
                    }
                    Bound::PosInf => {
                        h.update(&[0u8]);
                    }
                }
            }
        }
        ProofDigest(h.finalize())
    }

    /// Discharges a Rule-74 [`BoundsCheckElidedProof`] when this closed octagon entails
    /// `0 <= idx && idx + width <= len`.
    ///
    /// Proves relational bounds such as `i < n`, `lo <= hi`, `off + 4 <= cap` that interval
    /// analysis cannot represent.
    pub fn prove_bounds_check(
        &self,
        idx: VarId,
        width: i64,
        len: VarId,
    ) -> Result<BoundsCheckElidedProof, BoundsProofError> {
        if width < 0 {
            return Err(BoundsProofError::NegativeWidth { width });
        }
        if idx.0 >= self.var_count {
            return Err(BoundsProofError::VarOutOfRange { var: idx, count: self.var_count });
        }
        if len.0 >= self.var_count {
            return Err(BoundsProofError::VarOutOfRange { var: len, count: self.var_count });
        }
        let neg_width = width.checked_neg().ok_or(BoundsProofError::WidthOverflow { width })?;

        if self.bottom {
            let digest = seal_bounds_proof(idx, width, len, true, self.state_digest());
            return Ok(BoundsCheckElidedProof { idx, width, len, vacuous: true, digest });
        }

        // Check `0 <= idx`: requires `m[pos(idx), neg(idx)] <= 0`.
        let lower_ok = self.entry(idx.pos_idx(), idx.neg_idx()) <= Bound::ZERO;
        if !lower_ok {
            let best_lower = match self.entry(idx.pos_idx(), idx.neg_idx()) {
                Bound::Finite(d) => i64::try_from(-i128::from(d).div_euclid(2)).ok(),
                Bound::PosInf => None,
            };
            return Err(BoundsProofError::LowerBoundNotProved { idx, best_lower });
        }

        // Check `idx + width <= len`, i.e., `idx - len <= -width`.
        let diff_bound = if idx == len {
            Bound::ZERO
        } else {
            self.entry(len.pos_idx(), idx.pos_idx())
        };
        if diff_bound > Bound::Finite(neg_width) {
            return Err(BoundsProofError::UpperBoundNotProved {
                idx,
                len,
                width,
                best_diff: diff_bound,
            });
        }

        let digest = seal_bounds_proof(idx, width, len, false, self.state_digest());
        Ok(BoundsCheckElidedProof { idx, width, len, vacuous: false, digest })
    }
}

#[inline]
fn signed_val(vals: &[i64], signed_idx: usize) -> i128 {
    let var = signed_idx / 2;
    let raw = match vals.get(var) {
        Some(&v) => i128::from(v),
        None => 0,
    };
    if (signed_idx & 1) == 0 {
        raw
    } else {
        -raw
    }
}

fn seal_bounds_proof(
    idx: VarId,
    width: i64,
    len: VarId,
    vacuous: bool,
    state_digest: ProofDigest,
) -> ProofDigest {
    let mut h = Hasher::new_derive_key(DOMAIN_BOUNDS_PROOF);
    h.update(&idx.0.to_le_bytes());
    h.update(&width.to_le_bytes());
    h.update(&len.0.to_le_bytes());
    h.update(&[u8::from(vacuous)]);
    h.update(state_digest.as_bytes());
    ProofDigest(h.finalize())
}
