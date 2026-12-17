//! Unified Pattern Types & Value-Refinement Algebra (`blaze-ty::pat_ty`).
//!
//! Unifies Blaze's single-value refinement surface around pattern types (`T is PAT`,
//! `ty::PAT` in [`crate::kind::ty`]):
//!
//! 1. **Integer range pattern types (`i32 is 0..=100`, `usize is 1..`)**: replaces standalone
//!    `Int<LO, HI>` wrapper structs with zero-cost, same-layout canonical sorted disjoint
//!    intervals ([`IntPatTy`]), free subtyping (`T is 1..=10 <: T is 1.. <: T`), exact
//!    niche-count computation for `Option<T is PAT>`, overflow-checked interval addition, and
//!    exact bridging to packed `#![blaze::arbitrary_ints]` widths (`u30` ↔ `u32 is 0..=1073741823`).
//! 2. **Enum variant pattern types (`Conn is Conn::Open { .. } | Conn::Draining { .. }`)**:
//!    same-layout variant narrowing ([`VariantPatTy`]) with direct single-variant field access
//!    (`sole_variant()`), flow-sensitive arm exclusion (`narrow_exclude`), and `&uniq (T is PAT)`
//!    write guards forbidding whole-value overwrites that could escape `PAT`.
//! 3. **Finite const value-set pattern types (`SemVer is in VERSIONS`, `&str is in ["1.1.1", "1.2.2"]`)**:
//!    same-layout canonical sorted deduplicated sets of `StructuralPartialEq` compile-time values
//!    ([`ConstSetPatTy`]), with free subset subtyping (`OLD <: ALL <: T`), flow-sensitive
//!    exhaustiveness narrowing (`narrow_exclude` + `missing_members` witnesses), strict `&uniq`
//!    field-and-whole write guards, and deterministic interning into `TyKind::Pat`.
//! 4. **Symbolic length-refined indices (`u32 is 0..soa.len`) & `Soa<T>` column layouts**:
//!    symbolic container length tokens ([`SymLen`]), zero-cost length-refined index types
//!    ([`LenRefinedIdx`]), cross-column bounds-check elimination proofs ([`proves_in_bounds`]),
//!    free widening back to the base integer ([`widen_to_int`]), and [`SoaColumnLayout`] proving
//!    every column of `Soa<T>` shares one [`SymLen`].
//! 5. **Flux-style Generic Associated Refinements (POPL '25)**:
//!    trait-level length refinements ([`AssocRefinement`]) and indexing contracts
//!    ([`TraitIndexRefinement`]) for `Index`/`IndexMut` over slices, fixed arrays, `Vec`, and
//!    `Soa<C>`, statically discharging `0 <= i < Self::len(receiver)` into an unforgeable
//!    [`IndexBoundProof`] for direct LIR `Op::Assume(i < len)` lowering with zero wrapper types.

use core::fmt;

use blaze_int::Cast;
use blaze_own::{Alloc, cap::Vec};

use crate::guarded::{GuardedVec, guard};

use crate::cx::TyCx;
use crate::ids::{Arg, Def, IntTy, Ty, UintTy};

/// Inclusive integer interval `[lo, hi]` (`lo <= hi`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct IntInterval {
    pub lo: i128,
    pub hi: i128,
}

impl IntInterval {
    /// Constructs a validated inclusive interval `[lo, hi]`, rejecting inverted bounds (`lo > hi`).
    #[inline]
    pub const fn new(lo: i128, hi: i128) -> Result<Self, PatTyError> {
        if lo > hi {
            Err(PatTyError::InvertedRange { lo, hi })
        } else {
            Ok(Self { lo, hi })
        }
    }

    /// Number of values in this interval, saturating at `u128::MAX`.
    #[inline]
    pub const fn count(self) -> u128 {
        self.hi.abs_diff(self.lo).saturating_add(1)
    }

    /// Returns `true` iff `value` lies within `[self.lo, self.hi]`.
    #[inline]
    pub const fn contains(self, value: i128) -> bool {
        value >= self.lo && value <= self.hi
    }
}

/// Errors produced by pattern-type construction, subtyping, or `&uniq (T is PAT)` mutation checks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PatTyError {
    /// Range had `lo > hi`.
    InvertedRange { lo: i128, hi: i128 },
    /// Range exceeded the base integer type's representable domain.
    OutOfBaseDomain { lo: i128, hi: i128 },
    /// Pattern type cannot be empty (no valid values).
    EmptyPattern,
    /// Bit width must be in `1..=128`.
    InvalidBitWidth { width: u8 },
    /// The base must be a primitive integer of the declared width and signedness.
    InvalidIntegerBase { base: Ty, width: u8, signed: bool },
    /// Variant index exceeded `total_variants` (or `total_variants > 64`).
    VariantOutOfBounds { variant: u8, total: u8 },
    /// Assigning or swapping the whole value through `&uniq (T is PAT)` could escape `PAT`.
    WholeWriteThroughUniqRef,
    /// Base type of a finite const value-set pattern type does not implement `StructuralPartialEq`.
    NotStructuralEq,
    /// Attempted to exclude or match a value that is not a member of the finite pattern set.
    ValueNotInPattern,
    /// Mutating a field through `&uniq (T is in CONST_SLICE)` could escape the finite value set.
    FieldWriteThroughConstSet,
}

impl fmt::Display for PatTyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            PatTyError::InvertedRange { lo, hi } => {
                write!(f, "inverted pattern range `{lo}..={hi}`")
            }
            PatTyError::OutOfBaseDomain { lo, hi } => {
                write!(f, "pattern range `{lo}..={hi}` exceeds the base integer type's domain")
            }
            PatTyError::EmptyPattern => {
                write!(f, "pattern type has no valid values")
            }
            PatTyError::InvalidBitWidth { width } => {
                write!(f, "invalid integer bit width '{width}'")
            }
            PatTyError::InvalidIntegerBase { base, width, signed } => {
                write!(f, "integer base {base:?} does not match width {width}, signed={signed}")
            }
            PatTyError::VariantOutOfBounds { variant, total } => {
                write!(f, "variant index {variant} out of range for enum with {total} variants")
            }
            PatTyError::WholeWriteThroughUniqRef => {
                write!(
                    f,
                    "cannot assign or swap the whole value through `&uniq (T is PAT)`; mutate its fields or widen first"
                )
            }
            PatTyError::NotStructuralEq => {
                write!(
                    f,
                    "finite const value-set pattern type requires its base type to implement `StructuralPartialEq`"
                )
            }
            PatTyError::ValueNotInPattern => {
                write!(f, "constant value is not a member of the pattern type's allowed set")
            }
            PatTyError::FieldWriteThroughConstSet => {
                write!(
                    f,
                    "cannot mutate a field through `&uniq (T is in CONST_SLICE)` because the resulting value may leave the allowed set"
                )
            }
        }
    }
}

/// Inclusive domain intersected with representable `i128` endpoints. For `u128`
/// the upper half cannot be expressed by an interval.
pub const fn domain_bounds(bit_width: u8, signed: bool) -> Result<IntInterval, PatTyError> {
    if bit_width == 0 || bit_width > 128 {
        return Err(PatTyError::InvalidBitWidth { width: bit_width });
    }
    if signed {
        if bit_width == 128 {
            return Ok(IntInterval { lo: i128::MIN, hi: i128::MAX });
        }
        let shift = Cast::<u8, u32>::widen(bit_width) - 1;
        let bound = 1i128 << shift;
        Ok(IntInterval { lo: -bound, hi: bound - 1 })
    } else {
        if bit_width >= 127 {
            return Ok(IntInterval { lo: 0, hi: i128::MAX });
        }
        let max = (1i128 << Cast::<u8, u32>::widen(bit_width)) - 1;
        Ok(IntInterval { lo: 0, hi: max })
    }
}

/// Canonical integer pattern type `base is R1 | R2 | ...` (replaces `Int<LO, HI>` with zero
/// wrapper overhead, same layout as `base`, sorted merged disjoint intervals).
#[derive(Debug)]
pub struct IntPatTy<'a> {
    base: Ty,
    bit_width: u8,
    signed: bool,
    /// Strictly ascending, non-overlapping, non-adjacent inclusive intervals.
    ranges: Vec<IntInterval>,
    alloc: Alloc<'a>,
}

impl Drop for IntPatTy<'_> {
    fn drop(&mut self) {
        with alloc = self.alloc { self.ranges.clear_and_free(); }
    }
}

impl<'a> IntPatTy<'a> {
    /// Canonicalizes an unordered slice of inclusive intervals over `base`, checking domain
    /// bounds, sorting, and coalescing overlapping or adjacent ranges (`0..=5 | 6..=10` → `0..=10`).
    pub fn from_ranges(
        base: Ty,
        bit_width: u8,
        signed: bool,
        raw: &[IntInterval],
        alloc: Alloc<'a>,
    ) -> Result<Self, PatTyError> {
        let domain = domain_bounds(bit_width, signed)?;
        if !IdxIntTy::from_ty(base).is_some_and(|k| k.bit_width() == bit_width && k.is_signed() == signed) {
            return Err(PatTyError::InvalidIntegerBase { base, width: bit_width, signed });
        }
        for &iv in raw {
            if iv.lo > iv.hi {
                return Err(PatTyError::InvertedRange { lo: iv.lo, hi: iv.hi });
            }
            if iv.lo < domain.lo || iv.hi > domain.hi {
                return Err(PatTyError::OutOfBaseDomain { lo: iv.lo, hi: iv.hi });
            }
        }
        let mut pattern = Self {
            base, bit_width, signed, alloc,
            ranges: with alloc = alloc { Vec::from_slice(raw) },
        };
        let ranges = &mut pattern.ranges;
        ranges.sort_unstable();
        let Some(mut pending) = ranges.first().copied() else {
            return Err(PatTyError::EmptyPattern);
        };
        // Emit a completed interval at each gap. The first element merges
        // with itself, leaving room for the final interval without growth.
        ranges.retain_mut(|next| {
            if next.lo <= pending.hi.saturating_add(1) {
                pending.hi = pending.hi.max(next.hi);
                false
            } else {
                core::mem::swap(&mut pending, next);
                true
            }
        });
        with alloc = alloc { ranges.push(pending); }
        Ok(pattern)
    }

    /// Base integer type (`u8`, `i32`, `usize`, ...).
    #[inline]
    pub const fn base(&self) -> Ty {
        self.base
    }

    /// Canonical sorted, disjoint, non-adjacent intervals.
    #[inline]
    pub fn ranges(&self) -> &[IntInterval] {
        &self.ranges
    }

    /// Minimum valid value across all intervals.
    #[inline]
    pub fn min_value(&self) -> Option<i128> {
        self.ranges.first().map(|r| r.lo)
    }

    /// Maximum valid value across all intervals.
    #[inline]
    pub fn max_value(&self) -> Option<i128> {
        self.ranges.last().map(|r| r.hi)
    }

    /// Returns `true` iff `value` satisfies this pattern type.
    pub fn contains_value(&self, value: i128) -> bool {
        let i = self.ranges.partition_point(|r| r.hi < value);
        self.ranges.get(i).is_some_and(|r| r.contains(value))
    }

    /// Free subtyping check: `self <: wider` iff both share the same base type and every interval
    /// of `self` is contained inside some interval of `wider` (`u32 is 1..=10 <: u32 is 1..`).
    pub fn is_subset_of(&self, wider: &IntPatTy<'_>) -> bool {
        if self.base != wider.base || self.bit_width != wider.bit_width || self.signed != wider.signed {
            return false;
        }
        let mut j = 0usize;
        for a in self.ranges.iter() {
            while let Some(b) = wider.ranges.get(j) {
                if b.hi < a.lo {
                    j += 1;
                } else {
                    break;
                }
            }
            let Some(b) = wider.ranges.get(j) else {
                return false;
            };
            if a.lo < b.lo || a.hi > b.hi {
                return false;
            }
        }
        true
    }

    /// Exact number of invalid bit patterns available as niches (e.g. for `Option<T is PAT>`).
    pub fn niche_count(&self) -> u128 {
        // Remove one valid value from both counts first, so even 2^128 fits.
        let mut niches = u128::MAX >> (128 - self.bit_width);
        for (i, r) in self.ranges.iter().enumerate() {
            niches -= r.hi.abs_diff(r.lo);
            if i != 0 {
                niches -= 1;
            }
        }
        niches
    }

    /// Exact bridge to `#![blaze::arbitrary_ints]`: if this pattern type is a single contiguous
    /// power-of-two integer domain `0..=2^N-1` or `-2^(N-1)..=2^(N-1)-1`, returns
    /// `Some((signed, N))` (e.g. `0..=1073741823` → `Some((false, 30))` for `u30`).
    pub fn exact_arbitrary_int(&self) -> Option<(bool, u8)> {
        if self.ranges.len() != 1 {
            return None;
        }
        let r = *self.ranges.first()?;
        if r.lo == 0 && r.hi >= 1 {
            let span = r.hi.abs_diff(0).saturating_add(1);
            if span.is_power_of_two() {
                let bits = u8::try_from(span.trailing_zeros()).ok()?;
                if bits >= 1 && bits <= 127 {
                    return Some((false, bits));
                }
            }
        } else if r.lo < 0 && r.hi >= 0 {
            let neg_mag = r.lo.unsigned_abs();
            let pos_mag = r.hi.abs_diff(0).saturating_add(1);
            if neg_mag == pos_mag && neg_mag.is_power_of_two() {
                let bits = u8::try_from(neg_mag.trailing_zeros().saturating_add(1)).ok()?;
                if bits >= 1 && bits <= 128 {
                    return Some((true, bits));
                }
            }
        }
        None
    }

    /// Interval addition of two pattern types on the same base: `(T is A..=B) + (T is C..=D)`
    /// produces `T is (A+C)..=(B+D)` when guaranteed not to overflow `base`'s domain, replacing
    /// `Int<A, B>::add` with zero wrapper types.
    pub fn add_checked<'b>(
        &self,
        rhs: &IntPatTy<'_>,
        alloc: Alloc<'b>,
    ) -> Result<IntPatTy<'b>, PatTyError> {
        if self.base != rhs.base || self.bit_width != rhs.bit_width || self.signed != rhs.signed {
            return Err(PatTyError::OutOfBaseDomain { lo: 0, hi: 0 });
        }
        let (Some(a_lo), Some(a_hi)) = (self.min_value(), self.max_value()) else {
            return Err(PatTyError::EmptyPattern);
        };
        let (Some(b_lo), Some(b_hi)) = (rhs.min_value(), rhs.max_value()) else {
            return Err(PatTyError::EmptyPattern);
        };
        let (Some(lo), Some(hi)) = (a_lo.checked_add(b_lo), a_hi.checked_add(b_hi)) else {
            return Err(PatTyError::OutOfBaseDomain { lo: a_lo, hi: a_hi });
        };
        IntPatTy::from_ranges(self.base, self.bit_width, self.signed, &[IntInterval { lo, hi }], alloc)
    }

    /// Interns this integer pattern type directly into `cx.tys` as a first-class `ty::PAT` node
    /// (`TyKind::Pat(base, ranges)`).
    pub fn intern_into(&self, cx: &mut TyCx<'_>, scratch: Alloc<'_>) -> Ty {
        let mut args = guard(with alloc = scratch { Vec::<Arg>::with_capacity(self.ranges.len() * 2) }, scratch);
        with alloc = scratch {
            for r in self.ranges.iter() {
                let lo_bits = u128::from_ne_bytes(r.lo.to_ne_bytes());
                let hi_bits = u128::from_ne_bytes(r.hi.to_ne_bytes());
                args.0.push(cx.tys.const_value(self.base, lo_bits).arg());
                args.0.push(cx.tys.const_value(self.base, hi_bits).arg());
            }
        }
        let list = cx.tys.mk_list(&args.0);
        cx.tys.pat(self.base, list)
    }
}

/// Kind of mutation attempted through `&uniq (T is PAT)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VariantWriteKind {
    /// Mutating a field inside an active variant (`conn.socket = new_sock`): preserves the tag.
    FieldWrite,
    /// Overwriting or swapping the whole enum value (`*conn = other`): may violate `PAT`.
    WholeAssign,
}

/// Enum variant pattern type (`Conn is Conn::Open { .. } | Conn::Draining { .. }`), stored as an
/// inline bitset over up to 64 enum variants with the exact same layout as `base`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct VariantPatTy {
    base: Ty,
    total_variants: u8,
    allowed_mask: u64,
}

impl VariantPatTy {
    /// Constructs a variant pattern type from the allowed variant indices (`0..total_variants`).
    pub fn from_variants(base: Ty, total_variants: u8, variants: &[u8]) -> Result<Self, PatTyError> {
        if total_variants == 0 || total_variants > 64 {
            return Err(PatTyError::VariantOutOfBounds { variant: total_variants, total: 64 });
        }
        if variants.is_empty() {
            return Err(PatTyError::EmptyPattern);
        }
        let mut mask = 0u64;
        for &v in variants {
            if v >= total_variants {
                return Err(PatTyError::VariantOutOfBounds { variant: v, total: total_variants });
            }
            mask |= 1u64 << u32::from(v);
        }
        Ok(Self { base, total_variants, allowed_mask: mask })
    }

    /// Full enum (all `0..total_variants` permitted).
    pub fn full(base: Ty, total_variants: u8) -> Result<Self, PatTyError> {
        if total_variants == 0 || total_variants > 64 {
            return Err(PatTyError::VariantOutOfBounds { variant: total_variants, total: 64 });
        }
        let mask = if total_variants == 64 {
            u64::MAX
        } else {
            (1u64 << u32::from(total_variants)) - 1
        };
        Ok(Self { base, total_variants, allowed_mask: mask })
    }

    /// Base enum type.
    #[inline]
    pub const fn base(self) -> Ty {
        self.base
    }

    /// Number of variants allowed by this pattern type.
    #[inline]
    pub const fn active_count(self) -> u32 {
        self.allowed_mask.count_ones()
    }

    /// Returns `true` iff `variant` is permitted in this pattern type.
    #[inline]
    pub const fn allows_variant(self, variant: u8) -> bool {
        variant < self.total_variants
            && (self.allowed_mask & (1u64 << Cast::<u8, u32>::widen(variant))) != 0
    }

    /// Free subtyping check: `Conn is Open <: Conn is Open | Draining <: Conn`.
    #[inline]
    pub const fn is_subset_of(self, wider: VariantPatTy) -> bool {
        self.base.index() == wider.base.index()
            && self.total_variants == wider.total_variants
            && (self.allowed_mask & !wider.allowed_mask) == 0
    }

    /// If narrowed to a single variant (`Conn is Conn::Open { .. }`), returns its variant index,
    /// permitting direct field reads (`conn.socket`) with no `unreachable!()` or second `match`.
    #[inline]
    pub const fn sole_variant(self) -> Option<u8> {
        if self.allowed_mask.count_ones() == 1 {
            let tz = self.allowed_mask.trailing_zeros();
            if tz < 64 {
                // `tz < 64` fits cleanly in `u8`.
                let bits = tz.to_le_bytes();
                Some(bits[0])
            } else {
                None
            }
        } else {
            None
        }
    }

    /// Flow-sensitive narrowing: excludes `variant` after a `match` arm or `let else` handles it.
    /// Returns `None` when every variant has been covered (exhaustive!).
    pub fn narrow_exclude(self, variant: u8) -> Result<Option<VariantPatTy>, PatTyError> {
        if variant >= self.total_variants {
            return Err(PatTyError::VariantOutOfBounds { variant, total: self.total_variants });
        }
        let next_mask = self.allowed_mask & !(1u64 << u32::from(variant));
        if next_mask == 0 {
            Ok(None)
        } else {
            Ok(Some(VariantPatTy { base: self.base, total_variants: self.total_variants, allowed_mask: next_mask }))
        }
    }

    /// Checks a write through `&uniq (T is PAT)`: field writes are permitted; whole-value
    /// assignment/swap is rejected unless all variants of `base` are allowed.
    pub fn check_unique_write(self, kind: VariantWriteKind) -> Result<(), PatTyError> {
        match kind {
            VariantWriteKind::FieldWrite => Ok(()),
            VariantWriteKind::WholeAssign => {
                let full_mask = if self.total_variants == 64 {
                    u64::MAX
                } else {
                    (1u64 << u32::from(self.total_variants)) - 1
                };
                if self.allowed_mask == full_mask {
                    Ok(())
                } else {
                    Err(PatTyError::WholeWriteThroughUniqRef)
                }
            }
        }
    }
}

/// One canonical compile-time constant member of a [`ConstSetPatTy`] (e.g. a `SemVer` struct
/// value encoded by structural fields, a `&str` literal `"1.2.2"`, or a scalar).
///
/// Equality and ordering are defined purely on `bytes` (the canonical structural encoding of the
/// constant value), so two representations of the same value compare equal regardless of display
/// formatting; `label` is carried for diagnostics (`missing match arm: SemVer { 1, 2, 2 }`).
#[derive(Clone, Copy, Debug)]
pub struct ConstPatMember<'s> {
    bytes: &'s [u8],
    label: &'s str,
}

impl<'s> ConstPatMember<'s> {
    /// Constructs a member from its canonical structural byte encoding and diagnostic label.
    #[inline]
    pub const fn from_bytes(bytes: &'s [u8], label: &'s str) -> Self {
        Self { bytes, label }
    }

    /// Constructs a member for a string literal (`&str is in ["1.1.1", "1.2.2"]`).
    #[inline]
    pub const fn from_str(value: &'s str) -> Self {
        Self { bytes: value.as_bytes(), label: value }
    }

    /// Canonical structural byte representation of this constant value.
    #[inline]
    pub const fn bytes(self) -> &'s [u8] {
        self.bytes
    }

    /// Human-readable label for compiler diagnostics and missing-arm witnesses.
    #[inline]
    pub const fn label(self) -> &'s str {
        self.label
    }

    /// Deterministic 128-bit domain-separated digest of `self.bytes`, used when interning a
    /// [`ConstSetPatTy`] into `cx.tys` as `TyKind::Pat(base, list)`.
    pub const fn digest128(self) -> u128 {
        // Two independent FNV-1a 64-bit lanes mixed with SplitMix64 finalizers over length + bytes.
        let len = Cast::<usize, u64>::widen(self.bytes.len());
        let mut h1 = 0xcbf2_9ce4_8422_2325 ^ len;
        let mut h2 = 0xaf63_dc4c_8601_ec8c ^ len.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let mut i = 0usize;
        while i < self.bytes.len() {
            let b = Cast::<u8, u64>::widen(self.bytes[i]);
            h1 ^= b;
            h1 = h1.wrapping_mul(0x0000_0100_0000_01b3);
            h2 ^= b.wrapping_add(Cast::<usize, u64>::widen(i));
            h2 = h2.wrapping_mul(0x94d0_49bb_1331_11eb);
            i += 1;
        }
        h1 ^= h1 >> 30;
        h1 = h1.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        h1 ^= h1 >> 27;
        h1 = h1.wrapping_mul(0x94d0_49bb_1331_11eb);
        h1 ^= h1 >> 31;

        h2 ^= h2 >> 30;
        h2 = h2.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        h2 ^= h2 >> 27;
        h2 = h2.wrapping_mul(0x94d0_49bb_1331_11eb);
        h2 ^= h2 >> 31;

        (Cast::<u64, u128>::widen(h1) << 64) | Cast::<u64, u128>::widen(h2)
    }
}

impl PartialEq for ConstPatMember<'_> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.bytes == other.bytes
    }
}

impl Eq for ConstPatMember<'_> {}

impl PartialOrd for ConstPatMember<'_> {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ConstPatMember<'_> {
    #[inline]
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        self.bytes.cmp(other.bytes)
    }
}

impl core::hash::Hash for ConstPatMember<'_> {
    #[inline]
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.bytes.hash(state);
    }
}

/// Kind of mutation attempted through `&uniq (T is in CONST_SLICE)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ConstSetWriteKind {
    /// Mutating a single field (`v.major = 99`): forbidden because the modified struct may leave
    /// the finite allowed set.
    FieldWrite,
    /// Assigning or swapping an arbitrary `T` value: forbidden unless proven in the set.
    WholeAssign,
    /// Assigning a value already typed as a subset of `self` (`*v = known_version`).
    ProvenInSet,
}

/// Finite const value-set pattern type (`SemVer is in VERSIONS`, `&str is in ["1.1.1", "1.2.2"]`).
///
/// Stores a canonical, strictly sorted, deduplicated set of `StructuralPartialEq` compile-time
/// values with the exact same layout as `base`:
/// - Free subset subtyping: `(SemVer is in OLD_VERSIONS) <: (SemVer is in ALL_VERSIONS) <: SemVer`.
/// - Flow-sensitive exhaustiveness: `narrow_exclude` removes each handled `match` arm until
///   `Ok(None)` (exhaustive, no `_` arm required); `missing_members` names every uncovered value.
/// - Strict `&uniq` write guard: forbids both field writes and arbitrary whole-value overwrites
///   that could escape the finite set.
#[derive(Debug)]
pub struct ConstSetPatTy<'a, 's> {
    base: Ty,
    values: Vec<ConstPatMember<'s>>,
    alloc: Alloc<'a>,
}

impl Drop for ConstSetPatTy<'_, '_> {
    fn drop(&mut self) {
        with alloc = self.alloc { self.values.clear_and_free(); }
    }
}

impl<'a, 's> ConstSetPatTy<'a, 's> {
    /// Constructs a canonical finite const value-set pattern type over `base`.
    ///
    /// Refuses non-`StructuralPartialEq` base types (`PatTyError::NotStructuralEq`) and empty
    /// slices (`PatTyError::EmptyPattern`). Sorts and deduplicates members by canonical structural
    /// bytes so declaration order and duplicates do not change type identity.
    pub fn from_values(
        base: Ty,
        structural_eq: bool,
        raw: &[ConstPatMember<'s>],
        alloc: Alloc<'a>,
    ) -> Result<Self, PatTyError> {
        if !structural_eq {
            return Err(PatTyError::NotStructuralEq);
        }
        if raw.is_empty() {
            return Err(PatTyError::EmptyPattern);
        }
        let mut set = Self { base, alloc, values: with alloc = alloc { Vec::from_slice(raw) } };
        set.values.sort_unstable();
        set.values.dedup();
        Ok(set)
    }

    /// Base type (`SemVer`, `&str`, integer, tuple, ...).
    #[inline]
    pub const fn base(&self) -> Ty {
        self.base
    }

    /// Canonical sorted, deduplicated allowed values.
    #[inline]
    pub fn values(&self) -> &[ConstPatMember<'s>] {
        &self.values
    }

    /// Number of distinct allowed values in the set.
    #[inline]
    pub fn len(&self) -> usize {
        self.values.len()
    }

    /// Always `false` for a valid [`ConstSetPatTy`] (empty sets are refused on construction).
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    /// Returns `true` iff `member` is in this finite value set (`O(log n)` binary search).
    #[inline]
    pub fn contains(&self, member: &ConstPatMember<'_>) -> bool {
        self.values.binary_search_by(|m| m.bytes.cmp(member.bytes)).is_ok()
    }

    /// If narrowed to a single value, returns that sole value.
    #[inline]
    pub fn sole_value(&self) -> Option<ConstPatMember<'s>> {
        if self.values.len() == 1 { self.values.first().copied() } else { None }
    }

    /// Free subtyping check: `self <: wider` iff both share `base` and every value in `self` is
    /// present in `wider` (`(SemVer is in OLD) <: (SemVer is in ALL) <: SemVer`).
    pub fn is_subset_of(&self, wider: &ConstSetPatTy<'_, '_>) -> bool {
        if self.base != wider.base {
            return false;
        }
        let mut j = 0usize;
        for a in self.values.iter() {
            while let Some(b) = wider.values.get(j) {
                if b.bytes < a.bytes {
                    j += 1;
                } else {
                    break;
                }
            }
            match wider.values.get(j) {
                Some(b) if b.bytes == a.bytes => j += 1,
                Some(_) | None => return false,
            }
        }
        true
    }

    /// Flow-sensitive narrowing: excludes `handled` after a `match` arm or `let else` covers it.
    ///
    /// - Returns `Ok(None)` when the last remaining member has been covered (exhaustive `match`
    ///   with no `_` wildcard required).
    /// - Returns `Err(PatTyError::ValueNotInPattern)` if `handled` is not in `self` (unreachable
    ///   arm).
    pub fn narrow_exclude<'b>(
        &self,
        handled: &ConstPatMember<'_>,
        alloc: Alloc<'b>,
    ) -> Result<Option<ConstSetPatTy<'b, 's>>, PatTyError> {
        let Ok(idx) = self.values.binary_search_by(|m| m.bytes.cmp(handled.bytes)) else {
            return Err(PatTyError::ValueNotInPattern);
        };
        if self.values.len() == 1 {
            return Ok(None);
        }
        let mut rem = ConstSetPatTy {
            base: self.base,
            alloc,
            values: with alloc = alloc { Vec::with_capacity(self.values.len() - 1) },
        };
        with alloc = alloc {
            for (i, &m) in self.values.iter().enumerate() {
                if i != idx {
                    rem.values.push(m);
                }
            }
        }
        Ok(Some(rem))
    }

    /// Returns every member of `self` not covered by `covered`, in canonical order, for
    /// non-exhaustive `match` diagnostics (e.g. `missing match arm: SemVer { 1, 2, 2 }`).
    pub fn missing_members<'b>(
        &self,
        covered: &[ConstPatMember<'_>],
        alloc: Alloc<'b>,
    ) -> GuardedVec<'b, ConstPatMember<'s>> {
        let mut ordered = guard(with alloc = alloc { Vec::with_capacity(covered.len()) }, alloc);
        with alloc = alloc {
            for c in covered {
                ordered.0.push(c.bytes);
            }
        }
        ordered.0.sort_unstable();
        let mut missing = GuardedVec::new_in(alloc);
        for &m in self.values.iter() {
            if ordered.0.binary_search(&m.bytes).is_err() {
                missing.push(m);
            }
        }
        missing
    }

    /// Checks a write through `&uniq (T is in CONST_SLICE)`: only values proven to be in the set
    /// may be written; both field mutation and unrefined whole-value assignment are refused.
    pub const fn check_unique_write(&self, kind: ConstSetWriteKind) -> Result<(), PatTyError> {
        match kind {
            ConstSetWriteKind::ProvenInSet => Ok(()),
            ConstSetWriteKind::FieldWrite => Err(PatTyError::FieldWriteThroughConstSet),
            ConstSetWriteKind::WholeAssign => Err(PatTyError::WholeWriteThroughUniqRef),
        }
    }

    /// Interns this finite value-set pattern type directly into `cx.tys` as a first-class
    /// `ty::PAT` node with the same Never tag and sorted u128 digests as InferCtx.
    ///
    /// Because `self.values` is canonically sorted and deduplicated, two sets with the same
    /// members in different declaration orders intern to the exact same `Ty` id.
    pub fn intern_into(&self, cx: &mut TyCx<'_>, scratch: Alloc<'_>) -> Ty {
        let mut digests = guard(with alloc = scratch { Vec::with_capacity(self.values.len()) }, scratch);
        with alloc = scratch {
            for &m in self.values.iter() {
                digests.0.push(m.digest128());
            }
        }
        digests.0.sort_unstable();
        assert!(digests.0.windows(2).all(|w| w[0] != w[1]), "distinct pattern members share a digest");
        let mut args = guard(with alloc = scratch { Vec::with_capacity(digests.0.len() + 1) }, scratch);
        with alloc = scratch {
            args.0.push(Ty::NEVER.arg());
            for &digest in digests.0.iter() {
                args.0.push(cx.tys.const_value(IdxIntTy::U128.to_ty(), digest).arg());
            }
        }
        let list = cx.tys.mk_list(&args.0);
        cx.tys.pat(self.base, list)
    }
}

/// Symbolic container length binding (`soa.len`, `col_a.len`, `other_vec.len`).
///
/// Two containers or columns that carry the same canonical `SymLen` are statically known to have
/// identical runtime lengths within the current scope.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct SymLen(pub u32);

impl SymLen {
    /// Underlying symbolic length identifier.
    #[inline(always)]
    pub const fn id(self) -> u32 {
        self.0
    }
}

impl fmt::Display for SymLen {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "len#{}", self.0)
    }
}

/// Base integer type of a [`LenRefinedIdx`] (`u32 is 0..LEN`, `usize is 0..LEN`, `i32 is 0..LEN`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum IdxIntTy {
    Uint(UintTy),
    Int(IntTy),
}

impl IdxIntTy {
    pub const USIZE: Self = Self::Uint(UintTy::Usize);
    pub const U8: Self = Self::Uint(UintTy::U8);
    pub const U16: Self = Self::Uint(UintTy::U16);
    pub const U32: Self = Self::Uint(UintTy::U32);
    pub const U64: Self = Self::Uint(UintTy::U64);
    pub const U128: Self = Self::Uint(UintTy::U128);
    pub const ISIZE: Self = Self::Int(IntTy::Isize);
    pub const I8: Self = Self::Int(IntTy::I8);
    pub const I16: Self = Self::Int(IntTy::I16);
    pub const I32: Self = Self::Int(IntTy::I32);
    pub const I64: Self = Self::Int(IntTy::I64);
    pub const I128: Self = Self::Int(IntTy::I128);

    /// Converts this index base integer kind into its primitive [`Ty`].
    #[inline(always)]
    pub const fn to_ty(self) -> Ty {
        match self {
            Self::Uint(u) => Ty::uint(u),
            Self::Int(i) => Ty::int(i),
        }
    }

    /// Recovers the integer kind from a primitive integer [`Ty`], returning `None` for non-integers.
    #[inline]
    pub const fn from_ty(ty: Ty) -> Option<Self> {
        let idx = ty.index();
        if idx >= Ty::INT0 && idx < Ty::UINT0 {
            match IntTy::of_code(idx - Ty::INT0) {
                Some(i) => Some(Self::Int(i)),
                None => None,
            }
        } else if idx >= Ty::UINT0 && idx < Ty::FLOAT0 {
            match UintTy::of_code(idx - Ty::UINT0) {
                Some(u) => Some(Self::Uint(u)),
                None => None,
            }
        } else {
            None
        }
    }

    /// Returns `true` iff this integer kind is signed (`i8..i128` or `isize`).
    #[inline(always)]
    pub const fn is_signed(self) -> bool {
        matches!(self, Self::Int(_))
    }

    /// Bit width of this integer kind (`isize`/`usize` match the host pointer width).
    #[inline(always)]
    pub const fn bit_width(self) -> u8 {
        match self {
            Self::Uint(UintTy::U8) | Self::Int(IntTy::I8) => 8,
            Self::Uint(UintTy::U16) | Self::Int(IntTy::I16) => 16,
            Self::Uint(UintTy::U32) | Self::Int(IntTy::I32) => 32,
            Self::Uint(UintTy::U64) | Self::Int(IntTy::I64) => 64,
            Self::Uint(UintTy::U128) | Self::Int(IntTy::I128) => 128,
            Self::Uint(UintTy::Usize) | Self::Int(IntTy::Isize) => usize::BITS.to_le_bytes()[0],
        }
    }
}

impl From<UintTy> for IdxIntTy {
    #[inline(always)]
    fn from(u: UintTy) -> Self {
        Self::Uint(u)
    }
}

impl From<IntTy> for IdxIntTy {
    #[inline(always)]
    fn from(i: IntTy) -> Self {
        Self::Int(i)
    }
}

/// Symbolic length-refined index pattern type (`base is 0..bound`, e.g. `u32 is 0..soa.len`).
///
/// Carries the exact same runtime layout as `base` with zero wrapper overhead:
/// - [`proves_in_bounds`] proves that indexing any slice/column with symbolic length `target_len`
///   is statically in bounds (no runtime bounds check needed).
/// - [`widen_to_int`] freely forgets the refinement back to the underlying integer [`Ty`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct LenRefinedIdx {
    pub base: IdxIntTy,
    pub bound: SymLen,
}

/// Returns `true` iff `idx` (`base is 0..idx.bound`) statically proves an access into a
/// container/column of symbolic length `target_len` is strictly in bounds (`0 <= idx < target_len`).
#[inline(always)]
pub const fn proves_in_bounds(idx: &LenRefinedIdx, target_len: SymLen) -> bool {
    idx.bound.0 == target_len.0
}

/// Freely widens a [`LenRefinedIdx`] (`T is 0..LEN`) back to its underlying integer [`Ty`] (`T`).
#[inline(always)]
pub const fn widen_to_int(idx: &LenRefinedIdx) -> Ty {
    idx.base.to_ty()
}

impl LenRefinedIdx {
    /// Constructs `base is 0..bound`.
    #[inline(always)]
    pub const fn new(base: IdxIntTy, bound: SymLen) -> Self {
        Self { base, bound }
    }

    /// Constructs an unsigned length-refined index (`u32 is 0..bound`, `usize is 0..bound`, ...).
    #[inline(always)]
    pub const fn uint(base: UintTy, bound: SymLen) -> Self {
        Self { base: IdxIntTy::Uint(base), bound }
    }

    /// Constructs a signed non-negative length-refined index (`i32 is 0..bound`, ...).
    #[inline(always)]
    pub const fn int(base: IntTy, bound: SymLen) -> Self {
        Self { base: IdxIntTy::Int(base), bound }
    }

    /// Checks whether this index proves an access into `target_len` is strictly in bounds.
    #[inline(always)]
    pub const fn proves_in_bounds(&self, target_len: SymLen) -> bool {
        proves_in_bounds(self, target_len)
    }

    /// Freely widens `T is 0..LEN` back to its base integer type `T` (`Ty`).
    #[inline(always)]
    pub const fn widen_to_int(self) -> Ty {
        widen_to_int(&self)
    }

    /// Subtyping check between two length-refined indices: `self <: other` iff both share the same
    /// base integer type and symbolic length bound.
    #[inline(always)]
    pub const fn is_subtype_of(self, other: LenRefinedIdx) -> bool {
        self.base.to_ty().index() == other.base.to_ty().index() && self.bound.0 == other.bound.0
    }

    /// Interns `base is 0..bound` into `cx.tys` as a first-class `TyKind::Pat(base, [sym_len])`.
    ///
    /// Uses a 1-element list holding `ConstValue(Ty::U32, bound.0)` (scalar `u32`, matching
    /// `InferCtx::mk`'s scalar `ConstValue` invariant) so it never collides with concrete
    /// [`IntPatTy`] ranges (even length `>= 2`) or [`ConstSetPatTy`] sets (leading `Never` tag,
    /// length `>= 2`).
    pub fn intern_into(&self, cx: &mut TyCx<'_>) -> Ty {
        let sym_const = cx.tys.const_value(IdxIntTy::U32.to_ty(), u128::from(self.bound.0)).arg();
        let list = cx.tys.mk_list(&[sym_const]);
        cx.tys.pat(self.base.to_ty(), list)
    }

    /// Decodes a `TyKind::Pat(base, [ConstValue { ty: u32, bits }])` interned by
    /// [`Self::intern_into`] back into a [`LenRefinedIdx`].
    pub fn decode_from_ty(cx: &TyCx<'_>, ty: Ty) -> Option<Self> {
        let crate::tys::TyKind::Pat(base_ty, list) = cx.tys.ty_kind(ty) else {
            return None;
        };
        let base = IdxIntTy::from_ty(base_ty)?;
        let args = cx.tys.list(list);
        if args.len() != 1 {
            return None;
        }
        let ct = args[0].konst()?;
        let crate::tys::ConstKind::Value(ct_ty, bits) = cx.tys.const_kind(ct) else {
            return None;
        };
        if ct_ty != IdxIntTy::U32.to_ty() {
            return None;
        }
        let sym = u32::try_from(bits).ok()?;
        Some(Self { base, bound: SymLen(sym) })
    }
}

/// Errors produced when validating a [`SoaColumnLayout`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SoaLayoutError {
    /// A `Soa<T>` row must declare at least one column.
    EmptySoaLayout,
    /// Two columns in the same `Soa<T>` row shared the same field name.
    DuplicateColumn { index: u16 },
    /// Column count exceeded `u16::MAX`.
    TooManyColumns { count: usize },
}

impl fmt::Display for SoaLayoutError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            SoaLayoutError::EmptySoaLayout => {
                write!(f, "Soa<T> column layout must have at least one field")
            }
            SoaLayoutError::DuplicateColumn { index } => {
                write!(f, "duplicate column name in Soa<T> layout at field index {index}")
            }
            SoaLayoutError::TooManyColumns { count } => {
                write!(f, "Soa<T> layout has {count} columns, exceeding maximum {}", u16::MAX)
            }
        }
    }
}

/// One column of a [`SoaColumnLayout`], carrying its element type and the parent `Soa<T>`'s
/// shared [`SymLen`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SoaColumnField<'s> {
    pub name: &'s str,
    pub ordinal: u16,
    pub elem_ty: Ty,
    pub len: SymLen,
}

/// Compile-time column layout for `Soa<T>`, statically proving that every column shares the exact
/// same [`SymLen`] as the parent container.
///
/// Any [`LenRefinedIdx`] bound to `soa.len` (or to any sibling column's length) therefore proves
/// bounds-check elimination across **all** columns of `Soa<T>`.
#[derive(Debug)]
pub struct SoaColumnLayout<'a, 's> {
    row_ty: Ty,
    shared_len: SymLen,
    columns: Vec<SoaColumnField<'s>>,
    alloc: Alloc<'a>,
}

impl Drop for SoaColumnLayout<'_, '_> {
    fn drop(&mut self) {
        with alloc = self.alloc { self.columns.clear_and_free(); }
    }
}

impl<'a, 's> SoaColumnLayout<'a, 's> {
    /// Builds a `Soa<T>` column layout whose every column shares `shared_len`.
    pub fn new(
        row_ty: Ty,
        shared_len: SymLen,
        fields: &[(&'s str, Ty)],
        alloc: Alloc<'a>,
    ) -> Result<Self, SoaLayoutError> {
        if fields.is_empty() {
            return Err(SoaLayoutError::EmptySoaLayout);
        }
        if fields.len() > usize::from(u16::MAX) {
            return Err(SoaLayoutError::TooManyColumns { count: fields.len() });
        }
        let mut layout = Self {
            row_ty, shared_len, alloc,
            columns: with alloc = alloc { Vec::with_capacity(fields.len()) },
        };
        let mut names = GuardedVec::with_capacity_in(fields.len(), alloc);
        with alloc = alloc {
            for (&(name, elem_ty), ordinal) in fields.iter().zip(0u16..) {
                names.push((name, ordinal));
                layout.columns.push(SoaColumnField { name, ordinal, elem_ty, len: shared_len });
            }
        }
        names.sort_unstable();
        let duplicate = names.windows(2).filter(|w| w[0].0 == w[1].0).map(|w| w[1].1).min();
        if let Some(index) = duplicate {
            return Err(SoaLayoutError::DuplicateColumn { index });
        }
        Ok(layout)
    }

    /// Row struct type `T` of `Soa<T>`.
    #[inline(always)]
    pub const fn row_ty(&self) -> Ty {
        self.row_ty
    }

    /// The single [`SymLen`] shared by the `Soa<T>` container and every one of its columns.
    #[inline(always)]
    pub const fn shared_len(&self) -> SymLen {
        self.shared_len
    }

    /// All columns in declaration order.
    #[inline(always)]
    pub fn columns(&self) -> &[SoaColumnField<'s>] {
        &self.columns
    }

    /// Number of columns in this `Soa<T>` layout.
    #[inline(always)]
    pub fn column_count(&self) -> usize {
        self.columns.len()
    }

    /// Looks up a column descriptor by field name.
    #[inline]
    pub fn column(&self, name: &str) -> Option<SoaColumnField<'s>> {
        self.columns.iter().copied().find(|c| c.name == name)
    }

    /// Looks up a column descriptor by zero-based ordinal.
    #[inline]
    pub fn column_at(&self, ordinal: usize) -> Option<SoaColumnField<'s>> {
        self.columns.get(ordinal).copied()
    }

    /// Constructs the canonical [`LenRefinedIdx`] (`base is 0..self.shared_len`) for this `Soa<T>`.
    #[inline(always)]
    pub const fn index_ty(&self, base: IdxIntTy) -> LenRefinedIdx {
        LenRefinedIdx { base, bound: self.shared_len }
    }

    /// Proves whether `idx` is statically in bounds for column `column_name` of this `Soa<T>`.
    ///
    /// Returns `Some(field)` iff `column_name` exists in this layout AND
    /// [`proves_in_bounds(idx, field.len)`](proves_in_bounds) holds.
    #[inline]
    pub fn proves_column_access(
        &self,
        idx: &LenRefinedIdx,
        column_name: &str,
    ) -> Option<SoaColumnField<'s>> {
        let field = self.column(column_name)?;
        if proves_in_bounds(idx, field.len) { Some(field) } else { None }
    }

    /// Structural invariant check: every column in this layout carries `self.shared_len()`.
    #[inline]
    pub fn all_columns_share_len(&self) -> bool {
        self.columns.iter().all(|c| c.len == self.shared_len)
    }
}

// ============================================================================
// Flux POPL '25 Generic Associated Refinements (`Index` / `IndexMut`)
// ============================================================================

/// Indexing trait governed by an associated length refinement (`Index` vs `IndexMut`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IndexTraitKind {
    /// Shared indexing (`core::ops::Index<Idx>`).
    Index,
    /// Mutable indexing (`core::ops::IndexMut<Idx>`).
    IndexMut,
}

/// Collection family providing a `Self::len(receiver)` associated refinement interpretation.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ContainerKind {
    /// Dynamically sized slice `&[T]` / `&mut [T]`.
    Slice,
    /// Fixed-length array `[T; N]` with exact compile-time length `N`.
    Array { exact_len: u128 },
    /// Growable contiguous buffer `Vec<T>`.
    Vec,
    /// Structure-of-Arrays container `Soa<C>` whose columns all share one [`SymLen`].
    Soa,
}

/// Flux-style Generic Associated Refinement (POPL '25) binding a trait-level length
/// refinement `Self::len(receiver)` to a container's symbolic [`SymLen`] and optional
/// static lower/exact bounds.
///
/// Generalizes [`SymLen`] onto trait-level contracts (`Index` / `IndexMut` for slices, arrays,
/// `Vec`, and `Soa<C>`) with zero wrapper types and zero runtime layout overhead.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct AssocRefinement {
    /// Canonical trait `Def` declaring this associated refinement (e.g. `Index` / `IndexMut`).
    pub trait_def: Def,
    /// Receiver container type (`[T]`, `[T; N]`, `Vec<T>`, `Soa<C>`, ...).
    pub receiver_ty: Ty,
    /// Container family interpreting `Self::len(receiver)`.
    pub container: ContainerKind,
    /// Symbolic length token `Self::len(receiver)` in the current scope.
    pub sym_len: SymLen,
    /// Statically known inclusive lower bound on `Self::len(receiver)` (`0` when purely symbolic).
    pub known_min_len: u128,
    /// Optional exact compile-time length when `Self::len(receiver) == exact` is known.
    pub known_exact_len: Option<u128>,
}

impl AssocRefinement {
    /// Associated length refinement `Self::len` for a slice `[T]`.
    #[inline]
    pub const fn slice(trait_def: Def, receiver_ty: Ty, sym_len: SymLen) -> Self {
        Self {
            trait_def,
            receiver_ty,
            container: ContainerKind::Slice,
            sym_len,
            known_min_len: 0,
            known_exact_len: None,
        }
    }

    /// Associated length refinement `Self::len` for a fixed-size array `[T; exact_len]`.
    #[inline]
    pub const fn array(trait_def: Def, receiver_ty: Ty, sym_len: SymLen, exact_len: u128) -> Self {
        Self {
            trait_def,
            receiver_ty,
            container: ContainerKind::Array { exact_len },
            sym_len,
            known_min_len: exact_len,
            known_exact_len: Some(exact_len),
        }
    }

    /// Associated length refinement `Self::len` for a `Vec<T>`.
    #[inline]
    pub const fn vec(trait_def: Def, receiver_ty: Ty, sym_len: SymLen) -> Self {
        Self {
            trait_def,
            receiver_ty,
            container: ContainerKind::Vec,
            sym_len,
            known_min_len: 0,
            known_exact_len: None,
        }
    }

    /// Associated length refinement `Self::len` for a `Soa<C>` layout (shared by every column).
    #[inline]
    pub const fn soa(trait_def: Def, layout: &SoaColumnLayout<'_, '_>) -> Self {
        Self {
            trait_def,
            receiver_ty: layout.row_ty(),
            container: ContainerKind::Soa,
            sym_len: layout.shared_len(),
            known_min_len: 0,
            known_exact_len: None,
        }
    }

    /// Refines `known_min_len` monotonically (e.g. after `if v.len() >= k`).
    #[inline]
    pub const fn with_min_len(mut self, min_len: u128) -> Self {
        if min_len > self.known_min_len {
            self.known_min_len = min_len;
        }
        self
    }

    /// Refines `Self::len(receiver)` to an exact statically known length.
    #[inline]
    pub const fn with_exact_len(mut self, exact_len: u128) -> Self {
        // Preserve both bounds when successive exact facts disagree. Otherwise
        // a larger second length can incorrectly authorize an out-of-bounds index.
        if let Some(previous) = self.known_exact_len {
            if previous > self.known_min_len {
                self.known_min_len = previous;
            }
            if exact_len < previous {
                self.known_exact_len = Some(exact_len);
            }
        } else {
            self.known_exact_len = Some(exact_len);
        }
        if exact_len > self.known_min_len {
            self.known_min_len = exact_len;
        }
        self
    }

    // Public fields allow conflicting facts. Validate them at each proof boundary.
    const fn consistent_len(&self) -> bool {
        if let Some(exact) = self.known_exact_len {
            if self.known_min_len > exact {
                return false;
            }
        }
        match self.container {
            ContainerKind::Array { exact_len } => {
                matches!(self.known_exact_len, Some(n) if n == exact_len)
            }
            ContainerKind::Slice | ContainerKind::Vec | ContainerKind::Soa => true,
        }
    }

    /// Projects a `Soa<C>` associated refinement onto a column sharing the same [`SymLen`],
    /// returning `None` if `field.len != self.sym_len`.
    #[inline]
    pub const fn for_soa_column(&self, field: SoaColumnField<'_>) -> Option<Self> {
        if !matches!(self.container, ContainerKind::Soa) || field.len.0 != self.sym_len.0 || !self.consistent_len() {
            return None;
        }
        Some(Self {
            trait_def: self.trait_def,
            receiver_ty: field.elem_ty,
            container: ContainerKind::Slice,
            sym_len: field.len,
            known_min_len: self.known_min_len,
            known_exact_len: self.known_exact_len,
        })
    }
}

/// Loud, typed refusal when an index cannot be statically proven `< Self::len(receiver)`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum IndexBoundError {
    /// The receiver's minimum, exact or array lengths disagree.
    InconsistentLength,
    /// Index pattern type is empty (no valid integer values).
    EmptyIndexPattern,
    /// Index pattern permits negative values (`min_value < 0`), violating `0 <= idx`.
    NegativeIndex { min_value: i128 },
    /// Symbolic index bound `idx_len` does not match receiver's `Self::len` (`receiver_len`).
    SymbolicLenMismatch { idx_len: SymLen, receiver_len: SymLen },
    /// Static index upper bound `max_value` is not strictly less than `Self::len`'s known
    /// minimum length (`max_value >= known_min_len`).
    StaticUpperOutOfBounds { max_value: u128, known_min_len: u128 },
    /// Requested `Soa<C>` column does not exist or belongs to a different [`SymLen`].
    UnknownSoaColumn,
}

/// Static evidence class justifying a minted [`IndexBoundProof`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum BoundProofKind {
    /// Discharged by matching symbolic lengths (`idx: T is 0..LEN` with `Self::len == LEN`).
    SymbolicLenMatch,
    /// Discharged by static interval containment (`0 <= min <= idx <= max < known_min_len <= Self::len`).
    StaticRangeBelowMinLen { min_value: u128, max_value: u128, min_len: u128 },
}

/// Zero-overhead lowering payload derived from [`IndexBoundProof`] for emitting
/// `Op::Assume(0 <= idx && idx < len)` directly into LIR with zero wrapper types.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct AssumeBoundsHint {
    /// Widened runtime base integer type of the index (`u32`, `usize`, ...).
    pub index_ty: Ty,
    /// Symbolic length `Self::len(receiver)` of the indexed container/column.
    pub sym_len: SymLen,
    /// Optional statically proven inclusive upper bound on the index (`idx <= max`).
    pub known_max_idx: Option<u128>,
    /// Statically known inclusive lower bound on `Self::len(receiver)`.
    pub known_min_len: u128,
}

/// Unforgeable static proof token discharging `0 <= idx < Self::len(receiver)` for a trait
/// indexing operation (`Index` / `IndexMut`) with zero wrapper types.
///
/// Private fields ensure this token can ONLY be constructed by [`TraitIndexRefinement`] after
/// statically discharging the associated refinement obligation. Downstream LIR lowering consumes
/// [`IndexBoundProof::assume_bounds_hint`] to emit `Op::Assume(idx < len)` directly.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct IndexBoundProof {
    trait_kind: IndexTraitKind,
    trait_def: Def,
    receiver_ty: Ty,
    container: ContainerKind,
    output_ty: Ty,
    index_ty: Ty,
    sym_len: SymLen,
    known_min_len: u128,
    proof_kind: BoundProofKind,
}

impl IndexBoundProof {
    /// Whether this proof discharges `Index` or `IndexMut`.
    #[inline]
    pub const fn trait_kind(&self) -> IndexTraitKind {
        self.trait_kind
    }

    /// Trait `Def` whose associated refinement was discharged.
    #[inline]
    pub const fn trait_def(&self) -> Def {
        self.trait_def
    }

    /// Receiver container type.
    #[inline]
    pub const fn receiver_ty(&self) -> Ty {
        self.receiver_ty
    }

    /// Container family (`Slice`, `Array`, `Vec`, `Soa`).
    #[inline]
    pub const fn container(&self) -> ContainerKind {
        self.container
    }

    /// Indexed element/row type (`Self::Output`).
    #[inline]
    pub const fn output_ty(&self) -> Ty {
        self.output_ty
    }

    /// Widened runtime integer type of the index (zero wrapper type).
    #[inline]
    pub const fn index_ty(&self) -> Ty {
        self.index_ty
    }

    /// Symbolic length `Self::len(receiver)` discharged by this proof.
    #[inline]
    pub const fn sym_len(&self) -> SymLen {
        self.sym_len
    }

    /// Static evidence justifying this proof.
    #[inline]
    pub const fn proof_kind(&self) -> BoundProofKind {
        self.proof_kind
    }

    /// Extracts the direct LIR `Op::Assume(0 <= idx && idx < len)` hint for bounds-check elision.
    #[inline]
    pub const fn assume_bounds_hint(&self) -> AssumeBoundsHint {
        let known_max_idx = match self.proof_kind {
            BoundProofKind::SymbolicLenMatch => None,
            BoundProofKind::StaticRangeBelowMinLen { max_value, .. } => Some(max_value),
        };
        AssumeBoundsHint {
            index_ty: self.index_ty,
            sym_len: self.sym_len,
            known_max_idx,
            known_min_len: self.known_min_len,
        }
    }
}

/// Index refinement operand accepted by [`TraitIndexRefinement::discharge`].
#[derive(Clone, Copy)]
pub enum IndexRefinementArg<'r, 'a> {
    /// Symbolic length-refined index (`base is 0..LEN`).
    LenRefined(LenRefinedIdx),
    /// Concrete integer range pattern type (`base is lo..=hi`).
    IntPat(&'r IntPatTy<'a>),
}

/// Trait-level indexing refinement contract (`Index<Idx>` / `IndexMut<Idx>`) generalizing
/// [`SymLen`] across slices, arrays, `Vec<T>`, and `Soa<C>` (Flux POPL '25).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct TraitIndexRefinement {
    /// Shared `Index` or mutable `IndexMut`.
    pub kind: IndexTraitKind,
    /// Receiver's associated length refinement (`Self::len(receiver)`).
    pub receiver: AssocRefinement,
    /// Element or row output type (`Self::Output`).
    pub output_ty: Ty,
}

impl TraitIndexRefinement {
    /// Builds a shared `Index` refinement contract for `receiver` returning `output_ty`.
    #[inline]
    pub const fn index(receiver: AssocRefinement, output_ty: Ty) -> Self {
        Self { kind: IndexTraitKind::Index, receiver, output_ty }
    }

    /// Builds a mutable `IndexMut` refinement contract for `receiver` returning `output_ty`.
    #[inline]
    pub const fn index_mut(receiver: AssocRefinement, output_ty: Ty) -> Self {
        Self { kind: IndexTraitKind::IndexMut, receiver, output_ty }
    }

    /// Switches this contract to mutable `IndexMut` while preserving the receiver refinement.
    #[inline]
    pub const fn as_index_mut(mut self) -> Self {
        self.kind = IndexTraitKind::IndexMut;
        self
    }

    /// Discharges `0 <= idx < Self::len(receiver)` against either a [`LenRefinedIdx`] or an
    /// [`IntPatTy`], returning an unforgeable [`IndexBoundProof`] for LIR `Op::Assume` lowering.
    pub fn discharge(
        &self,
        idx: IndexRefinementArg<'_, '_>,
    ) -> Result<IndexBoundProof, IndexBoundError> {
        match idx {
            IndexRefinementArg::LenRefined(ref r) => self.discharge_len_refined(r),
            IndexRefinementArg::IntPat(p) => self.discharge_int_pat(p),
        }
    }

    /// Statically discharges `0 <= idx < Self::len(receiver)` from a symbolic [`LenRefinedIdx`]
    /// (`base is 0..idx.bound`), proving `idx.bound == Self::len(receiver)`.
    pub const fn discharge_len_refined(
        &self,
        idx: &LenRefinedIdx,
    ) -> Result<IndexBoundProof, IndexBoundError> {
        if !self.receiver.consistent_len() {
            return Err(IndexBoundError::InconsistentLength);
        }
        if idx.bound.0 != self.receiver.sym_len.0 {
            return Err(IndexBoundError::SymbolicLenMismatch {
                idx_len: idx.bound,
                receiver_len: self.receiver.sym_len,
            });
        }
        Ok(IndexBoundProof {
            trait_kind: self.kind,
            trait_def: self.receiver.trait_def,
            receiver_ty: self.receiver.receiver_ty,
            container: self.receiver.container,
            output_ty: self.output_ty,
            index_ty: idx.widen_to_int(),
            sym_len: self.receiver.sym_len,
            known_min_len: self.receiver.known_min_len,
            proof_kind: BoundProofKind::SymbolicLenMatch,
        })
    }

    /// Statically discharges `0 <= idx < Self::len(receiver)` from an [`IntPatTy`]
    /// (`base is lo..=hi`), verifying `0 <= min(idx)` and `max(idx) < Self::len(receiver)`
    /// via `receiver.known_min_len`.
    pub fn discharge_int_pat(&self, idx: &IntPatTy<'_>) -> Result<IndexBoundProof, IndexBoundError> {
        if !self.receiver.consistent_len() {
            return Err(IndexBoundError::InconsistentLength);
        }
        let (Some(min_val), Some(max_val)) = (idx.min_value(), idx.max_value()) else {
            return Err(IndexBoundError::EmptyIndexPattern);
        };
        if min_val < 0 {
            return Err(IndexBoundError::NegativeIndex { min_value: min_val });
        }
        let min_u = min_val.unsigned_abs();
        let max_u = max_val.unsigned_abs();
        if max_u >= self.receiver.known_min_len {
            return Err(IndexBoundError::StaticUpperOutOfBounds {
                max_value: max_u,
                known_min_len: self.receiver.known_min_len,
            });
        }
        Ok(IndexBoundProof {
            trait_kind: self.kind,
            trait_def: self.receiver.trait_def,
            receiver_ty: self.receiver.receiver_ty,
            container: self.receiver.container,
            output_ty: self.output_ty,
            index_ty: idx.base(),
            sym_len: self.receiver.sym_len,
            known_min_len: self.receiver.known_min_len,
            proof_kind: BoundProofKind::StaticRangeBelowMinLen {
                min_value: min_u,
                max_value: max_u,
                min_len: self.receiver.known_min_len,
            },
        })
    }

    fn column_contract(
        &self,
        layout: &SoaColumnLayout<'_, '_>,
        column_name: &str,
    ) -> Result<Self, IndexBoundError> {
        if !self.receiver.consistent_len() {
            return Err(IndexBoundError::InconsistentLength);
        }
        if self.receiver.receiver_ty != layout.row_ty() {
            return Err(IndexBoundError::UnknownSoaColumn);
        }
        let field = layout.column(column_name).ok_or(IndexBoundError::UnknownSoaColumn)?;
        let receiver = self.receiver.for_soa_column(field).ok_or(IndexBoundError::UnknownSoaColumn)?;
        Ok(Self { kind: self.kind, receiver, output_ty: field.elem_ty })
    }

    /// Discharges a `Soa<C>` column indexing operation (`soa.col[idx]`) from a symbolic
    /// [`LenRefinedIdx`], binding the proof's `output_ty` to the column's element type.
    pub fn discharge_soa_column(
        &self,
        layout: &SoaColumnLayout<'_, '_>,
        column_name: &str,
        idx: &LenRefinedIdx,
    ) -> Result<IndexBoundProof, IndexBoundError> {
        self.column_contract(layout, column_name)?.discharge_len_refined(idx)
    }

    /// Discharges a `Soa<C>` column indexing operation (`soa.col[idx]`) from a concrete
    /// [`IntPatTy`] against the `Soa`'s statically known minimum length.
    pub fn discharge_soa_column_int_pat(
        &self,
        layout: &SoaColumnLayout<'_, '_>,
        column_name: &str,
        idx: &IntPatTy<'_>,
    ) -> Result<IndexBoundProof, IndexBoundError> {
        self.column_contract(layout, column_name)?.discharge_int_pat(idx)
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;

    use super::{
        AssocRefinement, BoundProofKind, ConstPatMember, ConstSetPatTy, ConstSetWriteKind,
        ContainerKind, IdxIntTy, IndexBoundError, IndexBoundProof, IndexRefinementArg, IndexTraitKind,
        IntInterval, IntPatTy, LenRefinedIdx, PatTyError, SoaColumnLayout, SoaLayoutError, SymLen,
        TraitIndexRefinement, VariantPatTy, VariantWriteKind, domain_bounds, proves_in_bounds, widen_to_int,
    };
    use crate::cx::TyCx;
    use crate::ids::{Def, IntTy, List, Ty, UintTy};
    use crate::tys::TyKind;
    use core::fmt;

    impl fmt::Debug for IndexTraitKind {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match self {
                Self::Index => f.write_str("Index"),
                Self::IndexMut => f.write_str("IndexMut"),
            }
        }
    }

    impl fmt::Debug for ContainerKind {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match self {
                Self::Slice => f.write_str("Slice"),
                Self::Array { exact_len } => write!(f, "Array({exact_len})"),
                Self::Vec => f.write_str("Vec"),
                Self::Soa => f.write_str("Soa"),
            }
        }
    }

    impl fmt::Debug for IndexBoundError {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match self {
                Self::InconsistentLength => f.write_str("InconsistentLength"),
                Self::EmptyIndexPattern => f.write_str("EmptyIndexPattern"),
                Self::NegativeIndex { min_value } => write!(f, "NegativeIndex({min_value})"),
                Self::SymbolicLenMismatch { idx_len, receiver_len } => {
                    write!(f, "SymbolicLenMismatch({idx_len}, {receiver_len})")
                }
                Self::StaticUpperOutOfBounds { max_value, known_min_len } => {
                    write!(f, "StaticUpperOutOfBounds({max_value}, {known_min_len})")
                }
                Self::UnknownSoaColumn => f.write_str("UnknownSoaColumn"),
            }
        }
    }

    impl fmt::Debug for BoundProofKind {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match self {
                Self::SymbolicLenMatch => f.write_str("SymbolicLenMatch"),
                Self::StaticRangeBelowMinLen { min_value, max_value, min_len } => {
                    write!(f, "StaticRangeBelowMinLen({min_value}..={max_value} < {min_len})")
                }
            }
        }
    }

    impl fmt::Debug for IndexBoundProof {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(f, "IndexBoundProof({:?}, {:?})", self.trait_kind, self.container)
        }
    }

    #[test]
    fn pattern_buffers_release_on_success_and_duplicate_column() -> Result<(), PatTyError> {
        let counting = blaze_own::testing::Counting::new(heap().alloc());
        let erased = blaze_own::Erased::new(&counting);
        let alloc = erased.handle();
        let base = IdxIntTy::U8.to_ty();
        let intervals = [
            IntInterval { lo: 8, hi: 10 },
            IntInterval { lo: 1, hi: 3 },
            IntInterval { lo: 2, hi: 5 },
            IntInterval { lo: 11, hi: 11 },
        ];
        {
            let pattern = IntPatTy::from_ranges(base, 8, false, &intervals, alloc)?;
            assert_eq!(pattern.ranges(), &[IntInterval { lo: 1, hi: 5 }, IntInterval { lo: 8, hi: 11 }]);
            let member = ConstPatMember::from_str("x");
            let set = ConstSetPatTy::from_values(Ty::STR, true, &[member, member], alloc)?;
            assert_eq!(set.missing_members(&[], alloc).as_slice(), &[member]);
        }
        counting.assert_empty();
        assert_eq!(
            SoaColumnLayout::new(base, SymLen(1), &[("x", base), ("x", base)], alloc).err(),
            Some(SoaLayoutError::DuplicateColumn { index: 1 })
        );
        counting.assert_empty();
        Ok(())
    }

    #[test]
    fn integer_patterns_validate_base_and_count_full_width_niches() -> Result<(), PatTyError> {
        let h = heap();
        let a = h.alloc();
        let zero = [IntInterval { lo: 0, hi: 0 }];
        assert!(IntPatTy::from_ranges(Ty::BOOL, 8, false, &zero, a).is_err());
        assert!(IntPatTy::from_ranges(IdxIntTy::U8.to_ty(), 16, false, &zero, a).is_err());
        assert!(IntPatTy::from_ranges(IdxIntTy::I8.to_ty(), 8, false, &zero, a).is_err());
        let i = IdxIntTy::I128.to_ty();
        let u = IdxIntTy::U128.to_ty();
        assert_eq!(IntPatTy::from_ranges(u, 128, false, &zero, a)?.niche_count(), u128::MAX);
        let all = domain_bounds(128, true)?;
        assert_eq!(IntPatTy::from_ranges(i, 128, true, &[all], a)?.niche_count(), 0);
        let split = [IntInterval { lo: i128::MIN, hi: -1 }, IntInterval { lo: 1, hi: i128::MAX }];
        let pat = IntPatTy::from_ranges(i, 128, true, &split, a)?;
        assert_eq!(pat.niche_count(), 1);
        assert!(!pat.contains_value(0));
        assert!(pat.contains_value(i128::MIN) && pat.contains_value(i128::MAX));
        assert!(pat.add_checked(&pat, a).is_err());
        Ok(())
    }

    #[test]
    fn const_sets_cannot_alias_integer_ranges() -> Result<(), PatTyError> {
        let h = heap();
        let a = h.alloc();
        let mut cx = TyCx::new_in(a);
        let base = IdxIntTy::I128.to_ty();
        let members = [ConstPatMember::from_str("a"), ConstPatMember::from_str("b")];
        let set = ConstSetPatTy::from_values(base, true, &members, a)?;
        let ty = set.intern_into(&mut cx, a);
        let TyKind::Pat(_, list) = cx.tys.ty_kind(ty) else { panic!("expected pattern") };
        let args = cx.tys.list(list);
        assert_eq!(args.len(), 3);
        assert_eq!(args[0], Ty::NEVER.arg());
        assert_eq!(set.missing_members(&[members[1], members[1]], a).as_slice(), &members[..1]);
        Ok(())
    }

    #[test]
    fn contradictory_lengths_and_foreign_rows_cannot_prove_bounds() -> Result<(), SoaLayoutError> {
        let h = heap();
        let a = h.alloc();
        let mut cx = TyCx::new_in(a);
        let elem = IdxIntTy::U8.to_ty();
        let len = SymLen(1);
        let symbolic = LenRefinedIdx::new(IdxIntTy::U8, len);
        let Ok(idx) = IntPatTy::from_ranges(elem, 8, false, &[IntInterval { lo: 1, hi: 1 }], a) else {
            panic!("singleton u8 index must be valid");
        };
        let array = AssocRefinement::array(Def(1), cx.tys.array_n(elem, 1), len, 1);
        for invalid in [array.with_min_len(2), array.with_exact_len(2)] {
            let contract = TraitIndexRefinement::index(invalid, elem);
            assert_eq!(contract.discharge_int_pat(&idx), Err(IndexBoundError::InconsistentLength));
            assert_eq!(contract.discharge_len_refined(&symbolic), Err(IndexBoundError::InconsistentLength));
        }
        let row = cx.tys.adt(Def(2), List::EMPTY);
        let other = cx.tys.adt(Def(3), List::EMPTY);
        let layout = SoaColumnLayout::new(row, len, &[("x", elem)], a)?;
        let foreign = SoaColumnLayout::new(other, len, &[("x", elem)], a)?;
        let soa = AssocRefinement::soa(Def(1), &layout).with_min_len(2);
        for (first, second) in [(1, 2), (2, 1)] {
            let facts = AssocRefinement::soa(Def(1), &layout)
                .with_exact_len(first)
                .with_exact_len(second);
            let invalid = TraitIndexRefinement::index(facts, row);
            assert_eq!(invalid.discharge_int_pat(&idx), Err(IndexBoundError::InconsistentLength));
            assert_eq!(
                invalid.discharge_soa_column(&layout, "x", &symbolic),
                Err(IndexBoundError::InconsistentLength)
            );
        }
        let contract = TraitIndexRefinement::index(soa, row);
        assert!(contract.discharge_soa_column(&foreign, "x", &symbolic).is_err());
        assert!(contract.discharge_soa_column_int_pat(&foreign, "x", &idx).is_err());
        assert!(array.for_soa_column(layout.columns()[0]).is_none());
        assert_eq!(
            SoaColumnLayout::new(row, len, &[("z", elem), ("z", elem), ("a", elem), ("a", elem)], a).err(),
            Some(SoaLayoutError::DuplicateColumn { index: 1 })
        );
        Ok(())
    }

    #[test]
    fn int_pattern_type_replaces_int_wrapper_with_niche_and_interval_math() -> Result<(), PatTyError> {
        let h = heap();
        let a = h.alloc();
        let mut cx = TyCx::new_in(a);
        let u8_ty = Ty::uint(UintTy::U8);
        let i32_ty = Ty::int(IntTy::I32);

        // Coalesces adjacent/overlapping ranges: `0..=50 | 51..=100` -> `0..=100`.
        let p = IntPatTy::from_ranges(
            u8_ty,
            8,
            false,
            &[IntInterval { lo: 51, hi: 100 }, IntInterval { lo: 0, hi: 50 }],
            a,
        )?;
        assert_eq!(p.ranges(), &[IntInterval { lo: 0, hi: 100 }]);
        assert_eq!(p.niche_count(), 155); // 256 - 101 -> Option<u8 is 0..=100> = 1 byte!

        // Subtyping: `u8 is 10..=20 <: u8 is 0..=100` (free widening!).
        let sub = IntPatTy::from_ranges(u8_ty, 8, false, &[IntInterval { lo: 10, hi: 20 }], a)?;
        assert!(sub.is_subset_of(&p));
        assert!(!p.is_subset_of(&sub));

        // Exact bridge to `#![blaze::arbitrary_ints]`: `0..=1073741823` is `u30`!
        let u30_range = IntPatTy::from_ranges(
            i32_ty,
            32,
            true,
            &[IntInterval { lo: 0, hi: (1i128 << 30) - 1 }],
            a,
        )?;
        assert_eq!(u30_range.exact_arbitrary_int(), Some((false, 30)));

        // Interval addition replaces `Int<A, B>::add`: `(i32 is 0..=10) + (i32 is 0..=20)` = `i32 is 0..=30`.
        let r1 = IntPatTy::from_ranges(i32_ty, 32, true, &[IntInterval { lo: 0, hi: 10 }], a)?;
        let r2 = IntPatTy::from_ranges(i32_ty, 32, true, &[IntInterval { lo: 0, hi: 20 }], a)?;
        let sum = r1.add_checked(&r2, a)?;
        assert_eq!(sum.ranges(), &[IntInterval { lo: 0, hi: 30 }]);

        // Overflowing interval addition is refused!
        let big = IntPatTy::from_ranges(i32_ty, 32, true, &[IntInterval { lo: 0, hi: i128::from(i32::MAX) }], a)?;
        assert!(matches!(big.add_checked(&r1, a), Err(PatTyError::OutOfBaseDomain { .. })));

        // Interns cleanly into first-class `TyKind::Pat(base, ranges)`.
        let interned = sum.intern_into(&mut cx, a);
        assert!(matches!(cx.tys.ty_kind(interned), TyKind::Pat(base, _) if base == i32_ty));
        Ok(())
    }

    #[test]
    fn variant_pattern_type_narrowing_sole_field_access_and_uniq_guard() -> Result<(), PatTyError> {
        let h = heap();
        let a = h.alloc();
        let mut cx = TyCx::new_in(a);
        let conn = cx.tys.adt(Def(42), List::EMPTY);

        // Conn has 3 variants: 0=Closed, 1=Open, 2=Draining.
        let full = VariantPatTy::full(conn, 3)?;
        let open_or_drain = VariantPatTy::from_variants(conn, 3, &[1, 2])?;
        let open_only = VariantPatTy::from_variants(conn, 3, &[1])?;

        assert!(open_only.is_subset_of(open_or_drain));
        assert!(open_or_drain.is_subset_of(full));
        assert!(!full.is_subset_of(open_or_drain));

        // Direct field read unlocked when narrowed to one variant!
        assert_eq!(open_or_drain.sole_variant(), None);
        assert_eq!(open_only.sole_variant(), Some(1));

        // Flow-sensitive exclusion: handle Draining (2) -> leaves sole Open (1) -> handle Open -> exhaustive (None)!
        assert_eq!(open_or_drain.narrow_exclude(2)?, Some(open_only));
        assert_eq!(open_only.narrow_exclude(1)?, None);

        // `&uniq (Conn is Open)`: field write ok, whole-value overwrite forbidden!
        assert!(open_only.check_unique_write(VariantWriteKind::FieldWrite).is_ok());
        assert_eq!(
            open_only.check_unique_write(VariantWriteKind::WholeAssign),
            Err(PatTyError::WholeWriteThroughUniqRef)
        );
        assert!(full.check_unique_write(VariantWriteKind::WholeAssign).is_ok());
        Ok(())
    }

    #[test]
    fn const_set_pattern_type_semver_and_str_canonical_subtyping_narrowing_and_guards() -> Result<(), PatTyError> {
        let h = heap();
        let a = h.alloc();
        let mut cx = TyCx::new_in(a);
        let semver = cx.tys.adt(Def(77), List::EMPTY);
        let other_adt = cx.tys.adt(Def(78), List::EMPTY);
        let str_ref = cx.tys.reference(crate::ids::Region::STATIC, Ty::STR, crate::ids::Mutability::Not);

        // Canonical structural bytes for `SemVer { major: u16, minor: u16, patch: u16 }`.
        let encode_semver = |major: u16, minor: u16, patch: u16| -> [u8; 6] {
            let mut buf = [0u8; 6];
            buf[0..2].copy_from_slice(&major.to_le_bytes());
            buf[2..4].copy_from_slice(&minor.to_le_bytes());
            buf[4..6].copy_from_slice(&patch.to_le_bytes());
            buf
        };
        let b_111 = encode_semver(1, 1, 1);
        let b_122 = encode_semver(1, 2, 2);
        let b_345 = encode_semver(3, 4, 5);
        let b_999 = encode_semver(9, 9, 9);

        let v111 = ConstPatMember::from_bytes(&b_111, "SemVer { 1, 1, 1 }");
        let v122 = ConstPatMember::from_bytes(&b_122, "SemVer { 1, 2, 2 }");
        let v345 = ConstPatMember::from_bytes(&b_345, "SemVer { 3, 4, 5 }");
        let v999 = ConstPatMember::from_bytes(&b_999, "SemVer { 9, 9, 9 }");

        // Canonical sorting & deduplication: different input orders + duplicates produce
        // identical `values()` and identical interned `Ty`.
        let all_a = ConstSetPatTy::from_values(semver, true, &[v345, v111, v122, v111], a)?;
        let all_b = ConstSetPatTy::from_values(semver, true, &[v122, v345, v345, v111], a)?;
        assert_eq!(all_a.base(), semver);
        assert_eq!(all_a.len(), 3);
        assert!(!all_a.is_empty());
        assert_eq!(all_a.values(), &[v111, v122, v345]);
        assert_eq!(all_a.values(), all_b.values());
        assert!(all_a.contains(&v111));
        assert!(all_a.contains(&v122));
        assert!(all_a.contains(&v345));
        assert!(!all_a.contains(&v999));

        let ty_a = all_a.intern_into(&mut cx, a);
        let ty_b = all_b.intern_into(&mut cx, a);
        assert_eq!(ty_a, ty_b);
        assert!(matches!(cx.tys.ty_kind(ty_a), TyKind::Pat(base, _) if base == semver));

        // `&str` literals (`&str is in ["1.1.1", "1.2.2", "3.4.5"]`).
        let s111 = ConstPatMember::from_str("1.1.1");
        let s122 = ConstPatMember::from_str("1.2.2");
        let s345 = ConstPatMember::from_str("3.4.5");
        let s_set_1 = ConstSetPatTy::from_values(str_ref, true, &[s345, s111, s122], a)?;
        let s_set_2 = ConstSetPatTy::from_values(str_ref, true, &[s111, s122, s345, s122], a)?;
        assert_eq!(s_set_1.values(), &[s111, s122, s345]);
        assert_eq!(s_set_1.intern_into(&mut cx, a), s_set_2.intern_into(&mut cx, a));
        assert_eq!(s_set_1.values()[0].label(), "1.1.1");

        // Free subset subtyping: `OLD <: ALL`, `!ALL <: OLD`, different base rejected.
        let old = ConstSetPatTy::from_values(semver, true, &[v111, v122], a)?;
        let other_base = ConstSetPatTy::from_values(other_adt, true, &[v111, v122], a)?;
        assert!(old.is_subset_of(&all_a));
        assert!(all_a.is_subset_of(&all_b));
        assert!(!all_a.is_subset_of(&old));
        assert!(!other_base.is_subset_of(&all_a));
        assert!(!old.is_subset_of(&other_base));

        // Flow-sensitive narrowing: exclude arms down to `sole_value()` then `Ok(None)` (exhaustive).
        assert_eq!(all_a.sole_value(), None);
        let Some(rem1) = all_a.narrow_exclude(&v111, a)? else { panic!("2 versions remain") };
        assert_eq!(rem1.len(), 2);
        assert_eq!(rem1.sole_value(), None);
        let Some(rem2) = rem1.narrow_exclude(&v345, a)? else { panic!("1 version remains") };
        assert_eq!(rem2.sole_value(), Some(v122));
        assert!(rem2.narrow_exclude(&v122, a)?.is_none());

        // Impossible arm (`v999` not in set, or already-handled `v111`) -> `ValueNotInPattern`.
        assert_eq!(all_a.narrow_exclude(&v999, a).err(), Some(PatTyError::ValueNotInPattern));
        assert_eq!(rem1.narrow_exclude(&v111, a).err(), Some(PatTyError::ValueNotInPattern));

        // Missing-member witnesses name uncovered versions in canonical order.
        let missing = all_a.missing_members(&[v111], a);
        assert_eq!(missing.as_slice(), &[v122, v345]);
        assert_eq!(missing[0].label(), "SemVer { 1, 2, 2 }");
        assert_eq!(missing[1].label(), "SemVer { 3, 4, 5 }");
        assert!(all_a.missing_members(&[v345, v111, v122], a).is_empty());

        // `&uniq (SemVer is in VERSIONS)` write guards.
        assert_eq!(all_a.check_unique_write(ConstSetWriteKind::ProvenInSet), Ok(()));
        assert_eq!(
            all_a.check_unique_write(ConstSetWriteKind::FieldWrite),
            Err(PatTyError::FieldWriteThroughConstSet)
        );
        assert_eq!(
            all_a.check_unique_write(ConstSetWriteKind::WholeAssign),
            Err(PatTyError::WholeWriteThroughUniqRef)
        );

        // Refusals: non-`StructuralPartialEq` base and empty slice.
        assert_eq!(
            ConstSetPatTy::from_values(semver, false, &[v111], a).err(),
            Some(PatTyError::NotStructuralEq)
        );
        assert_eq!(
            ConstSetPatTy::from_values(semver, true, &[], a).err(),
            Some(PatTyError::EmptyPattern)
        );
        Ok(())
    }

    #[test]
    fn len_refined_idx_proves_cross_column_soa_bounds_and_refuses_other_vec() {
        let h = heap();
        let a = h.alloc();
        let mut cx = TyCx::new_in(a);
        let dom_row = cx.tys.adt(Def(101), List::EMPTY);
        let u32_ty = Ty::uint(UintTy::U32);
        let u64_ty = Ty::uint(UintTy::U64);
        let i32_ty = Ty::int(IntTy::I32);

        let soa_len = SymLen(1);
        let other_vec_len = SymLen(2);

        let layout = match SoaColumnLayout::new(
            dom_row,
            soa_len,
            &[("col_a", u32_ty), ("col_b", u64_ty), ("idom", u32_ty)],
            a,
        ) {
            Ok(l) => l,
            Err(err) => panic!("valid SoaColumnLayout must succeed: {err}"),
        };

        assert_eq!(layout.row_ty(), dom_row);
        assert_eq!(layout.shared_len(), soa_len);
        assert_eq!(layout.column_count(), 3);
        assert!(layout.all_columns_share_len());

        let Some(col_a) = layout.column("col_a") else {
            panic!("col_a must exist");
        };
        let Some(col_b) = layout.column("col_b") else {
            panic!("col_b must exist");
        };
        assert_eq!(col_a.len, soa_len);
        assert_eq!(col_b.len, soa_len);
        assert_eq!(col_a.len, col_b.len);
        assert_eq!(layout.column_at(1), Some(col_b));
        assert_eq!(layout.column("missing"), None);

        // `idx: u32 is 0..soa.len` proves BOTH `soa.col_a[idx]` and `soa.col_b[idx]` in bounds.
        let idx = layout.index_ty(IdxIntTy::U32);
        assert!(proves_in_bounds(&idx, col_a.len));
        assert!(proves_in_bounds(&idx, col_b.len));
        assert!(idx.proves_in_bounds(soa_len));
        assert_eq!(layout.proves_column_access(&idx, "col_a"), Some(col_a));
        assert_eq!(layout.proves_column_access(&idx, "col_b"), Some(col_b));
        assert_eq!(layout.proves_column_access(&idx, "nonexistent"), None);

        // `other_vec.len != soa.len`: refused for both `proves_in_bounds` and `proves_column_access`.
        assert!(!proves_in_bounds(&idx, other_vec_len));
        let other_idx = LenRefinedIdx::uint(UintTy::U32, other_vec_len);
        assert!(!proves_in_bounds(&other_idx, col_a.len));
        assert_eq!(layout.proves_column_access(&other_idx, "col_a"), None);
        assert_eq!(layout.proves_column_access(&other_idx, "col_b"), None);

        // Free widening back to base integer `Ty` (`u32` / `i32`).
        assert_eq!(idx.widen_to_int(), u32_ty);
        assert_eq!(widen_to_int(&idx), u32_ty);
        let signed_idx = LenRefinedIdx::int(IntTy::I32, soa_len);
        assert_eq!(signed_idx.widen_to_int(), i32_ty);
        assert_eq!(IdxIntTy::from_ty(u32_ty), Some(IdxIntTy::U32));
        assert_eq!(IdxIntTy::from_ty(i32_ty), Some(IdxIntTy::I32));
        assert_eq!(IdxIntTy::from_ty(Ty::BOOL), None);
        assert!(!IdxIntTy::U32.is_signed());
        assert!(IdxIntTy::I32.is_signed());

        // Subtyping and deterministic interning into `TyKind::Pat`.
        assert!(idx.is_subtype_of(LenRefinedIdx::uint(UintTy::U32, soa_len)));
        assert!(!idx.is_subtype_of(other_idx));
        assert!(!idx.is_subtype_of(signed_idx));

        let ty_soa_1 = idx.intern_into(&mut cx);
        let ty_soa_2 = LenRefinedIdx::uint(UintTy::U32, soa_len).intern_into(&mut cx);
        let ty_other = other_idx.intern_into(&mut cx);
        assert_eq!(ty_soa_1, ty_soa_2);
        assert_ne!(ty_soa_1, ty_other);
        assert!(matches!(cx.tys.ty_kind(ty_soa_1), TyKind::Pat(base, _) if base == u32_ty));
        assert_eq!(LenRefinedIdx::decode_from_ty(&cx, ty_soa_1), Some(idx));
        assert_eq!(LenRefinedIdx::decode_from_ty(&cx, ty_other), Some(other_idx));
        assert_eq!(LenRefinedIdx::decode_from_ty(&cx, u32_ty), None);

        // Layout validation refuses empty layouts and duplicate column names.
        assert_eq!(
            SoaColumnLayout::new(dom_row, soa_len, &[], a).err(),
            Some(SoaLayoutError::EmptySoaLayout)
        );
        assert_eq!(
            SoaColumnLayout::new(dom_row, soa_len, &[("x", u32_ty), ("x", u64_ty)], a).err(),
            Some(SoaLayoutError::DuplicateColumn { index: 1 })
        );
    }

    #[test]
    fn flux_assoc_refinement_proves_slice_vec_array_and_soa_index_bounds() -> Result<(), IndexBoundError> {
        let h = heap();
        let a = h.alloc();
        let mut cx = TyCx::new_in(a);

        let index_trait = Def(200);
        let index_mut_trait = Def(201);
        let vec_ty = cx.tys.adt(Def(210), List::EMPTY);
        let soa_row_ty = cx.tys.adt(Def(211), List::EMPTY);
        let u32_ty = Ty::uint(UintTy::U32);
        let u64_ty = Ty::uint(UintTy::U64);
        let usize_ty = Ty::uint(UintTy::Usize);
        let slice_u64 = cx.tys.slice(u64_ty);

        // 1. Slice `&[u64]` with symbolic `LenRefinedIdx` (`usize is 0..slice.len`).
        let slice_len = SymLen(10);
        let slice_assoc = AssocRefinement::slice(index_trait, slice_u64, slice_len);
        let slice_contract = TraitIndexRefinement::index(slice_assoc, u64_ty);
        let slice_idx = LenRefinedIdx::uint(UintTy::Usize, slice_len);

        let slice_proof = slice_contract.discharge(IndexRefinementArg::LenRefined(slice_idx))?;
        assert_eq!(slice_proof.trait_kind(), IndexTraitKind::Index);
        assert_eq!(slice_proof.trait_def(), index_trait);
        assert_eq!(slice_proof.receiver_ty(), slice_u64);
        assert_eq!(slice_proof.container(), ContainerKind::Slice);
        assert_eq!(slice_proof.output_ty(), u64_ty);
        assert_eq!(slice_proof.index_ty(), usize_ty);
        assert_eq!(slice_proof.sym_len(), slice_len);
        assert_eq!(slice_proof.proof_kind(), BoundProofKind::SymbolicLenMatch);
        let slice_hint = slice_proof.assume_bounds_hint();
        assert_eq!(slice_hint.index_ty, usize_ty);
        assert_eq!(slice_hint.sym_len, slice_len);
        assert_eq!(slice_hint.known_max_idx, None);

        // 2. Fixed array `[u32; 16]` with concrete `IntPatTy` (`u32 is 0..=15`).
        let arr_len = SymLen(11);
        let arr_u32_16 = cx.tys.array_n(u32_ty, 16);
        let arr_assoc = AssocRefinement::array(index_trait, arr_u32_16, arr_len, 16);
        let arr_contract = TraitIndexRefinement::index(arr_assoc, u32_ty);
        let Ok(idx_0_15) = IntPatTy::from_ranges(u32_ty, 32, false, &[IntInterval { lo: 0, hi: 15 }], a) else {
            panic!("0..=15 fits u32");
        };
        let arr_proof = arr_contract.discharge(IndexRefinementArg::IntPat(&idx_0_15))?;
        assert_eq!(arr_proof.container(), ContainerKind::Array { exact_len: 16 });
        assert_eq!(
            arr_proof.proof_kind(),
            BoundProofKind::StaticRangeBelowMinLen { min_value: 0, max_value: 15, min_len: 16 }
        );
        let arr_hint = arr_proof.assume_bounds_hint();
        assert_eq!(arr_hint.known_max_idx, Some(15));
        assert_eq!(arr_hint.known_min_len, 16);

        // 3. `Vec<u32>` with both `Index` (symbolic) and `IndexMut` (refined `with_min_len(8)` + `IntPatTy`).
        let vec_len = SymLen(12);
        let vec_assoc = AssocRefinement::vec(index_mut_trait, vec_ty, vec_len).with_min_len(8);
        let vec_mut_contract = TraitIndexRefinement::index_mut(vec_assoc, u32_ty);
        let vec_idx = LenRefinedIdx::uint(UintTy::U32, vec_len);
        let vec_sym_proof = vec_mut_contract.discharge_len_refined(&vec_idx)?;
        assert_eq!(vec_sym_proof.trait_kind(), IndexTraitKind::IndexMut);
        assert_eq!(vec_sym_proof.container(), ContainerKind::Vec);
        assert_eq!(vec_sym_proof.index_ty(), u32_ty);

        let Ok(idx_0_7) =
            IntPatTy::from_ranges(usize_ty, IdxIntTy::USIZE.bit_width(), false, &[IntInterval { lo: 0, hi: 7 }], a)
        else { panic!("0..=7 fits usize") };
        let vec_pat_proof = vec_mut_contract.discharge_int_pat(&idx_0_7)?;
        assert_eq!(vec_pat_proof.index_ty(), usize_ty);
        assert_eq!(vec_pat_proof.assume_bounds_hint().known_max_idx, Some(7));

        // 4. `Soa<Row>` generalizing `SymLen` onto `Index` / `IndexMut` across all columns!
        let soa_len = SymLen(13);
        let Ok(soa_layout) = SoaColumnLayout::new(
            soa_row_ty,
            soa_len,
            &[("pos", u32_ty), ("vel", u64_ty), ("mass", u32_ty)],
            a,
        ) else { panic!("three distinct columns must form a valid layout") };
        let soa_assoc = AssocRefinement::soa(index_trait, &soa_layout).with_exact_len(32);
        let soa_index = TraitIndexRefinement::index(soa_assoc, soa_row_ty);
        let soa_index_mut = soa_index.as_index_mut();
        let soa_idx = soa_layout.index_ty(IdxIntTy::U32);

        let pos_proof = soa_index.discharge_soa_column(&soa_layout, "pos", &soa_idx)?;
        assert_eq!(pos_proof.trait_kind(), IndexTraitKind::Index);
        assert_eq!(pos_proof.output_ty(), u32_ty);
        assert_eq!(pos_proof.sym_len(), soa_len);

        let vel_proof = soa_index_mut.discharge_soa_column(&soa_layout, "vel", &soa_idx)?;
        assert_eq!(vel_proof.trait_kind(), IndexTraitKind::IndexMut);
        assert_eq!(vel_proof.output_ty(), u64_ty);
        assert_eq!(vel_proof.sym_len(), soa_len);

        let Ok(idx_0_31) = IntPatTy::from_ranges(u32_ty, 32, false, &[IntInterval { lo: 0, hi: 31 }], a) else {
            panic!("0..=31 fits u32");
        };
        let mass_pat_proof = soa_index_mut.discharge_soa_column_int_pat(&soa_layout, "mass", &idx_0_31)?;
        assert_eq!(mass_pat_proof.output_ty(), u32_ty);
        assert_eq!(mass_pat_proof.assume_bounds_hint().known_max_idx, Some(31));
        assert_eq!(mass_pat_proof.assume_bounds_hint().known_min_len, 32);
        Ok(())
    }

    #[test]
    fn flux_assoc_refinement_rejects_out_of_bounds_and_mismatched_indices() -> Result<(), PatTyError> {
        let h = heap();
        let a = h.alloc();
        let mut cx = TyCx::new_in(a);

        let index_trait = Def(220);
        let vec_ty = cx.tys.adt(Def(221), List::EMPTY);
        let soa_row_a = cx.tys.adt(Def(222), List::EMPTY);
        let soa_row_b = cx.tys.adt(Def(223), List::EMPTY);
        let u32_ty = Ty::uint(UintTy::U32);
        let i32_ty = Ty::int(IntTy::I32);
        let usize_ty = Ty::uint(UintTy::Usize);
        let slice_u32 = cx.tys.slice(u32_ty);

        let len_a = SymLen(30);
        let len_b = SymLen(31);

        // 1. Symbolic length mismatch: `idx: 0..len_b` rejected for `Vec` of `len_a`.
        let vec_contract = TraitIndexRefinement::index(
            AssocRefinement::vec(index_trait, vec_ty, len_a).with_min_len(8),
            u32_ty,
        );
        let wrong_idx = LenRefinedIdx::uint(UintTy::U32, len_b);
        assert_eq!(
            vec_contract.discharge_len_refined(&wrong_idx),
            Err(IndexBoundError::SymbolicLenMismatch { idx_len: len_b, receiver_len: len_a })
        );

        // 2. Off-by-one static upper bound: `0..=8` rejected when `known_min_len == 8`.
        let oob_pat =
            IntPatTy::from_ranges(usize_ty, IdxIntTy::USIZE.bit_width(), false, &[IntInterval { lo: 0, hi: 8 }], a)?;
        assert_eq!(
            vec_contract.discharge_int_pat(&oob_pat),
            Err(IndexBoundError::StaticUpperOutOfBounds { max_value: 8, known_min_len: 8 })
        );

        // 3. Unbounded symbolic slice (`known_min_len == 0`) refuses even `0..=0` statically.
        let slice_contract =
            TraitIndexRefinement::index(AssocRefinement::slice(index_trait, slice_u32, len_a), u32_ty);
        let zero_pat =
            IntPatTy::from_ranges(usize_ty, IdxIntTy::USIZE.bit_width(), false, &[IntInterval { lo: 0, hi: 0 }], a)?;
        assert_eq!(
            slice_contract.discharge_int_pat(&zero_pat),
            Err(IndexBoundError::StaticUpperOutOfBounds { max_value: 0, known_min_len: 0 })
        );

        // 4. Signed negative lower bound (`i32 is -1..=3`) rejected even when `3 < 8`.
        let neg_pat =
            IntPatTy::from_ranges(i32_ty, 32, true, &[IntInterval { lo: -1, hi: 3 }], a)?;
        assert_eq!(
            vec_contract.discharge_int_pat(&neg_pat),
            Err(IndexBoundError::NegativeIndex { min_value: -1 })
        );

        // 5. `Soa<C>` negative controls: nonexistent column, foreign index, and foreign layout.
        let Ok(layout_a) = SoaColumnLayout::new(soa_row_a, len_a, &[("x", u32_ty)], a) else {
            panic!("row A must accept column x");
        };
        let Ok(layout_b) = SoaColumnLayout::new(soa_row_b, len_b, &[("x", u32_ty)], a) else {
            panic!("row B must accept column x");
        };
        let soa_contract = TraitIndexRefinement::index(
            AssocRefinement::soa(index_trait, &layout_a).with_min_len(4),
            soa_row_a,
        );
        let idx_a = layout_a.index_ty(IdxIntTy::U32);
        let idx_b = layout_b.index_ty(IdxIntTy::U32);

        assert_eq!(
            soa_contract.discharge_soa_column(&layout_a, "missing", &idx_a),
            Err(IndexBoundError::UnknownSoaColumn)
        );
        assert_eq!(
            soa_contract.discharge_soa_column(&layout_a, "x", &idx_b),
            Err(IndexBoundError::SymbolicLenMismatch { idx_len: len_b, receiver_len: len_a })
        );
        assert_eq!(
            soa_contract.discharge_soa_column(&layout_b, "x", &idx_b),
            Err(IndexBoundError::UnknownSoaColumn)
        );
        assert_eq!(
            soa_contract.discharge_soa_column_int_pat(&layout_a, "x", &oob_pat),
            Err(IndexBoundError::StaticUpperOutOfBounds { max_value: 8, known_min_len: 4 })
        );
        Ok(())
    }
}
