//! Compiler-proven plain-old-data (`Pod`), `Zeroable`, `NoPadding`, and Safe Transmute analysis
//! (`blaze-ty::pod_ty`).
//!
//! Computes exact per-byte [`BitValidity`] maps ([`LayoutByteMap`]) for concrete Rust/Blaze types
//! and emits sealed, private-field proof tokens ([`PodProof`], [`ZeroableProof`],
//! [`NoPaddingProof`], [`SafeTransmuteProof`]) following Rule 74 (`verify-once`): checks run once
//! over the layout byte map and later passes consume the proof token rather than re-verifying.
//!
//! # Soundness Model
//!
//! - **Per-byte validity ([`BitValidity`])**: every byte in `0..size` is classified as
//!   `AllBitsValid`, `ZeroValidOnly`, `Restricted { valid_ranges }`, or `InvalidPadding`.
//! - **Multi-byte scalar invariants ([`ScalarConstraint`])**: captures invariants spanning multiple
//!   bytes that cannot be factored into independent byte sets (such as `NonZeroU16..NonZeroU128`
//!   forbidding all-zeroes and `char` forbidding UTF-16 surrogates `0xD800..=0xDFFF`).
//! - **Structural soundness flags**: tracks references (`&T`/`&mut T`), raw pointers
//!   (`*const T`/`*mut T`), `Drop` glue, interior mutability (`UnsafeCell`), `#[non_exhaustive]`
//!   enums, and unsized/opaque types.
//! - **Safe transmute (`check_safe_transmute(src, dst)`)**: proves
//!   1. `src.size == dst.size`,
//!   2. no `Drop` glue, references, raw pointers, `#[non_exhaustive]` enums, or unsized/opaque
//!      components in either `src` or `dst`,
//!   3. **zero padding leak**: no `InvalidPadding` byte of `src` lands on a non-padding byte of
//!      `dst` (whereas initialized `src` bytes landing on `dst` padding are allowed),
//!   4. **exact byte-level bit-pattern inclusion**: for every initialized byte of `dst`,
//!      `valid_bits(src[i]) ⊆ valid_bits(dst[i])`,
//!   5. **multi-byte constraint inclusion**: every multi-byte constraint of `dst` is implied by
//!      `src`.

#![forbid(unsafe_code)]

use core::fmt;

use blaze_int::Cast;
use blaze_own::Alloc;
use blaze_own::cap::Vec;

use crate::ids::Ty;

/// Maximum number of canonical disjoint byte ranges stored inline in [`ValidByteRanges`].
pub const MAX_VALID_BYTE_RANGES: usize = 8;

/// Maximum byte map size accepted by layout builders (Rule 18: bounded allocation).
pub const MAX_LAYOUT_BYTES: u32 = 65_536;

/// Inclusive range of valid byte values `[lo, hi]` (`lo <= hi`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ByteRange {
    pub lo: u8,
    pub hi: u8,
}

impl ByteRange {
    /// Constructs a validated inclusive byte range `[lo, hi]`, returning `None` if `lo > hi`.
    #[inline]
    pub const fn new(lo: u8, hi: u8) -> Option<Self> {
        if lo <= hi {
            Some(Self { lo, hi })
        } else {
            None
        }
    }

    /// A single valid byte value `[v, v]`.
    #[inline]
    pub const fn single(v: u8) -> Self {
        Self { lo: v, hi: v }
    }

    /// Returns `true` iff `b` lies in `[self.lo, self.hi]`.
    #[inline]
    pub const fn contains(self, b: u8) -> bool {
        b >= self.lo && b <= self.hi
    }
}

/// Canonical sorted, disjoint, non-adjacent set of inclusive byte ranges (`1..=MAX_VALID_BYTE_RANGES`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ValidByteRanges {
    ranges: [ByteRange; MAX_VALID_BYTE_RANGES],
    len: u8,
}

impl ValidByteRanges {
    /// Valid byte values for `bool`: `{0, 1}`.
    pub const BOOL: Self = Self::single_range(0, 1);

    /// Valid byte values for `NonZeroU8` / `NonZeroI8`: `1..=255`.
    pub const NON_ZERO_U8: Self = Self::single_range(1, 255);

    /// Valid byte value `{0}` only.
    pub const ZERO_ONLY: Self = Self::single_range(0, 0);

    /// All 256 byte values `0..=255`.
    pub const ALL: Self = Self::single_range(0, 255);

    const fn single_range(lo: u8, hi: u8) -> Self {
        let mut ranges = [ByteRange { lo: 0, hi: 0 }; MAX_VALID_BYTE_RANGES];
        ranges[0] = ByteRange { lo, hi };
        Self { ranges, len: 1 }
    }

    /// Builds a single-range [`ValidByteRanges`] covering `lo..=hi`, or `None` if `lo > hi`.
    #[inline]
    pub const fn from_range(lo: u8, hi: u8) -> Option<Self> {
        if lo > hi {
            return None;
        }
        Some(Self::single_range(lo, hi))
    }

    /// Canonicalizes an arbitrary slice of [`ByteRange`]s (sorting and merging overlapping or
    /// adjacent ranges). Returns `None` if `input` is empty, contains an inverted range, or
    /// exceeds [`MAX_VALID_BYTE_RANGES`] after merging.
    pub fn from_ranges(input: &[ByteRange]) -> Option<Self> {
        if input.is_empty() {
            return None;
        }
        let mut mask = [0u64; 4];
        for &r in input {
            if r.lo > r.hi {
                return None;
            }
            add_range_to_mask(&mut mask, r.lo, r.hi);
        }
        Self::from_bitmask(mask)
    }

    /// Reconstructs canonical disjoint ranges from a 256-bit byte validity mask.
    /// Returns `None` if the mask is empty or requires more than [`MAX_VALID_BYTE_RANGES`] ranges.
    pub const fn from_bitmask(mask: [u64; 4]) -> Option<Self> {
        let mut ranges = [ByteRange { lo: 0, hi: 0 }; MAX_VALID_BYTE_RANGES];
        let mut count: usize = 0;
        let mut in_run = false;
        let mut run_start: u8 = 0;
        let mut b: u16 = 0;
        while b < 256 {
            let word = Cast::<u16, usize>::widen(b >> 6);
            let bit = Cast::<u16, u32>::widen(b & 63);
            let present = ((mask[word] >> bit) & 1) != 0;
            let b_u8 = Cast::<u16, u8>::truncate(b);
            if present && !in_run {
                in_run = true;
                run_start = b_u8;
            } else if !present && in_run {
                if count >= MAX_VALID_BYTE_RANGES {
                    return None;
                }
                ranges[count] = ByteRange { lo: run_start, hi: b_u8 - 1 };
                count += 1;
                in_run = false;
            }
            b += 1;
        }
        if in_run {
            if count >= MAX_VALID_BYTE_RANGES {
                return None;
            }
            ranges[count] = ByteRange { lo: run_start, hi: 255 };
            count += 1;
        }
        if count == 0 {
            return None;
        }
        Some(Self { ranges, len: Cast::<usize, u8>::truncate(count) })
    }

    /// Canonical slice of sorted, disjoint inclusive ranges.
    #[inline]
    pub fn as_slice(&self) -> &[ByteRange] {
        let n = Cast::<u8, usize>::widen(self.len);
        &self.ranges[..n]
    }

    /// Exact 256-bit mask where bit `v` is set iff byte value `v` is valid.
    #[inline]
    pub const fn bitmask(&self) -> [u64; 4] {
        let mut mask = [0u64; 4];
        let n = Cast::<u8, usize>::widen(self.len);
        let mut i = 0usize;
        while i < n {
            let r = self.ranges[i];
            add_range_to_mask(&mut mask, r.lo, r.hi);
            i += 1;
        }
        mask
    }

    /// Returns `true` iff `byte` is valid in this range set.
    #[inline]
    pub const fn contains(&self, byte: u8) -> bool {
        let mask = self.bitmask();
        let word = Cast::<u8, usize>::widen(byte >> 6);
        let bit = Cast::<u8, u32>::widen(byte & 63);
        ((mask[word] >> bit) & 1) != 0
    }

    /// Returns `true` iff byte `0x00` is valid in this range set.
    #[inline]
    pub const fn contains_zero(&self) -> bool {
        (self.bitmask()[0] & 1) != 0
    }

    /// Returns `true` iff every byte `0x00..=0xFF` is valid.
    #[inline]
    pub const fn is_all_bytes(&self) -> bool {
        let m = self.bitmask();
        m[0] == u64::MAX && m[1] == u64::MAX && m[2] == u64::MAX && m[3] == u64::MAX
    }

    /// Returns `true` iff every valid byte in `self` is also valid in `other` (`self ⊆ other`).
    #[inline]
    pub const fn is_subset_of(&self, other: &Self) -> bool {
        mask_is_subset(self.bitmask(), other.bitmask())
    }
}

#[inline]
const fn add_range_to_mask(mask: &mut [u64; 4], lo: u8, hi: u8) {
    let mut b = Cast::<u8, u16>::widen(lo);
    let end = Cast::<u8, u16>::widen(hi);
    while b <= end {
        let word = Cast::<u16, usize>::widen(b >> 6);
        let bit = Cast::<u16, u32>::widen(b & 63);
        mask[word] |= 1u64 << bit;
        b += 1;
    }
}

#[inline]
const fn mask_is_subset(src: [u64; 4], dst: [u64; 4]) -> bool {
    (src[0] & !dst[0]) == 0
        && (src[1] & !dst[1]) == 0
        && (src[2] & !dst[2]) == 0
        && (src[3] & !dst[3]) == 0
}

/// Bit-validity classification of one byte slot inside a type's memory layout.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum BitValidity {
    /// Every byte pattern `0x00..=0xFF` is valid and initialized.
    AllBitsValid,
    /// Only the all-zero byte `0x00` is guaranteed valid (e.g. null-only or zero-tag byte).
    ZeroValidOnly,
    /// Only byte values in `valid_ranges` are valid (e.g. `bool` = `0..=1`, `NonZeroU8` = `1..=255`).
    Restricted { valid_ranges: ValidByteRanges },
    /// Uninitialized padding hole (must never be read as initialized bytes).
    InvalidPadding,
}

impl BitValidity {
    /// Exact 256-bit mask of valid byte values, or `None` for [`BitValidity::InvalidPadding`].
    #[inline]
    pub const fn bitmask(self) -> Option<[u64; 4]> {
        match self {
            BitValidity::AllBitsValid => Some([u64::MAX; 4]),
            BitValidity::ZeroValidOnly => Some([1, 0, 0, 0]),
            BitValidity::Restricted { valid_ranges } => Some(valid_ranges.bitmask()),
            BitValidity::InvalidPadding => None,
        }
    }

    /// Returns `true` iff every bit pattern `0x00..=0xFF` is valid for this byte.
    #[inline]
    pub const fn is_all_bits_valid(self) -> bool {
        match self {
            BitValidity::AllBitsValid => true,
            BitValidity::Restricted { valid_ranges } => valid_ranges.is_all_bytes(),
            BitValidity::ZeroValidOnly | BitValidity::InvalidPadding => false,
        }
    }

    /// Returns `true` iff writing `0x00` to this byte produces a valid value (padding allows `0x00`).
    #[inline]
    pub const fn is_zero_valid(self) -> bool {
        match self {
            BitValidity::AllBitsValid
            | BitValidity::ZeroValidOnly
            | BitValidity::InvalidPadding => true,
            BitValidity::Restricted { valid_ranges } => valid_ranges.contains_zero(),
        }
    }

    /// Returns `true` iff this byte is an uninitialized padding hole.
    #[inline]
    pub const fn is_padding(self) -> bool {
        matches!(self, BitValidity::InvalidPadding)
    }

    /// Returns `true` iff transmuting one byte from `self` (`src`) to `dst` is sound:
    /// - writing anything into `dst = InvalidPadding` is sound (padding is unobserved),
    /// - reading `self = InvalidPadding` into any initialized `dst` is UNSOUND (padding leak),
    /// - otherwise `valid_bytes(self) ⊆ valid_bytes(dst)`.
    #[inline]
    pub const fn is_transmute_subset_of(self, dst: Self) -> bool {
        if dst.is_padding() {
            return true;
        }
        let (Some(sm), Some(dm)) = (self.bitmask(), dst.bitmask()) else {
            return false;
        };
        mask_is_subset(sm, dm)
    }

    /// Upper bound for source bytes only. If the exact set exceeds the inline range
    /// budget, every byte must be considered possible. Never use this approximation
    /// as evidence of destination validity.
    #[inline]
    pub const fn union(self, other: Self) -> Self {
        let (Some(a), Some(b)) = (self.bitmask(), other.bitmask()) else {
            return BitValidity::InvalidPadding;
        };
        let u = [a[0] | b[0], a[1] | b[1], a[2] | b[2], a[3] | b[3]];
        if u[0] == u64::MAX && u[1] == u64::MAX && u[2] == u64::MAX && u[3] == u64::MAX {
            return BitValidity::AllBitsValid;
        }
        if u[0] == 1 && u[1] == 0 && u[2] == 0 && u[3] == 0 {
            return BitValidity::ZeroValidOnly;
        }
        match ValidByteRanges::from_bitmask(u) {
            Some(valid_ranges) => BitValidity::Restricted { valid_ranges },
            None => BitValidity::AllBitsValid,
        }
    }
}

/// Multi-byte scalar validity invariant that cannot be factored into independent per-byte sets.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ScalarConstraintKind {
    /// At least one byte in `offset..offset + len` must be non-zero (`NonZeroU16..NonZeroU128`,
    /// `NonZeroI16..NonZeroI128`, `NonZeroUsize`, `NonZeroIsize`).
    NonZero,
    /// 4-byte little-endian Unicode scalar value (`char`: excludes surrogates `0xD800..=0xDFFF`
    /// and values `> 0x10FFFF`; `0` is valid).
    UnicodeScalar,
    /// Multi-byte restricted value (e.g. wide enum discriminant or multi-byte pattern type) whose
    /// all-zero validity is given by `zero_valid`.
    RestrictedMultiByte { zero_valid: bool },
}

impl ScalarConstraintKind {
    /// Whether an all-zero bit pattern satisfies this multi-byte constraint.
    #[inline]
    pub const fn allows_zero(self) -> bool {
        match self {
            ScalarConstraintKind::NonZero => false,
            ScalarConstraintKind::UnicodeScalar => true,
            ScalarConstraintKind::RestrictedMultiByte { zero_valid } => zero_valid,
        }
    }
}

/// A multi-byte validity constraint anchored at `[offset, offset + len)` within a [`LayoutByteMap`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ScalarConstraint {
    pub offset: u32,
    pub len: u32,
    pub field: u32,
    pub ty: Ty,
    pub kind: ScalarConstraintKind,
}

/// Metadata identifying the field and type that owns a byte span `[offset, offset + len)`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FieldSpan {
    pub offset: u32,
    pub len: u32,
    pub field: u32,
    pub ty: Ty,
}

/// Structural soundness flags accumulated over a type's layout.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct LayoutFlags {
    /// First reference field (`&T` / `&mut T` / `fn(..)`) as `(field_index, byte_offset)`.
    pub first_ref: Option<(u32, u32)>,
    /// First raw pointer field (`*const T` / `*mut T`) as `(field_index, byte_offset)`.
    pub first_raw_ptr: Option<(u32, u32)>,
    /// First field carrying `Drop` glue (`field_index`).
    pub first_drop_glue: Option<u32>,
    /// First field carrying interior mutability (`UnsafeCell`, `field_index`).
    pub first_interior_mut: Option<u32>,
    /// Whether this layout contains a `#[non_exhaustive]` enum.
    pub non_exhaustive_enum: bool,
    /// Whether this layout (or a nested struct field) lacks `#[repr(C)]` or `#[repr(transparent)]`.
    pub invalid_repr: bool,
    /// First outer field index carrying an invalid repr (`None` if the root struct itself lacks
    /// `#[repr(C)]` / `#[repr(transparent)]`).
    pub first_invalid_repr_field: Option<u32>,
    /// First unsized, opaque, or unresolved field (`field_index`).
    pub first_unsized_or_opaque: Option<u32>,
}

impl LayoutFlags {
    /// Merges child flags shifted by `base_offset` and attributed to outer `field_index`.
    #[inline]
    pub fn merge_child(&mut self, child: LayoutFlags, field_index: u32, base_offset: u32) {
        if let (None, Some((_, off))) = (self.first_ref, child.first_ref) {
            self.first_ref = Some((field_index, base_offset.saturating_add(off)));
        }
        if let (None, Some((_, off))) = (self.first_raw_ptr, child.first_raw_ptr) {
            self.first_raw_ptr = Some((field_index, base_offset.saturating_add(off)));
        }
        if self.first_drop_glue.is_none() && child.first_drop_glue.is_some() {
            self.first_drop_glue = Some(field_index);
        }
        if self.first_interior_mut.is_none() && child.first_interior_mut.is_some() {
            self.first_interior_mut = Some(field_index);
        }
        if child.non_exhaustive_enum {
            self.non_exhaustive_enum = true;
        }
        if child.invalid_repr && !self.invalid_repr {
            self.invalid_repr = true;
            self.first_invalid_repr_field = Some(field_index);
        }
        if self.first_unsized_or_opaque.is_none() && child.first_unsized_or_opaque.is_some() {
            self.first_unsized_or_opaque = Some(field_index);
        }
    }

    /// Returns the first pointer or reference `(field, offset)` if either is present.
    #[inline]
    pub const fn any_pointer_or_ref(self) -> Option<(u32, u32)> {
        match (self.first_ref, self.first_raw_ptr) {
            (Some(r), Some(p)) => {
                if r.1 <= p.1 {
                    Some(r)
                } else {
                    Some(p)
                }
            }
            (Some(r), None) => Some(r),
            (None, Some(p)) => Some(p),
            (None, None) => None,
        }
    }
}

/// Complete byte-level layout and bit-validity map for a concrete type, explicitly allocated in
/// `Alloc<'a>`.
pub struct LayoutByteMap<'a> {
    alloc: Alloc<'a>,
    // Every constructor caps this at MAX_LAYOUT_BYTES before allocating.
    // All byte indices, offsets and span lengths therefore fit in u32.
    bytes: Vec<BitValidity>,
    align: u32,
    constraints: Vec<ScalarConstraint>,
    spans: Vec<FieldSpan>,
    flags: LayoutFlags,
}

impl Drop for LayoutByteMap<'_> {
    fn drop(&mut self) {
        let alloc = self.alloc;
        let _spans = crate::GuardedVec::take_from(&mut self.spans, alloc);
        let _constraints = crate::GuardedVec::take_from(&mut self.constraints, alloc);
        let _bytes = crate::GuardedVec::take_from(&mut self.bytes, alloc);
    }
}

impl fmt::Debug for LayoutByteMap<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LayoutByteMap")
            .field("bytes", &self.bytes())
            .field("align", &self.align)
            .field("constraints", &self.constraints())
            .field("spans", &self.spans.as_slice())
            .field("flags", &self.flags)
            .finish()
    }
}

impl PartialEq for LayoutByteMap<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.bytes() == other.bytes()
            && self.align == other.align
            && self.constraints() == other.constraints()
            && self.spans.as_slice() == other.spans.as_slice()
            && self.flags == other.flags
    }
}

impl Eq for LayoutByteMap<'_> {}

impl<'a> LayoutByteMap<'a> {
    /// A zero-sized type requires a known power-of-two alignment even when it has no bytes.
    pub fn zst(align: u32, alloc: Alloc<'a>) -> Self {
        if !align.is_power_of_two() {
            return Self::unsized_or_opaque(alloc);
        }
        Self {
            alloc,
            bytes: Vec::new(),
            align,
            constraints: Vec::new(),
            spans: Vec::new(),
            flags: LayoutFlags::default(),
        }
    }

    /// Constructs a layout map for an all-bits-valid primitive (`u8..u128`, `i8..i128`, `f32`, `f64`,
    /// `usize`, `isize`).
    pub fn all_bits_valid(size: u32, align: u32, ty: Ty, alloc: Alloc<'a>) -> Result<Self, PodViolation> {
        if size > MAX_LAYOUT_BYTES || !align.is_power_of_two() || size % align != 0 {
            return Err(PodViolation::LayoutOverflow);
        }
        let n = Cast::<u32, usize>::widen(size);
        let mut map = Self::zst(align, alloc);
        with alloc = alloc {
            map.bytes.try_resize(n, BitValidity::AllBitsValid)?;
            if size > 0 {
                map.spans.try_reserve_exact(1)?;
                map.spans.try_push(FieldSpan { offset: 0, len: size, field: 0, ty })?;
            }
        }
        Ok(map)
    }

    /// Constructs a 1-byte layout map for `bool` (`valid_ranges = [0..=1]`, align 1).
    pub fn bool_layout(alloc: Alloc<'a>) -> Result<Self, PodViolation> {
        Self::restricted_byte(ValidByteRanges::BOOL, Ty::BOOL, alloc)
    }

    /// Constructs a 4-byte little-endian layout map for `char` (Unicode scalar: zero-valid,
    /// non-POD, surrogate range `0xD800..=0xDFFF` excluded).
    pub fn char_layout(alloc: Alloc<'a>) -> Result<Self, PodViolation> {
        let mut map = Self::zst(4, alloc);
        let b2 = ValidByteRanges::single_range(0, 0x10);
        with alloc = alloc {
            map.bytes.try_extend_from_slice(&[
                BitValidity::AllBitsValid,
                BitValidity::AllBitsValid,
                BitValidity::Restricted { valid_ranges: b2 },
                BitValidity::ZeroValidOnly,
            ])?;
            map.constraints.try_reserve_exact(1)?;
            map.constraints.try_push(ScalarConstraint {
                offset: 0,
                len: 4,
                field: 0,
                ty: Ty::CHAR,
                kind: ScalarConstraintKind::UnicodeScalar,
            })?;
            map.spans.try_reserve_exact(1)?;
            map.spans.try_push(FieldSpan { offset: 0, len: 4, field: 0, ty: Ty::CHAR })?;
        }
        Ok(map)
    }

    /// Constructs a layout map for a `NonZero*` integer of `size` bytes (`1, 2, 4, 8, 16`).
    pub fn non_zero_int(size: u32, align: u32, ty: Ty, alloc: Alloc<'a>) -> Result<Self, PodViolation> {
        if size == 0 {
            return Err(PodViolation::LayoutOverflow);
        }
        if size == 1 && align == 1 {
            return Self::restricted_byte(ValidByteRanges::NON_ZERO_U8, ty, alloc);
        }
        let mut map = Self::all_bits_valid(size, align, ty, alloc)?;
        map.mark_nonzero_scalar(0, ty)?;
        Ok(map)
    }

    /// Constructs a layout map for a single-byte restricted scalar (e.g. `#[repr(u8)]` enum or
    /// `u8 is lo..=hi` pattern type).
    pub fn restricted_byte(valid_ranges: ValidByteRanges, ty: Ty, alloc: Alloc<'a>) -> Result<Self, PodViolation> {
        let mut map = Self::zst(1, alloc);
        let validity = if valid_ranges.is_all_bytes() {
            BitValidity::AllBitsValid
        } else {
            BitValidity::Restricted { valid_ranges }
        };
        with alloc = alloc {
            map.bytes.try_reserve_exact(1)?;
            map.bytes.try_push(validity)?;
            map.spans.try_reserve_exact(1)?;
            map.spans.try_push(FieldSpan { offset: 0, len: 1, field: 0, ty })?;
        }
        Ok(map)
    }

    /// Constructs a layout map for a multi-byte restricted scalar (e.g. `#[repr(u16)]` /
    /// `#[repr(u32)]` enum or multi-byte pattern type).
    pub fn restricted_scalar(
        size: u32,
        align: u32,
        zero_valid: bool,
        ty: Ty,
        alloc: Alloc<'a>,
    ) -> Result<Self, PodViolation> {
        if size == 0 {
            return Err(PodViolation::LayoutOverflow);
        }
        let mut map = Self::all_bits_valid(size, align, ty, alloc)?;
        map.mark_restricted_scalar(0, zero_valid, ty)?;
        Ok(map)
    }

    /// Constructs a layout map for a reference (`&T`, `&mut T`, or `fn(..)`) of `ptr_size` bytes.
    pub fn reference_layout(ptr_size: u32, ty: Ty, alloc: Alloc<'a>) -> Result<Self, PodViolation> {
        let mut map = Self::all_bits_valid(ptr_size, ptr_size, ty, alloc)?;
        map.flags.first_ref = Some((0, 0));
        Ok(map)
    }

    /// Constructs a layout map for a raw pointer (`*const T`, `*mut T`) of `ptr_size` bytes.
    /// Raw pointers are `Zeroable` (null is valid) but NEVER `Pod` or safe-transmutable.
    pub fn raw_ptr_layout(ptr_size: u32, ty: Ty, alloc: Alloc<'a>) -> Result<Self, PodViolation> {
        let mut map = Self::all_bits_valid(ptr_size, ptr_size, ty, alloc)?;
        map.bytes.fill(BitValidity::ZeroValidOnly);
        map.flags.first_raw_ptr = Some((0, 0));
        Ok(map)
    }

    /// Constructs a layout map for a `#[non_exhaustive]` enum placeholder.
    pub fn non_exhaustive_enum(size: u32, align: u32, alloc: Alloc<'a>) -> Result<Self, PodViolation> {
        if size > MAX_LAYOUT_BYTES || !align.is_power_of_two() || size % align != 0 {
            return Err(PodViolation::LayoutOverflow);
        }
        let n = Cast::<u32, usize>::widen(size);
        let mut map = Self::zst(align, alloc);
        with alloc = alloc { map.bytes.try_resize(n, BitValidity::InvalidPadding)?; }
        map.flags.non_exhaustive_enum = true;
        Ok(map)
    }

    /// Constructs a layout map for an unsized, opaque, or unresolved type.
    pub fn unsized_or_opaque(alloc: Alloc<'a>) -> Self {
        let mut map = Self::zst(1, alloc);
        map.flags.first_unsized_or_opaque = Some(0);
        map
    }

    /// Builds the layout of a fixed-length array `[elem; count]`, repeating `elem`'s bytes,
    /// constraints, and flags. Every sized map already includes trailing padding.
    pub fn array_of(
        elem: &LayoutByteMap<'_>,
        count: u32,
        alloc: Alloc<'a>,
    ) -> Result<Self, PodViolation> {
        if let Some(field) = elem.flags.first_unsized_or_opaque {
            return Err(PodViolation::UnsizedOrOpaque { field });
        }
        let stride = elem.size_u32();
        let align = elem.align;
        let total = stride.checked_mul(count).ok_or(PodViolation::LayoutOverflow)?;
        if total > MAX_LAYOUT_BYTES {
            return Err(PodViolation::LayoutOverflow);
        }
        let total_usize = Cast::<u32, usize>::widen(total);
        let mut map = Self::zst(align, alloc);
        // A nonempty array of ZSTs inherits the element flags exactly once.
        if count > 0 {
            map.flags.merge_child(elem.flags, 0, 0);
        }
        if total == 0 {
            return Ok(map);
        }
        with alloc = alloc { map.bytes.try_reserve_exact(total_usize)?; }
        let mut idx = 0u32;
        while idx < count {
            let base = idx.checked_mul(stride).ok_or(PodViolation::LayoutOverflow)?;
            map.append_layout(elem, base, None)?;
            idx += 1;
        }
        Ok(map)
    }

    fn append_layout(&mut self, child: &LayoutByteMap<'_>, base: u32, field: Option<u32>) -> Result<(), PodViolation> {
        with alloc = self.alloc {
            self.bytes.try_extend_from_slice(child.bytes())?;
            for &c in child.constraints() {
                let offset = base.checked_add(c.offset).ok_or(PodViolation::LayoutOverflow)?;
                self.constraints.try_push(ScalarConstraint { offset, field: field.unwrap_or(c.field), ..c })?;
            }
            for &s in child.spans.as_slice() {
                let offset = base.checked_add(s.offset).ok_or(PodViolation::LayoutOverflow)?;
                self.spans.try_push(FieldSpan { offset, field: field.unwrap_or(s.field), ..s })?;
            }
        }
        Ok(())
    }

    /// Builds a C-ordered (or packed) struct/tuple layout from field layouts in declaration order,
    /// explicitly recording every inter-field and trailing padding byte as
    /// [`BitValidity::InvalidPadding`].
    pub fn from_fields(
        fields: &[&LayoutByteMap<'_>],
        packed: bool,
        has_drop_impl: bool,
        alloc: Alloc<'a>,
    ) -> Result<Self, PodViolation> {
        Self::from_fields_with_repr(
            fields,
            if packed { Some(1) } else { None },
            1,
            has_drop_impl,
            alloc,
        )
    }

    /// Builds a C-ordered struct layout honoring explicit `#[repr(packed(N))]` (`packed_max_align`)
    /// and `#[repr(align(M))]` (`min_align`), explicitly recording every inter-field and trailing
    /// padding byte as [`BitValidity::InvalidPadding`].
    pub fn from_fields_with_repr(
        fields: &[&LayoutByteMap<'_>],
        packed_max_align: Option<u32>,
        min_align: u32,
        has_drop_impl: bool,
        alloc: Alloc<'a>,
    ) -> Result<Self, PodViolation> {
        if !min_align.is_power_of_two() || packed_max_align.is_some_and(|cap| !cap.is_power_of_two()) {
            return Err(PodViolation::LayoutOverflow);
        }
        let mut map = Self::zst(min_align, alloc);
        if has_drop_impl {
            map.flags.first_drop_glue = Some(0);
        }

        let mut cursor: u32 = 0;
        let mut max_align: u32 = 1;

        for (idx, field_map) in fields.iter().enumerate() {
            let field_idx = u32::try_from(idx).map_err(PodViolation::overflow)?;
            let natural_align = field_map.align;
            let field_align = match packed_max_align {
                Some(cap) => natural_align.min(cap),
                None => natural_align,
            };
            if field_align > max_align {
                max_align = field_align;
            }
            let aligned = align_up_u32(cursor, field_align)?;
            if aligned > MAX_LAYOUT_BYTES {
                return Err(PodViolation::LayoutOverflow);
            }
            with alloc = alloc {
                map.bytes.try_resize(Cast::<u32, usize>::widen(aligned), BitValidity::InvalidPadding)?;
            }
            cursor = aligned;

            let field_size = field_map.size_u32();
            let next_cursor = cursor.checked_add(field_size).ok_or(PodViolation::LayoutOverflow)?;
            if next_cursor > MAX_LAYOUT_BYTES {
                return Err(PodViolation::LayoutOverflow);
            }

            map.flags.merge_child(field_map.flags, field_idx, cursor);
            map.append_layout(field_map, cursor, Some(field_idx))?;
            cursor = next_cursor;
        }

        let final_align = max_align.max(min_align);
        let total = align_up_u32(cursor, final_align)?;
        if total > MAX_LAYOUT_BYTES {
            return Err(PodViolation::LayoutOverflow);
        }
        with alloc = alloc {
            map.bytes.try_resize(Cast::<u32, usize>::widen(total), BitValidity::InvalidPadding)?;
        }

        map.align = final_align;
        Ok(map)
    }

    /// Marks this layout as having a `Drop` implementation on the outer type.
    #[inline]
    pub fn mark_drop_glue(&mut self, field: u32) {
        if self.flags.first_drop_glue.is_none() {
            self.flags.first_drop_glue = Some(field);
        }
    }

    /// Marks this layout as containing interior mutability (`UnsafeCell`).
    #[inline]
    pub fn mark_interior_mut(&mut self, field: u32) {
        if self.flags.first_interior_mut.is_none() {
            self.flags.first_interior_mut = Some(field);
        }
    }

    /// Marks this layout as a `#[non_exhaustive]` enum.
    #[inline]
    pub fn mark_non_exhaustive(&mut self) {
        self.flags.non_exhaustive_enum = true;
    }

    /// Marks the root struct itself as lacking `#[repr(C)]` or `#[repr(transparent)]`
    /// (e.g. `#[repr(Rust)]`). Preserved and attributed to the enclosing field index if nested.
    #[inline]
    pub fn mark_invalid_repr(&mut self) {
        self.flags.invalid_repr = true;
        self.flags.first_invalid_repr_field = None;
    }

    /// Only the exact integer range `1..=MAX` admits every nonzero bit pattern.
    fn mark_nonzero_scalar(&mut self, field: u32, ty: Ty) -> Result<(), PodViolation> {
        let len = self.size_u32();
        if len == 0 {
            // No scalar exists at this offset. Do not certify an unconstrained ZST.
            self.flags.first_unsized_or_opaque = Some(field);
            return Ok(());
        }
        with alloc = self.alloc {
            self.constraints.try_push(ScalarConstraint {
                offset: 0,
                len,
                field,
                ty,
                kind: ScalarConstraintKind::NonZero,
            })?;
        }
        if let [first] = self.bytes.as_mut_slice() {
            if *first == BitValidity::AllBitsValid {
                *first = BitValidity::Restricted { valid_ranges: ValidByteRanges::NON_ZERO_U8 };
            }
        }
        Ok(())
    }

    /// Attaches a restricted scalar valid-range constraint (`#[rustc_layout_scalar_valid_range_*]`)
    /// while preserving existing flags.
    pub fn mark_restricted_scalar(&mut self, field: u32, zero_valid: bool, ty: Ty) -> Result<(), PodViolation> {
        let len = self.size_u32();
        if len == 0 {
            self.flags.first_unsized_or_opaque = Some(field);
            return Ok(());
        }
        with alloc = self.alloc {
            self.constraints.try_push(ScalarConstraint {
                offset: 0,
                len,
                field,
                ty,
                kind: ScalarConstraintKind::RestrictedMultiByte { zero_valid },
            })?;
        }
        Ok(())
    }

    /// Total layout size in bytes.
    #[inline]
    pub fn size(&self) -> usize {
        self.bytes.len()
    }

    /// Only constructors grow the private byte vector, up to [`MAX_LAYOUT_BYTES`].
    /// Its length therefore has no bits above the low 32.
    #[inline]
    pub fn size_u32(&self) -> u32 {
        Cast::<usize, u32>::truncate(self.bytes.len())
    }

    /// Natural alignment in bytes (always `>= 1`).
    #[inline]
    pub const fn align(&self) -> u32 {
        self.align
    }

    /// Per-byte validity slice of length [`Self::size`].
    #[inline]
    pub fn bytes(&self) -> &[BitValidity] {
        self.bytes.as_slice()
    }

    /// Multi-byte scalar validity constraints attached to this layout.
    #[inline]
    pub fn constraints(&self) -> &[ScalarConstraint] {
        self.constraints.as_slice()
    }

    /// Structural soundness flags for this layout.
    #[inline]
    pub const fn flags(&self) -> LayoutFlags {
        self.flags
    }

    /// Finds the owning `(field, ty)` covering `byte_offset`, falling back to `(0, Ty::ERROR)`.
    fn owner_at(&self, byte_offset: u32) -> (u32, Ty) {
        for &s in self.spans.iter() {
            if byte_offset >= s.offset && byte_offset < s.offset.saturating_add(s.len) {
                return (s.field, s.ty);
            }
        }
        (0, Ty::ERROR)
    }

    /// Finds the first contiguous run of [`BitValidity::InvalidPadding`] bytes as `(offset, len)`.
    pub fn first_padding_hole(&self) -> Option<(u32, u32)> {
        let slice = self.bytes.as_slice();
        let mut i = 0usize;
        while let Some(&b) = slice.get(i) {
            if b.is_padding() {
                let start = i;
                while slice.get(i).is_some_and(|v| v.is_padding()) {
                    i += 1;
                }
                let off = Cast::<usize, u32>::truncate(start);
                let len = Cast::<usize, u32>::truncate(i - start);
                return Some((off, len));
            }
            i += 1;
        }
        None
    }
}

#[inline]
const fn align_up_u32(val: u32, align: u32) -> Result<u32, PodViolation> {
    if align <= 1 {
        return Ok(val);
    }
    let rem = val % align;
    if rem == 0 {
        Ok(val)
    } else {
        match val.checked_add(align - rem) {
            Some(v) => Ok(v),
            None => Err(PodViolation::LayoutOverflow),
        }
    }
}

// -------------------------------------------------------------------------------------------------
// Sealed Compiler Proof Tokens (Rule 74: verify-once)
// -------------------------------------------------------------------------------------------------

/// Compiler proof token witnessing that a type has zero padding bytes, every bit pattern is valid,
/// and no references, raw pointers, interior mutability, or `Drop` glue exist.
///
/// Private fields prevent construction outside [`check_pod_layout`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct PodProof {
    size: u32,
    align: u32,
    _sealed: (),
}

impl PodProof {
    /// Verified byte size of the `Pod` type.
    #[inline]
    pub const fn size(self) -> u32 {
        self.size
    }

    /// Verified alignment of the `Pod` type.
    #[inline]
    pub const fn align(self) -> u32 {
        self.align
    }

    /// Weakens a [`PodProof`] into a [`ZeroableProof`] (every `Pod` type is `Zeroable`).
    #[inline]
    pub const fn into_zeroable(self) -> ZeroableProof {
        ZeroableProof { size: self.size, align: self.align, _sealed: () }
    }

    /// Weakens a [`PodProof`] into a [`NoPaddingProof`] (every `Pod` type has no padding).
    #[inline]
    pub const fn into_no_padding(self) -> NoPaddingProof {
        NoPaddingProof { size: self.size, align: self.align, _sealed: () }
    }
}

/// Compiler proof token witnessing that an all-zero byte pattern is a valid value of the type.
///
/// Private fields prevent construction outside [`check_zeroable_layout`] / [`PodProof::into_zeroable`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ZeroableProof {
    size: u32,
    align: u32,
    _sealed: (),
}

impl ZeroableProof {
    /// Verified byte size of the `Zeroable` type.
    #[inline]
    pub const fn size(self) -> u32 {
        self.size
    }

    /// Verified alignment of the `Zeroable` type.
    #[inline]
    pub const fn align(self) -> u32 {
        self.align
    }
}

/// Compiler proof token witnessing that every byte in `0..size` is initialized (zero padding holes)
/// and free of interior mutability (`NoUninit`).
///
/// Private fields prevent construction outside [`check_no_padding_layout`] / [`PodProof::into_no_padding`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct NoPaddingProof {
    size: u32,
    align: u32,
    _sealed: (),
}

impl NoPaddingProof {
    /// Verified byte size of the padding-free type.
    #[inline]
    pub const fn size(self) -> u32 {
        self.size
    }

    /// Verified alignment of the padding-free type.
    #[inline]
    pub const fn align(self) -> u32 {
        self.align
    }
}

/// Compiler proof token witnessing that transmuting a value of `src` into `dst` is unconditionally
/// sound (`src.size == dst.size`, `src.valid_bits ⊆ dst.valid_bits`, zero padding leak).
///
/// Private fields prevent construction outside [`check_safe_transmute`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SafeTransmuteProof {
    size: u32,
    src_align: u32,
    dst_align: u32,
    _sealed: (),
}

impl SafeTransmuteProof {
    /// Verified common byte size of `src` and `dst`.
    #[inline]
    pub const fn size(self) -> u32 {
        self.size
    }

    /// Natural alignment of `src`.
    #[inline]
    pub const fn src_align(self) -> u32 {
        self.src_align
    }

    /// Natural alignment of `dst`.
    #[inline]
    pub const fn dst_align(self) -> u32 {
        self.dst_align
    }

    /// Returns `true` iff `&src` is always sufficiently aligned to borrow directly as `&dst`.
    #[inline]
    pub const fn is_ref_cast_aligned(self) -> bool {
        self.src_align >= self.dst_align
    }
}

// -------------------------------------------------------------------------------------------------
// Typed Violations (Rule 3, Rule 93)
// -------------------------------------------------------------------------------------------------

/// Allocation failures in diagnostics that require a hashable payload.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AllocationCause(pub blaze_own::AllocFailure);

impl From<blaze_own::AllocFailure> for AllocationCause {
    fn from(error: blaze_own::AllocFailure) -> Self { Self(error) }
}

impl From<AllocationCause> for blaze_own::AllocFailure {
    fn from(error: AllocationCause) -> Self { error.0 }
}

impl core::fmt::Display for AllocationCause {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.0, f)
    }
}

impl core::hash::Hash for AllocationCause {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        match self.0 {
            blaze_own::AllocFailure::CapacityOverflow { what, len, additional } => {
                core::hash::Hash::hash(&(0u8, what, len, additional), state);
            }
            blaze_own::AllocFailure::Refused { what, layout } => {
                core::hash::Hash::hash(&(1u8, what, layout.size(), layout.align()), state);
            }
        }
    }
}

/// Why a type failed [`check_pod_layout`], [`check_zeroable_layout`], or [`check_no_padding_layout`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum PodViolation {
    /// Struct (or nested struct field) is `#[repr(Rust)]` instead of `#[repr(C)]` or
    /// `#[repr(transparent)]`.
    InvalidRepr { field: Option<u32> },
    /// Uninitialized padding hole of `len` bytes starting at byte `offset`.
    PaddingHole { offset: u32, len: u32 },
    /// Field has restricted bit patterns (e.g. `bool`, `char`, `NonZeroU32`, partial enum).
    RestrictedBitPattern { field: u32, ty: Ty },
    /// Field stores a reference (`&T`, `&mut T`, `fn(..)`) or raw pointer (`*const T`, `*mut T`).
    PointerOrRef { field: u32 },
    /// Type or field carries `Drop` glue.
    DropGlue { field: u32 },
    /// Type is or contains a `#[non_exhaustive]` enum whose variants/layout may grow.
    NonExhaustiveEnum,
    /// Field contains interior mutability (`UnsafeCell`).
    InteriorMutability { field: u32 },
    /// Type or field is unsized, opaque (`impl Trait`), or unresolved.
    UnsizedOrOpaque { field: u32 },
    /// Layout size exceeded bounds or alignment was invalid for the size.
    LayoutOverflow,
    /// A byte, constraint, or field span could not be allocated.
    Allocation(AllocationCause),
}

impl From<blaze_own::AllocFailure> for PodViolation {
    fn from(cause: blaze_own::AllocFailure) -> Self {
        Self::Allocation(cause.into())
    }
}

impl<T> From<blaze_own::Refused<T>> for PodViolation {
    fn from(refused: blaze_own::Refused<T>) -> Self {
        Self::from(refused.why)
    }
}

impl PodViolation {
    fn overflow(_: core::num::TryFromIntError) -> Self {
        Self::LayoutOverflow
    }
}

impl fmt::Display for PodViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            PodViolation::InvalidRepr { field: None } => {
                f.write_str("struct must be #[repr(C)] or #[repr(transparent)] (found #[repr(Rust)])")
            }
            PodViolation::InvalidRepr { field: Some(field) } => {
                write!(
                    f,
                    "field #{field} must be #[repr(C)] or #[repr(transparent)] (found #[repr(Rust)])"
                )
            }
            PodViolation::PaddingHole { offset, len } => {
                write!(
                    f,
                    "type has a {len}-byte uninitialized padding hole at byte offset {offset}; \
                     reorder fields by descending alignment or add an explicit `_pad: [u8; {len}]` field"
                )
            }
            PodViolation::RestrictedBitPattern { field, ty } => {
                write!(f, "field #{field} ({ty:?}) has restricted valid bit patterns")
            }
            PodViolation::PointerOrRef { field } => {
                write!(f, "field #{field} contains a pointer or reference")
            }
            PodViolation::DropGlue { field } => {
                write!(f, "field #{field} carries Drop glue")
            }
            PodViolation::NonExhaustiveEnum => {
                write!(f, "type contains a #[non_exhaustive] enum")
            }
            PodViolation::InteriorMutability { field } => {
                write!(f, "field #{field} contains interior mutability (UnsafeCell)")
            }
            PodViolation::UnsizedOrOpaque { field } => {
                write!(f, "field #{field} is unsized, opaque, or has unknown layout")
            }
            PodViolation::Allocation(cause) => write!(f, "POD layout allocation failed: {cause}"),
            PodViolation::LayoutOverflow => {
                write!(f, "type layout size exceeded bounds or alignment is invalid")
            }
        }
    }
}

impl core::error::Error for PodViolation {}

/// Why [`check_safe_transmute`] refused transmuting `src` to `dst`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TransmuteViolation {
    /// `src` and `dst` have different byte sizes.
    SizeMismatch { src_size: u32, dst_size: u32 },
    /// Uninitialized padding in `src` at `offset..offset + len` would leak into initialized `dst`.
    PaddingLeak { offset: u32, len: u32 },
    /// Byte at `offset` permits bit patterns in `src` that are invalid in `dst`.
    InvalidBitPattern { offset: u32, src: BitValidity, dst: BitValidity },
    /// Multi-byte scalar constraint in `dst` at `offset..offset + len` is not guaranteed by `src`.
    ScalarConstraintMismatch { offset: u32, len: u32 },
    /// Either `src` or `dst` contains a pointer or reference at `offset`.
    PointerOrRef { offset: u32 },
    /// Either `src` or `dst` carries `Drop` glue.
    DropGlue,
    /// Either `src` or `dst` contains interior mutability (`UnsafeCell`).
    InteriorMutability,
    /// Either `src` or `dst` contains a `#[non_exhaustive]` enum.
    NonExhaustiveEnum,
    /// Either `src` or `dst` is unsized, opaque, or has unknown layout.
    UnsizedOrOpaque,
}

impl fmt::Display for TransmuteViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            TransmuteViolation::SizeMismatch { src_size, dst_size } => {
                write!(f, "safe transmute refused: size mismatch (src={src_size}B, dst={dst_size}B)")
            }
            TransmuteViolation::PaddingLeak { offset, len } => {
                write!(
                    f,
                    "safe transmute refused: {len}-byte padding hole at offset {offset} would leak into initialized destination"
                )
            }
            TransmuteViolation::InvalidBitPattern { offset, src, dst } => {
                write!(
                    f,
                    "safe transmute refused at byte {offset}: source validity {src:?} is not a subset of destination {dst:?}"
                )
            }
            TransmuteViolation::ScalarConstraintMismatch { offset, len } => {
                write!(
                    f,
                    "safe transmute refused: multi-byte constraint at {offset}..{} is not satisfied by source",
                    offset.saturating_add(len)
                )
            }
            TransmuteViolation::PointerOrRef { offset } => {
                write!(f, "safe transmute refused: pointer or reference at byte offset {offset}")
            }
            TransmuteViolation::DropGlue => {
                write!(f, "safe transmute refused: type carries Drop glue")
            }
            TransmuteViolation::InteriorMutability => {
                write!(f, "safe transmute refused: type contains interior mutability")
            }
            TransmuteViolation::NonExhaustiveEnum => {
                write!(f, "safe transmute refused: type contains a #[non_exhaustive] enum")
            }
            TransmuteViolation::UnsizedOrOpaque => {
                write!(f, "safe transmute refused: type is unsized or opaque")
            }
        }
    }
}

impl core::error::Error for TransmuteViolation {}

/// Unified error combining POD layout violations and safe-transmute violations (Rule 93).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum PodError {
    Pod(PodViolation),
    Transmute(TransmuteViolation),
}

blaze_own::enum_from!(PodError {
    Pod(PodViolation),
    Transmute(TransmuteViolation),
});

impl fmt::Display for PodError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PodError::Pod(e) => fmt::Display::fmt(e, f),
            PodError::Transmute(e) => fmt::Display::fmt(e, f),
        }
    }
}

impl core::error::Error for PodError {}

// -------------------------------------------------------------------------------------------------
// Core Analysis Entrypoints
// -------------------------------------------------------------------------------------------------

/// Verifies the layout side of `Pod` (zero padding holes, every bit pattern valid,
/// no pointers/references, no `Drop` glue, no interior mutability, no `#[non_exhaustive]` enums,
/// concrete sized layout) and emits a sealed [`PodProof`].
/// The caller must separately establish `Copy + 'static`, including for empty arrays.
pub fn check_pod_layout(map: &LayoutByteMap<'_>) -> Result<PodProof, PodViolation> {
    let flags = map.flags;
    if let Some(field) = flags.first_unsized_or_opaque {
        return Err(PodViolation::UnsizedOrOpaque { field });
    }
    if flags.non_exhaustive_enum {
        return Err(PodViolation::NonExhaustiveEnum);
    }
    if flags.invalid_repr {
        return Err(PodViolation::InvalidRepr { field: flags.first_invalid_repr_field });
    }
    if let Some(field) = flags.first_drop_glue {
        return Err(PodViolation::DropGlue { field });
    }
    if let Some(field) = flags.first_interior_mut {
        return Err(PodViolation::InteriorMutability { field });
    }
    if let Some((field, _)) = flags.any_pointer_or_ref() {
        return Err(PodViolation::PointerOrRef { field });
    }
    if let Some((offset, len)) = map.first_padding_hole() {
        return Err(PodViolation::PaddingHole { offset, len });
    }
    if let Some(c) = map.constraints.first() {
        return Err(PodViolation::RestrictedBitPattern { field: c.field, ty: c.ty });
    }
    for (off, &b) in (0..map.size_u32()).zip(map.bytes.iter()) {
        if !b.is_all_bits_valid() {
            let (field, ty) = map.owner_at(off);
            return Err(PodViolation::RestrictedBitPattern { field, ty });
        }
    }
    let size = map.size_u32();
    Ok(PodProof { size, align: map.align, _sealed: () })
}

/// Verifies that an all-zero byte pattern is a valid value of `map` and emits a sealed
/// [`ZeroableProof`].
///
/// Padding holes and raw pointers (`*const T`/`*mut T`, null is valid) are permitted; references
/// (`&T`/`&mut T`), drop glue, `NonZero*`, `#[non_exhaustive]` enums, and types whose restricted bytes exclude
/// `0x00` are rejected.
pub fn check_zeroable_layout(map: &LayoutByteMap<'_>) -> Result<ZeroableProof, PodViolation> {
    let flags = map.flags;
    if let Some(field) = flags.first_unsized_or_opaque {
        return Err(PodViolation::UnsizedOrOpaque { field });
    }
    if flags.non_exhaustive_enum {
        return Err(PodViolation::NonExhaustiveEnum);
    }
    if let Some((field, _)) = flags.first_ref {
        return Err(PodViolation::PointerOrRef { field });
    }
    // Byte validity cannot establish a user destructor's ownership preconditions.
    if let Some(field) = flags.first_drop_glue {
        return Err(PodViolation::DropGlue { field });
    }
    for &c in map.constraints.iter() {
        if !c.kind.allows_zero() {
            return Err(PodViolation::RestrictedBitPattern { field: c.field, ty: c.ty });
        }
    }
    for (off, &b) in (0..map.size_u32()).zip(map.bytes.iter()) {
        if !b.is_zero_valid() {
            let (field, ty) = map.owner_at(off);
            return Err(PodViolation::RestrictedBitPattern { field, ty });
        }
    }
    let size = map.size_u32();
    Ok(ZeroableProof { size, align: map.align, _sealed: () })
}

/// Verifies the layout side of `NoUninit`. Callers must also establish `Copy + 'static`
/// for the exact type whose layout was supplied.
pub fn check_no_padding_layout(map: &LayoutByteMap<'_>) -> Result<NoPaddingProof, PodViolation> {
    let flags = map.flags;
    if let Some(field) = flags.first_unsized_or_opaque {
        return Err(PodViolation::UnsizedOrOpaque { field });
    }
    if flags.non_exhaustive_enum {
        return Err(PodViolation::NonExhaustiveEnum);
    }
    if flags.invalid_repr {
        return Err(PodViolation::InvalidRepr { field: flags.first_invalid_repr_field });
    }
    if let Some(field) = flags.first_drop_glue {
        return Err(PodViolation::DropGlue { field });
    }
    // An initialized pointer can carry provenance that a byte view cannot read.
    if let Some((field, _)) = flags.any_pointer_or_ref() {
        return Err(PodViolation::PointerOrRef { field });
    }
    if let Some(field) = flags.first_interior_mut {
        return Err(PodViolation::InteriorMutability { field });
    }
    if let Some((offset, len)) = map.first_padding_hole() {
        return Err(PodViolation::PaddingHole { offset, len });
    }
    let size = map.size_u32();
    Ok(NoPaddingProof { size, align: map.align, _sealed: () })
}

/// Verifies that transmuting a value of layout `src` into `dst` is unconditionally sound and emits
/// a sealed [`SafeTransmuteProof`].
///
/// Guarantees:
/// 1. `src.size == dst.size`,
/// 2. neither `src` nor `dst` has unsized/opaque parts, `#[non_exhaustive]` enums, `Drop` glue,
///    interior mutability, or pointers/references,
/// 3. no padding byte of `src` leaks into an initialized byte of `dst`,
/// 4. every initialized byte of `dst` satisfies `valid_bits(src[i]) ⊆ valid_bits(dst[i])`,
/// 5. every multi-byte [`ScalarConstraint`] of `dst` is implied by `src`.
pub fn check_safe_transmute(
    src: &LayoutByteMap<'_>,
    dst: &LayoutByteMap<'_>,
) -> Result<SafeTransmuteProof, TransmuteViolation> {
    // Declaration-order maps cannot establish offsets for reorderable fields.
    if src.flags.first_unsized_or_opaque.is_some() || dst.flags.first_unsized_or_opaque.is_some()
        || src.flags.invalid_repr || dst.flags.invalid_repr
    {
        return Err(TransmuteViolation::UnsizedOrOpaque);
    }
    if src.flags.non_exhaustive_enum || dst.flags.non_exhaustive_enum {
        return Err(TransmuteViolation::NonExhaustiveEnum);
    }
    if src.flags.first_drop_glue.is_some() || dst.flags.first_drop_glue.is_some() {
        return Err(TransmuteViolation::DropGlue);
    }
    if src.flags.first_interior_mut.is_some() || dst.flags.first_interior_mut.is_some() {
        return Err(TransmuteViolation::InteriorMutability);
    }
    if let Some((_, offset)) = src.flags.any_pointer_or_ref() {
        return Err(TransmuteViolation::PointerOrRef { offset });
    }
    if let Some((_, offset)) = dst.flags.any_pointer_or_ref() {
        return Err(TransmuteViolation::PointerOrRef { offset });
    }

    let src_size = src.size_u32();
    let dst_size = dst.size_u32();
    if src_size != dst_size {
        return Err(TransmuteViolation::SizeMismatch { src_size, dst_size });
    }

    let s_bytes = src.bytes.as_slice();
    let d_bytes = dst.bytes.as_slice();
    let mut i = 0usize;
    while let (Some(&sb), Some(&db)) = (s_bytes.get(i), d_bytes.get(i)) {
        if db.is_padding() {
            i += 1;
            continue;
        }
        if sb.is_padding() {
            let start = i;
            while s_bytes.get(i).is_some_and(|b| b.is_padding())
                && d_bytes.get(i).is_some_and(|b| !b.is_padding())
            {
                i += 1;
            }
            let offset = Cast::<usize, u32>::truncate(start);
            let len = Cast::<usize, u32>::truncate(i - start);
            return Err(TransmuteViolation::PaddingLeak { offset, len });
        }
        if !sb.is_transmute_subset_of(db) {
            let offset = Cast::<usize, u32>::truncate(i);
            return Err(TransmuteViolation::InvalidBitPattern { offset, src: sb, dst: db });
        }
        i += 1;
    }

    for &dc in dst.constraints.iter() {
        if !core::ptr::eq(src.constraints(), dst.constraints()) && !src_satisfies_constraint(src, dc) {
            return Err(TransmuteViolation::ScalarConstraintMismatch {
                offset: dc.offset,
                len: dc.len,
            });
        }
    }

    Ok(SafeTransmuteProof {
        size: src_size,
        src_align: src.align,
        dst_align: dst.align,
        _sealed: (),
    })
}

/// Checks whether `src` guarantees the destination multi-byte constraint `dc`.
fn src_satisfies_constraint(src: &LayoutByteMap<'_>, dc: ScalarConstraint) -> bool {
    // A zero-validity bit does not identify a predicate. Even ty can be Ty::ERROR
    // or the same underlying integer for two different refinements.
    if matches!(dc.kind, ScalarConstraintKind::RestrictedMultiByte { .. }) {
        return false;
    }
    // Fields and array elements append in byte order, and outer constraints
    // end at the size of their enclosing map. End offsets are thus monotone.
    let end_offset = dc.offset + dc.len;
    let start = src.constraints.partition_point(|sc| sc.offset + sc.len < end_offset);
    for &sc in &src.constraints[start..] {
        if sc.offset + sc.len > end_offset {
            break;
        }
        if sc.offset == dc.offset && sc.len == dc.len && sc.kind == dc.kind {
            return true;
        }
    }
    // 2. For `NonZero`, if any single byte of `src` within `dc.offset..dc.offset + dc.len`
    //    forbids `0x00`, the multi-byte value can never be all-zero.
    if dc.kind == ScalarConstraintKind::NonZero {
        let start = Cast::<u32, usize>::widen(dc.offset);
        let end = start.saturating_add(Cast::<u32, usize>::widen(dc.len));
        if let Some(span) = src.bytes.get(start..end) {
            for &b in span {
                if !b.is_padding() && !b.is_zero_valid() {
                    return true;
                }
            }
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::{
        Alloc, BitValidity, LayoutByteMap, MAX_LAYOUT_BYTES, MAX_VALID_BYTE_RANGES, PodError, PodViolation,
        TransmuteViolation, Ty, ValidByteRanges, check_no_padding_layout, check_pod_layout,
        check_safe_transmute, check_zeroable_layout,
    };
    use crate::ids::{FloatTy, IntTy, UintTy};

    #[test]
    fn transmute_size_is_bounded_at_layout_construction() -> Result<(), PodViolation> {
        let alloc = test_alloc();
        let map = LayoutByteMap::all_bits_valid(MAX_LAYOUT_BYTES, 1, Ty::ERROR, alloc)?;
        assert_eq!(check_safe_transmute(&map, &map).map(|proof| proof.size()), Ok(MAX_LAYOUT_BYTES));
        assert_eq!(
            LayoutByteMap::all_bits_valid(MAX_LAYOUT_BYTES + 1, 1, Ty::ERROR, alloc),
            Err(PodViolation::LayoutOverflow)
        );
        Ok(())
    }

    fn test_alloc() -> Alloc<'static> {
        Alloc::global()
    }

    #[test]
    fn layout_allocation_failures_preserve_the_cause_and_release_partial_columns() {
        fn build(alloc: Alloc<'_>) -> Result<(), PodViolation> {
            let flag = LayoutByteMap::bool_layout(alloc)?;
            let scalar = LayoutByteMap::char_layout(alloc)?;
            let restricted = LayoutByteMap::restricted_scalar(2, 2, true, Ty::ERROR, alloc)?;
            let fields = LayoutByteMap::from_fields(&[&flag, &scalar, &restricted], false, false, alloc)?;
            let array = LayoutByteMap::array_of(&fields, 8, alloc)?;
            assert_eq!(array.size(), 96);
            Ok(())
        }

        let events = blaze_own::testing::every_failure(&test_alloc(), |failing| {
            let erased = blaze_own::Erased::new(failing);
            let result = build(erased.handle());
            if let Err(cause) = result {
                assert!(matches!(cause, PodViolation::Allocation(super::AllocationCause(
                    blaze_own::AllocFailure::Refused { .. }
                ))));
            }
            result
        });
        assert!(matches!(events, Ok(count) if count > 0), "{events:?}");
    }

    #[test]
    fn final_alignment_error_releases_all_three_partial_columns() -> Result<(), PodViolation> {
        let counting = blaze_own::testing::Counting::new(test_alloc());
        let erased = blaze_own::Erased::new(&counting);
        let field = LayoutByteMap::char_layout(test_alloc())?;
        assert_eq!(
            LayoutByteMap::from_fields_with_repr(&[&field], None, MAX_LAYOUT_BYTES * 2, false, erased.handle()),
            Err(PodViolation::LayoutOverflow),
        );
        counting.assert_empty();
        Ok(())
    }

    #[test]
    fn invalid_alignment_cannot_produce_a_proof() {
        let alloc = test_alloc();
        for align in [0, 3] {
            assert_eq!(LayoutByteMap::all_bits_valid(6, align, Ty::ERROR, alloc), Err(PodViolation::LayoutOverflow));
            assert!(LayoutByteMap::reference_layout(align, Ty::ERROR, alloc).is_err());
            assert!(LayoutByteMap::from_fields_with_repr(&[], Some(align), 1, false, alloc).is_err());
            assert!(LayoutByteMap::from_fields_with_repr(&[], None, align, false, alloc).is_err());
            let zst = LayoutByteMap::zst(align, alloc);
            assert!(check_pod_layout(&zst).is_err());
            assert!(check_safe_transmute(&zst, &zst).is_err());
        }
        assert!(LayoutByteMap::restricted_scalar(3, 2, true, Ty::ERROR, alloc).is_err());
    }

    #[test]
    fn invalid_scalar_annotations_cannot_certify_empty_storage() -> Result<(), PodViolation> {
        let alloc = test_alloc();
        let mut nonzero = LayoutByteMap::zst(1, alloc);
        nonzero.mark_nonzero_scalar(0, Ty::ERROR)?;
        let mut restricted = LayoutByteMap::zst(1, alloc);
        restricted.mark_restricted_scalar(0, false, Ty::ERROR)?;
        for map in [&nonzero, &restricted] {
            assert!(check_pod_layout(map).is_err());
            assert!(check_zeroable_layout(map).is_err());
            assert!(check_safe_transmute(map, map).is_err());
        }
        Ok(())
    }

    #[test]
    fn arrays_preserve_element_layout_without_walking_empty_bytes() -> Result<(), PodViolation> {
        let alloc = test_alloc();
        let opaque = LayoutByteMap::unsized_or_opaque(alloc);
        assert_eq!(LayoutByteMap::array_of(&opaque, 0, alloc), Err(PodViolation::UnsizedOrOpaque { field: 0 }));
        let mut elem = LayoutByteMap::zst(8, alloc);
        elem.mark_drop_glue(0);
        let array = LayoutByteMap::array_of(&elem, u32::MAX, alloc)?;
        assert_eq!((array.size(), array.align()), (0, 8));
        assert_eq!(check_pod_layout(&array), Err(PodViolation::DropGlue { field: 0 }));
        Ok(())
    }

    #[test]
    fn equal_zero_validity_does_not_prove_predicate_inclusion() -> Result<(), PodViolation> {
        let alloc = test_alloc();
        let a = LayoutByteMap::restricted_scalar(2, 2, true, Ty::ERROR, alloc)?;
        let b = LayoutByteMap::restricted_scalar(2, 2, true, Ty::ERROR, alloc)?;
        assert!(check_safe_transmute(&a, &a).is_ok());
        assert_eq!(check_safe_transmute(&a, &b),
            Err(TransmuteViolation::ScalarConstraintMismatch { offset: 0, len: 2 }));
        let c = LayoutByteMap::char_layout(alloc)?;
        let src = LayoutByteMap::array_of(&c, 128, alloc)?;
        let dst = LayoutByteMap::array_of(&c, 128, alloc)?;
        assert!(check_safe_transmute(&src, &dst).is_ok());
        Ok(())
    }

    #[test]
    fn byte_masks_round_trip_all_words_and_the_last_range() -> Result<(), &'static str> {
        const MASK: [u64; 4] = [5, 5, 5, (1u64 << 63) | 1];
        const RANGES: Option<ValidByteRanges> = ValidByteRanges::from_bitmask(MASK);
        let ranges = RANGES.ok_or("eight runs")?;
        assert_eq!(ranges.as_slice().len(), MAX_VALID_BYTE_RANGES);
        assert_eq!(ranges.bitmask(), MASK);
        assert!(ranges.contains(255));
        assert!(!ranges.contains(254));
        assert!(ValidByteRanges::from_bitmask([21, 5, 5, MASK[3]]).is_none());
        Ok(())
    }

    #[test]
    fn byte_union_capacity_cannot_hide_possible_source_values() -> Result<(), &'static str> {
        let even = ValidByteRanges::from_bitmask([0x5555, 0, 0, 0]).ok_or("eight runs")?;
        let ninth = ValidByteRanges::from_range(16, 16).ok_or("singleton")?;
        let union = BitValidity::Restricted { valid_ranges: even }
            .union(BitValidity::Restricted { valid_ranges: ninth });
        assert!(!union.is_transmute_subset_of(BitValidity::Restricted { valid_ranges: even }));
        Ok(())
    }

    #[test]
    fn accepts_integers_floats_arrays_and_padding_free_structs() -> Result<(), PodViolation> {
        let alloc = test_alloc();
        let u8_map = LayoutByteMap::all_bits_valid(1, 1, Ty::uint(UintTy::U8), alloc)?;
        let u16_map = LayoutByteMap::all_bits_valid(2, 2, Ty::uint(UintTy::U16), alloc)?;
        let u32_map = LayoutByteMap::all_bits_valid(4, 4, Ty::uint(UintTy::U32), alloc)?;
        let f64_map = LayoutByteMap::all_bits_valid(8, 8, Ty::float(FloatTy::F64), alloc)?;
        let i64_map = LayoutByteMap::all_bits_valid(8, 8, Ty::int(IntTy::I64), alloc)?;

        let p_u32 = check_pod_layout(&u32_map)?;
        assert_eq!(p_u32.size(), 4);
        assert_eq!(p_u32.align(), 4);
        assert_eq!(p_u32.into_zeroable().size(), 4);
        assert_eq!(p_u32.into_no_padding().align(), 4);

        assert!(check_pod_layout(&f64_map).is_ok());
        assert!(check_pod_layout(&i64_map).is_ok());

        // Fixed array `[u32; 4]` = 16 bytes, align 4, zero padding.
        let arr = LayoutByteMap::array_of(&u32_map, 4, alloc)?;
        let p_arr = check_pod_layout(&arr)?;
        assert_eq!(p_arr.size(), 16);
        assert_eq!(p_arr.align(), 4);

        // Aligned struct `{ a: u32, b: u16, c: u16 }` = 8 bytes, align 4, zero holes.
        let header = LayoutByteMap::from_fields(&[&u32_map, &u16_map, &u16_map], false, false, alloc)?;
        let p_hdr = check_pod_layout(&header)?;
        assert_eq!(p_hdr.size(), 8);
        assert_eq!(p_hdr.align(), 4);

        // Packed struct `#[repr(packed)] (u8, u32)` = 5 bytes, align 1, zero holes!
        let packed = LayoutByteMap::from_fields(&[&u8_map, &u32_map], true, false, alloc)?;
        let p_packed = check_pod_layout(&packed)?;
        assert_eq!(p_packed.size(), 5);
        assert_eq!(p_packed.align(), 1);

        // ZST `()` is trivially Pod & Zeroable.
        let unit = LayoutByteMap::zst(1, alloc);
        let p_unit = check_pod_layout(&unit)?;
        assert_eq!(p_unit.size(), 0);
        assert!(check_zeroable_layout(&unit).is_ok());
        Ok(())
    }

    #[test]
    fn rejects_bool_nonzero_padding_hole_refs_raw_ptrs_drop_and_non_exhaustive() -> Result<(), PodViolation> {
        let alloc = test_alloc();
        let u8_map = LayoutByteMap::all_bits_valid(1, 1, Ty::uint(UintTy::U8), alloc)?;
        let u32_map = LayoutByteMap::all_bits_valid(4, 4, Ty::uint(UintTy::U32), alloc)?;

        // 1. `bool`: rejected by Pod, accepted by Zeroable & NoPadding.
        let bool_map = LayoutByteMap::bool_layout(alloc)?;
        assert_eq!(
            check_pod_layout(&bool_map),
            Err(PodViolation::RestrictedBitPattern { field: 0, ty: Ty::BOOL })
        );
        assert!(check_zeroable_layout(&bool_map).is_ok());
        assert!(check_no_padding_layout(&bool_map).is_ok());

        // 2. `NonZeroU32`: rejected by BOTH Pod and Zeroable, accepted by NoPadding.
        let nz32 = LayoutByteMap::non_zero_int(4, 4, Ty::uint(UintTy::U32), alloc)?;
        assert_eq!(
            check_pod_layout(&nz32),
            Err(PodViolation::RestrictedBitPattern { field: 0, ty: Ty::uint(UintTy::U32) })
        );
        assert_eq!(
            check_zeroable_layout(&nz32),
            Err(PodViolation::RestrictedBitPattern { field: 0, ty: Ty::uint(UintTy::U32) })
        );
        assert!(check_no_padding_layout(&nz32).is_ok());

        // 3. `char`: rejected by Pod, accepted by Zeroable & NoPadding.
        let char_map = LayoutByteMap::char_layout(alloc)?;
        assert_eq!(
            check_pod_layout(&char_map),
            Err(PodViolation::RestrictedBitPattern { field: 0, ty: Ty::CHAR })
        );
        assert!(check_zeroable_layout(&char_map).is_ok());
        assert!(check_no_padding_layout(&char_map).is_ok());

        // 4. `(u8, u32)` non-packed: 3-byte padding hole at offset 1!
        let padded = LayoutByteMap::from_fields(&[&u8_map, &u32_map], false, false, alloc)?;
        assert_eq!(padded.size(), 8);
        assert_eq!(check_pod_layout(&padded), Err(PodViolation::PaddingHole { offset: 1, len: 3 }));
        assert_eq!(
            check_no_padding_layout(&padded),
            Err(PodViolation::PaddingHole { offset: 1, len: 3 })
        );
        // Zeroing `(u8, u32)` is still valid!
        assert!(check_zeroable_layout(&padded).is_ok());

        // 5. Trailing padding `(u32, u8)`: 3-byte hole at offset 5..8.
        let trail = LayoutByteMap::from_fields(&[&u32_map, &u8_map], false, false, alloc)?;
        assert_eq!(check_pod_layout(&trail), Err(PodViolation::PaddingHole { offset: 5, len: 3 }));

        // 6. `&T` reference: rejected by both Pod and Zeroable.
        let ref_map = LayoutByteMap::reference_layout(8, Ty::ERROR, alloc)?;
        let with_ref = LayoutByteMap::from_fields(&[&u32_map, &u32_map, &ref_map], false, false, alloc)?;
        assert_eq!(check_pod_layout(&with_ref), Err(PodViolation::PointerOrRef { field: 2 }));
        assert_eq!(check_no_padding_layout(&with_ref), Err(PodViolation::PointerOrRef { field: 2 }));
        assert_eq!(check_zeroable_layout(&with_ref), Err(PodViolation::PointerOrRef { field: 2 }));

        // 7. `*const T` raw pointer: rejected by Pod, allowed by Zeroable (null ptr is valid).
        let ptr_map = LayoutByteMap::raw_ptr_layout(8, Ty::ERROR, alloc)?;
        assert_eq!(check_pod_layout(&ptr_map), Err(PodViolation::PointerOrRef { field: 0 }));
        assert_eq!(check_no_padding_layout(&ptr_map), Err(PodViolation::PointerOrRef { field: 0 }));
        assert!(check_zeroable_layout(&ptr_map).is_ok());

        // 8. Drop glue: rejected by Pod.
        let with_drop = LayoutByteMap::from_fields(&[&u32_map], false, true, alloc)?;
        assert_eq!(check_pod_layout(&with_drop), Err(PodViolation::DropGlue { field: 0 }));
        assert_eq!(check_no_padding_layout(&with_drop), Err(PodViolation::DropGlue { field: 0 }));
        assert_eq!(check_zeroable_layout(&with_drop), Err(PodViolation::DropGlue { field: 0 }));

        // 9. `#[non_exhaustive]` enum: rejected by Pod and Zeroable.
        let non_ex = LayoutByteMap::non_exhaustive_enum(1, 1, alloc)?;
        assert_eq!(check_pod_layout(&non_ex), Err(PodViolation::NonExhaustiveEnum));
        assert_eq!(check_zeroable_layout(&non_ex), Err(PodViolation::NonExhaustiveEnum));
        Ok(())
    }

    #[test]
    fn safe_transmute_widening_vs_narrowing_and_padding_leak() -> Result<(), PodError> {
        let alloc = test_alloc();
        let u8_map = LayoutByteMap::all_bits_valid(1, 1, Ty::uint(UintTy::U8), alloc)?;
        let u16_map = LayoutByteMap::all_bits_valid(2, 2, Ty::uint(UintTy::U16), alloc)?;
        let u32_map = LayoutByteMap::all_bits_valid(4, 4, Ty::uint(UintTy::U32), alloc)?;
        let bool_map = LayoutByteMap::bool_layout(alloc)?;
        let nz32 = LayoutByteMap::non_zero_int(4, 4, Ty::uint(UintTy::U32), alloc)?;
        let char_map = LayoutByteMap::char_layout(alloc)?;

        // Widening `bool -> u8` is ALLOWED (`{0, 1} ⊆ 0..=255`).
        let proof = check_safe_transmute(&bool_map, &u8_map)?;
        assert_eq!(proof.size(), 1);
        assert!(proof.is_ref_cast_aligned());

        // Narrowing `u8 -> bool` is REFUSED (`0..=255 ⊄ {0, 1}`).
        assert_eq!(
            check_safe_transmute(&u8_map, &bool_map),
            Err(TransmuteViolation::InvalidBitPattern {
                offset: 0,
                src: BitValidity::AllBitsValid,
                dst: BitValidity::Restricted { valid_ranges: ValidByteRanges::BOOL },
            })
        );

        // Widening `NonZeroU32 -> u32` ALLOWED; narrowing `u32 -> NonZeroU32` REFUSED!
        assert!(check_safe_transmute(&nz32, &u32_map).is_ok());
        assert_eq!(
            check_safe_transmute(&u32_map, &nz32),
            Err(TransmuteViolation::ScalarConstraintMismatch { offset: 0, len: 4 })
        );
        // Same-constraint `NonZeroU32 -> NonZeroU32` ALLOWED!
        assert!(check_safe_transmute(&nz32, &nz32).is_ok());

        // Widening `char -> u32` ALLOWED; narrowing `u32 -> char` REFUSED!
        assert!(check_safe_transmute(&char_map, &u32_map).is_ok());
        assert!(matches!(
            check_safe_transmute(&u32_map, &char_map),
            Err(TransmuteViolation::InvalidBitPattern { offset: 2, .. })
        ));
        assert!(check_safe_transmute(&char_map, &char_map).is_ok());

        // Size mismatch `u16 -> u32` REFUSED!
        assert_eq!(
            check_safe_transmute(&u16_map, &u32_map),
            Err(TransmuteViolation::SizeMismatch { src_size: 2, dst_size: 4 })
        );

        // Padding leak: `(u8, u32) -> [u8; 8]` REFUSED (bytes 1..4 are uninit padding)!
        let padded = LayoutByteMap::from_fields(&[&u8_map, &u32_map], false, false, alloc)?;
        let bytes8 = LayoutByteMap::array_of(&u8_map, 8, alloc)?;
        assert_eq!(
            check_safe_transmute(&padded, &bytes8),
            Err(TransmuteViolation::PaddingLeak { offset: 1, len: 3 })
        );

        // Reverse direction `[u8; 8] -> (u8, u32)` ALLOWED (initialized bytes into dst padding)!
        let rev = check_safe_transmute(&bytes8, &padded)?;
        assert_eq!(rev.size(), 8);
        assert!(!rev.is_ref_cast_aligned()); // align 1 < align 4

        // `PodError` conversion via `enum_from!`.
        let err: PodError = PodViolation::NonExhaustiveEnum.into();
        assert_eq!(err, PodError::Pod(PodViolation::NonExhaustiveEnum));
        let err2: PodError = TransmuteViolation::DropGlue.into();
        assert_eq!(err2, PodError::Transmute(TransmuteViolation::DropGlue));
        Ok(())
    }

    #[test]
    fn invalid_repr_overalign_padding_and_nonzero_scalar_constraints() -> Result<(), PodViolation> {
        let alloc = test_alloc();
        let u8_map = LayoutByteMap::all_bits_valid(1, 1, Ty::uint(UintTy::U8), alloc)?;
        let u32_map = LayoutByteMap::all_bits_valid(4, 4, Ty::uint(UintTy::U32), alloc)?;

        // 1. `#[repr(Rust)]` struct is rejected for Pod (`InvalidRepr { field: None }`), accepted for Zeroable.
        let mut rust_repr = LayoutByteMap::from_fields(&[&u32_map, &u32_map], false, false, alloc)?;
        rust_repr.mark_invalid_repr();
        assert_eq!(check_pod_layout(&rust_repr), Err(PodViolation::InvalidRepr { field: None }));
        assert!(check_zeroable_layout(&rust_repr).is_ok());

        // 2. Nested `#[repr(Rust)]` struct inside `#[repr(C)]` reports `InvalidRepr { field: Some(1) }`.
        let outer = LayoutByteMap::from_fields(&[&u32_map, &rust_repr], false, false, alloc)?;
        assert_eq!(check_pod_layout(&outer), Err(PodViolation::InvalidRepr { field: Some(1) }));
        assert_eq!(check_no_padding_layout(&outer), Err(PodViolation::InvalidRepr { field: Some(1) }));
        assert_eq!(check_safe_transmute(&outer, &outer), Err(TransmuteViolation::UnsizedOrOpaque));
        assert!(check_zeroable_layout(&outer).is_ok());

        // 3. `#[repr(C, align(16))]` on single `u32` introduces 12-byte trailing padding hole at offset 4.
        let over_aligned = LayoutByteMap::from_fields_with_repr(&[&u32_map], None, 16, false, alloc)?;
        assert_eq!(over_aligned.size(), 16);
        assert_eq!(over_aligned.align(), 16);
        assert_eq!(
            check_pod_layout(&over_aligned),
            Err(PodViolation::PaddingHole { offset: 4, len: 12 })
        );

        // 4. `#[repr(C, packed(2))]` on `(u8, u32)` has 1-byte hole at offset 1.
        let packed2 = LayoutByteMap::from_fields_with_repr(&[&u8_map, &u32_map], Some(2), 1, false, alloc)?;
        assert_eq!(packed2.size(), 6);
        assert_eq!(packed2.align(), 2);
        assert_eq!(
            check_pod_layout(&packed2),
            Err(PodViolation::PaddingHole { offset: 1, len: 1 })
        );

        // 5. Padding diagnostic names the offset/len and suggests reorder or explicit `_pad`.
        let mut msg = blaze_own::FixedString::<256>::new();
        assert!(core::fmt::write(&mut msg, format_args!("{}", PodViolation::PaddingHole { offset: 1, len: 3 })).is_ok());
        assert!(msg.as_str().contains("_pad: [u8; 3]"), "padding suggestion: {}", msg.as_str());
        assert!(msg.as_str().contains("reorder"), "padding suggestion: {}", msg.as_str());

        // 6. `mark_nonzero_scalar` rejects both Pod and Zeroable.
        let mut nz_wrap = LayoutByteMap::from_fields(&[&u32_map], false, false, alloc)?;
        nz_wrap.mark_nonzero_scalar(0, Ty::uint(UintTy::U32))?;
        assert!(matches!(check_pod_layout(&nz_wrap), Err(PodViolation::RestrictedBitPattern { .. })));
        assert!(matches!(check_zeroable_layout(&nz_wrap), Err(PodViolation::RestrictedBitPattern { .. })));
        Ok(())
    }
}
