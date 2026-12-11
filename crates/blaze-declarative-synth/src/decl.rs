//! Spec-Only Function Declarations (`src/decl.rs`).
//!
//! Defines pure declarative function contracts (`SpecOnlyFn`) with **zero hand-written
//! implementation body**: callers specify parameter types + QTT usage, return type,
//! `requires` preconditions, `ensures` relational/behavioral postconditions, optimization
//! objective, and target silicon chip.
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, zero heap allocation, zero `as` casts.

use core::ops::{Index, IndexMut};

use blaze_blake3::Hasher;

/// Maximum number of parameters on a [`SpecOnlyFn`].
pub const MAX_PARAMS: usize = 8;

/// Maximum number of `requires` or `ensures` properties on a [`SpecOnlyFn`].
pub const MAX_PROPS: usize = 12;

/// Error returned when a fixed-capacity zero-allocation collection is full.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CapacityExceeded {
    pub capacity: usize,
}

/// Zero-allocation fixed-capacity sequence for `Copy` items.
#[derive(Clone, Copy, Debug)]
pub struct FixedVec<T: Copy, const N: usize> {
    items: [T; N],
    len: usize,
}

impl<T: Copy + PartialEq, const N: usize> PartialEq for FixedVec<T, N> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: Copy + Eq, const N: usize> Eq for FixedVec<T, N> {}

impl<T: Copy, const N: usize> FixedVec<T, N> {
    /// Creates an empty vector pre-filled internally with `fill`.
    #[inline]
    pub const fn new(fill: T) -> Self {
        Self { items: [fill; N], len: 0 }
    }

    /// Number of stored elements.
    #[inline]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// True if no elements are stored.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// True if no additional elements can be pushed.
    #[inline]
    pub const fn is_full(&self) -> bool {
        self.len >= N
    }

    /// Appends `value`, returning [`CapacityExceeded`] if full.
    #[inline]
    pub fn push(&mut self, value: T) -> Result<(), CapacityExceeded> {
        if self.len >= N {
            return Err(CapacityExceeded { capacity: N });
        }
        self.items[self.len] = value;
        self.len += 1;
        Ok(())
    }

    /// Appends `value` if spare capacity remains, ignoring overflow for bounded traces/pools.
    #[inline]
    pub fn push_saturating(&mut self, value: T) {
        if self.len < N {
            self.items[self.len] = value;
            self.len += 1;
        }
    }

    /// Removes all elements.
    #[inline]
    pub fn clear(&mut self) {
        self.len = 0;
    }

    /// Returns a slice of the stored elements.
    #[inline]
    pub fn as_slice(&self) -> &[T] {
        &self.items[..self.len]
    }

    /// Returns a mutable slice of the stored elements.
    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        &mut self.items[..self.len]
    }

    /// Returns a reference to the element at `index`, if in bounds.
    #[inline]
    pub fn get(&self, index: usize) -> Option<&T> {
        self.as_slice().get(index)
    }

    /// Iterates over stored elements by reference.
    #[inline]
    pub fn iter(&self) -> core::slice::Iter<'_, T> {
        self.as_slice().iter()
    }
}

impl<T: Copy, const N: usize> Index<usize> for FixedVec<T, N> {
    type Output = T;

    #[inline]
    fn index(&self, index: usize) -> &Self::Output {
        &self.as_slice()[index]
    }
}

impl<T: Copy, const N: usize> IndexMut<usize> for FixedVec<T, N> {
    #[inline]
    fn index_mut(&mut self, index: usize) -> &mut Self::Output {
        &mut self.as_mut_slice()[index]
    }
}

/// Zero-allocation fixed-capacity UTF-8 text buffer.
#[derive(Clone, Copy, Debug)]
pub struct FixedStr<const N: usize> {
    bytes: [u8; N],
    len: usize,
}

impl<const N: usize> PartialEq for FixedStr<N> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.as_bytes() == other.as_bytes()
    }
}

impl<const N: usize> Eq for FixedStr<N> {}

impl<const N: usize> Default for FixedStr<N> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize> FixedStr<N> {
    /// Creates an empty UTF-8 buffer.
    #[inline]
    pub const fn new() -> Self {
        Self { bytes: [0u8; N], len: 0 }
    }

    /// Byte length of the stored string.
    #[inline]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// True if empty.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Stored UTF-8 string slice.
    #[inline]
    pub fn as_str(&self) -> &str {
        core::str::from_utf8(&self.bytes[..self.len]).unwrap_or_default()
    }

    /// Stored raw UTF-8 bytes.
    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }

    /// Appends a UTF-8 string slice, failing if capacity would be exceeded.
    pub fn push_str(&mut self, text: &str) -> Result<(), CapacityExceeded> {
        let src = text.as_bytes();
        let end = self.len.saturating_add(src.len());
        if end > N {
            return Err(CapacityExceeded { capacity: N });
        }
        self.bytes[self.len..end].copy_from_slice(src);
        self.len = end;
        Ok(())
    }

    /// Appends a UTF-8 string slice, truncating at a valid UTF-8 boundary if full.
    pub fn push_str_truncating(&mut self, text: &str) {
        let remaining = N.saturating_sub(self.len);
        if remaining == 0 {
            return;
        }
        let mut take = text.len().min(remaining);
        while take > 0 && !text.is_char_boundary(take) {
            take -= 1;
        }
        let end = self.len + take;
        self.bytes[self.len..end].copy_from_slice(&text.as_bytes()[..take]);
        self.len = end;
    }

    /// Appends an unsigned 64-bit decimal integer.
    pub fn push_u64(&mut self, mut value: u64) -> Result<(), CapacityExceeded> {
        let mut digits = [0u8; 20];
        let mut count = 0usize;
        if value == 0 {
            digits[0] = b'0';
            count = 1;
        } else {
            while value > 0 {
                let rem = u8::try_from(value % 10).unwrap_or(0);
                digits[count] = b'0' + rem;
                count += 1;
                value /= 10;
            }
            digits[..count].reverse();
        }
        let s = core::str::from_utf8(&digits[..count]).unwrap_or_default();
        self.push_str(s)
    }

    /// Appends a signed 64-bit decimal integer.
    pub fn push_i64(&mut self, value: i64) -> Result<(), CapacityExceeded> {
        if value < 0 {
            self.push_str("-")?;
            self.push_u64(value.unsigned_abs())
        } else {
            self.push_u64(value.unsigned_abs())
        }
    }

    /// Appends a lower-case hex representation of `bytes`.
    pub fn push_hex(&mut self, bytes: &[u8]) -> Result<(), CapacityExceeded> {
        const HEX: [u8; 16] = *b"0123456789abcdef";
        for &b in bytes {
            let hi = usize::from(b >> 4);
            let lo = usize::from(b & 0x0f);
            let pair = [HEX[hi], HEX[lo]];
            let s = core::str::from_utf8(&pair).unwrap_or_default();
            self.push_str(s)?;
        }
        Ok(())
    }
}

/// Quantitative Type Theory (QTT) usage multiplicity for a parameter.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum QttUsage {
    /// Zero-runtime-cost erased proof/ghost parameter (must not be read at runtime).
    Erased,
    /// Linear resource parameter (consumed exactly once).
    Linear,
    /// Unrestricted runtime value parameter.
    Unrestricted,
}

impl QttUsage {
    /// Stable wire tag for canonical BLAKE3 hashing.
    #[inline]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Erased => 0,
            Self::Linear => 1,
            Self::Unrestricted => 2,
        }
    }
}

/// Declarative value type supported by [`SpecOnlyFn`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SpecTy {
    U64,
    I64,
    Bool,
    SliceI64,
    OptionUsize,
    OptionI64,
    TableRef { schema_id: u32 },
}

impl SpecTy {
    /// Stable wire tag for canonical BLAKE3 hashing.
    #[inline]
    pub const fn tag(self) -> u8 {
        match self {
            Self::U64 => 1,
            Self::I64 => 2,
            Self::Bool => 3,
            Self::SliceI64 => 4,
            Self::OptionUsize => 5,
            Self::OptionI64 => 6,
            Self::TableRef { .. } => 7,
        }
    }
}

/// One declared input parameter of a [`SpecOnlyFn`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ParamDecl {
    pub name: &'static str,
    pub ty: SpecTy,
    pub qtt_usage: QttUsage,
}

impl ParamDecl {
    /// Empty sentinel for zero-allocation stack storage.
    #[inline]
    pub const fn empty() -> Self {
        Self { name: "", ty: SpecTy::I64, qtt_usage: QttUsage::Unrestricted }
    }

    /// Constructs an unrestricted runtime parameter.
    #[inline]
    pub const fn new(name: &'static str, ty: SpecTy) -> Self {
        Self { name, ty, qtt_usage: QttUsage::Unrestricted }
    }

    /// Constructs a parameter with an explicit QTT usage multiplicity.
    #[inline]
    pub const fn with_qtt(name: &'static str, ty: SpecTy, qtt_usage: QttUsage) -> Self {
        Self { name, ty, qtt_usage }
    }
}

/// Optimization objective driving candidate synthesis and physical plan costing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SynthObjective {
    /// Minimize end-to-end single-call latency (cycles).
    Latency,
    /// Maximize streaming throughput (SIMD utilization and parallel lanes).
    Throughput,
    /// Minimize emitted code footprint and scratch memory.
    CodeSize,
    /// Minimize memory traffic and dynamic energy per call.
    Energy,
    /// Weighted balance of latency, cache lines, and memory footprint.
    Balanced,
}

impl SynthObjective {
    /// Stable wire tag for canonical BLAKE3 hashing.
    #[inline]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Latency => 1,
            Self::Throughput => 2,
            Self::CodeSize => 3,
            Self::Energy => 4,
            Self::Balanced => 5,
        }
    }

    /// Canonical identifier string.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Latency => "latency",
            Self::Throughput => "throughput",
            Self::CodeSize => "code_size",
            Self::Energy => "energy",
            Self::Balanced => "balanced",
        }
    }
}

/// Target silicon microarchitecture used by cost modeling, planning, and cache keying.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TargetChip {
    AppleM5Max,
    AppleM4Max,
    AmdZen5Avx512,
    IntelEmeraldRapids,
    ArmNeoverseV2,
    GenericScalar,
}

impl TargetChip {
    /// Stable wire tag for canonical BLAKE3 hashing.
    #[inline]
    pub const fn tag(self) -> u8 {
        match self {
            Self::AppleM5Max => 1,
            Self::AppleM4Max => 2,
            Self::AmdZen5Avx512 => 3,
            Self::IntelEmeraldRapids => 4,
            Self::ArmNeoverseV2 => 5,
            Self::GenericScalar => 6,
        }
    }

    /// Canonical chip identifier string.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::AppleM5Max => "apple-m5-max",
            Self::AppleM4Max => "apple-m4-max",
            Self::AmdZen5Avx512 => "amd-zen5-avx512",
            Self::IntelEmeraldRapids => "intel-emerald-rapids",
            Self::ArmNeoverseV2 => "arm-neoverse-v2",
            Self::GenericScalar => "generic-scalar",
        }
    }

    /// Native 64-bit SIMD lane count per vector instruction.
    #[inline]
    pub const fn simd_lanes_i64(self) -> u16 {
        match self {
            Self::AppleM5Max | Self::ArmNeoverseV2 => 4,
            Self::AppleM4Max => 2,
            Self::AmdZen5Avx512 | Self::IntelEmeraldRapids => 8,
            Self::GenericScalar => 1,
        }
    }

    /// Hardware cache-line size in bytes.
    #[inline]
    pub const fn cache_line_bytes(self) -> u16 {
        match self {
            Self::AppleM5Max | Self::AppleM4Max => 128,
            Self::AmdZen5Avx512
            | Self::IntelEmeraldRapids
            | Self::ArmNeoverseV2
            | Self::GenericScalar => 64,
        }
    }

    /// Parallel worker lanes available for tree reductions.
    #[inline]
    pub const fn parallel_cores(self) -> u16 {
        match self {
            Self::AppleM5Max => 16,
            Self::AppleM4Max => 12,
            Self::AmdZen5Avx512 | Self::IntelEmeraldRapids => 32,
            Self::ArmNeoverseV2 => 64,
            Self::GenericScalar => 1,
        }
    }

    /// Branch misprediction penalty in cycles.
    #[inline]
    pub const fn branch_mispredict_cycles(self) -> u64 {
        match self {
            Self::AppleM5Max | Self::AppleM4Max => 12,
            Self::AmdZen5Avx512 => 14,
            Self::IntelEmeraldRapids => 16,
            Self::ArmNeoverseV2 => 13,
            Self::GenericScalar => 15,
        }
    }
}

/// Reference to a parameter, the synthesized return value, or an inline constant.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ValueRef {
    /// Positional index into [`SpecOnlyFn::params`].
    Param(u8),
    /// Synthesized function return value.
    Output,
    /// Inline signed 64-bit constant.
    ConstI64(i64),
}

/// Associative binary operator usable in [`SpecProp::Associative`] and parallel reductions.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AssocOp {
    Add,
    Mul,
    BitAnd,
    BitOr,
    BitXor,
    Min,
    Max,
}

impl AssocOp {
    /// Stable wire tag for canonical BLAKE3 hashing.
    #[inline]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Add => 1,
            Self::Mul => 2,
            Self::BitAnd => 3,
            Self::BitOr => 4,
            Self::BitXor => 5,
            Self::Min => 6,
            Self::Max => 7,
        }
    }

    /// Identity element for reducing an empty sequence.
    #[inline]
    pub const fn identity(self) -> i64 {
        match self {
            Self::Add | Self::BitOr | Self::BitXor => 0,
            Self::Mul => 1,
            Self::BitAnd => -1,
            Self::Min => i64::MAX,
            Self::Max => i64::MIN,
        }
    }

    /// Applies the associative operator with wrapping semantics for arithmetic.
    #[inline]
    pub const fn apply(self, lhs: i64, rhs: i64) -> i64 {
        match self {
            Self::Add => lhs.wrapping_add(rhs),
            Self::Mul => lhs.wrapping_mul(rhs),
            Self::BitAnd => lhs & rhs,
            Self::BitOr => lhs | rhs,
            Self::BitXor => lhs ^ rhs,
            Self::Min => {
                if lhs < rhs {
                    lhs
                } else {
                    rhs
                }
            }
            Self::Max => {
                if lhs > rhs {
                    lhs
                } else {
                    rhs
                }
            }
        }
    }

    /// Reduces a slice left-to-right using [`Self::identity`] and [`Self::apply`].
    pub fn fold_slice(self, slice: &[i64]) -> i64 {
        let mut acc = self.identity();
        for &item in slice {
            acc = self.apply(acc, item);
        }
        acc
    }

    /// Canonical name string for Lean obligations and diagnostics.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Add => "add",
            Self::Mul => "mul",
            Self::BitAnd => "bitand",
            Self::BitOr => "bitor",
            Self::BitXor => "bitxor",
            Self::Min => "min",
            Self::Max => "max",
        }
    }
}

/// Declarative relational or behavioral invariant attached to `requires` or `ensures`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SpecProp {
    /// Target sequence is sorted in ascending (`true`) or descending (`false`) order.
    IsSorted { target: ValueRef, ascending: bool },
    /// `rhs` is an exact multiset permutation of `lhs`.
    IsPermutation { lhs: ValueRef, rhs: ValueRef },
    /// `seq[index] == expected`.
    ElementAtEquals { seq: ValueRef, index: ValueRef, expected: ValueRef },
    /// Lookup invariant: `found_idx = Some(i)` implies `seq[i] == key`, and `None` implies `key` is absent.
    FoundMatchesKey { seq: ValueRef, key: ValueRef, found_idx: ValueRef },
    /// All elements in `target` are pairwise distinct.
    UniqueElements { target: ValueRef },
    /// Scalar value or every element of a sequence lies within `[min, max]`.
    InRange { target: ValueRef, min: i64, max: i64 },
    /// Exact bit-level / structural equality between `lhs` and `rhs`.
    BitEq { lhs: ValueRef, rhs: ValueRef },
    /// `inverse(forward(target)) == target` identified by deterministic transform tags.
    RoundTripInverse { forward_tag: u32, inverse_tag: u32, target: ValueRef },
    /// Sequence is monotonically non-decreasing (or strictly increasing when `strictly == true`).
    Monotonic { target: ValueRef, strictly: bool },
    /// Target output equals the associative reduction of `input` under `op`.
    Associative { op: AssocOp, input: ValueRef, output: ValueRef },
    /// Domain-specific custom predicate evaluated by a pluggable oracle.
    CustomPredicate { id: u32, name: &'static str, target: ValueRef },
}

impl SpecProp {
    /// Empty sentinel for zero-allocation stack storage.
    #[inline]
    pub const fn sentinel() -> Self {
        Self::BitEq { lhs: ValueRef::Output, rhs: ValueRef::Output }
    }
}

/// Validation errors on a [`SpecOnlyFn`] declaration.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SpecDeclError {
    /// Function name is empty.
    EmptyName,
    /// Parameter name is empty.
    EmptyParamName { index: usize },
    /// Duplicate parameter name detected.
    DuplicateParamName { index: usize },
    /// A `SpecProp` references an out-of-bounds parameter index.
    InvalidParamRef { param_index: u8, param_count: usize },
    /// A `requires` clause refers to [`ValueRef::Output`], which does not exist pre-call.
    OutputReferencedInRequires,
    /// Spec has zero `ensures` clauses (completely unconstrained).
    MissingEnsures,
    /// `InRange` property has `min > max`.
    InvalidRange { min: i64, max: i64 },
    /// A `SpecProp` operand has an incompatible [`SpecTy`].
    TypeMismatch,
    /// Capacity limit exceeded while constructing the declaration.
    Capacity(CapacityExceeded),
}

/// Parameter list alias.
pub type ParamList = FixedVec<ParamDecl, MAX_PARAMS>;
/// Property list alias.
pub type PropList = FixedVec<SpecProp, MAX_PROPS>;

/// Spec-only function declaration with **zero implementation body**.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SpecOnlyFn {
    pub name: &'static str,
    pub params: ParamList,
    pub ret_ty: SpecTy,
    pub requires: PropList,
    pub ensures: PropList,
    pub objective: SynthObjective,
    pub target_chip: TargetChip,
}

impl SpecOnlyFn {
    /// Creates a new spec-only declaration with no parameters, preconditions, or postconditions yet.
    pub const fn new(
        name: &'static str,
        ret_ty: SpecTy,
        objective: SynthObjective,
        target_chip: TargetChip,
    ) -> Self {
        Self {
            name,
            params: FixedVec::new(ParamDecl::empty()),
            ret_ty,
            requires: FixedVec::new(SpecProp::sentinel()),
            ensures: FixedVec::new(SpecProp::sentinel()),
            objective,
            target_chip,
        }
    }

    /// Appends a parameter to the declaration.
    pub fn add_param(&mut self, param: ParamDecl) -> Result<u8, SpecDeclError> {
        let idx = self.params.len();
        self.params.push(param).map_err(SpecDeclError::Capacity)?;
        let idx_u8 = u8::try_from(idx)
            .map_err(|_| SpecDeclError::Capacity(CapacityExceeded { capacity: MAX_PARAMS }))?;
        Ok(idx_u8)
    }

    /// Appends a `requires` precondition.
    pub fn add_requires(&mut self, prop: SpecProp) -> Result<(), SpecDeclError> {
        self.requires.push(prop).map_err(SpecDeclError::Capacity)
    }

    /// Appends an `ensures` postcondition.
    pub fn add_ensures(&mut self, prop: SpecProp) -> Result<(), SpecDeclError> {
        self.ensures.push(prop).map_err(SpecDeclError::Capacity)
    }

    /// True if any `requires` or `ensures` property declares `IsSorted` on `target`.
    pub fn has_sorted_invariant(&self, target: ValueRef) -> bool {
        self.requires
            .iter()
            .chain(self.ensures.iter())
            .any(|p| matches!(p, SpecProp::IsSorted { target: t, .. } if *t == target))
    }

    /// True if `requires` declares ascending `IsSorted` on `target`.
    pub fn has_ascending_sorted_requires(&self, target: ValueRef) -> bool {
        self.requires.iter().any(|p| {
            matches!(p, SpecProp::IsSorted { target: t, ascending: true } if *t == target)
        })
    }

    /// True if any `ensures` property declares `IsPermutation` involving `Output`.
    pub fn has_output_permutation(&self) -> bool {
        self.ensures.iter().any(|p| {
            matches!(
                p,
                SpecProp::IsPermutation { lhs: ValueRef::Output, .. }
                    | SpecProp::IsPermutation { rhs: ValueRef::Output, .. }
            )
        })
    }

    /// Returns the first declared associative operator in `ensures` or `requires`, if any.
    pub fn associative_op(&self) -> Option<AssocOp> {
        for prop in self.ensures.iter().chain(self.requires.iter()) {
            if let SpecProp::Associative { op, .. } = *prop {
                return Some(op);
            }
        }
        None
    }

    /// Validates structural well-formedness of the declaration.
    pub fn validate(&self) -> Result<(), SpecDeclError> {
        if self.name.is_empty() {
            return Err(SpecDeclError::EmptyName);
        }
        if self.ensures.is_empty() {
            return Err(SpecDeclError::MissingEnsures);
        }
        for (i, param) in self.params.iter().enumerate() {
            if param.name.is_empty() {
                return Err(SpecDeclError::EmptyParamName { index: i });
            }
            for prev in &self.params.as_slice()[..i] {
                if prev.name == param.name {
                    return Err(SpecDeclError::DuplicateParamName { index: i });
                }
            }
        }
        for prop in self.requires.iter() {
            validate_prop(self, prop, true)?;
        }
        for prop in self.ensures.iter() {
            validate_prop(self, prop, false)?;
        }
        Ok(())
    }
}

fn resolve_val_ty(
    spec: &SpecOnlyFn,
    v: ValueRef,
    is_requires: bool,
) -> Result<SpecTy, SpecDeclError> {
    match v {
        ValueRef::Param(idx) => {
            let param_count = spec.params.len();
            let param = spec
                .params
                .get(usize::from(idx))
                .ok_or(SpecDeclError::InvalidParamRef { param_index: idx, param_count })?;
            Ok(param.ty)
        }
        ValueRef::Output => {
            if is_requires {
                return Err(SpecDeclError::OutputReferencedInRequires);
            }
            Ok(spec.ret_ty)
        }
        ValueRef::ConstI64(_) => Ok(SpecTy::I64),
    }
}

const fn is_seq_ty(ty: SpecTy) -> bool {
    matches!(ty, SpecTy::SliceI64 | SpecTy::TableRef { .. })
}

const fn is_int_ty(ty: SpecTy) -> bool {
    matches!(ty, SpecTy::I64 | SpecTy::U64)
}

fn validate_prop(
    spec: &SpecOnlyFn,
    prop: &SpecProp,
    is_requires: bool,
) -> Result<(), SpecDeclError> {
    match *prop {
        SpecProp::IsSorted { target, .. }
        | SpecProp::UniqueElements { target }
        | SpecProp::Monotonic { target, .. } => {
            let ty = resolve_val_ty(spec, target, is_requires)?;
            if !is_seq_ty(ty) {
                return Err(SpecDeclError::TypeMismatch);
            }
            Ok(())
        }
        SpecProp::RoundTripInverse { target, .. } | SpecProp::CustomPredicate { target, .. } => {
            let _ty = resolve_val_ty(spec, target, is_requires)?;
            Ok(())
        }
        SpecProp::InRange { target, min, max } => {
            if min > max {
                return Err(SpecDeclError::InvalidRange { min, max });
            }
            let ty = resolve_val_ty(spec, target, is_requires)?;
            if matches!(ty, SpecTy::Bool) {
                return Err(SpecDeclError::TypeMismatch);
            }
            Ok(())
        }
        SpecProp::IsPermutation { lhs, rhs } => {
            let lt = resolve_val_ty(spec, lhs, is_requires)?;
            let rt = resolve_val_ty(spec, rhs, is_requires)?;
            if !is_seq_ty(lt) || !is_seq_ty(rt) {
                return Err(SpecDeclError::TypeMismatch);
            }
            Ok(())
        }
        SpecProp::BitEq { lhs, rhs } => {
            let lt = resolve_val_ty(spec, lhs, is_requires)?;
            let rt = resolve_val_ty(spec, rhs, is_requires)?;
            if lt != rt {
                return Err(SpecDeclError::TypeMismatch);
            }
            Ok(())
        }
        SpecProp::ElementAtEquals { seq, index, expected } => {
            let st = resolve_val_ty(spec, seq, is_requires)?;
            let it = resolve_val_ty(spec, index, is_requires)?;
            let et = resolve_val_ty(spec, expected, is_requires)?;
            if !is_seq_ty(st)
                || !matches!(it, SpecTy::U64 | SpecTy::I64 | SpecTy::OptionUsize)
                || !is_int_ty(et)
            {
                return Err(SpecDeclError::TypeMismatch);
            }
            Ok(())
        }
        SpecProp::FoundMatchesKey { seq, key, found_idx } => {
            let st = resolve_val_ty(spec, seq, is_requires)?;
            let kt = resolve_val_ty(spec, key, is_requires)?;
            let ft = resolve_val_ty(spec, found_idx, is_requires)?;
            if !is_seq_ty(st)
                || !is_int_ty(kt)
                || !matches!(ft, SpecTy::OptionUsize | SpecTy::OptionI64 | SpecTy::Bool)
            {
                return Err(SpecDeclError::TypeMismatch);
            }
            Ok(())
        }
        SpecProp::Associative { input, output, .. } => {
            let it = resolve_val_ty(spec, input, is_requires)?;
            let ot = resolve_val_ty(spec, output, is_requires)?;
            if !is_seq_ty(it) || !is_int_ty(ot) {
                return Err(SpecDeclError::TypeMismatch);
            }
            Ok(())
        }
    }
}

fn hash_str(h: &mut Hasher, s: &str) {
    let bytes = s.as_bytes();
    let len_u64 = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    h.update(&len_u64.to_le_bytes());
    h.update(bytes);
}

fn hash_spec_ty(h: &mut Hasher, ty: SpecTy) {
    h.update(&[ty.tag()]);
    if let SpecTy::TableRef { schema_id } = ty {
        h.update(&schema_id.to_le_bytes());
    }
}

fn hash_value_ref(h: &mut Hasher, v: ValueRef) {
    match v {
        ValueRef::Param(idx) => {
            h.update(&[1u8, idx]);
        }
        ValueRef::Output => {
            h.update(&[2u8]);
        }
        ValueRef::ConstI64(c) => {
            h.update(&[3u8]);
            h.update(&c.to_le_bytes());
        }
    }
}

pub(crate) fn hash_spec_prop(h: &mut Hasher, prop: &SpecProp) {
    match *prop {
        SpecProp::IsSorted { target, ascending } => {
            h.update(&[1u8, u8::from(ascending)]);
            hash_value_ref(h, target);
        }
        SpecProp::IsPermutation { lhs, rhs } => {
            h.update(&[2u8]);
            hash_value_ref(h, lhs);
            hash_value_ref(h, rhs);
        }
        SpecProp::ElementAtEquals { seq, index, expected } => {
            h.update(&[3u8]);
            hash_value_ref(h, seq);
            hash_value_ref(h, index);
            hash_value_ref(h, expected);
        }
        SpecProp::FoundMatchesKey { seq, key, found_idx } => {
            h.update(&[4u8]);
            hash_value_ref(h, seq);
            hash_value_ref(h, key);
            hash_value_ref(h, found_idx);
        }
        SpecProp::UniqueElements { target } => {
            h.update(&[5u8]);
            hash_value_ref(h, target);
        }
        SpecProp::InRange { target, min, max } => {
            h.update(&[6u8]);
            hash_value_ref(h, target);
            h.update(&min.to_le_bytes());
            h.update(&max.to_le_bytes());
        }
        SpecProp::BitEq { lhs, rhs } => {
            h.update(&[7u8]);
            hash_value_ref(h, lhs);
            hash_value_ref(h, rhs);
        }
        SpecProp::RoundTripInverse { forward_tag, inverse_tag, target } => {
            h.update(&[8u8]);
            h.update(&forward_tag.to_le_bytes());
            h.update(&inverse_tag.to_le_bytes());
            hash_value_ref(h, target);
        }
        SpecProp::Monotonic { target, strictly } => {
            h.update(&[9u8, u8::from(strictly)]);
            hash_value_ref(h, target);
        }
        SpecProp::Associative { op, input, output } => {
            h.update(&[10u8, op.tag()]);
            hash_value_ref(h, input);
            hash_value_ref(h, output);
        }
        SpecProp::CustomPredicate { id, name, target } => {
            h.update(&[11u8]);
            h.update(&id.to_le_bytes());
            hash_str(h, name);
            hash_value_ref(h, target);
        }
    }
}

/// Feeds the complete canonical representation of `spec` (name, params, QTT, return type,
/// `requires`, `ensures`, `target_chip`, `objective`) into a BLAKE3 [`Hasher`].
pub fn hash_spec_canonical(h: &mut Hasher, spec: &SpecOnlyFn) {
    hash_str(h, spec.name);
    let param_len = u64::try_from(spec.params.len()).unwrap_or(u64::MAX);
    h.update(&param_len.to_le_bytes());
    for param in spec.params.iter() {
        hash_str(h, param.name);
        hash_spec_ty(h, param.ty);
        h.update(&[param.qtt_usage.tag()]);
    }
    hash_spec_ty(h, spec.ret_ty);

    let req_len = u64::try_from(spec.requires.len()).unwrap_or(u64::MAX);
    h.update(&req_len.to_le_bytes());
    for prop in spec.requires.iter() {
        hash_spec_prop(h, prop);
    }

    let ens_len = u64::try_from(spec.ensures.len()).unwrap_or(u64::MAX);
    h.update(&ens_len.to_le_bytes());
    for prop in spec.ensures.iter() {
        hash_spec_prop(h, prop);
    }

    h.update(&[spec.target_chip.tag()]);
    hash_str(h, spec.target_chip.as_str());
    h.update(&[spec.objective.tag()]);
    hash_str(h, spec.objective.as_str());
}
