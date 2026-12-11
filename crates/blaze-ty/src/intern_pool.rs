//! Zig-style dense `u32` hash-consed [`InternPool`], Enum-SoA storage, and path-halving
//! [`InferUnifyTable`] for canonical 1-cycle (`a == b`) type/const equality.
//!
//! # Layout (Rule 11, Rule 51, Rule 95)
//!
//! - **Enum-SoA row slab (`Soa<(TyTag, u32, u32)>`)**: a single alignment-sorted allocation holding
//!   1-byte [`TyTag`] discriminants (64 tags per 64-byte L1 cache line / 128 per 128-byte Apple
//!   line) alongside two `u32` payload columns (**9 bytes/entry**, zero padding, zero per-type
//!   heap allocations).
//! - **2-bit packed class column (`SmallTagCol<2>`)**: packs 32 [`TyClass`] discriminators per
//!   `u64` word (**0.25 bytes/entry**) for word-parallel classification without touching payloads.
//! - **Flat extra slab (`CompactVec<u32>`)**: stores variadic slices (tuple fields, canonicalized
//!   union members, fn signatures, ADT/alias/fn_def generic arguments, 128-bit const limbs) with
//!   zero per-node allocations.
//! - **Pre-interned fixed sentinels (`0..32`)**: `UNIT`, `BOOL`, `CHAR`, `NEVER`, `STR`, `ERROR`,
//!   `U8..U128`, `USIZE`, `I8..I128`, `ISIZE`, `F16..F128`, canonical regions, and canonical
//!   consts resolve at fixed constant [`InternIdx`] indices in **0 hash probes**.
//! - **128-byte cache-line 24-slot SIMD SwissTable index**: 32-lane `core::simd` tag probe over
//!   canonical `(tag, payload_a, payload_b, extra_slice)` guaranteeing structural uniqueness
//!   (`intern(x) == intern(y)` iff `x` and `y` are structurally identical, including
//!   order-independent associative/idempotent union canonicalization `A | B == B | A`).
//! - **Path-halving Union-Find (`InferUnifyTable`)**: single `Soa<(u32, u32, u8)>` slab
//!   (`parent`, `value`, `rank`) with iterative path-halving (`parent[x] = parent[parent[x]]`,
//!   zero recursion) and a nested speculative [`UnifySnapshot`] / rollback log.
//! - **Zero-copy `blaze-format`-compatible snapshots (`InternPoolSnapshot` / `InternPoolView`)**:
//!   position-independent little-endian SoA sections sealed by a deterministic 256-bit
//!   [`PoolContentHash`], verified once on load (`verify-once`, Rule 74) and read in place with
//!   zero allocations and zero `unsafe`.

#![blaze::sans_io]

use core::mem::size_of;
use core::simd::cmp::SimdPartialEq;
use core::simd::{Select, Simd};

use blaze_int::{Int, idx, len32};
use blaze_own::cap::{CompactVec, SmallTagCol, Soa};
use blaze_own::{Alloc, Bump, DropWith, LinearGuard, replace_linear};

use crate::hash;
use crate::ids::{
    ArgKind, Const, FloatTy, IntTy, Mutability, Node, Pred, Region, TAG_CONST, TAG_REGION, TAG_TY,
    Ty, UintTy, Universe,
};
use crate::quant_ty::{SmallFloat, SubByteInt};
use crate::tys::{AliasKind, ConstKind, FnHeader, PredKind, RegionKind, TyKind, Tys};

/// Maximum number of interned rows supported by [`InternIdx`].
pub const MOST_INTERN_ROWS: u32 = (1 << 30) - 1;

/// Number of pre-interned fixed sentinel indices (`0..32`).
pub const PRESET_COUNT: u32 = 32;

/// Snapshot wire magic (`BTIP`: Blaze Type Intern Pool).
pub const SNAPSHOT_MAGIC: [u8; 4] = *b"BTIP";

/// Snapshot wire format version.
pub const SNAPSHOT_VERSION: u32 = 1;

/// Fixed little-endian header byte length of an encoded [`InternPoolSnapshot`].
const SNAPSHOT_HEADER_BYTES: usize = 56;

/// Sentinel value marking an unbound inference variable in [`InferUnifyTable`].
const UNBOUND_VALUE: u32 = u32::MAX;

/// Slots per 128-byte cache-line SwissTable group.
const GROUP_SLOTS: usize = 24;
const CTRL_EMPTY: u8 = 0;
const CTRL_PAD: u8 = 0x7f;

/// Stack scratch cap for small variadic keys and union canonicalization (zero heap traffic).
const SMALL_STACK_LEN: usize = 16;

// ---- Dense handles & pre-interned sentinels ----------------------------------------------

/// A 4-byte canonical index into an [`InternPool`].
///
/// Structural equality is a single `u32` comparison (`a == b`, 1 CPU cycle).
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InternIdx(u32);

impl InternIdx {
    pub const UNIT: InternIdx = InternIdx(0);
    pub const BOOL: InternIdx = InternIdx(1);
    pub const CHAR: InternIdx = InternIdx(2);
    pub const NEVER: InternIdx = InternIdx(3);
    pub const STR: InternIdx = InternIdx(4);
    pub const ERROR: InternIdx = InternIdx(5);
    pub const U8: InternIdx = InternIdx(6);
    pub const U16: InternIdx = InternIdx(7);
    pub const U32: InternIdx = InternIdx(8);
    pub const U64: InternIdx = InternIdx(9);
    pub const U128: InternIdx = InternIdx(10);
    pub const USIZE: InternIdx = InternIdx(11);
    pub const I8: InternIdx = InternIdx(12);
    pub const I16: InternIdx = InternIdx(13);
    pub const I32: InternIdx = InternIdx(14);
    pub const I64: InternIdx = InternIdx(15);
    pub const I128: InternIdx = InternIdx(16);
    pub const ISIZE: InternIdx = InternIdx(17);
    pub const F16: InternIdx = InternIdx(18);
    pub const F32: InternIdx = InternIdx(19);
    pub const F64: InternIdx = InternIdx(20);
    pub const F128: InternIdx = InternIdx(21);
    pub const REGION_STATIC: InternIdx = InternIdx(22);
    pub const REGION_ERASED: InternIdx = InternIdx(23);
    pub const REGION_ERROR: InternIdx = InternIdx(24);
    pub const CONST_ERROR: InternIdx = InternIdx(25);
    pub const CONST_FALSE: InternIdx = InternIdx(26);
    pub const CONST_TRUE: InternIdx = InternIdx(27);
    pub const CONST_ZERO_USIZE: InternIdx = InternIdx(28);
    pub const CONST_ONE_USIZE: InternIdx = InternIdx(29);
    pub const CONST_UNIT: InternIdx = InternIdx(30);
    pub const EMPTY_UNION: InternIdx = InternIdx(31);

    /// Raw dense `u32` slot index.
    #[inline(always)]
    pub const fn raw(self) -> u32 {
        self.0
    }

    /// Constructs an index from a raw `u32` (validated by pool accessors).
    #[inline(always)]
    pub const fn from_raw(raw: u32) -> Self {
        Self(raw)
    }

    /// Whether this index is one of the 32 fixed pre-interned sentinels (`0..32`).
    #[inline(always)]
    pub const fn is_preset(self) -> bool {
        self.0 < PRESET_COUNT
    }

    /// Zero-probe constant mapping from [`UintTy`] to its fixed sentinel index.
    #[inline(always)]
    pub const fn from_uint(u: UintTy) -> Self {
        match u {
            UintTy::U8 => Self::U8,
            UintTy::U16 => Self::U16,
            UintTy::U32 => Self::U32,
            UintTy::U64 => Self::U64,
            UintTy::U128 => Self::U128,
            UintTy::Usize => Self::USIZE,
        }
    }

    /// Zero-probe constant mapping from [`IntTy`] to its fixed sentinel index.
    #[inline(always)]
    pub const fn from_int(i: IntTy) -> Self {
        match i {
            IntTy::I8 => Self::I8,
            IntTy::I16 => Self::I16,
            IntTy::I32 => Self::I32,
            IntTy::I64 => Self::I64,
            IntTy::I128 => Self::I128,
            IntTy::Isize => Self::ISIZE,
        }
    }

    /// Zero-probe constant mapping from [`FloatTy`] to its fixed sentinel index.
    #[inline(always)]
    pub const fn from_float(f: FloatTy) -> Self {
        match f {
            FloatTy::F16 => Self::F16,
            FloatTy::F32 => Self::F32,
            FloatTy::F64 => Self::F64,
            FloatTy::F128 => Self::F128,
        }
    }
}

/// A 4-byte inference variable identifier inside an [`InferUnifyTable`].
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InferVar(u32);

impl InferVar {
    #[inline(always)]
    pub const fn raw(self) -> u32 {
        self.0
    }

    #[inline(always)]
    pub const fn from_raw(raw: u32) -> Self {
        Self(raw)
    }
}

// ---- 1-byte Enum-SoA discriminant & 2-bit SmallTagCol class ------------------------------

/// 2-bit coarse class stored in [`SmallTagCol<2>`] (32 entries per `u64` word).
#[repr(u8)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TyClass {
    Prim = 0,
    Compound = 1,
    Const = 2,
    VarOrParam = 3,
}

impl TyClass {
    #[inline(always)]
    pub const fn as_u8(self) -> u8 {
        match self {
            Self::Prim => 0,
            Self::Compound => 1,
            Self::Const => 2,
            Self::VarOrParam => 3,
        }
    }

    #[inline(always)]
    pub const fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Prim),
            1 => Some(Self::Compound),
            2 => Some(Self::Const),
            3 => Some(Self::VarOrParam),
            _ => None,
        }
    }
}

/// 1-byte Enum-SoA discriminant for every interned type, region, or const in [`InternPool`].
///
/// 64 tags fit in one 64-byte L1 cache line (128 in one 128-byte Apple Silicon cache line).
#[repr(u8)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TyTag {
    // Primitives & sentinels
    Unit = 0,
    Bool = 1,
    Char = 2,
    Never = 3,
    Str = 4,
    Error = 5,
    Uint = 6,
    Int = 7,
    Float = 8,
    SubByteInt = 9,
    SmallFloat = 10,
    RegionStatic = 11,
    RegionErased = 12,
    RegionError = 13,
    ConstError = 14,
    EmptyUnion = 15,

    // Compound types
    Ref = 16,
    RefMut = 17,
    OutRef = 18,
    Ptr = 19,
    PtrMut = 20,
    Slice = 21,
    Array = 22,
    Tuple = 23,
    Union = 24,
    FnPtr = 25,
    Adt = 26,
    FnDef = 27,
    Alias = 28,
    Foreign = 29,
    Record = 30,
    Dynamic = 31,
    Closure = 32,
    CoroutineClosure = 33,
    Coroutine = 34,
    CoroutineWitness = 35,
    Pat = 36,
    ExTrait = 37,
    ExProjection = 38,
    ExAuto = 39,

    // Const values & expressions
    ConstInt = 40,
    ConstWide = 41,
    ConstUneval = 42,

    // Variables, parameters, placeholders, regions
    Param = 48,
    Bound = 49,
    Placeholder = 50,
    Canonical = 51,
    InferTy = 52,
    InferInt = 53,
    InferFloat = 54,
    InferConst = 55,
    InferRegion = 56,
    RegionEarlyParam = 57,
    RegionBound = 58,
    RegionLateParam = 59,
    RegionPlaceholder = 60,
    RegionCanonical = 61,
    ConstParam = 62,
    ConstBound = 63,
    ConstPlaceholder = 64,
    ConstCanonical = 65,
}

impl TyTag {
    /// Converts this 1-byte discriminant to its raw `u8` wire encoding.
    #[inline(always)]
    pub const fn as_u8(self) -> u8 {
        match self {
            Self::Unit => 0,
            Self::Bool => 1,
            Self::Char => 2,
            Self::Never => 3,
            Self::Str => 4,
            Self::Error => 5,
            Self::Uint => 6,
            Self::Int => 7,
            Self::Float => 8,
            Self::SubByteInt => 9,
            Self::SmallFloat => 10,
            Self::RegionStatic => 11,
            Self::RegionErased => 12,
            Self::RegionError => 13,
            Self::ConstError => 14,
            Self::EmptyUnion => 15,
            Self::Ref => 16,
            Self::RefMut => 17,
            Self::OutRef => 18,
            Self::Ptr => 19,
            Self::PtrMut => 20,
            Self::Slice => 21,
            Self::Array => 22,
            Self::Tuple => 23,
            Self::Union => 24,
            Self::FnPtr => 25,
            Self::Adt => 26,
            Self::FnDef => 27,
            Self::Alias => 28,
            Self::Foreign => 29,
            Self::Record => 30,
            Self::Dynamic => 31,
            Self::Closure => 32,
            Self::CoroutineClosure => 33,
            Self::Coroutine => 34,
            Self::CoroutineWitness => 35,
            Self::Pat => 36,
            Self::ExTrait => 37,
            Self::ExProjection => 38,
            Self::ExAuto => 39,
            Self::ConstInt => 40,
            Self::ConstWide => 41,
            Self::ConstUneval => 42,
            Self::Param => 48,
            Self::Bound => 49,
            Self::Placeholder => 50,
            Self::Canonical => 51,
            Self::InferTy => 52,
            Self::InferInt => 53,
            Self::InferFloat => 54,
            Self::InferConst => 55,
            Self::InferRegion => 56,
            Self::RegionEarlyParam => 57,
            Self::RegionBound => 58,
            Self::RegionLateParam => 59,
            Self::RegionPlaceholder => 60,
            Self::RegionCanonical => 61,
            Self::ConstParam => 62,
            Self::ConstBound => 63,
            Self::ConstPlaceholder => 64,
            Self::ConstCanonical => 65,
        }
    }

    /// Decodes a raw `u8` wire byte into a valid [`TyTag`].
    #[inline(always)]
    pub const fn from_u8(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::Unit),
            1 => Some(Self::Bool),
            2 => Some(Self::Char),
            3 => Some(Self::Never),
            4 => Some(Self::Str),
            5 => Some(Self::Error),
            6 => Some(Self::Uint),
            7 => Some(Self::Int),
            8 => Some(Self::Float),
            9 => Some(Self::SubByteInt),
            10 => Some(Self::SmallFloat),
            11 => Some(Self::RegionStatic),
            12 => Some(Self::RegionErased),
            13 => Some(Self::RegionError),
            14 => Some(Self::ConstError),
            15 => Some(Self::EmptyUnion),
            16 => Some(Self::Ref),
            17 => Some(Self::RefMut),
            18 => Some(Self::OutRef),
            19 => Some(Self::Ptr),
            20 => Some(Self::PtrMut),
            21 => Some(Self::Slice),
            22 => Some(Self::Array),
            23 => Some(Self::Tuple),
            24 => Some(Self::Union),
            25 => Some(Self::FnPtr),
            26 => Some(Self::Adt),
            27 => Some(Self::FnDef),
            28 => Some(Self::Alias),
            29 => Some(Self::Foreign),
            30 => Some(Self::Record),
            31 => Some(Self::Dynamic),
            32 => Some(Self::Closure),
            33 => Some(Self::CoroutineClosure),
            34 => Some(Self::Coroutine),
            35 => Some(Self::CoroutineWitness),
            36 => Some(Self::Pat),
            37 => Some(Self::ExTrait),
            38 => Some(Self::ExProjection),
            39 => Some(Self::ExAuto),
            40 => Some(Self::ConstInt),
            41 => Some(Self::ConstWide),
            42 => Some(Self::ConstUneval),
            48 => Some(Self::Param),
            49 => Some(Self::Bound),
            50 => Some(Self::Placeholder),
            51 => Some(Self::Canonical),
            52 => Some(Self::InferTy),
            53 => Some(Self::InferInt),
            54 => Some(Self::InferFloat),
            55 => Some(Self::InferConst),
            56 => Some(Self::InferRegion),
            57 => Some(Self::RegionEarlyParam),
            58 => Some(Self::RegionBound),
            59 => Some(Self::RegionLateParam),
            60 => Some(Self::RegionPlaceholder),
            61 => Some(Self::RegionCanonical),
            62 => Some(Self::ConstParam),
            63 => Some(Self::ConstBound),
            64 => Some(Self::ConstPlaceholder),
            65 => Some(Self::ConstCanonical),
            _ => None,
        }
    }

    /// Exhaustive 2-bit [`TyClass`] classification (no wildcard fallback).
    #[inline(always)]
    pub const fn class(self) -> TyClass {
        match self {
            Self::Unit
            | Self::Bool
            | Self::Char
            | Self::Never
            | Self::Str
            | Self::Error
            | Self::Uint
            | Self::Int
            | Self::Float
            | Self::SubByteInt
            | Self::SmallFloat
            | Self::RegionStatic
            | Self::RegionErased
            | Self::RegionError
            | Self::EmptyUnion => TyClass::Prim,

            Self::Ref
            | Self::RefMut
            | Self::OutRef
            | Self::Ptr
            | Self::PtrMut
            | Self::Slice
            | Self::Array
            | Self::Tuple
            | Self::Union
            | Self::FnPtr
            | Self::Adt
            | Self::FnDef
            | Self::Alias
            | Self::Foreign
            | Self::Record
            | Self::Dynamic
            | Self::Closure
            | Self::CoroutineClosure
            | Self::Coroutine
            | Self::CoroutineWitness
            | Self::Pat
            | Self::ExTrait
            | Self::ExProjection
            | Self::ExAuto => TyClass::Compound,

            Self::ConstError | Self::ConstInt | Self::ConstWide | Self::ConstUneval => TyClass::Const,

            Self::Param
            | Self::Bound
            | Self::Placeholder
            | Self::Canonical
            | Self::InferTy
            | Self::InferInt
            | Self::InferFloat
            | Self::InferConst
            | Self::InferRegion
            | Self::RegionEarlyParam
            | Self::RegionBound
            | Self::RegionLateParam
            | Self::RegionPlaceholder
            | Self::RegionCanonical
            | Self::ConstParam
            | Self::ConstBound
            | Self::ConstPlaceholder
            | Self::ConstCanonical => TyClass::VarOrParam,
        }
    }

    /// Whether this tag is an inference variable backed by [`InferUnifyTable`].
    #[inline(always)]
    pub const fn is_infer(self) -> bool {
        match self {
            Self::InferTy
            | Self::InferInt
            | Self::InferFloat
            | Self::InferConst
            | Self::InferRegion => true,
            Self::Unit
            | Self::Bool
            | Self::Char
            | Self::Never
            | Self::Str
            | Self::Error
            | Self::Uint
            | Self::Int
            | Self::Float
            | Self::SubByteInt
            | Self::SmallFloat
            | Self::RegionStatic
            | Self::RegionErased
            | Self::RegionError
            | Self::ConstError
            | Self::EmptyUnion
            | Self::Ref
            | Self::RefMut
            | Self::OutRef
            | Self::Ptr
            | Self::PtrMut
            | Self::Slice
            | Self::Array
            | Self::Tuple
            | Self::Union
            | Self::FnPtr
            | Self::Adt
            | Self::FnDef
            | Self::Alias
            | Self::Foreign
            | Self::Record
            | Self::Dynamic
            | Self::Closure
            | Self::CoroutineClosure
            | Self::Coroutine
            | Self::CoroutineWitness
            | Self::Pat
            | Self::ExTrait
            | Self::ExProjection
            | Self::ExAuto
            | Self::ConstInt
            | Self::ConstWide
            | Self::ConstUneval
            | Self::Param
            | Self::Bound
            | Self::Placeholder
            | Self::Canonical
            | Self::RegionEarlyParam
            | Self::RegionBound
            | Self::RegionLateParam
            | Self::RegionPlaceholder
            | Self::RegionCanonical
            | Self::ConstParam
            | Self::ConstBound
            | Self::ConstPlaceholder
            | Self::ConstCanonical => false,
        }
    }
}

// Compile-time density & layout proofs.
const _: () = {
    assert!(size_of::<TyTag>() == 1);
    assert!(size_of::<TyClass>() == 1);
    assert!(size_of::<InternIdx>() == 4);
    assert!(size_of::<InferVar>() == 4);
    assert!(size_of::<PoolGroup>() == 128);
};

// ---- Errors & diagnostics ----------------------------------------------------------------

/// Errors returned by [`InternPool`] construction, interning, and snapshot verification.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum InternPoolError {
    AllocFailed,
    PoolFull,
    ExtraFull,
    TruncatedSnapshot,
    BadMagic,
    UnsupportedVersion(u32),
    CorruptSnapshot,
    ContentHashMismatch,
    InvalidTag(u8),
    InvalidPresetRow(u32),
    ExtraOutOfBounds { row: u32, start: u32, len: u32 },
    ClassMismatch { row: u32 },
    DanglingIndex { row: u32, target: u32 },
    NonCanonicalUnion { row: u32 },
    DuplicateSnapshotRow(u32),
}

/// Errors returned by [`InferUnifyTable`] unification and speculative snapshot management.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum UnifyError {
    AllocFailed,
    TableFull,
    UnknownVar(InferVar),
    TypeMismatch {
        var: InferVar,
        existing: InternIdx,
        incoming: InternIdx,
    },
    InvalidSnapshot {
        expected_depth: u32,
        got_depth: u32,
    },
    ResolutionCycle(InferVar),
}

/// Causal observability counters for [`InternPool`] (Rule 23).
#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub struct InternPoolStats {
    /// Resolutions answered directly by fixed sentinels (`0..32`) with **0 hash probes**.
    pub preset_hits: u64,
    /// Deduplicating hits in the open-addressed SwissTable hash-consing index.
    pub cache_hits: u64,
    /// New entries inserted after a hash-cons miss.
    pub cache_misses: u64,
    /// Total 128-byte SwissTable group probes executed (always `0` for presets).
    pub hash_probes: u64,
    /// Number of hash-cons table rehash doublings.
    pub rehashes: u64,
}

/// Memory footprint breakdown of an [`InternPool`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PoolMemoryBytes {
    /// Exact live bytes of Enum-SoA rows (`len * 9`) + `SmallTagCol<2>` live words.
    pub soa_live_bytes: usize,
    /// Allocated capacity bytes of Enum-SoA rows + `SmallTagCol<2>`.
    pub soa_alloc_bytes: usize,
    /// Live bytes in the flat variadic `extra` slab (`extra.len() * 4`).
    pub extra_live_bytes: usize,
    /// Allocated capacity bytes of the `extra` slab.
    pub extra_alloc_bytes: usize,
    /// Allocated bytes of the 128-byte SIMD SwissTable index.
    pub index_alloc_bytes: usize,
}

impl PoolMemoryBytes {
    /// Total live bytes across Enum-SoA rows, 2-bit class column, and variadic `extra` slab.
    #[inline]
    pub const fn total_live_bytes(self) -> usize {
        self.soa_live_bytes + self.extra_live_bytes
    }

    /// Total allocated bytes across Enum-SoA rows, 2-bit class column, `extra` slab, and index.
    #[inline]
    pub const fn total_alloc_bytes(self) -> usize {
        self.soa_alloc_bytes + self.extra_alloc_bytes + self.index_alloc_bytes
    }
}

/// Deterministic 256-bit content digest of an [`InternPool`] or [`InternPoolView`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PoolContentHash(pub [u8; 32]);

// ---- Borrowed canonical key for uniform `InternPool::intern` -----------------------------

/// Structured key accepted by [`InternPool::intern`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PoolKey<'a> {
    Unit,
    Bool,
    Char,
    Never,
    Str,
    Error,
    Uint(UintTy),
    Int(IntTy),
    Float(FloatTy),
    SubByteInt(SubByteInt),
    SmallFloat(SmallFloat),
    RegionStatic,
    RegionErased,
    RegionError,
    ConstError,
    Ref { pointee: InternIdx, region: InternIdx, mutability: Mutability },
    OutRef { pointee: InternIdx, region: InternIdx },
    Ptr { pointee: InternIdx, mutability: Mutability },
    Slice(InternIdx),
    Array { elem: InternIdx, len: InternIdx },
    Tuple(&'a [InternIdx]),
    Union(&'a [InternIdx]),
    FnPtr { sig: &'a [InternIdx], header: FnHeader },
    Adt { def_id: u32, args: &'a [InternIdx] },
    FnDef { def_id: u32, args: &'a [InternIdx] },
    Alias { kind: AliasKind, rigid: bool, def_id: u32, args: &'a [InternIdx] },
    Foreign { def_id: u32 },
    Record { schema: u64, fields: &'a [InternIdx] },
    Dynamic { region: InternIdx, preds: &'a [InternIdx] },
    Closure { def_id: u32, args: &'a [InternIdx] },
    CoroutineClosure { def_id: u32, args: &'a [InternIdx] },
    Coroutine { def_id: u32, args: &'a [InternIdx] },
    CoroutineWitness { def_id: u32, args: &'a [InternIdx] },
    Pat { base: InternIdx, ranges: &'a [InternIdx] },
    ExTrait { def_id: u32, args: &'a [InternIdx] },
    ExProjection { def_id: u32, args: &'a [InternIdx] },
    ExAuto { def_id: u32 },
    ConstVal { ty: InternIdx, bits: u128 },
    ConstUneval { def_id: u32, args: &'a [InternIdx] },
    Param(u32),
    Bound { debruijn: u32, var: u32 },
    Placeholder { universe: Universe, var: u32 },
    Canonical(u32),
    InferTy(u32),
    InferInt(u32),
    InferFloat(u32),
    InferConst(u32),
    InferRegion(u32),
    RegionEarlyParam(u32),
    RegionBound { debruijn: u32, var: u32 },
    RegionLateParam { scope_def_id: u32, var: u32 },
    RegionPlaceholder { universe: Universe, var: u32 },
    RegionCanonical(u32),
    ConstParam(u32),
    ConstBound { debruijn: u32, var: u32 },
    ConstPlaceholder { universe: Universe, var: u32 },
    ConstCanonical(u32),
}

// ---- SwissTable 24-slot 128B cache-line group --------------------------------------------

#[derive(Clone, Copy)]
#[repr(C, align(128))]
struct PoolGroup {
    ctrl: [u8; 32],
    ids: [u32; GROUP_SLOTS],
}

const BLANK_GROUP: PoolGroup = {
    let mut ctrl = [CTRL_EMPTY; 32];
    let mut i = GROUP_SLOTS;
    while i < 32 {
        ctrl[i] = CTRL_PAD;
        i += 1;
    }
    PoolGroup { ctrl, ids: [0; GROUP_SLOTS] }
};

#[inline(always)]
fn ctrl_tag(h: u64) -> u8 {
    0x80 | (h >> 57).truncate_to::<u8>()
}

#[inline(always)]
fn group_matches(g: &PoolGroup, byte: u8) -> [u64; 3] {
    let eq = Simd::<u8, 32>::from_array(g.ctrl).simd_eq(Simd::splat(byte));
    let m = eq.select(Simd::<u8, 32>::splat(0x80), Simd::splat(0)).to_array();
    let word = |i: usize| {
        u64::from_le_bytes([m[i], m[i + 1], m[i + 2], m[i + 3], m[i + 4], m[i + 5], m[i + 6], m[i + 7]])
    };
    [word(0), word(8), word(16)]
}

#[inline(always)]
fn first_match(m: &[u64; 3]) -> Option<usize> {
    for (k, w) in m.iter().enumerate() {
        if *w != 0 {
            return Some(k * 8 + w.trailing_zeros().widen_to::<usize>() / 8);
        }
    }
    None
}

enum SlotProbe {
    Found(u32),
    Vacant { group: usize, slot: usize, hash: u64 },
}

// ---- Canonical extra-slice descriptor per row --------------------------------------------

/// How a stored row `(tag, payload_a, payload_b)` maps to an `extra` slice (if any).
#[derive(Clone, Copy, PartialEq, Eq)]
enum ExtraShape {
    /// Inline fixed-arity entry: identity is `(tag, payload_a, payload_b)` with no `extra` slice.
    Inline,
    /// Variadic entry: identity is `(tag, meta, extra[start..start + words])`.
    Slice { meta: u32, start: u32, words: u32 },
}

/// Decodes the canonical `(meta, extra_start, extra_word_len)` of a stored row.
#[inline(always)]
fn row_extra_shape(tag: TyTag, payload_a: u32, payload_b: u32, extra: &[u32]) -> Option<ExtraShape> {
    match tag {
        TyTag::Tuple | TyTag::Union => Some(ExtraShape::Slice {
            meta: payload_b,
            start: payload_a,
            words: payload_b,
        }),
        TyTag::FnPtr => {
            let sig_len = *extra.get(idx(payload_a))?;
            let words = sig_len.checked_add(1)?;
            Some(ExtraShape::Slice { meta: payload_b, start: payload_a, words })
        }
        TyTag::Adt
        | TyTag::FnDef
        | TyTag::Closure
        | TyTag::CoroutineClosure
        | TyTag::Coroutine
        | TyTag::CoroutineWitness
        | TyTag::ExTrait
        | TyTag::ExProjection
        | TyTag::ConstUneval => {
            if payload_b == 0 {
                Some(ExtraShape::Inline)
            } else {
                let words = payload_b.checked_add(1)?;
                Some(ExtraShape::Slice { meta: payload_b, start: payload_a, words })
            }
        }
        TyTag::Alias | TyTag::Record => {
            let words = payload_b.checked_add(2)?;
            Some(ExtraShape::Slice { meta: payload_b, start: payload_a, words })
        }
        TyTag::Dynamic => {
            let words = payload_b.checked_add(1)?;
            Some(ExtraShape::Slice { meta: payload_b, start: payload_a, words })
        }
        TyTag::Pat => {
            let range_len = *extra.get(idx(payload_b))?;
            let words = range_len.checked_add(1)?;
            Some(ExtraShape::Slice { meta: payload_a, start: payload_b, words })
        }
        TyTag::ConstWide => Some(ExtraShape::Slice {
            meta: payload_a,
            start: payload_b,
            words: 4,
        }),
        TyTag::Unit
        | TyTag::Bool
        | TyTag::Char
        | TyTag::Never
        | TyTag::Str
        | TyTag::Error
        | TyTag::Uint
        | TyTag::Int
        | TyTag::Float
        | TyTag::SubByteInt
        | TyTag::SmallFloat
        | TyTag::RegionStatic
        | TyTag::RegionErased
        | TyTag::RegionError
        | TyTag::ConstError
        | TyTag::EmptyUnion
        | TyTag::Ref
        | TyTag::RefMut
        | TyTag::OutRef
        | TyTag::Ptr
        | TyTag::PtrMut
        | TyTag::Slice
        | TyTag::Array
        | TyTag::Foreign
        | TyTag::ExAuto
        | TyTag::ConstInt
        | TyTag::Param
        | TyTag::Bound
        | TyTag::Placeholder
        | TyTag::Canonical
        | TyTag::InferTy
        | TyTag::InferInt
        | TyTag::InferFloat
        | TyTag::InferConst
        | TyTag::InferRegion
        | TyTag::RegionEarlyParam
        | TyTag::RegionBound
        | TyTag::RegionLateParam
        | TyTag::RegionPlaceholder
        | TyTag::RegionCanonical
        | TyTag::ConstParam
        | TyTag::ConstBound
        | TyTag::ConstPlaceholder
        | TyTag::ConstCanonical => Some(ExtraShape::Inline),
    }
}

#[inline(always)]
fn hash_inline(tag: TyTag, a: u32, b: u32) -> u64 {
    hash::row(tag.as_u8(), a, b)
}

#[inline]
fn hash_variadic(tag: TyTag, meta: u32, extra_words: &[u32]) -> u64 {
    let head = hash::row(tag.as_u8(), meta, extra_words.len().truncate_to::<u32>());
    let body = hash::words(extra_words.iter().copied());
    hash::fold_mul(head ^ 0x9e37_79b9_7f4a_7c15, body | 1)
}

#[inline(always)]
const fn pack_alias_flags(kind: AliasKind, rigid: bool) -> u32 {
    let k = match kind {
        AliasKind::Projection => 0u32,
        AliasKind::Inherent => 1u32,
        AliasKind::Opaque => 2u32,
        AliasKind::Free => 3u32,
    };
    k | if rigid { 1 << 3 } else { 0 }
}

/// Canonical preset `(TyTag, payload_a, payload_b)` for fixed index `0..32`.
const PRESET_ROWS: [(TyTag, u32, u32); 32] = [
    (TyTag::Unit, 0, 0),                                   // 0: UNIT
    (TyTag::Bool, 0, 0),                                   // 1: BOOL
    (TyTag::Char, 0, 0),                                   // 2: CHAR
    (TyTag::Never, 0, 0),                                  // 3: NEVER
    (TyTag::Str, 0, 0),                                    // 4: STR
    (TyTag::Error, 0, 0),                                  // 5: ERROR
    (TyTag::Uint, UintTy::U8.code(), 0),                   // 6: U8
    (TyTag::Uint, UintTy::U16.code(), 0),                  // 7: U16
    (TyTag::Uint, UintTy::U32.code(), 0),                  // 8: U32
    (TyTag::Uint, UintTy::U64.code(), 0),                  // 9: U64
    (TyTag::Uint, UintTy::U128.code(), 0),                 // 10: U128
    (TyTag::Uint, UintTy::Usize.code(), 0),                // 11: USIZE
    (TyTag::Int, IntTy::I8.code(), 0),                     // 12: I8
    (TyTag::Int, IntTy::I16.code(), 0),                    // 13: I16
    (TyTag::Int, IntTy::I32.code(), 0),                    // 14: I32
    (TyTag::Int, IntTy::I64.code(), 0),                    // 15: I64
    (TyTag::Int, IntTy::I128.code(), 0),                   // 16: I128
    (TyTag::Int, IntTy::Isize.code(), 0),                  // 17: ISIZE
    (TyTag::Float, FloatTy::F16.code(), 0),                // 18: F16
    (TyTag::Float, FloatTy::F32.code(), 0),                // 19: F32
    (TyTag::Float, FloatTy::F64.code(), 0),                // 20: F64
    (TyTag::Float, FloatTy::F128.code(), 0),               // 21: F128
    (TyTag::RegionStatic, 0, 0),                           // 22: REGION_STATIC
    (TyTag::RegionErased, 0, 0),                           // 23: REGION_ERASED
    (TyTag::RegionError, 0, 0),                            // 24: REGION_ERROR
    (TyTag::ConstError, 0, 0),                             // 25: CONST_ERROR
    (TyTag::ConstInt, InternIdx::BOOL.raw(), 0),           // 26: CONST_FALSE
    (TyTag::ConstInt, InternIdx::BOOL.raw(), 1),           // 27: CONST_TRUE
    (TyTag::ConstInt, InternIdx::USIZE.raw(), 0),          // 28: CONST_ZERO_USIZE
    (TyTag::ConstInt, InternIdx::USIZE.raw(), 1),          // 29: CONST_ONE_USIZE
    (TyTag::ConstInt, InternIdx::UNIT.raw(), 0),           // 30: CONST_UNIT
    (TyTag::EmptyUnion, 0, 0),                             // 31: EMPTY_UNION
];

// ---- Deterministic 256-bit sponge digest -------------------------------------------------

struct Sponge256 {
    s: [u64; 4],
}

impl Sponge256 {
    #[inline]
    const fn new() -> Self {
        Self {
            s: [
                0x243f_6a88_85a3_08d3,
                0x1319_8a2e_0370_7344,
                0xa409_3822_299f_31d0,
                0x082e_fa98_ec4e_6c89,
            ],
        }
    }

    #[inline]
    fn permute(&mut self) {
        let a = hash::fold_mul(self.s[0] ^ 0x9e37_79b9_7f4a_7c15, self.s[1] | 1);
        let b = hash::fold_mul(self.s[1] ^ 0xbf58_476d_1ce4_e5b9, self.s[2] | 1);
        let c = hash::fold_mul(self.s[2] ^ 0x94d0_49bb_1331_11eb, self.s[3] | 1);
        let d = hash::fold_mul(self.s[3] ^ 0xd6e8_feb8_6659_fd93, self.s[0] | 1);
        self.s[0] = a ^ b.rotate_left(17);
        self.s[1] = b ^ c.rotate_left(29);
        self.s[2] = c ^ d.rotate_left(41);
        self.s[3] = d ^ a.rotate_left(53);
    }

    #[inline]
    fn absorb_u64(&mut self, word: u64) {
        self.s[0] ^= word;
        self.permute();
    }

    #[inline]
    fn absorb_u32_pair(&mut self, lo: u32, hi: u32) {
        self.absorb_u64(u64::from(lo) | (u64::from(hi) << 32));
    }

    fn absorb_bytes(&mut self, bytes: &[u8]) {
        self.absorb_u64(bytes.len().widen_to::<u64>());
        let mut chunks = bytes.chunks_exact(8);
        for c in &mut chunks {
            let w = u64::from_le_bytes([c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7]]);
            self.absorb_u64(w);
        }
        let rem = chunks.remainder();
        if !rem.is_empty() {
            let mut tail = [0u8; 8];
            tail[..rem.len()].copy_from_slice(rem);
            self.absorb_u64(u64::from_le_bytes(tail));
        }
    }

    fn absorb_u32_slice(&mut self, words: &[u32]) {
        self.absorb_u64(words.len().widen_to::<u64>());
        let mut pairs = words.chunks_exact(2);
        for p in &mut pairs {
            self.absorb_u32_pair(p[0], p[1]);
        }
        if let [last] = pairs.remainder() {
            self.absorb_u32_pair(*last, 0);
        }
    }

    fn absorb_u64_slice(&mut self, words: &[u64]) {
        self.absorb_u64(words.len().widen_to::<u64>());
        for &w in words {
            self.absorb_u64(w);
        }
    }

    fn finish(mut self) -> PoolContentHash {
        self.permute();
        self.permute();
        let mut out = [0u8; 32];
        out[0..8].copy_from_slice(&self.s[0].to_le_bytes());
        out[8..16].copy_from_slice(&self.s[1].to_le_bytes());
        out[16..24].copy_from_slice(&self.s[2].to_le_bytes());
        out[24..32].copy_from_slice(&self.s[3].to_le_bytes());
        PoolContentHash(out)
    }
}

// ---- Zig-Style Dense u32 Hash-Consed InternPool ------------------------------------------

/// Single dense `u32` hash-consed type/const/region interning pool with Enum-SoA storage.
///
/// Zero stored allocator: all allocating methods take `using alloc: Alloc<'_>` and teardown runs
/// via [`DropWith<Alloc<'_>>`] / [`DropWith<Bump<'_>>`] / [`Self::free`].
#[blaze::linear]
pub struct InternPool {
    /// Single alignment-sorted Enum-SoA slab:
    /// - column 0: `tags: [TyTag]` (1 byte/entry — 64 tags per 64B cache line)
    /// - column 1: `payload_a: [u32]` (4 bytes/entry)
    /// - column 2: `payload_b: [u32]` (4 bytes/entry)
    rows: Soa<(TyTag, u32, u32)>,
    /// 2-bit packed [`TyClass`] column (32 entries per `u64` word — 0.25 bytes/entry).
    classes: SmallTagCol<2>,
    /// Flat `u32` extra slab for variadic payloads (tuples, unions, fn sigs, ADT args, u128 consts).
    extra: CompactVec<u32>,
    /// 128-byte aligned 24-slot SIMD SwissTable groups (non-preset entries only).
    groups: CompactVec<PoolGroup>,
    /// `groups.len() - 1` (power-of-two group count >= 1).
    group_mask: usize,
    /// Number of non-preset entries inserted in `groups`.
    indexed_len: usize,
    /// Causal observability counters (Rule 23).
    stats: InternPoolStats,
}

impl InternPool {
    /// Creates an [`InternPool`] pre-populated with the 32 fixed sentinel entries (`0..32`).
    #[inline]
    pub fn try_new() -> Result<Self, InternPoolError> using alloc: Alloc<'_> {
        Self::try_with_capacity(64)
    }

    /// Creates an [`InternPool`] pre-sized for `expected_types` total entries (including the 32
    /// fixed sentinels) with zero wasted rehashing up to `expected_types`.
    pub fn try_with_capacity(expected_types: usize) -> Result<Self, InternPoolError>
    using alloc: Alloc<'_>
    {
        let cap = expected_types.max(idx(PRESET_COUNT));
        let non_preset = cap.saturating_sub(idx(PRESET_COUNT));
        let group_count = if non_preset == 0 {
            1usize
        } else {
            (non_preset.saturating_mul(8) / 7 / GROUP_SLOTS + 1).next_power_of_two()
        };

        let mut rows = LinearGuard::new(
            Soa::<(TyTag, u32, u32)>::try_with_capacity(cap)
                .map_err(|_| InternPoolError::AllocFailed)?,
            move |v| v.drop_with(alloc),
        );
        let mut classes = LinearGuard::new(
            SmallTagCol::<2>::try_with_capacity(cap)
                .map_err(|_| InternPoolError::AllocFailed)?,
            move |v| v.drop_with(alloc),
        );
        let extra = LinearGuard::new(
            CompactVec::<u32>::new(),
            move |v| v.drop_with(alloc),
        );
        let groups = LinearGuard::new(
            CompactVec::<PoolGroup>::try_from_elem(BLANK_GROUP, group_count)
                .map_err(|_| InternPoolError::AllocFailed)?,
            move |v| v.drop_with(alloc),
        );

        for &(tag, a, b) in &PRESET_ROWS {
            rows.try_push((tag, a, b)).map_err(|_| InternPoolError::AllocFailed)?;
            classes.try_push(tag.class().as_u8()).map_err(|_| InternPoolError::AllocFailed)?;
        }

        Ok(Self {
            rows: LinearGuard::dismiss(rows),
            classes: LinearGuard::dismiss(classes),
            extra: LinearGuard::dismiss(extra),
            groups: LinearGuard::dismiss(groups),
            group_mask: group_count - 1,
            indexed_len: 0,
            stats: InternPoolStats::default(),
        })
    }

    /// Total number of interned entries (always `>= PRESET_COUNT`).
    #[inline(always)]
    pub fn len(&self) -> u32 {
        len32(self.rows.len()).unwrap_or(MOST_INTERN_ROWS)
    }

    /// Whether the pool contains only the 32 pre-interned sentinels.
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.rows.len() <= idx(PRESET_COUNT)
    }

    /// Causal statistics (preset 0-probe hits, hash-cons hits/misses, probe count, rehashes).
    #[inline(always)]
    pub const fn stats(&self) -> InternPoolStats {
        self.stats
    }

    /// Resets causal statistics counters to zero (for scoped phase measurements).
    #[inline(always)]
    pub fn reset_stats(&mut self) {
        self.stats = InternPoolStats::default();
    }

    /// Detailed memory footprint across Enum-SoA rows, `SmallTagCol<2>`, `extra`, and SwissTable.
    pub fn memory_bytes(&self) -> PoolMemoryBytes {
        let row_stride = size_of::<TyTag>() + size_of::<u32>() + size_of::<u32>();
        let soa_live_bytes =
            self.rows.len() * row_stride + self.classes.words().len() * size_of::<u64>();
        let soa_alloc_bytes = self.rows.capacity() * row_stride
            + self.classes.capacity().div_ceil(SmallTagCol::<2>::TAGS_PER_WORD) * size_of::<u64>();
        let extra_live_bytes = self.extra.len() * size_of::<u32>();
        let extra_alloc_bytes = self.extra.capacity() * size_of::<u32>();
        let index_alloc_bytes = self.groups.capacity() * size_of::<PoolGroup>();
        PoolMemoryBytes {
            soa_live_bytes,
            soa_alloc_bytes,
            extra_live_bytes,
            extra_alloc_bytes,
            index_alloc_bytes,
        }
    }

    /// Shrinks the Enum-SoA row slab to exact capacity after bulk interning.
    #[inline]
    pub fn shrink_rows_to_fit(&mut self) -> Result<(), InternPoolError> using alloc: Alloc<'_> {
        self.rows.try_shrink_to(0).map_err(|_| InternPoolError::AllocFailed)
    }

    // ---- Direct Enum-SoA column accessors ------------------------------------------------

    /// Contiguous 1-byte [`TyTag`] column (64 tags per 64-byte L1 cache line).
    #[inline(always)]
    pub fn tags(&self) -> &[TyTag] {
        self.rows.column::<0>()
    }

    /// Contiguous primary `u32` payload column.
    #[inline(always)]
    pub fn payload_a_col(&self) -> &[u32] {
        self.rows.column::<1>()
    }

    /// Contiguous secondary `u32` payload column.
    #[inline(always)]
    pub fn payload_b_col(&self) -> &[u32] {
        self.rows.column::<2>()
    }

    /// Packed 2-bit [`TyClass`] words (32 classes per `u64`).
    #[inline(always)]
    pub fn class_words(&self) -> &[u64] {
        self.classes.words()
    }

    /// Flat `u32` extra slab.
    #[inline(always)]
    pub fn extra_words(&self) -> &[u32] {
        self.extra.as_slice()
    }

    #[inline(always)]
    pub fn tag(&self, id: InternIdx) -> Option<TyTag> {
        self.tags().get(idx(id.0)).copied()
    }

    #[inline(always)]
    pub fn payload_a(&self, id: InternIdx) -> Option<u32> {
        self.payload_a_col().get(idx(id.0)).copied()
    }

    #[inline(always)]
    pub fn payload_b(&self, id: InternIdx) -> Option<u32> {
        self.payload_b_col().get(idx(id.0)).copied()
    }

    #[inline(always)]
    pub fn class(&self, id: InternIdx) -> Option<TyClass> {
        self.classes.get(idx(id.0)).and_then(TyClass::from_u8)
    }

    /// Returns the member slice of a `TyTag::Tuple` or `TyTag::Union` entry (empty for `UNIT` / `EMPTY_UNION`).
    pub fn slice_members(&self, id: InternIdx) -> Option<&[u32]> {
        let tag = self.tag(id)?;
        match tag {
            TyTag::Unit | TyTag::EmptyUnion => Some(&[]),
            TyTag::Tuple | TyTag::Union => {
                let start = idx(self.payload_a(id)?);
                let len = idx(self.payload_b(id)?);
                self.extra.as_slice().get(start..start.checked_add(len)?)
            }
            _ => None,
        }
    }

    /// Decodes a `TyTag::ConstInt` or `TyTag::ConstWide` back to `(ty, u128)`.
    pub fn const_value(&self, id: InternIdx) -> Option<(InternIdx, u128)> {
        let tag = self.tag(id)?;
        match tag {
            TyTag::ConstInt => {
                let ty = InternIdx(self.payload_a(id)?);
                let val = u128::from(self.payload_b(id)?);
                Some((ty, val))
            }
            TyTag::ConstWide => {
                let ty = InternIdx(self.payload_a(id)?);
                let start = idx(self.payload_b(id)?);
                let w = self.extra.as_slice().get(start..start.checked_add(4)?)?;
                let val = u128::from(w[0])
                    | (u128::from(w[1]) << 32)
                    | (u128::from(w[2]) << 64)
                    | (u128::from(w[3]) << 96);
                Some((ty, val))
            }
            _ => None,
        }
    }

    // ---- Zero-probe primitive & structured interning -------------------------------------

    /// Zero-probe resolution of any fixed sentinel [`InternIdx`].
    #[inline(always)]
    fn hit_preset(&mut self, id: InternIdx) -> InternIdx {
        self.stats.preset_hits += 1;
        id
    }

    /// Uniform structured interning entry point (0 hash probes for all pre-interned sentinels).
    pub fn intern(&mut self, key: PoolKey<'_>) -> Result<InternIdx, InternPoolError>
    using alloc: Alloc<'_>
    {
        match key {
            PoolKey::Unit => Ok(self.hit_preset(InternIdx::UNIT)),
            PoolKey::Bool => Ok(self.hit_preset(InternIdx::BOOL)),
            PoolKey::Char => Ok(self.hit_preset(InternIdx::CHAR)),
            PoolKey::Never => Ok(self.hit_preset(InternIdx::NEVER)),
            PoolKey::Str => Ok(self.hit_preset(InternIdx::STR)),
            PoolKey::Error => Ok(self.hit_preset(InternIdx::ERROR)),
            PoolKey::Uint(u) => Ok(self.hit_preset(InternIdx::from_uint(u))),
            PoolKey::Int(i) => Ok(self.hit_preset(InternIdx::from_int(i))),
            PoolKey::Float(f) => Ok(self.hit_preset(InternIdx::from_float(f))),
            PoolKey::SubByteInt(sb) => self.intern_inline(TyTag::SubByteInt, sb.code(), 0),
            PoolKey::SmallFloat(sf) => {
                if matches!(sf, SmallFloat::F16) {
                    Ok(self.hit_preset(InternIdx::F16))
                } else {
                    self.intern_inline(TyTag::SmallFloat, sf.code(), 0)
                }
            }
            PoolKey::RegionStatic => Ok(self.hit_preset(InternIdx::REGION_STATIC)),
            PoolKey::RegionErased => Ok(self.hit_preset(InternIdx::REGION_ERASED)),
            PoolKey::RegionError => Ok(self.hit_preset(InternIdx::REGION_ERROR)),
            PoolKey::ConstError => Ok(self.hit_preset(InternIdx::CONST_ERROR)),
            PoolKey::Ref { pointee, region, mutability } => {
                self.intern_ref(region, pointee, mutability)
            }
            PoolKey::OutRef { pointee, region } => self.intern_out_ref(region, pointee),
            PoolKey::Ptr { pointee, mutability } => self.intern_ptr(pointee, mutability),
            PoolKey::Slice(elem) => self.intern_slice(elem),
            PoolKey::Array { elem, len } => self.intern_array(elem, len),
            PoolKey::Tuple(elems) => self.intern_tuple(elems),
            PoolKey::Union(members) => self.intern_union(members),
            PoolKey::FnPtr { sig, header } => self.intern_fn_ptr(sig, header),
            PoolKey::Adt { def_id, args } => self.intern_adt(def_id, args),
            PoolKey::FnDef { def_id, args } => self.intern_fn_def(def_id, args),
            PoolKey::Alias { kind, rigid, def_id, args } => {
                self.intern_alias(kind, rigid, def_id, args)
            }
            PoolKey::Foreign { def_id } => self.intern_inline(TyTag::Foreign, def_id, 0),
            PoolKey::Record { schema, fields } => self.intern_record(schema, fields),
            PoolKey::Dynamic { region, preds } => self.intern_dynamic(region, preds),
            PoolKey::Closure { def_id, args } => self.intern_def_with_args(TyTag::Closure, def_id, args),
            PoolKey::CoroutineClosure { def_id, args } => {
                self.intern_def_with_args(TyTag::CoroutineClosure, def_id, args)
            }
            PoolKey::Coroutine { def_id, args } => {
                self.intern_def_with_args(TyTag::Coroutine, def_id, args)
            }
            PoolKey::CoroutineWitness { def_id, args } => {
                self.intern_def_with_args(TyTag::CoroutineWitness, def_id, args)
            }
            PoolKey::Pat { base, ranges } => self.intern_pat(base, ranges),
            PoolKey::ExTrait { def_id, args } => {
                self.intern_def_with_args(TyTag::ExTrait, def_id, args)
            }
            PoolKey::ExProjection { def_id, args } => {
                self.intern_def_with_args(TyTag::ExProjection, def_id, args)
            }
            PoolKey::ExAuto { def_id } => self.intern_inline(TyTag::ExAuto, def_id, 0),
            PoolKey::ConstVal { ty, bits } => self.intern_const_value(ty, bits),
            PoolKey::ConstUneval { def_id, args } => {
                self.intern_def_with_args(TyTag::ConstUneval, def_id, args)
            }
            PoolKey::Param(i) => self.intern_inline(TyTag::Param, i, 0),
            PoolKey::Bound { debruijn, var } => self.intern_inline(TyTag::Bound, debruijn, var),
            PoolKey::Placeholder { universe, var } => {
                self.intern_inline(TyTag::Placeholder, universe.0, var)
            }
            PoolKey::Canonical(v) => self.intern_inline(TyTag::Canonical, v, 0),
            PoolKey::InferTy(v) => self.intern_inline(TyTag::InferTy, v, 0),
            PoolKey::InferInt(v) => self.intern_inline(TyTag::InferInt, v, 0),
            PoolKey::InferFloat(v) => self.intern_inline(TyTag::InferFloat, v, 0),
            PoolKey::InferConst(v) => self.intern_inline(TyTag::InferConst, v, 0),
            PoolKey::InferRegion(v) => self.intern_inline(TyTag::InferRegion, v, 0),
            PoolKey::RegionEarlyParam(i) => self.intern_inline(TyTag::RegionEarlyParam, i, 0),
            PoolKey::RegionBound { debruijn, var } => {
                self.intern_inline(TyTag::RegionBound, debruijn, var)
            }
            PoolKey::RegionLateParam { scope_def_id, var } => {
                self.intern_inline(TyTag::RegionLateParam, scope_def_id, var)
            }
            PoolKey::RegionPlaceholder { universe, var } => {
                self.intern_inline(TyTag::RegionPlaceholder, universe.0, var)
            }
            PoolKey::RegionCanonical(v) => self.intern_inline(TyTag::RegionCanonical, v, 0),
            PoolKey::ConstParam(i) => self.intern_inline(TyTag::ConstParam, i, 0),
            PoolKey::ConstBound { debruijn, var } => {
                self.intern_inline(TyTag::ConstBound, debruijn, var)
            }
            PoolKey::ConstPlaceholder { universe, var } => {
                self.intern_inline(TyTag::ConstPlaceholder, universe.0, var)
            }
            PoolKey::ConstCanonical(v) => self.intern_inline(TyTag::ConstCanonical, v, 0),
        }
    }

    #[inline]
    pub fn intern_ref(
        &mut self,
        region: InternIdx,
        pointee: InternIdx,
        mutability: Mutability,
    ) -> Result<InternIdx, InternPoolError> using alloc: Alloc<'_> {
        let tag = match mutability {
            Mutability::Not => TyTag::Ref,
            Mutability::Mut => TyTag::RefMut,
        };
        self.intern_inline(tag, pointee.raw(), region.raw())
    }

    #[inline]
    pub fn intern_out_ref(
        &mut self,
        region: InternIdx,
        pointee: InternIdx,
    ) -> Result<InternIdx, InternPoolError> using alloc: Alloc<'_> {
        self.intern_inline(TyTag::OutRef, pointee.raw(), region.raw())
    }

    #[inline]
    pub fn intern_ptr(
        &mut self,
        pointee: InternIdx,
        mutability: Mutability,
    ) -> Result<InternIdx, InternPoolError> using alloc: Alloc<'_> {
        let tag = match mutability {
            Mutability::Not => TyTag::Ptr,
            Mutability::Mut => TyTag::PtrMut,
        };
        self.intern_inline(tag, pointee.raw(), 0)
    }

    #[inline]
    pub fn intern_slice(&mut self, elem: InternIdx) -> Result<InternIdx, InternPoolError>
    using alloc: Alloc<'_>
    {
        self.intern_inline(TyTag::Slice, elem.raw(), 0)
    }

    #[inline]
    pub fn intern_array(
        &mut self,
        elem: InternIdx,
        len: InternIdx,
    ) -> Result<InternIdx, InternPoolError> using alloc: Alloc<'_> {
        self.intern_inline(TyTag::Array, elem.raw(), len.raw())
    }

    /// Interns a tuple (`&[]` resolves to `InternIdx::UNIT` in 0 hash probes).
    pub fn intern_tuple(&mut self, elems: &[InternIdx]) -> Result<InternIdx, InternPoolError>
    using alloc: Alloc<'_>
    {
        if elems.is_empty() {
            return Ok(self.hit_preset(InternIdx::UNIT));
        }
        let len = len32(elems.len()).map_err(|_| InternPoolError::ExtraFull)?;
        if elems.len() <= SMALL_STACK_LEN {
            let mut buf = [0u32; SMALL_STACK_LEN];
            for (slot, elem) in buf.iter_mut().zip(elems.iter()) {
                *slot = elem.raw();
            }
            return self.intern_variadic_start_a(TyTag::Tuple, len, &buf[..elems.len()]);
        }
        let mut buf = LinearGuard::new(
            CompactVec::<u32>::try_with_capacity(elems.len())
                .map_err(|_| InternPoolError::AllocFailed)?,
            move |v| v.drop_with(alloc),
        );
        for &e in elems {
            buf.try_push(e.raw()).map_err(|_| InternPoolError::AllocFailed)?;
        }
        self.intern_variadic_start_a(TyTag::Tuple, len, buf.as_slice())
    }

    /// Interns a structural union with canonical order-independent, associative, idempotent
    /// normalization (`A | B == B | A`, `A | A == A`, `(A | B) | C == A | (B | C)`).
    ///
    /// Empty unions resolve to [`InternIdx::EMPTY_UNION`] and singleton unions collapse to their
    /// sole member in **0 hash probes**.
    pub fn intern_union(&mut self, members: &[InternIdx]) -> Result<InternIdx, InternPoolError>
    using alloc: Alloc<'_>
    {
        if let [only] = members {
            return match self.tag(*only) {
                Some(TyTag::EmptyUnion) => Ok(self.hit_preset(InternIdx::EMPTY_UNION)),
                _ => Ok(self.hit_preset(*only)),
            };
        }
        // Pass 1: count flattened non-empty members.
        let mut total = 0usize;
        for &m in members {
            match self.tag(m) {
                Some(TyTag::EmptyUnion) => {}
                Some(TyTag::Union) => {
                    let sub_len = idx(self.payload_b(m).unwrap_or(0));
                    total = total.checked_add(sub_len).ok_or(InternPoolError::ExtraFull)?;
                }
                _ => {
                    total = total.checked_add(1).ok_or(InternPoolError::ExtraFull)?;
                }
            }
        }
        if total == 0 {
            return Ok(self.hit_preset(InternIdx::EMPTY_UNION));
        }
        if total <= SMALL_STACK_LEN {
            let mut buf = [0u32; SMALL_STACK_LEN];
            let mut n = 0usize;
            for &m in members {
                match self.tag(m) {
                    Some(TyTag::EmptyUnion) => {}
                    Some(TyTag::Union) => {
                        if let Some(sub) = self.slice_members(m) {
                            for &w in sub {
                                buf[n] = w;
                                n += 1;
                            }
                        }
                    }
                    _ => {
                        buf[n] = m.raw();
                        n += 1;
                    }
                }
            }
            let unique = sort_and_dedup_u32(&mut buf[..n]);
            if unique == 0 {
                return Ok(self.hit_preset(InternIdx::EMPTY_UNION));
            }
            if unique == 1 {
                return Ok(self.hit_preset(InternIdx(buf[0])));
            }
            let len = len32(unique).map_err(|_| InternPoolError::ExtraFull)?;
            return self.intern_variadic_start_a(TyTag::Union, len, &buf[..unique]);
        }

        let mut buf = LinearGuard::new(
            CompactVec::<u32>::try_with_capacity(total)
                .map_err(|_| InternPoolError::AllocFailed)?,
            move |v| v.drop_with(alloc),
        );
        for &m in members {
            match self.tag(m) {
                Some(TyTag::EmptyUnion) => {}
                Some(TyTag::Union) => {
                    if let Some(sub) = self.slice_members(m) {
                        buf.try_extend_from_slice(sub)
                            .map_err(|_| InternPoolError::AllocFailed)?;
                    }
                }
                _ => {
                    buf.try_push(m.raw()).map_err(|_| InternPoolError::AllocFailed)?;
                }
            }
        }
        let unique = sort_and_dedup_u32(buf.as_mut_slice());
        buf.truncate(unique);
        if unique == 0 {
            return Ok(self.hit_preset(InternIdx::EMPTY_UNION));
        }
        if unique == 1 {
            return Ok(self.hit_preset(InternIdx(buf[0])));
        }
        let len = len32(unique).map_err(|_| InternPoolError::ExtraFull)?;
        self.intern_variadic_start_a(TyTag::Union, len, buf.as_slice())
    }

    pub fn intern_fn_ptr(
        &mut self,
        sig: &[InternIdx],
        header: FnHeader,
    ) -> Result<InternIdx, InternPoolError> using alloc: Alloc<'_> {
        let sig_len = len32(sig.len()).map_err(|_| InternPoolError::ExtraFull)?;
        let total = sig.len().checked_add(1).ok_or(InternPoolError::ExtraFull)?;
        if total <= SMALL_STACK_LEN {
            let mut buf = [0u32; SMALL_STACK_LEN];
            buf[0] = sig_len;
            for (slot, item) in buf[1..total].iter_mut().zip(sig.iter()) {
                *slot = item.raw();
            }
            return self.intern_variadic_start_a(TyTag::FnPtr, header.0, &buf[..total]);
        }
        let mut buf = LinearGuard::new(
            CompactVec::<u32>::try_with_capacity(total)
                .map_err(|_| InternPoolError::AllocFailed)?,
            move |v| v.drop_with(alloc),
        );
        buf.try_push(sig_len).map_err(|_| InternPoolError::AllocFailed)?;
        for &item in sig {
            buf.try_push(item.raw()).map_err(|_| InternPoolError::AllocFailed)?;
        }
        self.intern_variadic_start_a(TyTag::FnPtr, header.0, buf.as_slice())
    }

    pub fn intern_adt(
        &mut self,
        def_id: u32,
        args: &[InternIdx],
    ) -> Result<InternIdx, InternPoolError> using alloc: Alloc<'_> {
        self.intern_def_with_args(TyTag::Adt, def_id, args)
    }

    pub fn intern_fn_def(
        &mut self,
        def_id: u32,
        args: &[InternIdx],
    ) -> Result<InternIdx, InternPoolError> using alloc: Alloc<'_> {
        self.intern_def_with_args(TyTag::FnDef, def_id, args)
    }

    fn intern_def_with_args(
        &mut self,
        tag: TyTag,
        def_id: u32,
        args: &[InternIdx],
    ) -> Result<InternIdx, InternPoolError> using alloc: Alloc<'_> {
        if args.is_empty() {
            return self.intern_inline(tag, def_id, 0);
        }
        let arg_len = len32(args.len()).map_err(|_| InternPoolError::ExtraFull)?;
        let total = args.len().checked_add(1).ok_or(InternPoolError::ExtraFull)?;
        if total <= SMALL_STACK_LEN {
            let mut buf = [0u32; SMALL_STACK_LEN];
            buf[0] = def_id;
            for (slot, arg) in buf[1..total].iter_mut().zip(args.iter()) {
                *slot = arg.raw();
            }
            return self.intern_variadic_start_a(tag, arg_len, &buf[..total]);
        }
        let mut buf = LinearGuard::new(
            CompactVec::<u32>::try_with_capacity(total)
                .map_err(|_| InternPoolError::AllocFailed)?,
            move |v| v.drop_with(alloc),
        );
        buf.try_push(def_id).map_err(|_| InternPoolError::AllocFailed)?;
        for &a in args {
            buf.try_push(a.raw()).map_err(|_| InternPoolError::AllocFailed)?;
        }
        self.intern_variadic_start_a(tag, arg_len, buf.as_slice())
    }

    pub fn intern_alias(
        &mut self,
        kind: AliasKind,
        rigid: bool,
        def_id: u32,
        args: &[InternIdx],
    ) -> Result<InternIdx, InternPoolError> using alloc: Alloc<'_> {
        let arg_len = len32(args.len()).map_err(|_| InternPoolError::ExtraFull)?;
        let flags = pack_alias_flags(kind, rigid);
        let total = args.len().checked_add(2).ok_or(InternPoolError::ExtraFull)?;
        if total <= SMALL_STACK_LEN {
            let mut buf = [0u32; SMALL_STACK_LEN];
            buf[0] = def_id;
            buf[1] = flags;
            for (slot, arg) in buf[2..total].iter_mut().zip(args.iter()) {
                *slot = arg.raw();
            }
            return self.intern_variadic_start_a(TyTag::Alias, arg_len, &buf[..total]);
        }
        let mut buf = LinearGuard::new(
            CompactVec::<u32>::try_with_capacity(total)
                .map_err(|_| InternPoolError::AllocFailed)?,
            move |v| v.drop_with(alloc),
        );
        buf.try_push(def_id).map_err(|_| InternPoolError::AllocFailed)?;
        buf.try_push(flags).map_err(|_| InternPoolError::AllocFailed)?;
        for &a in args {
            buf.try_push(a.raw()).map_err(|_| InternPoolError::AllocFailed)?;
        }
        self.intern_variadic_start_a(TyTag::Alias, arg_len, buf.as_slice())
    }

    pub fn intern_record(
        &mut self,
        schema: u64,
        fields: &[InternIdx],
    ) -> Result<InternIdx, InternPoolError> using alloc: Alloc<'_> {
        let field_len = len32(fields.len()).map_err(|_| InternPoolError::ExtraFull)?;
        let lo = schema.truncate_to::<u32>();
        let hi = (schema >> 32).truncate_to::<u32>();
        let total = fields.len().checked_add(2).ok_or(InternPoolError::ExtraFull)?;
        if total <= SMALL_STACK_LEN {
            let mut buf = [0u32; SMALL_STACK_LEN];
            buf[0] = lo;
            buf[1] = hi;
            for (slot, f) in buf[2..total].iter_mut().zip(fields.iter()) {
                *slot = f.raw();
            }
            return self.intern_variadic_start_a(TyTag::Record, field_len, &buf[..total]);
        }
        let mut buf = LinearGuard::new(
            CompactVec::<u32>::try_with_capacity(total)
                .map_err(|_| InternPoolError::AllocFailed)?,
            move |v| v.drop_with(alloc),
        );
        buf.try_push(lo).map_err(|_| InternPoolError::AllocFailed)?;
        buf.try_push(hi).map_err(|_| InternPoolError::AllocFailed)?;
        for &f in fields {
            buf.try_push(f.raw()).map_err(|_| InternPoolError::AllocFailed)?;
        }
        self.intern_variadic_start_a(TyTag::Record, field_len, buf.as_slice())
    }

    pub fn intern_dynamic(
        &mut self,
        region: InternIdx,
        preds: &[InternIdx],
    ) -> Result<InternIdx, InternPoolError> using alloc: Alloc<'_> {
        let pred_len = len32(preds.len()).map_err(|_| InternPoolError::ExtraFull)?;
        let total = preds.len().checked_add(1).ok_or(InternPoolError::ExtraFull)?;
        if total <= SMALL_STACK_LEN {
            let mut buf = [0u32; SMALL_STACK_LEN];
            buf[0] = region.raw();
            for (slot, p) in buf[1..total].iter_mut().zip(preds.iter()) {
                *slot = p.raw();
            }
            return self.intern_variadic_start_a(TyTag::Dynamic, pred_len, &buf[..total]);
        }
        let mut buf = LinearGuard::new(
            CompactVec::<u32>::try_with_capacity(total)
                .map_err(|_| InternPoolError::AllocFailed)?,
            move |v| v.drop_with(alloc),
        );
        buf.try_push(region.raw()).map_err(|_| InternPoolError::AllocFailed)?;
        for &p in preds {
            buf.try_push(p.raw()).map_err(|_| InternPoolError::AllocFailed)?;
        }
        self.intern_variadic_start_a(TyTag::Dynamic, pred_len, buf.as_slice())
    }

    pub fn intern_pat(
        &mut self,
        base: InternIdx,
        ranges: &[InternIdx],
    ) -> Result<InternIdx, InternPoolError> using alloc: Alloc<'_> {
        let range_len = len32(ranges.len()).map_err(|_| InternPoolError::ExtraFull)?;
        let total = ranges.len().checked_add(1).ok_or(InternPoolError::ExtraFull)?;
        if total <= SMALL_STACK_LEN {
            let mut buf = [0u32; SMALL_STACK_LEN];
            buf[0] = range_len;
            for (slot, r) in buf[1..total].iter_mut().zip(ranges.iter()) {
                *slot = r.raw();
            }
            return self.intern_variadic_start_b(TyTag::Pat, base.raw(), &buf[..total]);
        }
        let mut buf = LinearGuard::new(
            CompactVec::<u32>::try_with_capacity(total)
                .map_err(|_| InternPoolError::AllocFailed)?,
            move |v| v.drop_with(alloc),
        );
        buf.try_push(range_len).map_err(|_| InternPoolError::AllocFailed)?;
        for &r in ranges {
            buf.try_push(r.raw()).map_err(|_| InternPoolError::AllocFailed)?;
        }
        self.intern_variadic_start_b(TyTag::Pat, base.raw(), buf.as_slice())
    }

    /// Interns a typed constant value (`false`, `true`, `0usize`, `1usize`, `()` resolve in 0 probes).
    pub fn intern_const_value(
        &mut self,
        ty: InternIdx,
        bits: u128,
    ) -> Result<InternIdx, InternPoolError> using alloc: Alloc<'_> {
        if ty == InternIdx::BOOL {
            if bits == 0 {
                return Ok(self.hit_preset(InternIdx::CONST_FALSE));
            }
            if bits == 1 {
                return Ok(self.hit_preset(InternIdx::CONST_TRUE));
            }
        } else if ty == InternIdx::USIZE {
            if bits == 0 {
                return Ok(self.hit_preset(InternIdx::CONST_ZERO_USIZE));
            }
            if bits == 1 {
                return Ok(self.hit_preset(InternIdx::CONST_ONE_USIZE));
            }
        } else if ty == InternIdx::UNIT && bits == 0 {
            return Ok(self.hit_preset(InternIdx::CONST_UNIT));
        }
        if bits <= u128::from(u32::MAX) {
            return self.intern_inline(TyTag::ConstInt, ty.raw(), bits.truncate_to::<u32>());
        }
        let limbs = [
            bits.truncate_to::<u32>(),
            (bits >> 32).truncate_to::<u32>(),
            (bits >> 64).truncate_to::<u32>(),
            (bits >> 96).truncate_to::<u32>(),
        ];
        self.intern_variadic_start_b(TyTag::ConstWide, ty.raw(), &limbs)
    }

    // ---- Core hash-consing machinery -----------------------------------------------------

    #[inline]
    fn intern_inline(
        &mut self,
        tag: TyTag,
        a: u32,
        b: u32,
    ) -> Result<InternIdx, InternPoolError> using alloc: Alloc<'_> {
        let h = hash_inline(tag, a, b);
        let probe = self.probe_inline(h, tag, a, b);
        match probe {
            SlotProbe::Found(id) => {
                self.stats.cache_hits += 1;
                Ok(InternIdx(id))
            }
            SlotProbe::Vacant { group, slot, hash: vh } => {
                let id = self.commit_row(group, slot, vh, tag, a, b, None)?;
                self.stats.cache_misses += 1;
                Ok(InternIdx(id))
            }
        }
    }

    /// Variadic interning where `payload_a = extra_start` and `payload_b = meta`.
    fn intern_variadic_start_a(
        &mut self,
        tag: TyTag,
        meta: u32,
        extra_words: &[u32],
    ) -> Result<InternIdx, InternPoolError> using alloc: Alloc<'_> {
        let h = hash_variadic(tag, meta, extra_words);
        let probe = self.probe_variadic(h, tag, meta, extra_words);
        match probe {
            SlotProbe::Found(id) => {
                self.stats.cache_hits += 1;
                Ok(InternIdx(id))
            }
            SlotProbe::Vacant { group, slot, hash: vh } => {
                let start = len32(self.extra.len()).map_err(|_| InternPoolError::ExtraFull)?;
                let id = self.commit_row(group, slot, vh, tag, start, meta, Some(extra_words))?;
                self.stats.cache_misses += 1;
                Ok(InternIdx(id))
            }
        }
    }

    /// Variadic interning where `payload_a = meta` and `payload_b = extra_start`.
    fn intern_variadic_start_b(
        &mut self,
        tag: TyTag,
        meta: u32,
        extra_words: &[u32],
    ) -> Result<InternIdx, InternPoolError> using alloc: Alloc<'_> {
        let h = hash_variadic(tag, meta, extra_words);
        let probe = self.probe_variadic(h, tag, meta, extra_words);
        match probe {
            SlotProbe::Found(id) => {
                self.stats.cache_hits += 1;
                Ok(InternIdx(id))
            }
            SlotProbe::Vacant { group, slot, hash: vh } => {
                let start = len32(self.extra.len()).map_err(|_| InternPoolError::ExtraFull)?;
                let id = self.commit_row(group, slot, vh, tag, meta, start, Some(extra_words))?;
                self.stats.cache_misses += 1;
                Ok(InternIdx(id))
            }
        }
    }

    fn probe_inline(&mut self, h: u64, tag: TyTag, a: u32, b: u32) -> SlotProbe {
        let t = ctrl_tag(h);
        let mut g = h.truncate_to::<usize>() & self.group_mask;
        let mut stride = 0usize;
        let (tags, col_a, col_b) = self.rows.columns();
        let groups = self.groups.as_slice();
        loop {
            self.stats.hash_probes += 1;
            let group = &groups[g];
            let hits = group_matches(group, t);
            for (k, word) in hits.iter().enumerate() {
                let mut w = *word;
                while w != 0 {
                    let at = (k * 8 + w.trailing_zeros().widen_to::<usize>() / 8) % GROUP_SLOTS;
                    let id = group.ids[at];
                    let row_i = idx(id);
                    if tags[row_i] == tag && col_a[row_i] == a && col_b[row_i] == b {
                        return SlotProbe::Found(id);
                    }
                    w &= w - 1;
                }
            }
            if let Some(at) = first_match(&group_matches(group, CTRL_EMPTY)) {
                return SlotProbe::Vacant { group: g, slot: at % GROUP_SLOTS, hash: h };
            }
            stride += 1;
            g = (g + stride) & self.group_mask;
        }
    }

    fn probe_variadic(&mut self, h: u64, tag: TyTag, meta: u32, words: &[u32]) -> SlotProbe {
        let t = ctrl_tag(h);
        let mut g = h.truncate_to::<usize>() & self.group_mask;
        let mut stride = 0usize;
        let (tags, col_a, col_b) = self.rows.columns();
        let extra = self.extra.as_slice();
        let groups = self.groups.as_slice();
        loop {
            self.stats.hash_probes += 1;
            let group = &groups[g];
            let hits = group_matches(group, t);
            for (k, word) in hits.iter().enumerate() {
                let mut w = *word;
                while w != 0 {
                    let at = (k * 8 + w.trailing_zeros().widen_to::<usize>() / 8) % GROUP_SLOTS;
                    let id = group.ids[at];
                    let row_i = idx(id);
                    if tags[row_i] == tag
                        && let Some(ExtraShape::Slice { meta: em, start, words: elen }) =
                            row_extra_shape(tag, col_a[row_i], col_b[row_i], extra)
                        && em == meta
                        && idx(elen) == words.len()
                    {
                        let s = idx(start);
                        if extra.get(s..s + words.len()) == Some(words) {
                            return SlotProbe::Found(id);
                        }
                    }
                    w &= w - 1;
                }
            }
            if let Some(at) = first_match(&group_matches(group, CTRL_EMPTY)) {
                return SlotProbe::Vacant { group: g, slot: at % GROUP_SLOTS, hash: h };
            }
            stride += 1;
            g = (g + stride) & self.group_mask;
        }
    }

    /// Atomically appends a new row + optional extra words and inserts into the SwissTable.
    /// Rolls back all columns cleanly if any allocation fails.
    fn commit_row(
        &mut self,
        vacant_group: usize,
        vacant_slot: usize,
        h: u64,
        tag: TyTag,
        a: u32,
        b: u32,
        extra_words: Option<&[u32]>,
    ) -> Result<u32, InternPoolError> using alloc: Alloc<'_> {
        let id = len32(self.rows.len()).map_err(|_| InternPoolError::PoolFull)?;
        if id >= MOST_INTERN_ROWS {
            return Err(InternPoolError::PoolFull);
        }

        let extra_mark = self.extra.len();
        let row_mark = self.rows.len();

        // Check whether index needs to grow before mutating `rows` / `extra`.
        let cap_slots = self.groups.len() * GROUP_SLOTS;
        let needs_grow = (self.indexed_len + 1) * 8 > cap_slots * 7;
        if needs_grow {
            self.grow_index()?;
        }

        if let Some(words) = extra_words {
            if self.extra.try_extend_from_slice(words).is_err() {
                self.extra.truncate(extra_mark);
                return Err(InternPoolError::AllocFailed);
            }
        }
        if self.rows.try_push((tag, a, b)).is_err() {
            self.extra.truncate(extra_mark);
            return Err(InternPoolError::AllocFailed);
        }
        if self.classes.try_push(tag.class().as_u8()).is_err() {
            self.rows.truncate(row_mark);
            self.extra.truncate(extra_mark);
            return Err(InternPoolError::AllocFailed);
        }

        if needs_grow {
            self.place_in_index(h, id);
        } else {
            let grp = &mut self.groups[vacant_group];
            grp.ctrl[vacant_slot] = ctrl_tag(h);
            grp.ids[vacant_slot] = id;
        }
        self.indexed_len += 1;
        Ok(id)
    }

    fn place_in_index(&mut self, h: u64, id: u32) {
        let mut g = h.truncate_to::<usize>() & self.group_mask;
        let mut stride = 0usize;
        let groups = self.groups.as_mut_slice();
        loop {
            let grp = &mut groups[g];
            if let Some(at) = first_match(&group_matches(grp, CTRL_EMPTY)) {
                let slot = at % GROUP_SLOTS;
                grp.ctrl[slot] = ctrl_tag(h);
                grp.ids[slot] = id;
                return;
            }
            stride += 1;
            g = (g + stride) & self.group_mask;
        }
    }

    #[inline]
    fn entry_hash(&self, id: u32) -> u64 {
        let i = idx(id);
        let (tags, col_a, col_b) = self.rows.columns();
        let tag = tags[i];
        let a = col_a[i];
        let b = col_b[i];
        let extra = self.extra.as_slice();
        match row_extra_shape(tag, a, b, extra) {
            Some(ExtraShape::Slice { meta, start, words }) => {
                let s = idx(start);
                let w = idx(words);
                match extra.get(s..s + w) {
                    Some(slice) => hash_variadic(tag, meta, slice),
                    None => hash_inline(tag, a, b),
                }
            }
            Some(ExtraShape::Inline) | None => hash_inline(tag, a, b),
        }
    }

    #[cold]
    fn grow_index(&mut self) -> Result<(), InternPoolError> using alloc: Alloc<'_> {
        let new_count = (self.group_mask + 1).checked_mul(2).ok_or(InternPoolError::PoolFull)?;
        let new_groups = CompactVec::<PoolGroup>::try_from_elem(BLANK_GROUP, new_count)
            .map_err(|_| InternPoolError::AllocFailed)?;
        let old_groups = replace_linear(&mut self.groups, new_groups);
        let old_guard = LinearGuard::new(old_groups, move |v| v.drop_with(alloc));
        self.group_mask = new_count - 1;
        self.stats.rehashes += 1;
        for grp in old_guard.as_slice() {
            for (c, &id) in grp.ctrl[..GROUP_SLOTS].iter().zip(grp.ids.iter()) {
                if *c != CTRL_EMPTY {
                    let h = self.entry_hash(id);
                    self.place_in_index(h, id);
                }
            }
        }
        Ok(())
    }

    // ---- Production bridge from `Tys` (iterative, zero recursion) ------------------------

    /// Exports every type row of a [`Tys`] arena into a freshly allocated, canonical Enum-SoA
    /// [`InternPool`] in O(N) time with a single shared memo table and zero recursion.
    pub fn try_from_tys(tys: &Tys<'_>) -> Result<Self, InternPoolError> using alloc: Alloc<'_> {
        let mut pool = LinearGuard::new(
            Self::try_with_capacity(tys.type_count().saturating_add(idx(PRESET_COUNT)))?,
            move |p| p.drop_with(alloc),
        );
        let mut ty_memo = LinearGuard::new(
            CompactVec::<u32>::try_from_elem(UNBOUND_VALUE, tys.type_count())
                .map_err(|_| InternPoolError::AllocFailed)?,
            move |v| v.drop_with(alloc),
        );
        let mut re_memo = LinearGuard::new(
            CompactVec::<u32>::try_from_elem(UNBOUND_VALUE, tys.re.len())
                .map_err(|_| InternPoolError::AllocFailed)?,
            move |v| v.drop_with(alloc),
        );
        let mut ct_memo = LinearGuard::new(
            CompactVec::<u32>::try_from_elem(UNBOUND_VALUE, tys.ct.len())
                .map_err(|_| InternPoolError::AllocFailed)?,
            move |v| v.drop_with(alloc),
        );
        let mut stack = LinearGuard::new(
            CompactVec::<(bool, Node)>::new(),
            move |v| v.drop_with(alloc),
        );
        let mut args_scratch = LinearGuard::new(
            CompactVec::<InternIdx>::new(),
            move |v| v.drop_with(alloc),
        );

        let count = len32(tys.type_count()).map_err(|_| InternPoolError::PoolFull)?;
        for raw in 0..count {
            let t = Ty(raw);
            if tys.as_pred(t).is_some() {
                continue;
            }
            pool.intern_from_tys_with_memo(
                tys,
                t,
                ty_memo.as_mut_slice(),
                re_memo.as_mut_slice(),
                ct_memo.as_mut_slice(),
                &mut stack,
                &mut args_scratch,
            )?;
        }

        Ok(LinearGuard::dismiss(pool))
    }

    /// Interns a single type from a [`Tys`] arena into `self` using an explicit iterative work
    /// stack (zero recursion) and O(1) per-node memoization.
    pub fn intern_from_tys(
        &mut self,
        tys: &Tys<'_>,
        root: Ty,
    ) -> Result<InternIdx, InternPoolError> using alloc: Alloc<'_> {
        let mut ty_memo = LinearGuard::new(
            CompactVec::<u32>::try_from_elem(UNBOUND_VALUE, tys.type_count())
                .map_err(|_| InternPoolError::AllocFailed)?,
            move |v| v.drop_with(alloc),
        );
        let mut re_memo = LinearGuard::new(
            CompactVec::<u32>::try_from_elem(UNBOUND_VALUE, tys.re.len())
                .map_err(|_| InternPoolError::AllocFailed)?,
            move |v| v.drop_with(alloc),
        );
        let mut ct_memo = LinearGuard::new(
            CompactVec::<u32>::try_from_elem(UNBOUND_VALUE, tys.ct.len())
                .map_err(|_| InternPoolError::AllocFailed)?,
            move |v| v.drop_with(alloc),
        );
        let mut stack = LinearGuard::new(
            CompactVec::<(bool, Node)>::new(),
            move |v| v.drop_with(alloc),
        );
        let mut args_scratch = LinearGuard::new(
            CompactVec::<InternIdx>::new(),
            move |v| v.drop_with(alloc),
        );
        self.intern_from_tys_with_memo(
            tys,
            root,
            ty_memo.as_mut_slice(),
            re_memo.as_mut_slice(),
            ct_memo.as_mut_slice(),
            &mut stack,
            &mut args_scratch,
        )
    }

    fn intern_from_tys_with_memo(
        &mut self,
        tys: &Tys<'_>,
        root: Ty,
        ty_memo: &mut [u32],
        re_memo: &mut [u32],
        ct_memo: &mut [u32],
        stack: &mut CompactVec<(bool, Node)>,
        args_scratch: &mut CompactVec<InternIdx>,
    ) -> Result<InternIdx, InternPoolError> using alloc: Alloc<'_> {
        stack.clear();
        stack.try_push((false, root.node())).map_err(|_| InternPoolError::AllocFailed)?;

        while let Some((ready, node)) = stack.pop() {
            let slot = idx(node.index());
            let already = match node.tag() {
                TAG_TY => ty_memo.get(slot).copied().unwrap_or(UNBOUND_VALUE),
                TAG_REGION => re_memo.get(slot).copied().unwrap_or(UNBOUND_VALUE),
                TAG_CONST => ct_memo.get(slot).copied().unwrap_or(UNBOUND_VALUE),
                _ => UNBOUND_VALUE,
            };
            if already != UNBOUND_VALUE {
                continue;
            }

            if !ready {
                stack.try_push((true, node)).map_err(|_| InternPoolError::AllocFailed)?;
                match node.tag() {
                    TAG_TY => {
                        let t = Ty(node.index());
                        match tys.ty_kind(t) {
                            TyKind::Bool
                            | TyKind::Char
                            | TyKind::Int(_)
                            | TyKind::Uint(_)
                            | TyKind::Float(_)
                            | TyKind::SubByteInt(_)
                            | TyKind::SmallFloat(_)
                            | TyKind::Str
                            | TyKind::Never
                            | TyKind::Foreign(_)
                            | TyKind::Param(_)
                            | TyKind::Bound(_, _)
                            | TyKind::Canonical(_)
                            | TyKind::Placeholder(_, _)
                            | TyKind::TyVar(_)
                            | TyKind::IntVar(_)
                            | TyKind::FloatVar(_)
                            | TyKind::Error => {}
                            TyKind::NotAType => match tys.pred_kind(Pred(t.index())) {
                                PredKind::ExTrait(_, args) | PredKind::ExProjection(_, args) => {
                                    for a in tys.list(args) {
                                        stack
                                            .try_push((false, a.node()))
                                            .map_err(|_| InternPoolError::AllocFailed)?;
                                    }
                                }
                                PredKind::ExAuto(_) => {}
                                _ => {}
                            },
                            TyKind::Slice(elem) | TyKind::RawPtr(elem, _) => {
                                stack.try_push((false, elem.node())).map_err(|_| InternPoolError::AllocFailed)?;
                            }
                            TyKind::Array(elem, len) => {
                                stack.try_push((false, elem.node())).map_err(|_| InternPoolError::AllocFailed)?;
                                stack.try_push((false, len.node())).map_err(|_| InternPoolError::AllocFailed)?;
                            }
                            TyKind::Ref(r, pt, _) | TyKind::OutRef(r, pt) => {
                                stack.try_push((false, r.node())).map_err(|_| InternPoolError::AllocFailed)?;
                                stack.try_push((false, pt.node())).map_err(|_| InternPoolError::AllocFailed)?;
                            }
                            TyKind::Pat(base, ranges) => {
                                stack.try_push((false, base.node())).map_err(|_| InternPoolError::AllocFailed)?;
                                for a in tys.list(ranges) {
                                    stack.try_push((false, a.node())).map_err(|_| InternPoolError::AllocFailed)?;
                                }
                            }
                            TyKind::Dynamic(preds, r) => {
                                stack.try_push((false, r.node())).map_err(|_| InternPoolError::AllocFailed)?;
                                for a in tys.list(preds) {
                                    stack.try_push((false, a.node())).map_err(|_| InternPoolError::AllocFailed)?;
                                }
                            }
                            TyKind::Adt(_, args)
                            | TyKind::FnDef(_, args)
                            | TyKind::FnPtr(args, _)
                            | TyKind::Closure(_, args)
                            | TyKind::CoroutineClosure(_, args)
                            | TyKind::Coroutine(_, args)
                            | TyKind::CoroutineWitness(_, args)
                            | TyKind::Tuple(args)
                            | TyKind::Record(_, args)
                            | TyKind::Union(args)
                            | TyKind::Alias { args, .. } => {
                                for a in tys.list(args) {
                                    stack.try_push((false, a.node())).map_err(|_| InternPoolError::AllocFailed)?;
                                }
                            }
                        }
                    }
                    TAG_REGION => {}
                    TAG_CONST => {
                        let c = Const(node.index());
                        match tys.const_kind(c) {
                            ConstKind::Value(t, _) => {
                                stack.try_push((false, t.node())).map_err(|_| InternPoolError::AllocFailed)?;
                            }
                            ConstKind::Unevaluated(_, args) => {
                                for a in tys.list(args) {
                                    stack.try_push((false, a.node())).map_err(|_| InternPoolError::AllocFailed)?;
                                }
                            }
                            ConstKind::Param(_)
                            | ConstKind::Var(_)
                            | ConstKind::Bound(_, _)
                            | ConstKind::Placeholder(_, _)
                            | ConstKind::Error
                            | ConstKind::Canonical(_) => {}
                        }
                    }
                    _ => {}
                }
                continue;
            }

            let lookup_ty = |t: Ty, memo: &[u32]| -> InternIdx {
                InternIdx(memo.get(idx(t.index())).copied().unwrap_or(InternIdx::ERROR.raw()))
            };
            let lookup_re = |r: Region, memo: &[u32]| -> InternIdx {
                InternIdx(memo.get(idx(r.index())).copied().unwrap_or(InternIdx::REGION_ERROR.raw()))
            };
            let lookup_ct = |c: Const, memo: &[u32]| -> InternIdx {
                InternIdx(memo.get(idx(c.index())).copied().unwrap_or(InternIdx::CONST_ERROR.raw()))
            };

            let mapped = match node.tag() {
                TAG_TY => {
                    let t = Ty(node.index());
                    match tys.ty_kind(t) {
                        TyKind::Bool => self.hit_preset(InternIdx::BOOL),
                        TyKind::Char => self.hit_preset(InternIdx::CHAR),
                        TyKind::Int(i) => self.hit_preset(InternIdx::from_int(i)),
                        TyKind::Uint(u) => self.hit_preset(InternIdx::from_uint(u)),
                        TyKind::Float(f) => self.hit_preset(InternIdx::from_float(f)),
                        TyKind::SubByteInt(sb) => self.intern(PoolKey::SubByteInt(sb))?,
                        TyKind::SmallFloat(sf) => self.intern(PoolKey::SmallFloat(sf))?,
                        TyKind::Str => self.hit_preset(InternIdx::STR),
                        TyKind::Never => self.hit_preset(InternIdx::NEVER),
                        TyKind::Error => self.hit_preset(InternIdx::ERROR),
                        TyKind::NotAType => match tys.pred_kind(Pred(t.index())) {
                            PredKind::ExTrait(def, args) => {
                                collect_mapped_list(
                                    tys.list(args),
                                    ty_memo,
                                    re_memo,
                                    ct_memo,
                                    args_scratch,
                                )?;
                                self.intern_def_with_args(
                                    TyTag::ExTrait,
                                    def.index(),
                                    args_scratch.as_slice(),
                                )?
                            }
                            PredKind::ExProjection(def, args) => {
                                collect_mapped_list(
                                    tys.list(args),
                                    ty_memo,
                                    re_memo,
                                    ct_memo,
                                    args_scratch,
                                )?;
                                self.intern_def_with_args(
                                    TyTag::ExProjection,
                                    def.index(),
                                    args_scratch.as_slice(),
                                )?
                            }
                            PredKind::ExAuto(def) => {
                                self.intern(PoolKey::ExAuto { def_id: def.index() })?
                            }
                            _ => self.hit_preset(InternIdx::ERROR),
                        },
                        TyKind::Foreign(def) => self.intern(PoolKey::Foreign { def_id: def.index() })?,
                        TyKind::Slice(elem) => self.intern_slice(lookup_ty(elem, ty_memo))?,
                        TyKind::RawPtr(pt, m) => self.intern_ptr(lookup_ty(pt, ty_memo), m)?,
                        TyKind::Array(elem, len) => self.intern_array(
                            lookup_ty(elem, ty_memo),
                            lookup_ct(len, ct_memo),
                        )?,
                        TyKind::Ref(r, pt, m) => self.intern_ref(
                            lookup_re(r, re_memo),
                            lookup_ty(pt, ty_memo),
                            m,
                        )?,
                        TyKind::OutRef(r, pt) => self.intern_out_ref(
                            lookup_re(r, re_memo),
                            lookup_ty(pt, ty_memo),
                        )?,
                        TyKind::Param(i) => self.intern(PoolKey::Param(i))?,
                        TyKind::Bound(db, v) => self.intern(PoolKey::Bound { debruijn: db, var: v })?,
                        TyKind::Canonical(v) => self.intern(PoolKey::Canonical(v))?,
                        TyKind::Placeholder(u, v) => {
                            self.intern(PoolKey::Placeholder { universe: u, var: v })?
                        }
                        TyKind::TyVar(v) => self.intern(PoolKey::InferTy(v))?,
                        TyKind::IntVar(v) => self.intern(PoolKey::InferInt(v))?,
                        TyKind::FloatVar(v) => self.intern(PoolKey::InferFloat(v))?,
                        TyKind::Pat(base, ranges) => {
                            collect_mapped_list(tys.list(ranges), ty_memo, re_memo, ct_memo, args_scratch)?;
                            self.intern_pat(lookup_ty(base, ty_memo), args_scratch.as_slice())?
                        }
                        TyKind::Dynamic(preds, r) => {
                            collect_mapped_list(tys.list(preds), ty_memo, re_memo, ct_memo, args_scratch)?;
                            self.intern_dynamic(lookup_re(r, re_memo), args_scratch.as_slice())?
                        }
                        TyKind::Adt(def, args) => {
                            collect_mapped_list(tys.list(args), ty_memo, re_memo, ct_memo, args_scratch)?;
                            self.intern_adt(def.index(), args_scratch.as_slice())?
                        }
                        TyKind::FnDef(def, args) => {
                            collect_mapped_list(tys.list(args), ty_memo, re_memo, ct_memo, args_scratch)?;
                            self.intern_fn_def(def.index(), args_scratch.as_slice())?
                        }
                        TyKind::FnPtr(sig, header) => {
                            collect_mapped_list(tys.list(sig), ty_memo, re_memo, ct_memo, args_scratch)?;
                            self.intern_fn_ptr(args_scratch.as_slice(), header)?
                        }
                        TyKind::Closure(def, args) => {
                            collect_mapped_list(tys.list(args), ty_memo, re_memo, ct_memo, args_scratch)?;
                            self.intern_def_with_args(TyTag::Closure, def.index(), args_scratch.as_slice())?
                        }
                        TyKind::CoroutineClosure(def, args) => {
                            collect_mapped_list(tys.list(args), ty_memo, re_memo, ct_memo, args_scratch)?;
                            self.intern_def_with_args(
                                TyTag::CoroutineClosure,
                                def.index(),
                                args_scratch.as_slice(),
                            )?
                        }
                        TyKind::Coroutine(def, args) => {
                            collect_mapped_list(tys.list(args), ty_memo, re_memo, ct_memo, args_scratch)?;
                            self.intern_def_with_args(TyTag::Coroutine, def.index(), args_scratch.as_slice())?
                        }
                        TyKind::CoroutineWitness(def, args) => {
                            collect_mapped_list(tys.list(args), ty_memo, re_memo, ct_memo, args_scratch)?;
                            self.intern_def_with_args(
                                TyTag::CoroutineWitness,
                                def.index(),
                                args_scratch.as_slice(),
                            )?
                        }
                        TyKind::Tuple(fields) => {
                            collect_mapped_list(tys.list(fields), ty_memo, re_memo, ct_memo, args_scratch)?;
                            self.intern_tuple(args_scratch.as_slice())?
                        }
                        TyKind::Record(schema, fields) => {
                            collect_mapped_list(tys.list(fields), ty_memo, re_memo, ct_memo, args_scratch)?;
                            self.intern_record(schema, args_scratch.as_slice())?
                        }
                        TyKind::Union(members) => {
                            collect_mapped_list(tys.list(members), ty_memo, re_memo, ct_memo, args_scratch)?;
                            self.intern_union(args_scratch.as_slice())?
                        }
                        TyKind::Alias { kind, rigid, def, args } => {
                            collect_mapped_list(tys.list(args), ty_memo, re_memo, ct_memo, args_scratch)?;
                            self.intern_alias(kind, rigid, def.index(), args_scratch.as_slice())?
                        }
                    }
                }
                TAG_REGION => {
                    let r = Region(node.index());
                    match tys.region_kind(r) {
                        RegionKind::Static => self.hit_preset(InternIdx::REGION_STATIC),
                        RegionKind::Erased => self.hit_preset(InternIdx::REGION_ERASED),
                        RegionKind::Error => self.hit_preset(InternIdx::REGION_ERROR),
                        RegionKind::EarlyParam(i) => self.intern(PoolKey::RegionEarlyParam(i))?,
                        RegionKind::Bound(db, v) => {
                            self.intern(PoolKey::RegionBound { debruijn: db, var: v })?
                        }
                        RegionKind::LateParam(def, v) => self.intern(PoolKey::RegionLateParam {
                            scope_def_id: def.index(),
                            var: v,
                        })?,
                        RegionKind::Var(v) => self.intern(PoolKey::InferRegion(v))?,
                        RegionKind::Placeholder(u, v) => {
                            self.intern(PoolKey::RegionPlaceholder { universe: u, var: v })?
                        }
                        RegionKind::Canonical(v) => self.intern(PoolKey::RegionCanonical(v))?,
                    }
                }
                TAG_CONST => {
                    let c = Const(node.index());
                    match tys.const_kind(c) {
                        ConstKind::Error => self.hit_preset(InternIdx::CONST_ERROR),
                        ConstKind::Param(i) => self.intern(PoolKey::ConstParam(i))?,
                        ConstKind::Var(v) => self.intern(PoolKey::InferConst(v))?,
                        ConstKind::Bound(db, v) => {
                            self.intern(PoolKey::ConstBound { debruijn: db, var: v })?
                        }
                        ConstKind::Placeholder(u, v) => {
                            self.intern(PoolKey::ConstPlaceholder { universe: u, var: v })?
                        }
                        ConstKind::Canonical(v) => self.intern(PoolKey::ConstCanonical(v))?,
                        ConstKind::Value(t, bits) => {
                            self.intern_const_value(lookup_ty(t, ty_memo), bits)?
                        }
                        ConstKind::Unevaluated(def, args) => {
                            collect_mapped_list(tys.list(args), ty_memo, re_memo, ct_memo, args_scratch)?;
                            self.intern_def_with_args(
                                TyTag::ConstUneval,
                                def.index(),
                                args_scratch.as_slice(),
                            )?
                        }
                    }
                }
                _ => InternIdx::ERROR,
            };

            match node.tag() {
                TAG_TY => {
                    if let Some(m) = ty_memo.get_mut(slot) {
                        *m = mapped.raw();
                    }
                }
                TAG_REGION => {
                    if let Some(m) = re_memo.get_mut(slot) {
                        *m = mapped.raw();
                    }
                }
                TAG_CONST => {
                    if let Some(m) = ct_memo.get_mut(slot) {
                        *m = mapped.raw();
                    }
                }
                _ => {}
            }
        }

        Ok(InternIdx(
            ty_memo.get(idx(root.index())).copied().unwrap_or(InternIdx::ERROR.raw()),
        ))
    }

    // ---- Deterministic Content Hash & Zero-Copy Store Snapshot ---------------------------

    /// Deterministic 256-bit content hash over all canonical SoA columns and extra words.
    ///
    /// Bit-identical to [`InternPoolView::content_hash`] for the encoded snapshot.
    pub fn content_hash(&self) -> PoolContentHash {
        let (tags, col_a, col_b) = self.rows.columns();
        let row_count = len32(tags.len()).unwrap_or(MOST_INTERN_ROWS);
        let extra_count = len32(self.extra.len()).unwrap_or(u32::MAX);
        let class_words = self.classes.words();
        let class_word_count = len32(class_words.len()).unwrap_or(u32::MAX);

        let mut h = Sponge256::new();
        h.absorb_u32_pair(SNAPSHOT_VERSION, row_count);
        h.absorb_u32_pair(extra_count, class_word_count);

        // Absorb raw tag bytes without allocation (chunk 8 bytes at a time, matching `absorb_bytes`).
        h.absorb_u64(tags.len().widen_to::<u64>());
        let mut chunks = tags.chunks_exact(8);
        for c in &mut chunks {
            let w = u64::from_le_bytes([
                c[0].as_u8(),
                c[1].as_u8(),
                c[2].as_u8(),
                c[3].as_u8(),
                c[4].as_u8(),
                c[5].as_u8(),
                c[6].as_u8(),
                c[7].as_u8(),
            ]);
            h.absorb_u64(w);
        }
        let rem = chunks.remainder();
        if !rem.is_empty() {
            let mut tail = [0u8; 8];
            for (slot, t) in tail.iter_mut().zip(rem.iter()) {
                *slot = t.as_u8();
            }
            h.absorb_u64(u64::from_le_bytes(tail));
        }

        h.absorb_u32_slice(col_a);
        h.absorb_u32_slice(col_b);
        h.absorb_u32_slice(self.extra.as_slice());
        h.absorb_u64_slice(class_words);
        h.finish()
    }

    /// Encodes `self` into a position-independent, zero-pointer [`InternPoolSnapshot`] byte
    /// buffer suitable for writing once to a `blaze-format` store record (Rule 51).
    pub fn encode_snapshot(&self) -> Result<InternPoolSnapshot, InternPoolError>
    using alloc: Alloc<'_>
    {
        let (tags, col_a, col_b) = self.rows.columns();
        let row_count = len32(tags.len()).map_err(|_| InternPoolError::PoolFull)?;
        let extra_count = len32(self.extra.len()).map_err(|_| InternPoolError::ExtraFull)?;
        let class_words = self.classes.words();
        let class_word_count = len32(class_words.len()).map_err(|_| InternPoolError::PoolFull)?;
        let digest = self.content_hash();

        let tags_padded = align_up_usize(tags.len(), 4).ok_or(InternPoolError::PoolFull)?;
        let a_bytes = tags.len().checked_mul(4).ok_or(InternPoolError::PoolFull)?;
        let b_bytes = a_bytes;
        let extra_bytes = self.extra.len().checked_mul(4).ok_or(InternPoolError::ExtraFull)?;
        let before_classes = SNAPSHOT_HEADER_BYTES
            .checked_add(tags_padded)
            .and_then(|v| v.checked_add(a_bytes))
            .and_then(|v| v.checked_add(b_bytes))
            .and_then(|v| v.checked_add(extra_bytes))
            .ok_or(InternPoolError::PoolFull)?;
        let class_start = align_up_usize(before_classes, 8).ok_or(InternPoolError::PoolFull)?;
        let class_bytes = class_words.len().checked_mul(8).ok_or(InternPoolError::PoolFull)?;
        let total_bytes = class_start.checked_add(class_bytes).ok_or(InternPoolError::PoolFull)?;

        let mut bytes = LinearGuard::new(
            CompactVec::<u8>::try_with_capacity(total_bytes)
                .map_err(|_| InternPoolError::AllocFailed)?,
            move |v| v.drop_with(alloc),
        );

        // 56-byte header
        bytes.try_extend_from_slice(&SNAPSHOT_MAGIC).map_err(|_| InternPoolError::AllocFailed)?;
        bytes.try_extend_from_slice(&SNAPSHOT_VERSION.to_le_bytes()).map_err(|_| InternPoolError::AllocFailed)?;
        bytes.try_extend_from_slice(&row_count.to_le_bytes()).map_err(|_| InternPoolError::AllocFailed)?;
        bytes.try_extend_from_slice(&extra_count.to_le_bytes()).map_err(|_| InternPoolError::AllocFailed)?;
        bytes.try_extend_from_slice(&class_word_count.to_le_bytes()).map_err(|_| InternPoolError::AllocFailed)?;
        bytes.try_extend_from_slice(&0u32.to_le_bytes()).map_err(|_| InternPoolError::AllocFailed)?;
        bytes.try_extend_from_slice(&digest.0).map_err(|_| InternPoolError::AllocFailed)?;

        // Tags section (padded to 4-byte boundary)
        for &t in tags {
            bytes.try_push(t.as_u8()).map_err(|_| InternPoolError::AllocFailed)?;
        }
        let pad_tags = tags_padded - tags.len();
        for _ in 0..pad_tags {
            bytes.try_push(0).map_err(|_| InternPoolError::AllocFailed)?;
        }

        // payload_a, payload_b, extra
        for &w in col_a {
            bytes.try_extend_from_slice(&w.to_le_bytes()).map_err(|_| InternPoolError::AllocFailed)?;
        }
        for &w in col_b {
            bytes.try_extend_from_slice(&w.to_le_bytes()).map_err(|_| InternPoolError::AllocFailed)?;
        }
        for &w in self.extra.as_slice() {
            bytes.try_extend_from_slice(&w.to_le_bytes()).map_err(|_| InternPoolError::AllocFailed)?;
        }

        // Pad to 8-byte boundary for class_words
        let pad_classes = class_start - before_classes;
        for _ in 0..pad_classes {
            bytes.try_push(0).map_err(|_| InternPoolError::AllocFailed)?;
        }
        for &cw in class_words {
            bytes.try_extend_from_slice(&cw.to_le_bytes()).map_err(|_| InternPoolError::AllocFailed)?;
        }

        Ok(InternPoolSnapshot { bytes: LinearGuard::dismiss(bytes), content_hash: digest })
    }

    /// Consumes and frees all slabs owned by this pool in `using alloc: Alloc<'_>`.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for InternPool {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { rows, classes, extra, groups, .. } = self;
        rows.drop_with(alloc);
        classes.drop_with(alloc);
        extra.drop_with(alloc);
        groups.drop_with(alloc);
    }
}

impl<'a> DropWith<Bump<'a>> for InternPool {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, bump: Bump<'a>) {
        let Self { rows, classes, extra, groups, .. } = self;
        rows.drop_with(bump);
        classes.drop_with(bump);
        extra.drop_with(bump);
        groups.drop_with(bump);
    }
}

// ---- Owned encoded snapshot & zero-copy verified read-only view --------------------------

/// Owned byte-serialized snapshot of an [`InternPool`], ready to persist as a `blaze-format`
/// store record (Rule 51).
#[blaze::linear]
pub struct InternPoolSnapshot {
    bytes: CompactVec<u8>,
    content_hash: PoolContentHash,
}

impl InternPoolSnapshot {
    #[inline(always)]
    pub fn as_bytes(&self) -> &[u8] {
        self.bytes.as_slice()
    }

    #[inline(always)]
    pub const fn content_hash(&self) -> PoolContentHash {
        self.content_hash
    }

    /// Verifies and borrows a zero-copy read-only [`InternPoolView`] over this snapshot's bytes.
    #[inline]
    pub fn view(&self) -> Result<InternPoolView<'_>, InternPoolError> {
        InternPoolView::verify(self.bytes.as_slice())
    }

    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for InternPoolSnapshot {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { bytes, .. } = self;
        bytes.drop_with(alloc);
    }
}

impl<'a> DropWith<Bump<'a>> for InternPoolSnapshot {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, bump: Bump<'a>) {
        let Self { bytes, .. } = self;
        bytes.drop_with(bump);
    }
}

/// Verified zero-copy read-only view over a persisted [`InternPoolSnapshot`] byte slice
/// (mapped directly from a `blaze-format` store record, zero heap allocations, zero `unsafe`).
#[derive(Clone, Copy)]
pub struct InternPoolView<'a> {
    bytes: &'a [u8],
    row_count: u32,
    extra_count: u32,
    content_hash: PoolContentHash,
    tags_start: usize,
    a_start: usize,
    b_start: usize,
    extra_start: usize,
    class_start: usize,
}

impl<'a> InternPoolView<'a> {
    /// Verifies magic, version, section bounds, zero padding, 256-bit [`PoolContentHash`],
    /// all 1-byte [`TyTag`]s, preset invariants, `SmallTagCol<2>` consistency, and variadic extra
    /// bounds once (Rule 74 `verify-once`), returning a zero-copy read-only view.
    pub fn verify(bytes: &'a [u8]) -> Result<Self, InternPoolError> {
        if bytes.len() < SNAPSHOT_HEADER_BYTES {
            return Err(InternPoolError::TruncatedSnapshot);
        }
        if bytes[0..4] != SNAPSHOT_MAGIC {
            return Err(InternPoolError::BadMagic);
        }
        let version = read_u32_le(bytes, 4).ok_or(InternPoolError::TruncatedSnapshot)?;
        if version != SNAPSHOT_VERSION {
            return Err(InternPoolError::UnsupportedVersion(version));
        }
        let row_count = read_u32_le(bytes, 8).ok_or(InternPoolError::TruncatedSnapshot)?;
        let extra_count = read_u32_le(bytes, 12).ok_or(InternPoolError::TruncatedSnapshot)?;
        let class_word_count = read_u32_le(bytes, 16).ok_or(InternPoolError::TruncatedSnapshot)?;
        let reserved = read_u32_le(bytes, 20).ok_or(InternPoolError::TruncatedSnapshot)?;
        if reserved != 0 || row_count < PRESET_COUNT || row_count > MOST_INTERN_ROWS {
            return Err(InternPoolError::CorruptSnapshot);
        }
        let expected_class_words = row_count.div_ceil(32);
        if class_word_count != expected_class_words {
            return Err(InternPoolError::CorruptSnapshot);
        }

        let mut stored_hash = [0u8; 32];
        stored_hash.copy_from_slice(&bytes[24..56]);

        let rows_n = idx(row_count);
        let extra_n = idx(extra_count);
        let class_n = idx(class_word_count);

        let tags_start = SNAPSHOT_HEADER_BYTES;
        let tags_end = tags_start.checked_add(rows_n).ok_or(InternPoolError::CorruptSnapshot)?;
        let tags_padded_end = align_up_usize(tags_end, 4).ok_or(InternPoolError::CorruptSnapshot)?;
        let a_start = tags_padded_end;
        let a_bytes = rows_n.checked_mul(4).ok_or(InternPoolError::CorruptSnapshot)?;
        let b_start = a_start.checked_add(a_bytes).ok_or(InternPoolError::CorruptSnapshot)?;
        let extra_start = b_start.checked_add(a_bytes).ok_or(InternPoolError::CorruptSnapshot)?;
        let extra_bytes = extra_n.checked_mul(4).ok_or(InternPoolError::CorruptSnapshot)?;
        let extra_end = extra_start.checked_add(extra_bytes).ok_or(InternPoolError::CorruptSnapshot)?;
        let class_start = align_up_usize(extra_end, 8).ok_or(InternPoolError::CorruptSnapshot)?;
        let class_bytes = class_n.checked_mul(8).ok_or(InternPoolError::CorruptSnapshot)?;
        let total_end = class_start.checked_add(class_bytes).ok_or(InternPoolError::CorruptSnapshot)?;

        if bytes.len() != total_end {
            return Err(InternPoolError::TruncatedSnapshot);
        }

        // Canonical zero-padding checks.
        for &pad in &bytes[tags_end..tags_padded_end] {
            if pad != 0 {
                return Err(InternPoolError::CorruptSnapshot);
            }
        }
        for &pad in &bytes[extra_end..class_start] {
            if pad != 0 {
                return Err(InternPoolError::CorruptSnapshot);
            }
        }

        // Recompute deterministic 256-bit content hash over all sections.
        let mut sponge = Sponge256::new();
        sponge.absorb_u32_pair(version, row_count);
        sponge.absorb_u32_pair(extra_count, class_word_count);
        sponge.absorb_bytes(&bytes[tags_start..tags_end]);
        absorb_le_u32_section(&mut sponge, &bytes[a_start..b_start], rows_n);
        absorb_le_u32_section(&mut sponge, &bytes[b_start..extra_start], rows_n);
        absorb_le_u32_section(&mut sponge, &bytes[extra_start..extra_end], extra_n);
        absorb_le_u64_section(&mut sponge, &bytes[class_start..total_end], class_n);
        let computed = sponge.finish();
        if computed.0 != stored_hash {
            return Err(InternPoolError::ContentHashMismatch);
        }

        // Validate unused high bits in the final 2-bit class word are zero.
        let tail_entries = rows_n % 32;
        if tail_entries != 0 && class_n > 0 {
            let last_cw = read_u64_le(bytes, class_start + (class_n - 1) * 8)
                .ok_or(InternPoolError::CorruptSnapshot)?;
            let valid_bits = (tail_entries * 2).truncate_to::<u32>();
            let mask = (1u64 << valid_bits) - 1;
            if (last_cw & !mask) != 0 {
                return Err(InternPoolError::CorruptSnapshot);
            }
        }

        // Validate every row's tag, class bit, preset invariants, and extra bounds.
        for i in 0..rows_n {
            let row_u32 = len32(i).map_err(|_| InternPoolError::CorruptSnapshot)?;
            let raw_tag = bytes[tags_start + i];
            let tag = TyTag::from_u8(raw_tag).ok_or(InternPoolError::InvalidTag(raw_tag))?;
            let a = read_u32_le(bytes, a_start + i * 4).ok_or(InternPoolError::CorruptSnapshot)?;
            let b = read_u32_le(bytes, b_start + i * 4).ok_or(InternPoolError::CorruptSnapshot)?;

            let cw = read_u64_le(bytes, class_start + (i / 32) * 8)
                .ok_or(InternPoolError::CorruptSnapshot)?;
            let shift = ((i % 32) * 2).truncate_to::<u32>();
            let class_bits = ((cw >> shift) & 0b11).truncate_to::<u8>();
            if class_bits != tag.class().as_u8() {
                return Err(InternPoolError::ClassMismatch { row: row_u32 });
            }

            if i < idx(PRESET_COUNT) {
                let (pt, pa, pb) = PRESET_ROWS[i];
                if tag != pt || a != pa || b != pb {
                    return Err(InternPoolError::InvalidPresetRow(row_u32));
                }
                continue;
            }

            // Validate extra slice bounds, child index bounds, and canonical union invariants.
            validate_view_row_integrity(
                bytes,
                tags_start,
                row_count,
                extra_start,
                extra_count,
                row_u32,
                tag,
                a,
                b,
            )?;
        }

        Ok(Self {
            bytes,
            row_count,
            extra_count,
            content_hash: computed,
            tags_start,
            a_start,
            b_start,
            extra_start,
            class_start,
        })
    }

    #[inline(always)]
    pub const fn len(&self) -> u32 {
        self.row_count
    }

    #[inline(always)]
    pub const fn is_empty(&self) -> bool {
        self.row_count <= PRESET_COUNT
    }

    #[inline(always)]
    pub const fn extra_len(&self) -> u32 {
        self.extra_count
    }

    #[inline(always)]
    pub const fn content_hash(&self) -> PoolContentHash {
        self.content_hash
    }

    /// Raw verified 1-byte tag slice (zero copy).
    #[inline(always)]
    pub fn raw_tags(&self) -> &'a [u8] {
        &self.bytes[self.tags_start..self.tags_start + idx(self.row_count)]
    }

    #[inline(always)]
    pub fn tag(&self, id: InternIdx) -> Option<TyTag> {
        if id.0 >= self.row_count {
            return None;
        }
        TyTag::from_u8(self.bytes[self.tags_start + idx(id.0)])
    }

    #[inline(always)]
    pub fn payload_a(&self, id: InternIdx) -> Option<u32> {
        if id.0 >= self.row_count {
            return None;
        }
        read_u32_le(self.bytes, self.a_start + idx(id.0) * 4)
    }

    #[inline(always)]
    pub fn payload_b(&self, id: InternIdx) -> Option<u32> {
        if id.0 >= self.row_count {
            return None;
        }
        read_u32_le(self.bytes, self.b_start + idx(id.0) * 4)
    }

    #[inline(always)]
    pub fn class(&self, id: InternIdx) -> Option<TyClass> {
        if id.0 >= self.row_count {
            return None;
        }
        let i = idx(id.0);
        let cw = read_u64_le(self.bytes, self.class_start + (i / 32) * 8)?;
        let shift = ((i % 32) * 2).truncate_to::<u32>();
        TyClass::from_u8(((cw >> shift) & 0b11).truncate_to::<u8>())
    }

    #[inline(always)]
    pub fn extra_word(&self, offset: u32) -> Option<u32> {
        if offset >= self.extra_count {
            return None;
        }
        read_u32_le(self.bytes, self.extra_start + idx(offset) * 4)
    }

    /// Reconstructs a live mutable [`InternPool`] (with rebuilt SwissTable hash-cons index)
    /// from this verified snapshot view.
    pub fn to_owned_pool(&self) -> Result<InternPool, InternPoolError> using alloc: Alloc<'_> {
        let mut pool = LinearGuard::new(
            InternPool::try_with_capacity(idx(self.row_count))?,
            move |p| p.drop_with(alloc),
        );

        pool.extra
            .try_reserve_exact(idx(self.extra_count))
            .map_err(|_| InternPoolError::AllocFailed)?;
        for off in 0..self.extra_count {
            let w = self.extra_word(off).ok_or(InternPoolError::CorruptSnapshot)?;
            pool.extra.try_push(w).map_err(|_| InternPoolError::AllocFailed)?;
        }

        for r in PRESET_COUNT..self.row_count {
            let id = InternIdx(r);
            let tag = self.tag(id).ok_or(InternPoolError::CorruptSnapshot)?;
            let a = self.payload_a(id).ok_or(InternPoolError::CorruptSnapshot)?;
            let b = self.payload_b(id).ok_or(InternPoolError::CorruptSnapshot)?;

            // Reject duplicate structural rows before inserting into the rebuilt hash-cons index.
            let shape = row_extra_shape(tag, a, b, pool.extra.as_slice());
            let probe = match shape {
                Some(ExtraShape::Inline) => {
                    let h = hash_inline(tag, a, b);
                    pool.probe_inline(h, tag, a, b)
                }
                Some(ExtraShape::Slice { meta, start, words }) => {
                    let extra_slice = pool.extra.as_slice();
                    let s = idx(start);
                    let w = idx(words);
                    let slice = extra_slice
                        .get(s..s + w)
                        .ok_or(InternPoolError::ExtraOutOfBounds { row: r, start, len: words })?;
                    let h = hash_variadic(tag, meta, slice);
                    let mut found_dup = false;
                    let mut vacant: Option<(usize, usize)> = None;
                    let t = ctrl_tag(h);
                    let mut g = h.truncate_to::<usize>() & pool.group_mask;
                    let mut stride = 0usize;
                    let (tags, col_a, col_b) = pool.rows.columns();
                    let groups = pool.groups.as_slice();
                    loop {
                        let group = &groups[g];
                        let hits = group_matches(group, t);
                        for (k, word) in hits.iter().enumerate() {
                            let mut wbits = *word;
                            while wbits != 0 {
                                let at = (k * 8 + wbits.trailing_zeros().widen_to::<usize>() / 8)
                                    % GROUP_SLOTS;
                                let existing_id = group.ids[at];
                                let ri = idx(existing_id);
                                if tags[ri] == tag
                                    && let Some(ExtraShape::Slice {
                                        meta: em,
                                        start: es,
                                        words: ew,
                                    }) = row_extra_shape(tag, col_a[ri], col_b[ri], extra_slice)
                                    && em == meta
                                    && ew == words
                                {
                                    let es_i = idx(es);
                                    if extra_slice.get(es_i..es_i + w) == Some(slice) {
                                        found_dup = true;
                                        break;
                                    }
                                }
                                wbits &= wbits - 1;
                            }
                            if found_dup {
                                break;
                            }
                        }
                        if found_dup {
                            break;
                        }
                        if let Some(at) = first_match(&group_matches(group, CTRL_EMPTY)) {
                            vacant = Some((g, at % GROUP_SLOTS));
                            break;
                        }
                        stride += 1;
                        g = (g + stride) & pool.group_mask;
                    }
                    if found_dup {
                        SlotProbe::Found(r)
                    } else if let Some((vg, vs)) = vacant {
                        SlotProbe::Vacant { group: vg, slot: vs, hash: h }
                    } else {
                        return Err(InternPoolError::CorruptSnapshot);
                    }
                }
                None => return Err(InternPoolError::CorruptSnapshot),
            };
            let (vacant_group, vacant_slot, h) = match probe {
                SlotProbe::Found(_) => return Err(InternPoolError::DuplicateSnapshotRow(r)),
                SlotProbe::Vacant { group, slot, hash } => (group, slot, hash),
            };

            let cap_slots = pool.groups.len() * GROUP_SLOTS;
            let needs_grow = (pool.indexed_len + 1) * 8 > cap_slots * 7;
            if needs_grow {
                pool.grow_index()?;
            }
            pool.rows.try_push((tag, a, b)).map_err(|_| InternPoolError::AllocFailed)?;
            pool.classes
                .try_push(tag.class().as_u8())
                .map_err(|_| InternPoolError::AllocFailed)?;
            if needs_grow {
                pool.place_in_index(h, r);
            } else {
                let grp = &mut pool.groups[vacant_group];
                grp.ctrl[vacant_slot] = ctrl_tag(h);
                grp.ids[vacant_slot] = r;
            }
            pool.indexed_len += 1;
        }
        pool.reset_stats();

        Ok(LinearGuard::dismiss(pool))
    }
}

// ---- Path-Halving Union-Find with Speculative Snapshot / Rollback ------------------------

const UNDO_NEW_VAR: u8 = 0;
const UNDO_PARENT: u8 = 1;
const UNDO_VALUE: u8 = 2;
const UNDO_RANK: u8 = 3;

#[derive(Clone, Copy)]
struct UnifyUndo {
    op: u8,
    var: u32,
    prev: u32,
}

/// Single-use speculative unification checkpoint returned by [`InferUnifyTable::snapshot`].
///
/// Intentionally non-`Copy` and epoch-stamped so a committed or foreign token can never roll back
/// a later checkpoint at the same nesting depth.
#[must_use]
#[derive(PartialEq, Eq)]
pub struct UnifySnapshot {
    undo_len: u32,
    depth: u32,
    epoch: u64,
}

/// Flat SoA Union-Find table with iterative path-halving (`parent[x] = parent[parent[x]]`,
/// zero recursion, amortized $O(\alpha(N))$) and nested speculative snapshot/rollback.
#[blaze::linear]
pub struct InferUnifyTable {
    /// Single alignment-sorted SoA slab:
    /// - column 0: `parent: u32`
    /// - column 1: `value: u32` (`UNBOUND_VALUE` while unbound, else `InternIdx::raw()`)
    /// - column 2: `rank: u8`
    nodes: Soa<(u32, u32, u8)>,
    /// Undo log active whenever `open_snapshots > 0`.
    undo_log: CompactVec<UnifyUndo>,
    /// Active snapshot epochs indexed by `depth - 1` (rejects stale or foreign tokens).
    active_epochs: CompactVec<u64>,
    /// Monotonic epoch counter stamped into each [`UnifySnapshot`].
    next_epoch: u64,
    /// Count of currently open nested snapshots.
    open_snapshots: u32,
    /// Causal counters (Rule 23): in-place path-halving rewrites & parent hops.
    halvings: u64,
    find_steps: u64,
}

impl InferUnifyTable {
    /// Creates an empty unification table with zero allocations.
    #[inline]
    pub const fn new() -> Self {
        Self {
            nodes: Soa::new(),
            undo_log: CompactVec::new(),
            active_epochs: CompactVec::new(),
            next_epoch: 0,
            open_snapshots: 0,
            halvings: 0,
            find_steps: 0,
        }
    }

    /// Creates an empty unification table pre-sized for `capacity` inference variables.
    #[inline]
    pub fn try_with_capacity(capacity: usize) -> Result<Self, UnifyError> using alloc: Alloc<'_> {
        let nodes = Soa::try_with_capacity(capacity).map_err(|_| UnifyError::AllocFailed)?;
        Ok(Self {
            nodes,
            undo_log: CompactVec::new(),
            active_epochs: CompactVec::new(),
            next_epoch: 0,
            open_snapshots: 0,
            halvings: 0,
            find_steps: 0,
        })
    }

    #[inline(always)]
    pub fn len(&self) -> u32 {
        len32(self.nodes.len()).unwrap_or(MOST_INTERN_ROWS)
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    #[inline(always)]
    pub const fn open_snapshots(&self) -> u32 {
        self.open_snapshots
    }

    /// Total in-place path-halving pointer rewrites performed by [`Self::find`].
    #[inline(always)]
    pub const fn halvings(&self) -> u64 {
        self.halvings
    }

    /// Total parent pointer hops performed by [`Self::find`].
    #[inline(always)]
    pub const fn find_steps(&self) -> u64 {
        self.find_steps
    }

    /// Resets causal path-halving / step counters for scoped measurements.
    #[inline(always)]
    pub fn reset_metrics(&mut self) {
        self.halvings = 0;
        self.find_steps = 0;
    }

    /// Allocates a fresh unbound inference variable.
    pub fn new_var(&mut self) -> Result<InferVar, UnifyError> using alloc: Alloc<'_> {
        let id = len32(self.nodes.len()).map_err(|_| UnifyError::TableFull)?;
        if id >= MOST_INTERN_ROWS {
            return Err(UnifyError::TableFull);
        }
        if self.open_snapshots > 0 {
            self.undo_log
                .try_push(UnifyUndo { op: UNDO_NEW_VAR, var: id, prev: 0 })
                .map_err(|_| UnifyError::AllocFailed)?;
        }
        if self.nodes.try_push((id, UNBOUND_VALUE, 0)).is_err() {
            if self.open_snapshots > 0 {
                let _ = self.undo_log.pop();
            }
            return Err(UnifyError::AllocFailed);
        }
        Ok(InferVar(id))
    }

    /// Read-only root & bound value probe (never mutates parent pointers or logs undo entries).
    #[inline]
    pub fn probe(&self, v: InferVar) -> Result<(InferVar, Option<InternIdx>), UnifyError> {
        let (parents, values, _) = self.nodes.columns();
        let len = parents.len();
        let mut cur = v.0;
        if idx(cur) >= len {
            return Err(UnifyError::UnknownVar(v));
        }
        let mut steps = 0usize;
        loop {
            let p = parents[idx(cur)];
            if p == cur {
                let raw_val = values[idx(cur)];
                let bound = if raw_val == UNBOUND_VALUE { None } else { Some(InternIdx(raw_val)) };
                return Ok((InferVar(cur), bound));
            }
            steps += 1;
            if steps > len {
                return Err(UnifyError::ResolutionCycle(v));
            }
            cur = p;
        }
    }

    /// Returns the representative root of `v` using iterative path-halving
    /// (`parent[x] = parent[parent[x]]`, zero recursion) when no speculative snapshot is open.
    #[inline]
    pub fn find(&mut self, v: InferVar) -> Result<InferVar, UnifyError> {
        let len = self.nodes.len();
        if idx(v.0) >= len {
            return Err(UnifyError::UnknownVar(v));
        }
        if self.open_snapshots > 0 {
            let parents = self.nodes.column::<0>();
            let mut cur = v.0;
            let mut steps = 0usize;
            loop {
                let p = parents[idx(cur)];
                if p == cur {
                    return Ok(InferVar(cur));
                }
                self.find_steps += 1;
                steps += 1;
                if steps > len {
                    return Err(UnifyError::ResolutionCycle(v));
                }
                cur = p;
            }
        }

        let parents = self.nodes.column_mut::<0>();
        let mut cur = v.0;
        let mut steps = 0usize;
        loop {
            let p = parents[idx(cur)];
            if p == cur {
                return Ok(InferVar(cur));
            }
            self.find_steps += 1;
            steps += 1;
            if steps > len {
                return Err(UnifyError::ResolutionCycle(v));
            }
            let gp = parents[idx(p)];
            if gp != p {
                parents[idx(cur)] = gp;
                self.halvings += 1;
            }
            cur = gp;
        }
    }

    /// Binds `v`'s equivalence class to concrete interned type `ty` (1-cycle `==` idempotence).
    pub fn bind(&mut self, v: InferVar, ty: InternIdx) -> Result<(), UnifyError>
    using alloc: Alloc<'_>
    {
        let root = self.find(v)?;
        let ri = idx(root.0);
        let existing = self.nodes.column::<1>()[ri];
        if existing == ty.raw() {
            return Ok(());
        }
        if existing != UNBOUND_VALUE {
            return Err(UnifyError::TypeMismatch {
                var: root,
                existing: InternIdx(existing),
                incoming: ty,
            });
        }
        if self.open_snapshots > 0 {
            self.undo_log
                .try_push(UnifyUndo { op: UNDO_VALUE, var: root.0, prev: existing })
                .map_err(|_| UnifyError::AllocFailed)?;
        }
        self.nodes.column_mut::<1>()[ri] = ty.raw();
        Ok(())
    }

    /// Unifies two inference variables by union-by-rank, propagating any bound [`InternIdx`]
    /// and rejecting conflicting bindings without partial mutation.
    pub fn unify_vars(&mut self, a: InferVar, b: InferVar) -> Result<InferVar, UnifyError>
    using alloc: Alloc<'_>
    {
        let ra = self.find(a)?;
        let rb = self.find(b)?;
        if ra == rb {
            return Ok(ra);
        }
        let ia = idx(ra.0);
        let ib = idx(rb.0);
        let (va, vb) = {
            let values = self.nodes.column::<1>();
            (values[ia], values[ib])
        };
        if va != UNBOUND_VALUE && vb != UNBOUND_VALUE && va != vb {
            return Err(UnifyError::TypeMismatch {
                var: ra,
                existing: InternIdx(va),
                incoming: InternIdx(vb),
            });
        }

        let (rank_a, rank_b) = {
            let ranks = self.nodes.column::<2>();
            (ranks[ia], ranks[ib])
        };
        let (root, child, v_root, v_child) = if rank_a >= rank_b {
            (ra, rb, va, vb)
        } else {
            (rb, ra, vb, va)
        };
        let r_idx = idx(root.0);
        let c_idx = idx(child.0);

        let needs_rank_bump = rank_a == rank_b;
        let needs_val_copy = v_root == UNBOUND_VALUE && v_child != UNBOUND_VALUE;

        // Pre-reserve undo capacity so no partial mutation can occur on OOM.
        if self.open_snapshots > 0 {
            let needed = 1 + usize::from(needs_rank_bump) + usize::from(needs_val_copy);
            self.undo_log.try_reserve(needed).map_err(|_| UnifyError::AllocFailed)?;
            let prev_parent = self.nodes.column::<0>()[c_idx];
            self.undo_log
                .try_push(UnifyUndo { op: UNDO_PARENT, var: child.0, prev: prev_parent })
                .map_err(|_| UnifyError::AllocFailed)?;
            if needs_rank_bump {
                let prev_rank = self.nodes.column::<2>()[r_idx];
                self.undo_log
                    .try_push(UnifyUndo { op: UNDO_RANK, var: root.0, prev: u32::from(prev_rank) })
                    .map_err(|_| UnifyError::AllocFailed)?;
            }
            if needs_val_copy {
                self.undo_log
                    .try_push(UnifyUndo { op: UNDO_VALUE, var: root.0, prev: v_root })
                    .map_err(|_| UnifyError::AllocFailed)?;
            }
        }

        let (parents, values, ranks) = self.nodes.columns_mut();
        parents[c_idx] = root.0;
        if needs_rank_bump {
            ranks[r_idx] = ranks[r_idx].saturating_add(1);
        }
        if needs_val_copy {
            values[r_idx] = v_child;
        }
        Ok(root)
    }

    /// Iteratively shallow-resolves `ty` through bound inference variables in `self`
    /// (zero recursion, cycle-checked).
    pub fn resolve(
        &mut self,
        pool: &InternPool,
        mut ty: InternIdx,
    ) -> Result<InternIdx, UnifyError> {
        let limit = self.nodes.len().saturating_add(1);
        let mut hops = 0usize;
        loop {
            let Some(tag) = pool.tag(ty) else {
                return Ok(ty);
            };
            if !tag.is_infer() {
                return Ok(ty);
            }
            let Some(raw_var) = pool.payload_a(ty) else {
                return Ok(ty);
            };
            let var = InferVar(raw_var);
            let root = self.find(var)?;
            let val = self.nodes.column::<1>()[idx(root.0)];
            if val == UNBOUND_VALUE {
                return Ok(ty);
            }
            let next = InternIdx(val);
            if next == ty {
                return Ok(ty);
            }
            hops += 1;
            if hops > limit {
                return Err(UnifyError::ResolutionCycle(var));
            }
            ty = next;
        }
    }

    /// Opens a speculative snapshot checkpoint (supports arbitrary nesting).
    pub fn snapshot(&mut self) -> Result<UnifySnapshot, UnifyError> using alloc: Alloc<'_> {
        let undo_len = len32(self.undo_log.len()).map_err(|_| UnifyError::TableFull)?;
        let depth = self.open_snapshots.checked_add(1).ok_or(UnifyError::TableFull)?;
        let epoch = self.next_epoch.checked_add(1).ok_or(UnifyError::TableFull)?;
        self.active_epochs.try_push(epoch).map_err(|_| UnifyError::AllocFailed)?;
        self.next_epoch = epoch;
        self.open_snapshots = depth;
        Ok(UnifySnapshot { undo_len, depth, epoch })
    }

    /// Rolls back every write made since `snap` (and any snapshots nested inside it), restoring
    /// the exact pre-snapshot `parent`, `value`, `rank`, and variable count.
    pub fn rollback_to(&mut self, snap: UnifySnapshot) -> Result<(), UnifyError> {
        if snap.depth == 0
            || snap.depth > self.open_snapshots
            || self.active_epochs.get(idx(snap.depth - 1)).copied() != Some(snap.epoch)
        {
            return Err(UnifyError::InvalidSnapshot {
                expected_depth: self.open_snapshots,
                got_depth: snap.depth,
            });
        }
        let target = idx(snap.undo_len);
        while self.undo_log.len() > target {
            let Some(entry) = self.undo_log.pop() else {
                break;
            };
            let at = idx(entry.var);
            match entry.op {
                UNDO_NEW_VAR => self.nodes.truncate(at),
                UNDO_PARENT => self.nodes.column_mut::<0>()[at] = entry.prev,
                UNDO_VALUE => self.nodes.column_mut::<1>()[at] = entry.prev,
                UNDO_RANK => self.nodes.column_mut::<2>()[at] = entry.prev.saturate::<u8>(),
                _ => {}
            }
        }
        self.open_snapshots = snap.depth - 1;
        self.active_epochs.truncate(idx(self.open_snapshots));
        Ok(())
    }

    /// Commits the innermost open snapshot, keeping all writes made since `snap`.
    pub fn commit(&mut self, snap: UnifySnapshot) -> Result<(), UnifyError> {
        if snap.depth == 0
            || snap.depth != self.open_snapshots
            || self.active_epochs.get(idx(snap.depth - 1)).copied() != Some(snap.epoch)
        {
            return Err(UnifyError::InvalidSnapshot {
                expected_depth: self.open_snapshots,
                got_depth: snap.depth,
            });
        }
        self.open_snapshots -= 1;
        let _ = self.active_epochs.pop();
        if self.open_snapshots == 0 {
            self.undo_log.clear();
        }
        Ok(())
    }

    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for InferUnifyTable {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { nodes, undo_log, active_epochs, .. } = self;
        nodes.drop_with(alloc);
        undo_log.drop_with(alloc);
        active_epochs.drop_with(alloc);
    }
}

impl<'a> DropWith<Bump<'a>> for InferUnifyTable {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, bump: Bump<'a>) {
        let Self { nodes, undo_log, active_epochs, .. } = self;
        nodes.drop_with(bump);
        undo_log.drop_with(bump);
        active_epochs.drop_with(bump);
    }
}

// ---- Private helpers ---------------------------------------------------------------------

#[inline]
fn align_up_usize(value: usize, align: usize) -> Option<usize> {
    let rem = value % align;
    if rem == 0 {
        Some(value)
    } else {
        value.checked_add(align - rem)
    }
}

#[inline(always)]
fn read_u32_le(bytes: &[u8], offset: usize) -> Option<u32> {
    let s = bytes.get(offset..offset.checked_add(4)?)?;
    Some(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}

#[inline(always)]
fn read_u64_le(bytes: &[u8], offset: usize) -> Option<u64> {
    let s = bytes.get(offset..offset.checked_add(8)?)?;
    Some(u64::from_le_bytes([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]]))
}

fn absorb_le_u32_section(sponge: &mut Sponge256, bytes: &[u8], count: usize) {
    sponge.absorb_u64(count.widen_to::<u64>());
    let mut i = 0usize;
    while i + 1 < count {
        let lo = read_u32_le(bytes, i * 4).unwrap_or(0);
        let hi = read_u32_le(bytes, (i + 1) * 4).unwrap_or(0);
        sponge.absorb_u32_pair(lo, hi);
        i += 2;
    }
    if i < count {
        let last = read_u32_le(bytes, i * 4).unwrap_or(0);
        sponge.absorb_u32_pair(last, 0);
    }
}

fn absorb_le_u64_section(sponge: &mut Sponge256, bytes: &[u8], count: usize) {
    sponge.absorb_u64(count.widen_to::<u64>());
    for i in 0..count {
        let w = read_u64_le(bytes, i * 8).unwrap_or(0);
        sponge.absorb_u64(w);
    }
}

fn validate_view_row_integrity(
    bytes: &[u8],
    tags_start: usize,
    row_count: u32,
    extra_start: usize,
    extra_count: u32,
    row: u32,
    tag: TyTag,
    a: u32,
    b: u32,
) -> Result<(), InternPoolError> {
    let check_idx = |target: u32| -> Result<(), InternPoolError> {
        if target >= row_count {
            return Err(InternPoolError::DanglingIndex { row, target });
        }
        Ok(())
    };
    let check_span = |start: u32, len: u32| -> Result<(), InternPoolError> {
        let end = start.checked_add(len).ok_or(InternPoolError::ExtraOutOfBounds {
            row,
            start,
            len,
        })?;
        if end > extra_count {
            return Err(InternPoolError::ExtraOutOfBounds { row, start, len });
        }
        Ok(())
    };
    let check_extra_indices = |start: u32, len: u32| -> Result<(), InternPoolError> {
        check_span(start, len)?;
        for off in 0..len {
            let target = read_u32_le(bytes, extra_start + idx(start + off) * 4)
                .ok_or(InternPoolError::CorruptSnapshot)?;
            check_idx(target)?;
        }
        Ok(())
    };

    match tag {
        TyTag::Tuple => {
            if b == 0 {
                return Err(InternPoolError::CorruptSnapshot);
            }
            check_extra_indices(a, b)
        }
        TyTag::Union => {
            if b < 2 {
                return Err(InternPoolError::NonCanonicalUnion { row });
            }
            check_span(a, b)?;
            let mut prev: Option<u32> = None;
            for off in 0..b {
                let target = read_u32_le(bytes, extra_start + idx(a + off) * 4)
                    .ok_or(InternPoolError::CorruptSnapshot)?;
                check_idx(target)?;
                if let Some(p) = prev
                    && target <= p
                {
                    return Err(InternPoolError::NonCanonicalUnion { row });
                }
                let member_tag = TyTag::from_u8(bytes[tags_start + idx(target)])
                    .ok_or(InternPoolError::CorruptSnapshot)?;
                if matches!(member_tag, TyTag::Union | TyTag::EmptyUnion) {
                    return Err(InternPoolError::NonCanonicalUnion { row });
                }
                prev = Some(target);
            }
            Ok(())
        }
        TyTag::FnPtr => {
            check_span(a, 1)?;
            let sig_len = read_u32_le(bytes, extra_start + idx(a) * 4)
                .ok_or(InternPoolError::CorruptSnapshot)?;
            let arg_start = a.checked_add(1).ok_or(InternPoolError::ExtraOutOfBounds {
                row,
                start: a,
                len: sig_len,
            })?;
            check_extra_indices(arg_start, sig_len)
        }
        TyTag::Adt
        | TyTag::FnDef
        | TyTag::Closure
        | TyTag::CoroutineClosure
        | TyTag::Coroutine
        | TyTag::CoroutineWitness
        | TyTag::ExTrait
        | TyTag::ExProjection
        | TyTag::ConstUneval => {
            if b == 0 {
                Ok(())
            } else {
                check_span(a, 1)?;
                let arg_start = a.checked_add(1).ok_or(InternPoolError::ExtraOutOfBounds {
                    row,
                    start: a,
                    len: b,
                })?;
                check_extra_indices(arg_start, b)
            }
        }
        TyTag::Alias | TyTag::Record => {
            check_span(a, 2)?;
            let arg_start = a.checked_add(2).ok_or(InternPoolError::ExtraOutOfBounds {
                row,
                start: a,
                len: b,
            })?;
            check_extra_indices(arg_start, b)
        }
        TyTag::Dynamic => {
            let total = b.checked_add(1).ok_or(InternPoolError::ExtraOutOfBounds {
                row,
                start: a,
                len: b,
            })?;
            check_extra_indices(a, total)
        }
        TyTag::Pat => {
            check_idx(a)?;
            check_span(b, 1)?;
            let rlen = read_u32_le(bytes, extra_start + idx(b) * 4)
                .ok_or(InternPoolError::CorruptSnapshot)?;
            let arg_start = b.checked_add(1).ok_or(InternPoolError::ExtraOutOfBounds {
                row,
                start: b,
                len: rlen,
            })?;
            check_extra_indices(arg_start, rlen)
        }
        TyTag::ConstWide => {
            check_idx(a)?;
            check_span(b, 4)
        }
        TyTag::Ref | TyTag::RefMut | TyTag::OutRef | TyTag::Array => {
            check_idx(a)?;
            check_idx(b)
        }
        TyTag::Ptr | TyTag::PtrMut | TyTag::Slice => check_idx(a),
        TyTag::ConstInt => {
            check_idx(a)?;
            let is_preset_const = (a == InternIdx::BOOL.raw() && b <= 1)
                || (a == InternIdx::USIZE.raw() && b <= 1)
                || (a == InternIdx::UNIT.raw() && b == 0);
            if is_preset_const {
                return Err(InternPoolError::DuplicateSnapshotRow(row));
            }
            Ok(())
        }
        TyTag::Unit
        | TyTag::Bool
        | TyTag::Char
        | TyTag::Never
        | TyTag::Str
        | TyTag::Error
        | TyTag::Uint
        | TyTag::Int
        | TyTag::Float
        | TyTag::RegionStatic
        | TyTag::RegionErased
        | TyTag::RegionError
        | TyTag::ConstError
        | TyTag::EmptyUnion => Err(InternPoolError::DuplicateSnapshotRow(row)),
        TyTag::SubByteInt
        | TyTag::SmallFloat
        | TyTag::Foreign
        | TyTag::ExAuto
        | TyTag::Param
        | TyTag::Bound
        | TyTag::Placeholder
        | TyTag::Canonical
        | TyTag::InferTy
        | TyTag::InferInt
        | TyTag::InferFloat
        | TyTag::InferConst
        | TyTag::InferRegion
        | TyTag::RegionEarlyParam
        | TyTag::RegionBound
        | TyTag::RegionLateParam
        | TyTag::RegionPlaceholder
        | TyTag::RegionCanonical
        | TyTag::ConstParam
        | TyTag::ConstBound
        | TyTag::ConstPlaceholder
        | TyTag::ConstCanonical => Ok(()),
    }
}

/// Sorts `slice` ascending and deduplicates adjacent duplicates in place, returning the unique length.
fn sort_and_dedup_u32(slice: &mut [u32]) -> usize {
    if slice.len() <= 1 {
        return slice.len();
    }
    if slice.len() <= SMALL_STACK_LEN {
        // Insertion sort for small unions (zero extra stack/branch overhead).
        for i in 1..slice.len() {
            let key = slice[i];
            let mut j = i;
            while j > 0 && slice[j - 1] > key {
                slice[j] = slice[j - 1];
                j -= 1;
            }
            slice[j] = key;
        }
    } else {
        slice.sort_unstable();
    }
    let mut write = 1usize;
    for read in 1..slice.len() {
        if slice[read] != slice[write - 1] {
            slice[write] = slice[read];
            write += 1;
        }
    }
    write
}

fn collect_mapped_list(
    list: &[crate::ids::Arg],
    ty_memo: &[u32],
    re_memo: &[u32],
    ct_memo: &[u32],
    out: &mut CompactVec<InternIdx>,
) -> Result<(), InternPoolError> using alloc: Alloc<'_> {
    out.clear();
    out.try_reserve(list.len()).map_err(|_| InternPoolError::AllocFailed)?;
    for &arg in list {
        let mapped = match arg.kind() {
            ArgKind::Ty(t) => {
                InternIdx(ty_memo.get(idx(t.index())).copied().unwrap_or(InternIdx::ERROR.raw()))
            }
            ArgKind::Region(r) => InternIdx(
                re_memo.get(idx(r.index())).copied().unwrap_or(InternIdx::REGION_ERROR.raw()),
            ),
            ArgKind::Const(c) => InternIdx(
                ct_memo.get(idx(c.index())).copied().unwrap_or(InternIdx::CONST_ERROR.raw()),
            ),
        };
        out.try_push(mapped).map_err(|_| InternPoolError::AllocFailed)?;
    }
    Ok(())
}

// ---- Tests & Rule 23 Causal Assertions + blaze-sim Property Tests ------------------------

#[cfg(test)]
mod tests {
    use core::mem::size_of;
    use std::format;

    use blaze_id::{ContentId, ItemKey};
    use blaze_int::{Int, idx, len32};
    use blaze_own::cap::CompactVec;
    use blaze_own::{DropWith, LinearGuard};
    use blaze_sim::{Broke, Config};

    use super::{
        InferUnifyTable, InferVar, InternIdx, InternPool, InternPoolError, InternPoolView,
        PRESET_COUNT, PoolKey, TyClass, TyTag, UnifyError,
    };
    use crate::ids::{FloatTy, IntTy, List, Mutability, Region, UintTy};
    use crate::tys::Tys;

    fn must_ok<T, E>(res: Result<T, E>, msg: &str) -> T {
        match res {
            Ok(v) => v,
            Err(_) => panic!("{msg}"),
        }
    }

    fn must_ok_linear<#[blaze::linear] T, E>(res: Result<T, E>, msg: &str) -> T {
        match res {
            Ok(v) => v,
            Err(_) => panic!("{msg}"),
        }
    }

    fn u32_of(n: usize) -> u32 {
        len32(n).unwrap_or(u32::MAX)
    }

    #[test]
    fn preset_sentinels_resolve_with_zero_hash_probes() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let pool = must_ok_linear(InternPool::try_new(), "new pool");
            let mut pool = LinearGuard::new(pool, move |p| p.drop_with(alloc));

            assert!(pool.len() == PRESET_COUNT);
            assert!(pool.stats().hash_probes == 0);

            let checks = [
                (PoolKey::Unit, InternIdx::UNIT, TyTag::Unit),
                (PoolKey::Bool, InternIdx::BOOL, TyTag::Bool),
                (PoolKey::Char, InternIdx::CHAR, TyTag::Char),
                (PoolKey::Never, InternIdx::NEVER, TyTag::Never),
                (PoolKey::Str, InternIdx::STR, TyTag::Str),
                (PoolKey::Error, InternIdx::ERROR, TyTag::Error),
                (PoolKey::Uint(UintTy::U8), InternIdx::U8, TyTag::Uint),
                (PoolKey::Uint(UintTy::U16), InternIdx::U16, TyTag::Uint),
                (PoolKey::Uint(UintTy::U32), InternIdx::U32, TyTag::Uint),
                (PoolKey::Uint(UintTy::U64), InternIdx::U64, TyTag::Uint),
                (PoolKey::Uint(UintTy::U128), InternIdx::U128, TyTag::Uint),
                (PoolKey::Uint(UintTy::Usize), InternIdx::USIZE, TyTag::Uint),
                (PoolKey::Int(IntTy::I8), InternIdx::I8, TyTag::Int),
                (PoolKey::Int(IntTy::I16), InternIdx::I16, TyTag::Int),
                (PoolKey::Int(IntTy::I32), InternIdx::I32, TyTag::Int),
                (PoolKey::Int(IntTy::I64), InternIdx::I64, TyTag::Int),
                (PoolKey::Int(IntTy::I128), InternIdx::I128, TyTag::Int),
                (PoolKey::Int(IntTy::Isize), InternIdx::ISIZE, TyTag::Int),
                (PoolKey::Float(FloatTy::F16), InternIdx::F16, TyTag::Float),
                (PoolKey::Float(FloatTy::F32), InternIdx::F32, TyTag::Float),
                (PoolKey::Float(FloatTy::F64), InternIdx::F64, TyTag::Float),
                (PoolKey::Float(FloatTy::F128), InternIdx::F128, TyTag::Float),
                (PoolKey::RegionStatic, InternIdx::REGION_STATIC, TyTag::RegionStatic),
                (PoolKey::RegionErased, InternIdx::REGION_ERASED, TyTag::RegionErased),
                (PoolKey::RegionError, InternIdx::REGION_ERROR, TyTag::RegionError),
                (PoolKey::ConstError, InternIdx::CONST_ERROR, TyTag::ConstError),
                (PoolKey::Tuple(&[]), InternIdx::UNIT, TyTag::Unit),
                (PoolKey::Union(&[]), InternIdx::EMPTY_UNION, TyTag::EmptyUnion),
                (PoolKey::Union(&[InternIdx::U32]), InternIdx::U32, TyTag::Uint),
                (PoolKey::ConstVal { ty: InternIdx::BOOL, bits: 0 }, InternIdx::CONST_FALSE, TyTag::ConstInt),
                (PoolKey::ConstVal { ty: InternIdx::BOOL, bits: 1 }, InternIdx::CONST_TRUE, TyTag::ConstInt),
                (PoolKey::ConstVal { ty: InternIdx::USIZE, bits: 0 }, InternIdx::CONST_ZERO_USIZE, TyTag::ConstInt),
                (PoolKey::ConstVal { ty: InternIdx::USIZE, bits: 1 }, InternIdx::CONST_ONE_USIZE, TyTag::ConstInt),
            ];

            for (key, expected_idx, expected_tag) in checks {
                let got = must_ok(pool.intern(key), "preset intern");
                assert!(got == expected_idx, "preset mismatch");
                assert!(pool.tag(got) == Some(expected_tag));
                assert!(got.is_preset());
            }

            // Rule 23 causal assertion: zero hash table probes for all pre-interned sentinels!
            assert!(
                pool.stats().hash_probes == 0,
                "expected 0 hash probes for presets, got {}",
                pool.stats().hash_probes
            );
            assert!(pool.stats().preset_hits == checks.len().widen_to::<u64>());
            assert!(pool.len() == PRESET_COUNT);
        }
    }

    #[test]
    fn structural_uniqueness_tuples_and_order_independent_unions() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let pool = must_ok_linear(InternPool::try_new(), "new pool");
            let mut pool = LinearGuard::new(pool, move |p| p.drop_with(alloc));

            // Tuple(u32, bool) interned twice yields the exact same u32 handle (1-cycle ==).
            let t1 = must_ok(pool.intern_tuple(&[InternIdx::U32, InternIdx::BOOL]), "t1");
            let t2 = must_ok(pool.intern_tuple(&[InternIdx::U32, InternIdx::BOOL]), "t2");
            let t_rev = must_ok(pool.intern_tuple(&[InternIdx::BOOL, InternIdx::U32]), "t_rev");
            assert!(t1 == t2, "identical tuples must share one InternIdx");
            assert!(t1 != t_rev, "tuples are order-sensitive");
            assert!(pool.stats().cache_hits >= 1, "second tuple intern must hit hash-cons cache");

            // Order-independent, idempotent, associative structural union canonicalization:
            // A | B == B | A, A | B | A == A | B, (A | B) | C == C | (B | A).
            let u_ab = must_ok(pool.intern_union(&[InternIdx::U32, InternIdx::BOOL]), "u_ab");
            let u_ba = must_ok(pool.intern_union(&[InternIdx::BOOL, InternIdx::U32]), "u_ba");
            let u_dup = must_ok(
                pool.intern_union(&[InternIdx::U32, InternIdx::BOOL, InternIdx::U32]),
                "u_dup",
            );
            assert!(u_ab == u_ba, "A | B must equal B | A in 1 cycle");
            assert!(u_ab == u_dup, "A | B | A must equal A | B");

            // Singleton union over an already-canonical union resolves in 0 hash probes.
            let probes_before = pool.stats().hash_probes;
            let u_single = must_ok(pool.intern_union(&[u_ab]), "u_single");
            assert!(u_single == u_ab);
            assert!(pool.stats().hash_probes == probes_before);

            let u_bc = must_ok(pool.intern_union(&[InternIdx::BOOL, InternIdx::STR]), "u_bc");
            let u_abc_l = must_ok(pool.intern_union(&[u_ab, InternIdx::STR]), "u_abc_l");
            let u_abc_r = must_ok(
                pool.intern_union(&[InternIdx::STR, u_bc, InternIdx::U32]),
                "u_abc_r",
            );
            assert!(u_abc_l == u_abc_r, "nested unions must flatten and canonicalize");

            // Wide 128-bit const deduplication.
            let big = (1u128 << 100) | 0xdead_beef;
            let c1 = must_ok(pool.intern_const_value(InternIdx::U128, big), "c1");
            let c2 = must_ok(pool.intern_const_value(InternIdx::U128, big), "c2");
            assert!(c1 == c2);
            assert!(pool.const_value(c1) == Some((InternIdx::U128, big)));
        }
    }

    #[test]
    fn enum_soa_density_under_16_bytes_per_type_across_10k_types() {
        assert!(size_of::<TyTag>() == 1, "TyTag must be 1 byte (64 per L1 cache line)");
        assert!(size_of::<InternIdx>() == 4, "InternIdx must be 4 bytes");

        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            const N: u32 = 10_000;
            let pool = must_ok_linear(
                InternPool::try_with_capacity(idx(N + PRESET_COUNT)),
                "pool",
            );
            let mut pool = LinearGuard::new(pool, move |p| p.drop_with(alloc));

            let mut cur = InternIdx::U32;
            for i in 0..N {
                cur = match i % 4 {
                    0 => must_ok(pool.intern_slice(cur), "slice"),
                    1 => must_ok(pool.intern_ptr(cur, Mutability::Not), "ptr"),
                    2 => must_ok(
                        pool.intern_ref(InternIdx::REGION_STATIC, cur, Mutability::Mut),
                        "ref",
                    ),
                    _ => must_ok(pool.intern(PoolKey::Param(i)), "param"),
                };
            }

            let total_entries = idx(pool.len());
            assert!(total_entries == idx(N + PRESET_COUNT));

            let mem = pool.memory_bytes();
            // Enum-SoA storage is 9.25 bytes/type (<= 12 B/type), and total including the
            // 128B-aligned SIMD SwissTable index stays <= 16 B/type!
            assert!(
                mem.soa_live_bytes <= total_entries * 12,
                "live Enum-SoA bytes {} exceeded 12 B/type for {} entries",
                mem.soa_live_bytes,
                total_entries
            );
            assert!(
                mem.soa_alloc_bytes <= total_entries * 12,
                "pre-sized Enum-SoA bytes {} exceeded 12 B/type for {} entries",
                mem.soa_alloc_bytes,
                total_entries
            );
            assert!(
                mem.total_alloc_bytes() <= total_entries * 16,
                "total all-in bytes {} exceeded 16 B/type for {} entries",
                mem.total_alloc_bytes(),
                total_entries
            );
            assert!(pool.stats().rehashes == 0, "pre-sized pool should not rehash");
        }
    }

    #[test]
    fn union_find_path_halving_500_chain_and_nested_snapshot_rollback() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let table = must_ok_linear(InferUnifyTable::try_with_capacity(512), "table");
            let mut table = LinearGuard::new(table, move |t| t.drop_with(alloc));

            // Create 500 inference variables and wire a pathological depth-499 chain
            // 0 -> 1 -> 2 -> ... -> 499 to directly exercise iterative path-halving.
            let mut vars = [InferVar::from_raw(0); 500];
            for slot in &mut vars {
                *slot = must_ok(table.new_var(), "new_var");
            }
            {
                let parents = table.nodes.column_mut::<0>();
                for i in 0..499usize {
                    parents[i] = u32_of(i + 1);
                }
            }

            table.reset_metrics();
            let root1 = must_ok(table.find(vars[0]), "find 1");
            assert!(root1 == vars[499]);
            let first_steps = table.find_steps();
            let first_halvings = table.halvings();
            assert!(
                first_halvings >= 200,
                "path-halving must rewrite >= 200 links, got {first_halvings}"
            );
            assert!(
                first_steps <= 260,
                "path-halving skips every other node, got {first_steps} steps"
            );

            // Repeated finds collapse depth logarithmically to O(1).
            for _ in 0..10 {
                let r = must_ok(table.find(vars[0]), "repeat find");
                assert!(r == vars[499]);
            }
            table.reset_metrics();
            let root_fast = must_ok(table.find(vars[0]), "fast find");
            assert!(root_fast == vars[499]);
            assert!(
                table.find_steps() <= 2,
                "compressed 500-chain must resolve in <= 2 hops, got {}",
                table.find_steps()
            );

            // Bind root to U64, then test nested speculative snapshots + rollback + commit.
            must_ok(table.bind(vars[0], InternIdx::U64), "bind u64");
            let pre_len = table.len();
            let pre_probe = must_ok(table.probe(vars[0]), "pre probe");
            assert!(pre_probe == (vars[499], Some(InternIdx::U64)));

            let s1 = must_ok(table.snapshot(), "snap 1");
            let v_spec1 = must_ok(table.new_var(), "spec1");
            let v_spec2 = must_ok(table.new_var(), "spec2");
            must_ok(table.unify_vars(v_spec1, v_spec2), "unify spec");
            must_ok(table.bind(v_spec1, InternIdx::BOOL), "bind bool");

            // Conflicting bind fails cleanly without corrupting state.
            let conflict = table.bind(v_spec2, InternIdx::STR);
            assert!(matches!(conflict, Err(UnifyError::TypeMismatch { .. })));

            let s2 = must_ok(table.snapshot(), "snap 2");
            let v_spec3 = must_ok(table.new_var(), "spec3");
            must_ok(table.bind(v_spec3, InternIdx::F64), "bind f64");
            assert!(must_ok(table.probe(v_spec3), "probe spec3").1 == Some(InternIdx::F64));

            // Rollback inner snapshot s2: v_spec3 disappears, v_spec1/v_spec2 remain bound to BOOL.
            must_ok(table.rollback_to(s2), "rollback s2");
            assert!(table.len() == pre_len + 2);
            assert!(must_ok(table.probe(v_spec2), "probe spec2").1 == Some(InternIdx::BOOL));
            assert!(matches!(table.probe(v_spec3), Err(UnifyError::UnknownVar(_))));

            // Rollback outer snapshot s1: exact pre-snapshot state restored!
            must_ok(table.rollback_to(s1), "rollback s1");
            assert!(table.len() == pre_len);
            assert!(table.open_snapshots() == 0);
            assert!(must_ok(table.probe(vars[0]), "post probe") == pre_probe);
            assert!(matches!(table.probe(v_spec1), Err(UnifyError::UnknownVar(_))));

            // Verify commit keeps mutations and closes snapshot cleanly.
            let sc = must_ok(table.snapshot(), "snap commit");
            let vc = must_ok(table.new_var(), "commit var");
            must_ok(table.bind(vc, InternIdx::CHAR), "bind char");
            must_ok(table.commit(sc), "commit");
            assert!(table.open_snapshots() == 0);
            assert!(must_ok(table.probe(vc), "post commit probe").1 == Some(InternIdx::CHAR));

            // Verify epoch guard rejects a foreign table's snapshot token at the same depth.
            let mut other = LinearGuard::new(InferUnifyTable::new(), move |t| t.drop_with(alloc));
            let s_main = must_ok(table.snapshot(), "snap main");
            let s_other = must_ok(other.snapshot(), "snap other");
            let wrong = table.rollback_to(s_other);
            assert!(matches!(wrong, Err(UnifyError::InvalidSnapshot { .. })));
            must_ok(table.rollback_to(s_main), "cleanup main");
        }
    }

    #[test]
    fn snapshot_zero_copy_round_trip_dyn_traits_and_tamper_rejection() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut tys = Tys::new_in(alloc);
            let tup = tys.tuple_of(&[crate::Ty::uint(UintTy::U32), crate::Ty::BOOL]);
            let r = tys.reference(Region::STATIC, tup, Mutability::Not);
            let union_list = tys.mk_ty_list(&[r, crate::Ty::STR]);
            let _u = tys.union(union_list);

            // Distinct `dyn Trait` existential predicates must preserve identity across export.
            let def_a = tys.def(ItemKey(ContentId([1u8; 32])));
            let def_b = tys.def(ItemKey(ContentId([2u8; 32])));
            let ex_a = tys.ex_trait(def_a, List::EMPTY);
            let ex_b = tys.ex_trait(def_b, List::EMPTY);
            let list_a = tys.mk_ty_list(&[ex_a]);
            let list_b = tys.mk_ty_list(&[ex_b]);
            let dyn_a = tys.dynamic(list_a, Region::STATIC);
            let dyn_b = tys.dynamic(list_b, Region::STATIC);

            // Live production bridge: Tys::snapshot_intern_pool -> encode_snapshot -> verify -> to_owned_pool.
            let pool1 = must_ok_linear(tys.snapshot_intern_pool(), "snapshot_intern_pool");
            let mut pool1 = LinearGuard::new(pool1, move |p| p.drop_with(alloc));
            let idx_dyn_a = must_ok(pool1.intern_from_tys(&tys, dyn_a), "dyn_a");
            let idx_dyn_b = must_ok(pool1.intern_from_tys(&tys, dyn_b), "dyn_b");
            assert!(idx_dyn_a != idx_dyn_b, "distinct dyn Trait objects must stay distinct");

            let snap1 = must_ok_linear(pool1.encode_snapshot(), "encode 1");
            let snap1 = LinearGuard::new(snap1, move |s| s.drop_with(alloc));

            let view = must_ok(snap1.view(), "verify view");
            assert!(view.len() == pool1.len());
            assert!(view.content_hash() == pool1.content_hash());
            assert!(view.class(InternIdx::U32) == Some(TyClass::Prim));

            // Rebuild owned pool and verify byte-identical snapshot & deduplication.
            let pool2 = must_ok_linear(view.to_owned_pool(), "rebuild");
            let mut pool2 = LinearGuard::new(pool2, move |p| p.drop_with(alloc));
            assert!(pool2.content_hash() == pool1.content_hash());
            let snap2 = must_ok_linear(pool2.encode_snapshot(), "encode 2");
            let snap2 = LinearGuard::new(snap2, move |s| s.drop_with(alloc));
            assert!(snap1.as_bytes() == snap2.as_bytes());

            // Hash-cons index rebuilt properly: re-interning an existing type hits cache.
            let before_len = pool2.len();
            let _ = must_ok(
                pool2.intern_tuple(&[InternIdx::U32, InternIdx::BOOL]),
                "re-intern",
            );
            assert!(pool2.len() == before_len);
            assert!(pool2.stats().cache_hits >= 1);

            // Flipping any byte is rejected by `verify`.
            let mut corrupted = LinearGuard::new(
                must_ok_linear(CompactVec::<u8>::try_from_slice(snap1.as_bytes()), "copy snap"),
                move |v| v.drop_with(alloc),
            );
            let mid = corrupted.len() - 1;
            corrupted[mid] ^= 0x01;
            assert!(matches!(
                InternPoolView::verify(corrupted.as_slice()),
                Err(InternPoolError::ContentHashMismatch | InternPoolError::CorruptSnapshot)
            ));
        }
    }

    #[test]
    fn blaze_sim_structural_uniqueness_and_union_commutativity() {
        blaze_sim::check(Config::cases(150), |tape| {
            let alloc = blaze_own::testing::heap().alloc();
            with alloc = alloc {
                let pool = InternPool::try_new().map_err(|_| Broke::Oracle(format!("alloc")))?;
                let mut pool = LinearGuard::new(pool, move |p| p.drop_with(alloc));

                let atoms = [
                    InternIdx::UNIT,
                    InternIdx::BOOL,
                    InternIdx::U32,
                    InternIdx::I64,
                    InternIdx::F64,
                    InternIdx::STR,
                ];
                let count = tape.int_in(2usize..=6, "union_arity");
                let mut forward = [InternIdx::UNIT; 6];
                let mut reversed = [InternIdx::UNIT; 6];
                for i in 0..count {
                    let a = atoms[tape.index(atoms.len(), "atom")];
                    forward[i] = a;
                    reversed[count - 1 - i] = a;
                }

                let u1 = pool
                    .intern_union(&forward[..count])
                    .map_err(|_| Broke::Oracle(format!("intern u1")))?;
                let u2 = pool
                    .intern_union(&reversed[..count])
                    .map_err(|_| Broke::Oracle(format!("intern u2")))?;
                if u1 != u2 {
                    return Err(Broke::Oracle(format!(
                        "union order broke canonical equality: {} != {}",
                        u1.raw(),
                        u2.raw()
                    )));
                }

                // Tuple containing canonical union deduplicates cleanly.
                let t1 = pool
                    .intern_tuple(&[u1, InternIdx::BOOL])
                    .map_err(|_| Broke::Oracle(format!("t1")))?;
                let t2 = pool
                    .intern_tuple(&[u2, InternIdx::BOOL])
                    .map_err(|_| Broke::Oracle(format!("t2")))?;
                if t1 != t2 {
                    return Err(Broke::Oracle(format!(
                        "tuple hash-consing failed: {} != {}",
                        t1.raw(),
                        t2.raw()
                    )));
                }

                // Snapshot round-trip preserves exact content hash.
                let snap = pool
                    .encode_snapshot()
                    .map_err(|_| Broke::Oracle(format!("encode")))?;
                let snap = LinearGuard::new(snap, move |s| s.drop_with(alloc));
                let view = snap
                    .view()
                    .map_err(|_| Broke::Oracle(format!("verify")))?;
                if view.content_hash() != pool.content_hash() {
                    return Err(Broke::Oracle(format!("snapshot content hash mismatch")));
                }
                Ok(())
            }
        });
    }

    #[test]
    fn blaze_sim_unify_snapshot_rollback_exact_oracle() {
        blaze_sim::check(Config::cases(150), |tape| {
            let alloc = blaze_own::testing::heap().alloc();
            with alloc = alloc {
                let mut table = LinearGuard::new(
                    InferUnifyTable::new(),
                    move |t| t.drop_with(alloc),
                );
                let base_vars = tape.int_in(2usize..=10, "base_vars");
                for _ in 0..base_vars {
                    table.new_var().map_err(|_| Broke::Oracle(format!("new_var")))?;
                }
                let candidates = [InternIdx::U32, InternIdx::BOOL, InternIdx::STR];

                // Perform some committed base unifications.
                let base_ops = tape.int_in(0usize..=6, "base_ops");
                for _ in 0..base_ops {
                    let a = InferVar::from_raw(u32_of(tape.index(base_vars, "a")));
                    if tape.coin("bind_or_union") {
                        let ty = candidates[tape.index(candidates.len(), "ty")];
                        let _ = table.bind(a, ty);
                    } else {
                        let b = InferVar::from_raw(u32_of(tape.index(base_vars, "b")));
                        let _ = table.unify_vars(a, b);
                    }
                }

                // Capture exact pre-snapshot oracle state.
                let mut before = LinearGuard::new(
                    CompactVec::<(InferVar, Option<InternIdx>)>::try_with_capacity(base_vars)
                        .map_err(|_| Broke::Oracle(format!("alloc before")))?,
                    move |v| v.drop_with(alloc),
                );
                for i in 0..base_vars {
                    let state = table
                        .probe(InferVar::from_raw(u32_of(i)))
                        .map_err(|_| Broke::Oracle(format!("pre probe")))?;
                    before
                        .try_push(state)
                        .map_err(|_| Broke::Oracle(format!("push before")))?;
                }

                let snap = table.snapshot().map_err(|_| Broke::Oracle(format!("snap")))?;
                let spec_ops = tape.int_in(1usize..=12, "spec_ops");
                for _ in 0..spec_ops {
                    let cur_len = idx(table.len());
                    match tape.index(3, "op") {
                        0 => {
                            table.new_var().map_err(|_| Broke::Oracle(format!("spec new_var")))?;
                        }
                        1 => {
                            let a = InferVar::from_raw(u32_of(tape.index(cur_len, "sa")));
                            let ty = candidates[tape.index(candidates.len(), "sty")];
                            let _ = table.bind(a, ty);
                        }
                        _ => {
                            let a = InferVar::from_raw(u32_of(tape.index(cur_len, "ua")));
                            let b = InferVar::from_raw(u32_of(tape.index(cur_len, "ub")));
                            let _ = table.unify_vars(a, b);
                        }
                    }
                }

                table.rollback_to(snap).map_err(|_| Broke::Oracle(format!("rollback")))?;
                if idx(table.len()) != base_vars {
                    return Err(Broke::Oracle(format!(
                        "len not restored: {} != {}",
                        table.len(),
                        base_vars
                    )));
                }
                for (i, expected) in before.as_slice().iter().enumerate() {
                    let actual = table
                        .probe(InferVar::from_raw(u32_of(i)))
                        .map_err(|_| Broke::Oracle(format!("post probe")))?;
                    if actual != *expected {
                        return Err(Broke::Oracle(format!(
                            "var {i} not restored by rollback"
                        )));
                    }
                }
                Ok(())
            }
        });
    }
}
