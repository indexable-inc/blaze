//! Layout-Canonicalized Monomorphization (Polymorphization) Engine.
//!
//! Attacks monomorphization blowup (Wave 26 measured `781,591` monomorphized functions compiled
//! from `70,925` source bodies — an 11x expansion) while preserving 100% Rust soundness
//! (Rule 4 `superset-of-rust`, Rule 21 `keys-cover-every-input`, Rule 25 `deterministic-output`).
//!
//! # Architecture (sans-IO, `#![no_std]`-clean, explicit `Alloc`)
//!
//! 1. **ADT parameter usage analysis ([`analyze_adt_fields`], [`analyze_adt_graph`])**:
//!    Determines whether an ADT `S<T>` ignores `T` (`PhantomData<T>` -> [`AdtParamUse::Unused`]),
//!    only stores `T` behind thin pointers (`NonNull<T>`, `Unique<T>`, `RawVec<T>`, `Vec<T>` ->
//!    [`AdtParamUse::OpaquePtr`]), embeds `T` by value (`Option<T>`, `Result<T, E>` ->
//!    [`AdtParamUse::ByValue`]), or projects/aliases `T` ([`AdtParamUse::Concrete`]).
//! 2. **Per-function body usage analysis ([`analyze_body`])**:
//!    Walks a `blaze_body::BodyRef` (locals, places, statements, terminators, drops, intrinsics,
//!    casts, constants, callees) iteratively with zero recursion and produces exact [`ParamUse`]
//!    bitflags per generic parameter plus direct callee/drop edges.
//! 3. **Transitive call-graph fixed-point propagation ([`propagate_call_graph`])**:
//!    Propagates [`ParamUse`] across direct function calls, drop edges, and mutually recursive
//!    SCCs until fixpoint. Any unanalyzed callee, trait method dispatch, inline `const { .. }`
//!    block, inline `asm!`, unsizing coercion, non-Rust ABI, or reflection intrinsic conservatively
//!    forces [`CanonLevel::Concrete`].
//! 4. **Canonical substitution & deterministic instance identity ([`canonicalize_args`],
//!    [`encode_canonical_instance`], [`canonical_fn_symbol`])**:
//!    Maps each concrete ground argument to [`CanonTy::Unused`], [`CanonTy::OpaqueThin`],
//!    [`CanonTy::Layout`]`(`[`LayoutShape`]`)`, or [`CanonTy::Concrete`]`(PTy)` and encodes a
//!    table-index-independent canonical forest & BLAKE3 [`Symbol`] (Rule 25).
//!
//! # Soundness invariants
//!
//! - [`CanonLevel::Unused`] -> [`CanonTy::Unused`] (unit `()`): only when `T_i` never appears
//!   (or only inside `PhantomData<T_i>`) and no callee/const-block/asm can observe `T_i`.
//! - [`CanonLevel::OpaquePtr`] -> [`CanonTy::OpaqueThin`]: only when `T_i` appears exclusively
//!   behind thin pointers/references/`NonNull`/`PhantomData` (never dereferenced by value, never
//!   sized/aligned/offset, never dropped, never trait-dispatched) **and** the concrete argument
//!   is a thin-pointer pointee (`Tail::Sized` or `PNode::Foreign`). Unsized DSTs stay concrete.
//! - [`CanonLevel::LayoutOnly`] -> [`CanonTy::Layout`]`(`[`LayoutShape`]`)`: only when `T_i` is
//!   used purely by layout/move/copy/index/size/align/niche with no trait dispatch or reflection,
//!   **and** the concrete argument is sized, `!needs_drop`, and carries a pure Rust ABI
//!   [`LayoutShape`] capturing `(size, align, abi_class, niche, uninhabited)`.
//!   - `f64` (`Float64`) never collapses with `u64` (`Int64`).
//!   - `i8` (`Int8Sext`) never collapses with `u8` (`Int8Zext`).
//!   - Non-transparent `struct S(u64)` (`Indirect`) never collapses with `u64` (`Int64`).
//!   - `Option<&Foo>` (`niche: NonNull`) never collapses with `Option<u64>` (`niche: None`).
//!   - `Option<bool>` (`0..=1`) never collapses with `Option<NonZero<u8>>` (`1..=255`).
//!   - `T: Drop` (`needs_drop == true`) never collapses with non-Drop types.
//! - [`CanonLevel::Concrete`] -> [`CanonTy::Concrete`]`(arg.ty)`: default whenever uncertain.

use core::fmt;

use blaze_body::{
    BadRow, BinOp, BodyRef, Callee, CastKind, ConstKind, Local, Operand, Place, Proj, Stmt, StmtKind, TyError, UnOp,
    Value,
};
use blaze_build::abi::Pass;
use blaze_build::intrinsics::Which;
use blaze_build::layout::{Layout, Niche, Tail};
use blaze_code::record::Symbol;
use blaze_ids::{ContentId, Hasher};
use blaze_lir::Ty as LirTy;
use blaze_lir::func::Ext;
use blaze_own::cap::Vec as CapVec;
use blaze_own::{AVec, Alloc, Vec};
use blaze_build::synthetic_item::OPAQUE_THIN_FOREIGN_KEY;
use blaze_typeck::{Abi, FloatTy, IntTy, ItemKey, List, Mutbl, PNode, PTy, PTys, PortableTys, UintTy};
use parser::{Edition, LexedStr, SyntaxKind};

use crate::guarded::Covariant;
use crate::symbols::{NAME_MOST_BYTES, NAME_MOST_NODES};

/// BLAKE3 domain for canonicalized function instance symbols (distinct from `symbols::FN_DOMAIN`
/// so canonical symbols never collide with uncanonicalized symbols; Rule 21).
const CANON_FN_DOMAIN: &str = "blaze-ladder poly-canon fn instance symbol 1";

/// BLAKE3 domain for Phase 2 reference/Box witness-table generic body symbols (strictly distinct
/// from both `symbols::FN_DOMAIN` and `CANON_FN_DOMAIN` so witness-erased keys NEVER collide with
/// monomorphic or witness-free canonicalized symbols; Rule 21).
pub const WITNESS_FN_DOMAIN: &str = "blaze-ladder poly-witness fn instance symbol 1";

/// Maximum distinct type nodes visited in one iterative type walk (Rule 18).
pub const MAX_TYPE_WALK_NODES: usize = 1 << 16;

/// Maximum place projection chain depth walked (Rule 18).
pub const MAX_PLACE_DEPTH: u32 = 256;

/// Maximum fixed-point iterations for call-graph or ADT-graph propagation (Rule 18).
pub const MAX_FIXED_POINT_ITERS: u32 = 1024;

/// Maximum generic parameters analyzed on a single item (Rule 18).
pub const MAX_GENERIC_PARAMS: u32 = 4096;

/// Typed errors from polymorphization analysis, propagation, or canonical encoding (Rule 3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PolyError {
    /// A body row was out of range or malformed.
    Body(BadRow),
    /// A body type handle failed to resolve against the type table and overlay.
    Ty(TyError),
    /// A ground type table lookup failed or met a non-ground type node.
    NotGround { what: &'static str },
    /// The caller passed a different number of arguments than generic parameters.
    ArgCountMismatch { expected: usize, got: usize },
    /// A generic parameter index exceeded `param_count`.
    ParamOutOfRange { index: u32, param_count: u32 },
    /// An item declared more than [`MAX_GENERIC_PARAMS`] generic parameters.
    TooManyParams { count: u32 },
    /// An iterative type walk exceeded [`MAX_TYPE_WALK_NODES`].
    TypeWalkCap { cap: usize },
    /// A place projection chain exceeded [`MAX_PLACE_DEPTH`].
    PlaceDepthCap { cap: u32 },
    /// Fixed-point propagation did not converge within [`MAX_FIXED_POINT_ITERS`].
    IterationCap { cap: u32 },
    /// Canonical forest encoding exceeded [`NAME_MOST_NODES`] or [`NAME_MOST_BYTES`].
    ForestTooLarge { nodes: u32, bytes: usize },
    /// The ground [`PortableTys`] table was full when interning a canonical representative.
    TableFull,
}

impl From<BadRow> for PolyError {
    fn from(e: BadRow) -> Self {
        PolyError::Body(e)
    }
}

impl From<TyError> for PolyError {
    fn from(e: TyError) -> Self {
        PolyError::Ty(e)
    }
}

impl fmt::Display for PolyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            PolyError::Body(e) => write!(f, "poly_canon: malformed body row {e:?}"),
            PolyError::Ty(e) => write!(f, "poly_canon: malformed type handle {e:?}"),
            PolyError::NotGround { what } => write!(f, "poly_canon: non-ground type in canonical instance: {what}"),
            PolyError::ArgCountMismatch { expected, got } => {
                write!(f, "poly_canon: argument count mismatch (expected {expected}, got {got})")
            }
            PolyError::ParamOutOfRange { index, param_count } => {
                write!(f, "poly_canon: generic param index {index} out of range (param_count = {param_count})")
            }
            PolyError::TooManyParams { count } => {
                write!(f, "poly_canon: item has {count} generic params, past cap {MAX_GENERIC_PARAMS}")
            }
            PolyError::TypeWalkCap { cap } => write!(f, "poly_canon: type walk exceeded cap of {cap} nodes"),
            PolyError::PlaceDepthCap { cap } => write!(f, "poly_canon: place projection chain exceeded cap of {cap}"),
            PolyError::IterationCap { cap } => write!(f, "poly_canon: fixed-point propagation exceeded {cap} iterations"),
            PolyError::ForestTooLarge { nodes, bytes } => {
                write!(f, "poly_canon: canonical instance forest reached {nodes} nodes and {bytes} bytes, past cap")
            }
            PolyError::TableFull => write!(f, "poly_canon: ground PortableTys table is full"),
        }
    }
}

impl core::error::Error for PolyError {}

// ---------------------------------------------------------------------------
// ParamUse bitflags & CanonLevel lattice
// ---------------------------------------------------------------------------

/// Six-tier canonicalization lattice derived from [`ParamUse`].
///
/// Ordered from most canonicalizable (`Unused`) to least (`Concrete`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum CanonLevel {
    /// Parameter is never used (or only inside `PhantomData`). Canonicalizes to `()`.
    Unused = 0,
    /// Parameter only appears behind thin pointers/refs/`NonNull`/`PhantomData` (never
    /// dereferenced by value, never sized/aligned/offset, never dropped, never trait-dispatched).
    /// Canonicalizes thin pointees to [`CanonTy::OpaqueThin`].
    OpaquePtr = 1,
    /// Parameter is used only for layout/move/copy/index/size/align/niche with no trait dispatch
    /// or reflection. Canonicalizes sized `!needs_drop` types to [`CanonTy::Layout`].
    LayoutOnly = 2,
    /// Parameter only appears behind fixed 8-byte pointers (`&T`, `&mut T`, `*const T`, `*mut T`,
    /// `&Box<T>`, `&mut Box<T>`) and dispatches direct object-safe trait methods through a hidden
    /// `*const PolyWitness` table (Phase 2 ref-witness generics; zero `DynAlloca` needed).
    WitnessRef = 3,
    /// Parameter appears bare by value (`x: T`, `let tmp: T`, `-> T`, swap/move/drop) and
    /// dispatches direct object-safe trait methods through a hidden `*const PolyWitness` table
    /// using `Op::DynAlloca(witness.size, witness.align)`, `Op::Memcpy`, and nullable
    /// `witness.drop_in_place` (Phase 3 by-value witness generics).
    WitnessByVal = 4,
    /// Parameter must remain concrete (reflection, const generic, non-Rust ABI, compound-embedded
    /// `T` with trait dispatch, `size_of`/`align_of` with trait dispatch, unsized metadata,
    /// unanalyzed callee, inline asm, uninhabited `!`, or anything uncertain).
    Concrete = 5,
}

/// Bitflags recording every observed way a generic parameter `T_i` is used by a function
/// (and transitively by its callees).
///
/// Forms a finite join-semilattice under bitwise OR (`|`), guaranteeing rapid monotone
/// convergence in call-graph fixed-point propagation.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct ParamUse(u16);

impl ParamUse {
    /// Parameter has not been observed anywhere (`CanonLevel::Unused`).
    pub const NONE: ParamUse = ParamUse(0);
    /// Parameter appeared inside `PhantomData<T>` (`CanonLevel::Unused`).
    pub const PHANTOM: ParamUse = ParamUse(1 << 0);
    /// Parameter appeared behind a thin pointer, reference, `NonNull`, slice len, or pointer-only
    /// ADT (`CanonLevel::OpaquePtr`).
    pub const OPAQUE_PTR: ParamUse = ParamUse(1 << 1);
    /// Parameter's `size_of`, `align_of`, or pointer/slice stride was read (`CanonLevel::LayoutOnly`).
    pub const SIZE_ALIGN: ParamUse = ParamUse(1 << 2);
    /// Parameter was moved, copied, stored, passed/returned by value, or embedded in a field/enum
    /// layout (`CanonLevel::LayoutOnly`).
    pub const BY_VALUE: ParamUse = ParamUse(1 << 3);
    /// Parameter may require drop glue or `needs_drop` check (`CanonLevel::LayoutOnly` when
    /// `!arg.needs_drop`, forced concrete when `arg.needs_drop`).
    pub const DROP_GLUE: ParamUse = ParamUse(1 << 4);
    /// Parameter participated in trait dispatch, associated type projection, or opaque type
    /// (`CanonLevel::Concrete`).
    pub const TRAIT_DISPATCH: ParamUse = ParamUse(1 << 5);
    /// Parameter passed to `TypeId::of`, `type_name`, `type_info`, `variant_count`, or `blaze_*`
    /// reflection intrinsics (`CanonLevel::Concrete`).
    pub const REFLECTION: ParamUse = ParamUse(1 << 6);
    /// Parameter used in a type-specific primitive/atomic/SIMD/validity/discriminant op
    /// (`CanonLevel::Concrete`).
    pub const VALUE_OP: ParamUse = ParamUse(1 << 7);
    /// Parameter is a used const generic parameter (`CanonLevel::Concrete`).
    pub const CONST_PARAM: ParamUse = ParamUse(1 << 8);
    /// Parameter passed to an unanalyzed callee, fn pointer, inline `const`, inline `asm!`,
    /// closure, coroutine, or unknown ADT (`CanonLevel::Concrete`).
    pub const UNANALYZED_CALLEE: ParamUse = ParamUse(1 << 9);
    /// Parameter appeared in a non-Rust ABI signature (e.g. `extern "C"`, where AAPCS64 HFA rules
    /// inspect struct fields; `CanonLevel::Concrete`).
    pub const NON_RUST_ABI: ParamUse = ParamUse(1 << 10);
    /// Parameter participated in unsized coercion (`&T as &dyn Tr` vtable creation) or pointer
    /// metadata extraction (`CanonLevel::Concrete`).
    pub const UNSIZED_META: ParamUse = ParamUse(1 << 11);
    /// Parameter dispatched at least one direct object-safe trait method behind a fixed 8-byte
    /// pointer (`CanonLevel::WitnessRef` when no `CONCRETE_MASK` or `LAYOUT_MASK` bits are set, or
    /// `CanonLevel::WitnessByVal` when its layout is observed and no `COMPOUND_EMBED` is set).
    pub const WITNESS_REF: ParamUse = ParamUse(1 << 12);
    /// Parameter appeared embedded inside a compound type (`Option<T>`, `(T, U)`, `[T; N]`,
    /// `&[T]`, non-pointer ADT): allowed for Phase 1 `LayoutOnly`, forbidden for Phase 3
    /// `WitnessByVal` (where static field offsets/niches are unavailable).
    pub const COMPOUND_EMBED: ParamUse = ParamUse(1 << 13);

    /// Bitmask of all flags that require [`CanonLevel::LayoutOnly`].
    pub const LAYOUT_MASK: ParamUse = ParamUse(Self::SIZE_ALIGN.0 | Self::BY_VALUE.0 | Self::DROP_GLUE.0);

    /// Bitmask of all flags that force [`CanonLevel::Concrete`].
    pub const CONCRETE_MASK: ParamUse = ParamUse(
        Self::TRAIT_DISPATCH.0
            | Self::REFLECTION.0
            | Self::VALUE_OP.0
            | Self::CONST_PARAM.0
            | Self::UNANALYZED_CALLEE.0
            | Self::NON_RUST_ABI.0
            | Self::UNSIZED_META.0,
    );

    #[inline]
    pub const fn bits(self) -> u16 {
        self.0
    }

    #[inline]
    pub const fn from_bits(bits: u16) -> ParamUse {
        ParamUse(bits)
    }

    #[inline]
    pub const fn union(self, other: ParamUse) -> ParamUse {
        ParamUse(self.0 | other.0)
    }

    #[inline]
    pub const fn contains(self, other: ParamUse) -> bool {
        (self.0 & other.0) == other.0
    }

    #[inline]
    pub const fn intersects(self, other: ParamUse) -> bool {
        (self.0 & other.0) != 0
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Joins `other` into `self` and returns `true` iff any new bit was set.
    #[inline]
    pub fn join_assign(&mut self, other: ParamUse) -> bool {
        let next = self.0 | other.0;
        let changed = next != self.0;
        self.0 = next;
        changed
    }

    /// Classifies these bitflags into the 6-level [`CanonLevel`] lattice.
    #[inline]
    pub const fn level(self) -> CanonLevel {
        if self.intersects(Self::CONCRETE_MASK) {
            CanonLevel::Concrete
        } else if self.contains(Self::WITNESS_REF) {
            if self.contains(Self::COMPOUND_EMBED) {
                CanonLevel::Concrete
            } else if self.intersects(Self::LAYOUT_MASK) {
                CanonLevel::WitnessByVal
            } else {
                CanonLevel::WitnessRef
            }
        } else if self.intersects(Self::LAYOUT_MASK) {
            CanonLevel::LayoutOnly
        } else if self.contains(Self::OPAQUE_PTR) {
            CanonLevel::OpaquePtr
        } else {
            CanonLevel::Unused
        }
    }

    /// Returns `true` iff the parameter is eligible for Phase 2 reference/Box witness passing.
    #[inline]
    pub const fn is_witness_ref(self) -> bool {
        matches!(self.level(), CanonLevel::WitnessRef)
    }

    /// Returns `true` iff the parameter is eligible for Phase 3 by-value witness passing.
    #[inline]
    pub const fn is_witness_byval(self) -> bool {
        matches!(self.level(), CanonLevel::WitnessByVal)
    }

    /// Returns `true` iff the parameter is effectively unused (never referenced, or only inside
    /// `PhantomData`).
    #[inline]
    pub const fn is_unused(self) -> bool {
        matches!(self.level(), CanonLevel::Unused)
    }

    /// Returns `true` iff the parameter can be canonicalized at least as `OPAQUE_PTR`.
    #[inline]
    pub const fn is_opaque_ptr(self) -> bool {
        matches!(self.level(), CanonLevel::OpaquePtr)
    }

    /// Returns `true` iff the parameter is layout-only canonicalizable.
    #[inline]
    pub const fn is_layout_only(self) -> bool {
        matches!(self.level(), CanonLevel::LayoutOnly)
    }

    /// Returns `true` iff the parameter must remain concrete.
    #[inline]
    pub const fn is_concrete(self) -> bool {
        matches!(self.level(), CanonLevel::Concrete)
    }
}

impl core::ops::BitOr for ParamUse {
    type Output = ParamUse;
    #[inline]
    fn bitor(self, rhs: ParamUse) -> ParamUse {
        self.union(rhs)
    }
}

impl core::ops::BitOrAssign for ParamUse {
    #[inline]
    fn bitor_assign(&mut self, rhs: ParamUse) {
        self.0 |= rhs.0;
    }
}

impl fmt::Debug for ParamUse {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0 == 0 {
            return f.write_str("ParamUse(NONE)");
        }
        f.write_str("ParamUse(")?;
        let flags: [(ParamUse, &str); 14] = [
            (Self::PHANTOM, "PHANTOM"),
            (Self::OPAQUE_PTR, "OPAQUE_PTR"),
            (Self::SIZE_ALIGN, "SIZE_ALIGN"),
            (Self::BY_VALUE, "BY_VALUE"),
            (Self::DROP_GLUE, "DROP_GLUE"),
            (Self::TRAIT_DISPATCH, "TRAIT_DISPATCH"),
            (Self::REFLECTION, "REFLECTION"),
            (Self::VALUE_OP, "VALUE_OP"),
            (Self::CONST_PARAM, "CONST_PARAM"),
            (Self::UNANALYZED_CALLEE, "UNANALYZED_CALLEE"),
            (Self::NON_RUST_ABI, "NON_RUST_ABI"),
            (Self::UNSIZED_META, "UNSIZED_META"),
            (Self::WITNESS_REF, "WITNESS_REF"),
            (Self::COMPOUND_EMBED, "COMPOUND_EMBED"),
        ];
        let mut first = true;
        for (bit, name) in flags {
            if self.contains(bit) {
                if !first {
                    f.write_str(" | ")?;
                }
                f.write_str(name)?;
                first = false;
            }
        }
        f.write_str(")")
    }
}

// ---------------------------------------------------------------------------
// AbiClass, NicheShape, LayoutShape, CanonTy, ArgInfo
// ---------------------------------------------------------------------------

/// How a sized value crosses the Rust function-call ABI boundary on 64-bit targets.
///
/// Derived directly from [`blaze_build::layout::Layout::rust_pass`] and [`Pass`]. Two types with
/// different [`AbiClass`]es NEVER share a [`CanonTy::Layout`] (e.g. `f64` in FPR vs `u64` in GPR,
/// `i8` sign-extended vs `u8` zero-extended, non-transparent `struct S(u64)` indirect vs `u64`
/// scalar).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum AbiClass {
    /// Zero-sized (`Pass::Ignore`).
    Zst = 0,
    /// 8-bit integer, zero-extended (`u8`, `bool`).
    Int8Zext = 1,
    /// 8-bit integer, sign-extended (`i8`).
    Int8Sext = 2,
    /// 16-bit integer, zero-extended (`u16`).
    Int16Zext = 3,
    /// 16-bit integer, sign-extended (`i16`).
    Int16Sext = 4,
    /// 32-bit GPR (`u32`, `i32`, `char`).
    Int32 = 5,
    /// 64-bit integer GPR (`u64`, `i64`, `usize`, `isize`).
    Int64 = 6,
    /// 128-bit integer in two GPRs (`u128`, `i128`).
    Int128 = 7,
    /// 16-bit float in FP/SIMD register (`f16`).
    Float16 = 8,
    /// 32-bit float in FP/SIMD register (`f32`).
    Float32 = 9,
    /// 64-bit float in FP/SIMD register (`f64`).
    Float64 = 10,
    /// 128-bit quad float in FP/SIMD register (`f128`).
    Float128 = 11,
    /// Two-register wide pointer with `usize` length metadata (`&[T]`, `&str`, `*const [T]`).
    WideSlice = 12,
    /// Two-register wide pointer with vtable pointer metadata (`&dyn Tr`, `*const dyn Tr`).
    WideDyn = 13,
    /// Passed indirectly by pointer in blaze's Rust ABI (`Pass::Ref`: tuples, arrays,
    /// non-transparent structs/enums, unions).
    Indirect = 14,
    /// 64-bit thin pointer register (`LirTy::PTR`: `*const T`, `*mut T`, `&T`, `&mut T`,
    /// `NonNull<T>`, `fn()`). Kept distinct from [`AbiClass::Int64`] (`LirTy::I64`) so every
    /// canonical representative preserves exact LIR `Ty` signatures (`lir_signature_invariant`).
    Ptr64 = 15,
}

impl AbiClass {
    /// Maps a Rust-ABI [`Pass`] from `blaze_build::layout::Layout::rust_pass` to its
    /// canonical [`AbiClass`]. Returns `None` for non-Rust C-ABI passes or unsupported vector
    /// registers (conservatively keeping such types concrete).
    pub const fn from_pass(pass: Pass) -> Option<AbiClass> {
        match pass {
            Pass::Ignore => Some(AbiClass::Zst),
            Pass::Scalar { ty, ext, agg: _ } => match (ty, ext) {
                (LirTy::I8, Ext::Sext) => Some(AbiClass::Int8Sext),
                (LirTy::I8, Ext::Zext | Ext::None) => Some(AbiClass::Int8Zext),
                (LirTy::I16, Ext::Sext) => Some(AbiClass::Int16Sext),
                (LirTy::I16, Ext::Zext | Ext::None) => Some(AbiClass::Int16Zext),
                (LirTy::I32, _) => Some(AbiClass::Int32),
                (LirTy::I64, _) => Some(AbiClass::Int64),
                (LirTy::PTR, _) => Some(AbiClass::Ptr64),
                (LirTy::I128, _) => Some(AbiClass::Int128),
                (LirTy::F16, _) => Some(AbiClass::Float16),
                (LirTy::F32, _) => Some(AbiClass::Float32),
                (LirTy::F64, _) => Some(AbiClass::Float64),
                (LirTy::F128, _) => Some(AbiClass::Float128),
                _ => None,
            },
            Pass::Wide { metadata: LirTy::I64 } => Some(AbiClass::WideSlice),
            Pass::Wide { metadata: LirTy::PTR } => Some(AbiClass::WideDyn),
            Pass::Wide { .. } => None,
            Pass::Ref => Some(AbiClass::Indirect),
            Pass::Memory { .. } | Pass::Words { .. } | Pass::Hfa { .. } => None,
        }
    }
}

/// Canonical description of a type's primary niche, derived from [`blaze_build::layout::Niche`].
///
/// Included in [`LayoutShape`] so that enum niche optimization (`Option<&Foo>` vs `Option<u64>`,
/// `Option<bool>` vs `Option<NonZero<u8>>`) never collides across incompatible validity ranges.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct NicheShape {
    /// Byte offset of the niche scalar inside the type.
    pub offset: u64,
    /// Size in bytes of the niche scalar (`1`, `2`, `4`, `8`, or `16`).
    pub scalar_bytes: u8,
    /// Inclusive wrapping valid-value range start (`WrappingRange::start`).
    pub valid_start: u128,
    /// Inclusive wrapping valid-value range end (`WrappingRange::end`).
    pub valid_end: u128,
}

impl NicheShape {
    /// Extracts a canonical [`NicheShape`] from a [`blaze_build::layout::Niche`].
    pub const fn from_niche(n: Niche) -> NicheShape {
        NicheShape {
            offset: n.offset,
            scalar_bytes: n.scalar.prim.size() as u8,
            valid_start: n.scalar.valid.start,
            valid_end: n.scalar.valid.end,
        }
    }

    /// Standard non-null 8-byte pointer niche (`offset = 0`, `1..=u64::MAX`), shared by `&T`,
    /// `&mut T`, `NonNull<T>`, `Box<T>`, `fn()`, and `NonZero<u64>` / `NonZero<usize>`.
    pub const NON_NULL_PTR: NicheShape =
        NicheShape { offset: 0, scalar_bytes: 8, valid_start: 1, valid_end: u64::MAX as u128 };

    /// Standard `bool` niche (`offset = 0`, `0..=1`, `None` encoded as `2`).
    pub const BOOL: NicheShape = NicheShape { offset: 0, scalar_bytes: 1, valid_start: 0, valid_end: 1 };

    /// Standard `char` niche (`offset = 0`, `0..=0x10FFFF`).
    pub const CHAR: NicheShape = NicheShape { offset: 0, scalar_bytes: 4, valid_start: 0, valid_end: 0x10_FFFF };
}

/// Complete, deterministic layout + ABI fingerprint of a sized, non-Drop ground type.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct LayoutShape {
    /// Byte size (`Layout::size`).
    pub size: u64,
    /// Alignment in bytes (`Layout::align_bytes`, always a power of two).
    pub align: u64,
    /// Rust calling-convention class (`AbiClass`).
    pub abi: AbiClass,
    /// Primary niche, if any (controls `Option<T>` / enum discriminant placement).
    pub niche: Option<NicheShape>,
    /// Whether the type is uninhabited (e.g. `!`, `Infallible`).
    pub uninhabited: bool,
}

impl LayoutShape {
    /// Extracts a [`LayoutShape`] from a [`blaze_build::layout::Layout`] in `ground`.
    ///
    /// Returns `None` if the type is unsized (`layout.tail != Tail::Sized`) or has an unsupported
    /// calling-convention pass.
    pub fn from_layout(layout: &Layout, ground: PTys<'_>) -> Option<LayoutShape> {
        if layout.tail != Tail::Sized {
            return None;
        }
        let pass = layout.rust_pass(ground).ok()?;
        let abi = AbiClass::from_pass(pass)?;
        Some(LayoutShape {
            size: layout.size,
            align: layout.align_bytes(),
            abi,
            niche: layout.niche.map(NicheShape::from_niche),
            uninhabited: layout.uninhabited,
        })
    }

    /// Convenience constructor for plain inhabited types without niches (e.g. integers, raw
    /// pointers, floats, plain byte-bag aggregates).
    pub const fn plain(size: u64, align: u64, abi: AbiClass) -> LayoutShape {
        LayoutShape { size, align, abi, niche: None, uninhabited: false }
    }

    /// Convenience constructor for inhabited types with a known primary niche (e.g. `&T`, `bool`,
    /// `NonZero<T>`, `NonNull<T>`).
    pub const fn with_niche(size: u64, align: u64, abi: AbiClass, niche: NicheShape) -> LayoutShape {
        LayoutShape { size, align, abi, niche: Some(niche), uninhabited: false }
    }

    /// Unit `()` layout shape: size 0, align 1, ZST, inhabited, no niche.
    pub const UNIT: LayoutShape = LayoutShape::plain(0, 1, AbiClass::Zst);

    /// Never `!` / `Infallible` layout shape: size 0, align 1, ZST, uninhabited.
    pub const NEVER: LayoutShape =
        LayoutShape { size: 0, align: 1, abi: AbiClass::Zst, niche: None, uninhabited: true };

    /// 64-bit integer GPR scalar without niche (`u64`, `i64`, `usize`, `isize`).
    pub const INT64: LayoutShape = LayoutShape::plain(8, 8, AbiClass::Int64);

    /// 64-bit nullable thin pointer scalar without niche (`*const T`, `*mut T`, `Option<&T>`).
    pub const PTR64: LayoutShape = LayoutShape::plain(8, 8, AbiClass::Ptr64);

    /// 64-bit non-null thin pointer/reference (`&T`, `&mut T`, `NonNull<T>`, `fn()`).
    pub const NON_NULL_PTR: LayoutShape = LayoutShape::with_niche(8, 8, AbiClass::Ptr64, NicheShape::NON_NULL_PTR);

    /// 64-bit IEEE float (`f64`).
    pub const FLOAT64: LayoutShape = LayoutShape::plain(8, 8, AbiClass::Float64);
}

/// Whether a generic argument is a type argument or a const generic argument.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum ParamKind {
    Type = 0,
    Const = 1,
}

/// Concrete facts about one ground generic argument at an instantiation site.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ArgInfo {
    /// Concrete ground type (or const value node) in the ground [`PortableTys`].
    pub ty: PTy,
    /// Whether this argument fills a type parameter or a const parameter.
    pub kind: ParamKind,
    /// `true` iff a pointer/reference to this type is thin (8 bytes, no metadata): i.e. `Tail::Sized`
    /// or `PNode::Foreign`. `false` for unsized DSTs (`str`, `[T]`, `dyn Tr`, DST structs) and
    /// const arguments.
    pub thin_pointee: bool,
    /// `true` iff `core::mem::needs_drop::<Self>()` is `true` (has custom `Drop` glue or drops a
    /// field/element that needs drop).
    pub needs_drop: bool,
    /// Layout + ABI fingerprint if the type is sized and has a pure Rust ABI; `None` if unsized,
    /// const, or non-canonicalizable.
    pub layout: Option<LayoutShape>,
    /// `true` iff this type's Rust-ABI pass is `Pass::Scalar { ty: LirTy::PTR, .. }` (as opposed
    /// to `LirTy::I64`), used by [`canonicalize_instance_key`] to prove exact LIR `Ty` signature
    /// equality (`lir_signature_invariant`) for AOT/LTO builds without `PTR` vs `I64` mismatches.
    pub lir_ptr_scalar: bool,
}

impl ArgInfo {
    /// Builds [`ArgInfo`] directly from a [`blaze_build::layout::Layout`] in `ground` and its
    /// `needs_drop` result (`blaze_build::drop_facts::needs_drop`).
    pub fn from_layout(ty: PTy, layout: &Layout, needs_drop: bool, ground: PTys<'_>) -> ArgInfo {
        let is_foreign = matches!(ground.node(ty), Ok(PNode::Foreign(_)));
        let thin_pointee = layout.tail == Tail::Sized || is_foreign;
        let pass = if layout.tail == Tail::Sized { layout.rust_pass(ground).ok() } else { None };
        let lir_ptr_scalar = matches!(pass, Some(Pass::Scalar { ty: LirTy::PTR, .. }));
        let shape = pass.and_then(AbiClass::from_pass).map(|abi| LayoutShape {
            size: layout.size,
            align: layout.align_bytes(),
            abi,
            niche: layout.niche.map(NicheShape::from_niche),
            uninhabited: layout.uninhabited,
        });
        ArgInfo { ty, kind: ParamKind::Type, thin_pointee, needs_drop, layout: shape, lir_ptr_scalar }
    }

    /// Builds [`ArgInfo`] for a `PNode::Foreign` extern type (thin pointer, no size, no drop).
    pub const fn foreign(ty: PTy) -> ArgInfo {
        ArgInfo { ty, kind: ParamKind::Type, thin_pointee: true, needs_drop: false, layout: None, lir_ptr_scalar: false }
    }

    /// Builds [`ArgInfo`] for an unsized DST (`str`, `[T]`, `dyn Tr`, DST struct).
    pub const fn unsized_ty(ty: PTy, needs_drop: bool) -> ArgInfo {
        ArgInfo { ty, kind: ParamKind::Type, thin_pointee: false, needs_drop, layout: None, lir_ptr_scalar: false }
    }

    /// Builds [`ArgInfo`] for a const generic argument (`PNode::ConstValue`).
    pub const fn const_arg(ty: PTy) -> ArgInfo {
        ArgInfo { ty, kind: ParamKind::Const, thin_pointee: false, needs_drop: false, layout: None, lir_ptr_scalar: false }
    }

    /// Builds [`ArgInfo`] for a sized type with known [`LayoutShape`] and `needs_drop`.
    ///
    /// Defaults `lir_ptr_scalar` to `true` for `LayoutShape::NON_NULL_PTR` (`&T`/`NonNull<T>`) and
    /// `false` otherwise (`u64`/`i64`/etc.). Use [`Self::with_lir_ptr_scalar`] when modeling
    /// nullable pointer scalars (`*const T`, `Option<&T>`) or non-pointer non-null scalars
    /// (`NonZero<u64>`).
    pub const fn sized(ty: PTy, shape: LayoutShape, needs_drop: bool) -> ArgInfo {
        let lir_ptr_scalar = matches!(shape.abi, AbiClass::Ptr64)
            || (matches!(shape.abi, AbiClass::Int64)
                && matches!(
                    shape.niche,
                    Some(n) if n.offset == 0 && n.scalar_bytes == 8 && n.valid_start == 1 && n.valid_end == 0xFFFF_FFFF_FFFF_FFFFu128
                ));
        ArgInfo { ty, kind: ParamKind::Type, thin_pointee: true, needs_drop, layout: Some(shape), lir_ptr_scalar }
    }

    /// Overrides [`Self::lir_ptr_scalar`] explicitly (e.g. `*const T` / `Option<&T>` with
    /// `LayoutShape::INT64` and `lir_ptr_scalar = true`, or `NonZero<u64>` with
    /// `LayoutShape::NON_NULL_PTR` and `lir_ptr_scalar = false`).
    #[inline]
    pub const fn with_lir_ptr_scalar(mut self, lir_ptr_scalar: bool) -> ArgInfo {
        self.lir_ptr_scalar = lir_ptr_scalar;
        self
    }

    /// Lifts a [`CanonTy`] back into an [`ArgInfo`] (using `placeholder_ty` for non-concrete
    /// variants). Used to prove and exercise idempotency:
    /// `canonicalize_args(u, lift(canonicalize_args(u, args))) == canonicalize_args(u, args)`.
    pub const fn from_canon(ct: CanonTy, placeholder_ty: PTy) -> ArgInfo {
        match ct {
            CanonTy::Unused => ArgInfo {
                ty: placeholder_ty,
                kind: ParamKind::Type,
                thin_pointee: true,
                needs_drop: false,
                layout: Some(LayoutShape::UNIT),
                lir_ptr_scalar: false,
            },
            CanonTy::OpaqueThin => ArgInfo {
                ty: placeholder_ty,
                kind: ParamKind::Type,
                thin_pointee: true,
                needs_drop: false,
                layout: None,
                lir_ptr_scalar: false,
            },
            CanonTy::Layout(shape) => Self::sized(placeholder_ty, shape, false),
            CanonTy::Concrete(ty) => {
                // Concrete stays concrete on re-canonicalization: mark non-thin, needs_drop, no layout.
                ArgInfo {
                    ty,
                    kind: ParamKind::Type,
                    thin_pointee: false,
                    needs_drop: true,
                    layout: None,
                    lir_ptr_scalar: false,
                }
            }
        }
    }
}

/// One canonicalized generic argument.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum CanonTy {
    /// Generic parameter was `UNUSED` (never referenced, or only inside `PhantomData`).
    /// Canonicalized to unit `()`.
    Unused,
    /// Generic parameter was `OPAQUE_PTR` and concrete argument is a thin-pointer pointee.
    OpaqueThin,
    /// Generic parameter was `LAYOUT_ONLY`, concrete argument is sized, `!needs_drop`, and has
    /// pure Rust ABI [`LayoutShape`].
    Layout(LayoutShape),
    /// Generic parameter kept concrete (either `ParamUse` is `Concrete`, or concrete argument is
    /// unsized / `needs_drop` / non-canonicalizable ABI / const param).
    Concrete(PTy),
}

impl CanonTy {
    /// Returns `true` iff this argument was collapsed (not [`CanonTy::Concrete`]).
    #[inline]
    pub const fn is_canonicalized(self) -> bool {
        !matches!(self, CanonTy::Concrete(_))
    }
}

/// Result of canonicalizing an instance's generic arguments.
pub struct CanonicalArgs<'a> {
    args: Covariant<'a, CapVec<CanonTy>>,
    canonicalized_count: usize,
}

impl core::fmt::Debug for CanonicalArgs<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("CanonicalArgs")
            .field("args", &self.args.as_slice())
            .field("canonicalized_count", &self.canonicalized_count)
            .finish()
    }
}

impl PartialEq for CanonicalArgs<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice() && self.canonicalized_count == other.canonicalized_count
    }
}

impl Eq for CanonicalArgs<'_> {}

impl<'a> CanonicalArgs<'a> {
    /// The canonicalized generic arguments, in parameter order.
    #[inline]
    pub fn as_slice(&self) -> &[CanonTy] {
        self.args.as_slice()
    }

    /// Number of generic parameters that were canonicalized (collapsed away from concrete).
    #[inline]
    pub fn canonicalized_count(&self) -> usize {
        self.canonicalized_count
    }

    /// `true` iff at least one parameter was canonicalized.
    #[inline]
    pub fn is_changed(&self) -> bool {
        self.canonicalized_count > 0
    }

    /// Total number of generic arguments.
    #[inline]
    pub fn len(&self) -> usize {
        self.args.len()
    }

    /// `true` iff there are zero generic arguments.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.args.is_empty()
    }
}

/// Canonicalizes concrete instantiation arguments `args` against a function's propagated
/// `usage` ([`ParamUse`] per generic parameter).
///
/// Soundness guarantees:
/// - `Unused` -> `CanonTy::Unused` (even for `Drop` or unsized types, because the parameter is
///   never observed).
/// - `OpaquePtr` -> `CanonTy::OpaqueThin` iff `arg.kind == ParamKind::Type && arg.thin_pointee`,
///   else `CanonTy::Concrete(arg.ty)`.
/// - `LayoutOnly` -> `CanonTy::Layout(shape)` iff `arg.kind == ParamKind::Type && !arg.needs_drop`
///   and `arg.layout == Some(shape)`, else `CanonTy::Concrete(arg.ty)`.
/// - `Concrete` -> always `CanonTy::Concrete(arg.ty)`.
pub fn canonicalize_args<'a>(
    usage: &[ParamUse],
    args: &[ArgInfo],
    alloc: Alloc<'a>,
) -> Result<CanonicalArgs<'a>, PolyError> {
    if usage.len() != args.len() {
        return Err(PolyError::ArgCountMismatch { expected: usage.len(), got: args.len() });
    }
    with alloc = alloc {
        let mut out = Covariant::new(CapVec::with_capacity(args.len()), alloc);
        let mut canonicalized_count = 0usize;
        for (&u, &arg) in usage.iter().zip(args.iter()) {
            let ct = match u.level() {
                CanonLevel::Unused => CanonTy::Unused,
                CanonLevel::OpaquePtr => {
                    if arg.kind == ParamKind::Type && arg.thin_pointee {
                        CanonTy::OpaqueThin
                    } else {
                        CanonTy::Concrete(arg.ty)
                    }
                }
                CanonLevel::LayoutOnly => {
                    if arg.kind == ParamKind::Type && !arg.needs_drop {
                        match arg.layout {
                            Some(shape) => CanonTy::Layout(shape),
                            None => CanonTy::Concrete(arg.ty),
                        }
                    } else {
                        CanonTy::Concrete(arg.ty)
                    }
                }
                CanonLevel::WitnessRef | CanonLevel::WitnessByVal => {
                    if arg.kind == ParamKind::Type && arg.thin_pointee {
                        CanonTy::OpaqueThin
                    } else {
                        CanonTy::Concrete(arg.ty)
                    }
                }
                CanonLevel::Concrete => CanonTy::Concrete(arg.ty),
            };
            if ct.is_canonicalized() {
                canonicalized_count += 1;
            }
            out.push(ct);
        }
        Ok(CanonicalArgs { args: out, canonicalized_count })
    }
}

/// Re-canonicalizes an already canonicalized argument slice under `usage`.
///
/// Satisfies strict idempotency: for any `usage` and `args`,
/// `canonicalize_canon(usage, canonicalize_args(usage, args)?.as_slice()) == canonicalize_args(usage, args)?`.
pub fn canonicalize_canon<'a>(
    usage: &[ParamUse],
    canon: &[CanonTy],
    alloc: Alloc<'a>,
) -> Result<CanonicalArgs<'a>, PolyError> {
    if usage.len() != canon.len() {
        return Err(PolyError::ArgCountMismatch { expected: usage.len(), got: canon.len() });
    }
    with alloc = alloc {
        let mut out = Covariant::new(CapVec::with_capacity(canon.len()), alloc);
        let mut canonicalized_count = 0usize;
        for (&u, &ct) in usage.iter().zip(canon.iter()) {
            let next = match (u.level(), ct) {
                (CanonLevel::Unused, _) => CanonTy::Unused,
                (CanonLevel::OpaquePtr, CanonTy::OpaqueThin | CanonTy::Unused | CanonTy::Layout(_)) => {
                    CanonTy::OpaqueThin
                }
                (CanonLevel::OpaquePtr, CanonTy::Concrete(ty)) => CanonTy::Concrete(ty),
                (CanonLevel::LayoutOnly, CanonTy::Layout(shape)) => CanonTy::Layout(shape),
                (CanonLevel::LayoutOnly, CanonTy::Unused) => CanonTy::Layout(LayoutShape::UNIT),
                (CanonLevel::LayoutOnly, CanonTy::OpaqueThin) => CanonTy::OpaqueThin,
                (CanonLevel::LayoutOnly, CanonTy::Concrete(ty)) => CanonTy::Concrete(ty),
                (
                    CanonLevel::WitnessRef | CanonLevel::WitnessByVal,
                    CanonTy::OpaqueThin | CanonTy::Unused | CanonTy::Layout(_),
                ) => CanonTy::OpaqueThin,
                (CanonLevel::WitnessRef | CanonLevel::WitnessByVal, CanonTy::Concrete(ty)) => {
                    CanonTy::Concrete(ty)
                }
                (CanonLevel::Concrete, other) => other,
            };
            if next.is_canonicalized() {
                canonicalized_count += 1;
            }
            out.push(next);
        }
        Ok(CanonicalArgs { args: out, canonicalized_count })
    }
}

// ---------------------------------------------------------------------------
// ADT Parameter Usage Analysis
// ---------------------------------------------------------------------------

/// How an ADT `S<P_0, ..., P_{n-1}>`'s memory layout uses its generic parameter `P_i`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum AdtParamUse {
    /// Parameter is not stored in any field (or only inside `PhantomData`).
    Unused = 0,
    /// Parameter only appears behind thin pointers/refs/`NonNull` (e.g. `NonNull<T>`,
    /// `Unique<T>`, `RawVec<T>`, `Vec<T>`).
    OpaquePtr = 1,
    /// Parameter is embedded by value in fields (e.g. `Option<T>`, `Result<T, E>`, `MaybeUninit<T>`).
    ByValue = 2,
    /// Parameter appears in an associated type projection (`<T as Tr>::Assoc`), opaque type,
    /// `dyn`, const length, or unknown ADT — layout depends on concrete `T`.
    Concrete = 3,
}

impl AdtParamUse {
    #[inline]
    pub const fn join(self, other: AdtParamUse) -> AdtParamUse {
        if (self as u8) >= (other as u8) { self } else { other }
    }

    #[inline]
    pub fn join_assign(&mut self, other: AdtParamUse) -> bool {
        let next = self.join(other);
        let changed = next != *self;
        *self = next;
        changed
    }
}

/// Read-only facts supplied to the sans-IO polymorphization analyzer (Rule 14, Rule 75).
pub trait AnalysisFacts {
    /// Well-known `core::marker::PhantomData` ADT key, if present.
    fn phantom_data(&self) -> Option<ItemKey> {
        None
    }

    /// Well-known `core::ptr::NonNull` ADT key, if present.
    fn non_null(&self) -> Option<ItemKey> {
        None
    }

    /// The two declared payloads of a default-repr two-variant witness enum, if supported.
    fn witness_enum(&self, _adt: ItemKey) -> Option<[WitnessEnumPayload; 2]> {
        None
    }

    fn witness_trivial_zst(&self, _adt: ItemKey) -> bool {
        false
    }

    /// Returns `true` if `adt` is statically uninhabited (e.g. a 0-variant enum like
    /// `core::convert::Infallible`).
    fn witness_uninhabited_adt(&self, _adt: ItemKey) -> bool {
        false
    }

    fn witness_constructor(&self, _item: ItemKey) -> bool {
        false
    }

    fn witness_builtin(&self, _item: ItemKey) -> Option<blaze_build::WitnessBuiltin> {
        None
    }

    /// Well-known `core::mem::ManuallyDrop` ADT key, if present.
    fn manually_drop(&self) -> Option<ItemKey> {
        None
    }

    /// Well-known `alloc::boxed::Box` ADT key, if present (needed only for `Proj::DerefBox`
    /// type peeling).
    fn own_box(&self) -> Option<ItemKey> {
        None
    }

    /// Returns `(param_layout_uses, has_drop_impl)` for ADT `adt`, if known.
    ///
    /// Returning `None` is always sound: unknown ADTs are conservatively treated as
    /// `AdtParamUse::Concrete` with `has_drop_impl = true`.
    fn adt_summary(&self, adt: ItemKey) -> Option<(&[AdtParamUse], bool)> {
        let _ = adt;
        None
    }

    /// Returns the `<Adt as Drop>::drop` function item key for `adt`, if `adt` implements `Drop`
    /// and its drop function is known (so drop calls participate in call-graph propagation).
    fn adt_drop_fn(&self, adt: ItemKey) -> Option<ItemKey> {
        let _ = adt;
        None
    }

    /// Classifies an intrinsic item key as a `blaze_build::intrinsics::Which`, if known.
    ///
    /// Returning `None` is always sound: unknown intrinsics conservatively force `Concrete`.
    fn intrinsic_which(&self, item: ItemKey) -> Option<Which> {
        let _ = item;
        None
    }

    /// Returns `true` iff `item` is a trait method declaration whose concrete callee depends on
    /// trait impl selection (forcing `ParamUse::TRAIT_DISPATCH`).
    ///
    /// Returning `false` is still sound when trait methods are absent from `analyses` (unanalyzed
    /// callees conservatively force `UNANALYZED_CALLEE` = `Concrete`), but returning `true` tags
    /// `TRAIT_DISPATCH` immediately and avoids chasing trait method edges.
    fn is_trait_method(&self, item: ItemKey) -> bool {
        let _ = item;
        false
    }

    /// Returns `true` iff field `field_name` (named identifier or tuple index like `"0"`) of
    /// struct `adt` has a built-in primitive integer/bool/char type (never an ADT or generic
    /// parameter), proving operators like `self.len == 0` cannot invoke any user `PartialEq` impl.
    fn adt_field_is_primitive(&self, adt: ItemKey, field_name: &str) -> bool {
        let _ = (adt, field_name);
        false
    }

    /// Returns the owning trait `ItemKey` when `item` is a trait method declaration (`FnKind::Trait`).
    fn trait_of_method(&self, item: ItemKey) -> Option<ItemKey> {
        let _ = item;
        None
    }

    /// Returns trait-object facts (`ObjectTrait`) for `trait_` so witness-plan analysis can verify
    /// `MethodDispatch::Direct` slots and supertrait coverage.
    fn object_trait(&self, trait_: ItemKey) -> Option<blaze_build::vtable::ObjectTrait<'_>> {
        let _ = trait_;
        None
    }

    /// Returns `true` iff trait method `item` uses plain `Abi::Rust`, is not `#[track_caller]`,
    /// is not C-variadic, and takes no trailing `using` capability parameters.
    fn trait_method_direct_witness_ok(&self, item: ItemKey) -> bool {
        let _ = item;
        false
    }
}

/// Empty facts implementation: 100% conservative default (every unknown ADT/intrinsic forces
/// `Concrete`).
pub struct NoFacts;

impl AnalysisFacts for NoFacts {}

/// Input describing one ADT's fields for [`analyze_adt_fields`] / [`analyze_adt_graph`].
#[derive(Clone, Copy)]
pub struct AdtDefInput<'a> {
    pub key: ItemKey,
    pub param_count: u32,
    pub field_tys: &'a [PTy],
    pub has_drop_impl: bool,
    pub tys: PTys<'a>,
}

/// Flat CSR result of [`analyze_adt_graph`].
pub struct AdtGraphSummary<'a> {
    keys: Covariant<'a, CapVec<(ItemKey, u32, u32, bool)>>,
    uses: Covariant<'a, CapVec<AdtParamUse>>,
}

impl<'a> AdtGraphSummary<'a> {
    /// Looks up `(param_uses, has_drop_impl)` for `adt` in `O(log N)`.
    pub fn get(&self, adt: ItemKey) -> Option<(&[AdtParamUse], bool)> {
        let idx = self.keys.binary_search_by_key(&adt, |row| row.0).ok()?;
        let (_, start, len, has_drop) = self.keys[idx];
        Some((&self.uses[start as usize..(start + len) as usize], has_drop))
    }
}

/// Analyzes one ADT's field types to determine its [`AdtParamUse`] per generic parameter, using
/// `facts` for nested ADTs.
pub fn analyze_adt_fields<'a>(
    input: AdtDefInput<'_>,
    facts: &dyn AnalysisFacts,
    alloc: Alloc<'a>,
) -> Result<AVec<'a, AdtParamUse>, PolyError> {
    if input.param_count > MAX_GENERIC_PARAMS {
        return Err(PolyError::TooManyParams { count: input.param_count });
    }
    let mut out: AVec<'a, AdtParamUse> = Vec::with_capacity_in(input.param_count as usize, alloc);
    out.resize(input.param_count as usize, AdtParamUse::Unused);
    if facts.phantom_data() == Some(input.key) {
        return Ok(out);
    }
    if facts.non_null() == Some(input.key) {
        if let Some(slot) = out.first_mut() {
            *slot = AdtParamUse::OpaquePtr;
        }
        return Ok(out);
    }
    with alloc = alloc {
        let mut stack = Covariant::new(CapVec::new(), alloc);
        for &field_ty in input.field_tys {
            walk_adt_field_ty(
                field_ty,
                WalkCtx::ByValue,
                input.tys,
                facts,
                None,
                &mut out,
                &mut stack,
            )?;
        }
    }
    Ok(out)
}

/// Computes the fixed-point [`AdtGraphSummary`] for a set of mutually referencing ADTs
/// (e.g. `Vec<T>` -> `RawVec<T>` -> `Unique<T>` -> `NonNull<T>` + `PhantomData<T>`).
pub fn analyze_adt_graph<'a>(
    adts: &[AdtDefInput<'_>],
    external_facts: &dyn AnalysisFacts,
    alloc: Alloc<'a>,
) -> Result<AdtGraphSummary<'a>, PolyError> {
    with alloc = alloc {
        let mut keys = Covariant::new(CapVec::with_capacity(adts.len()), alloc);
        let mut total_params: usize = 0;
        for a in adts {
            if a.param_count > MAX_GENERIC_PARAMS {
                return Err(PolyError::TooManyParams { count: a.param_count });
            }
            total_params += a.param_count as usize;
        }
        let mut uses = Covariant::new(CapVec::with_capacity(total_params), alloc);
        uses.resize(total_params, AdtParamUse::Unused);

        // Build deterministic index sorted by ItemKey so lookups are O(log N) and order-independent.
        let mut sorted_order = Covariant::new(CapVec::with_capacity(adts.len()), alloc);
        for (idx, a) in adts.iter().enumerate() {
            sorted_order.push((a.key, idx));
        }
        sorted_order.sort_unstable_by_key(|row| row.0);

        let mut offset: u32 = 0;
        for &(key, orig_idx) in sorted_order.iter() {
            let a = &adts[orig_idx];
            keys.push((key, offset, a.param_count, a.has_drop_impl));
            if external_facts.non_null() == Some(key) && a.param_count > 0 {
                uses[offset as usize] = AdtParamUse::OpaquePtr;
            }
            offset += a.param_count;
        }

        let mut stack = Covariant::new(CapVec::new(), alloc);
        let mut scratch_out = Covariant::new(CapVec::new(), alloc);

        for _iter in 0..MAX_FIXED_POINT_ITERS {
            let mut changed = false;
            for (pos, &(key, orig_idx)) in sorted_order.iter().enumerate() {
                if external_facts.phantom_data() == Some(key) || external_facts.non_null() == Some(key) {
                    continue;
                }
                let a = &adts[orig_idx];
                let (_, start, len, _) = keys[pos];
                let start = start as usize;
                let len = len as usize;
                scratch_out.clear();
                scratch_out.extend_from_slice(&uses[start..start + len]);
                let graph_lookup = AdtGraphView { keys: keys.as_slice(), uses: uses.as_slice() };
                for &field_ty in a.field_tys {
                    walk_adt_field_ty(
                        field_ty,
                        WalkCtx::ByValue,
                        a.tys,
                        external_facts,
                        Some(&graph_lookup),
                        &mut scratch_out,
                        &mut stack,
                    )?;
                }
                for i in 0..len {
                    if uses[start + i].join_assign(scratch_out[i]) {
                        changed = true;
                    }
                }
            }
            if !changed {
                return Ok(AdtGraphSummary { keys, uses });
            }
        }
        Err(PolyError::IterationCap { cap: MAX_FIXED_POINT_ITERS })
    }
}

struct AdtGraphView<'a> {
    keys: &'a [(ItemKey, u32, u32, bool)],
    uses: &'a [AdtParamUse],
}

impl AdtGraphView<'_> {
    fn get(&self, adt: ItemKey) -> Option<(&[AdtParamUse], bool)> {
        let idx = self.keys.binary_search_by_key(&adt, |row| row.0).ok()?;
        let (_, start, len, has_drop) = self.keys[idx];
        Some((&self.uses[start as usize..(start + len) as usize], has_drop))
    }
}

fn walk_adt_field_ty(
    root: PTy,
    root_ctx: WalkCtx,
    tys: PTys<'_>,
    facts: &dyn AnalysisFacts,
    graph: Option<&AdtGraphView<'_>>,
    out: &mut [AdtParamUse],
    stack: &mut CapVec<(PTy, WalkCtx)>,
) -> Result<(), PolyError> using alloc: Alloc<'_> {
    stack.clear();
    stack.push((root, root_ctx));
    let mut visited: usize = 0;
    while let Some((ty, ctx)) = stack.pop() {
        visited += 1;
        if visited > MAX_TYPE_WALK_NODES {
            return Err(PolyError::TypeWalkCap { cap: MAX_TYPE_WALK_NODES });
        }
        let node = tys.node(ty).map_err(|_| PolyError::Ty(TyError::NotInRecord(ty)))?;
        match node {
            PNode::Bool
            | PNode::Char
            | PNode::Int(_)
            | PNode::Uint(_)
            | PNode::Float(_)
            | PNode::Str
            | PNode::Never
            | PNode::Foreign(_) => {}
            PNode::Param(i) => {
                let idx = i as usize;
                let Some(slot) = out.get_mut(idx) else {
                    return Err(PolyError::ParamOutOfRange { index: i, param_count: out.len() as u32 });
                };
                slot.join_assign(ctx.to_adt_use());
            }
            PNode::ConstParam(i) => {
                let idx = i as usize;
                let Some(slot) = out.get_mut(idx) else {
                    return Err(PolyError::ParamOutOfRange { index: i, param_count: out.len() as u32 });
                };
                if ctx != WalkCtx::Phantom {
                    slot.join_assign(AdtParamUse::Concrete);
                }
            }
            PNode::Ref(_, inner) | PNode::OutRef(inner) | PNode::Ptr(_, inner) => {
                let inner_node = tys.node(inner).map_err(|_| PolyError::Ty(TyError::NotInRecord(inner)))?;
                let next_ctx = match ctx {
                    WalkCtx::Phantom => WalkCtx::Phantom,
                    WalkCtx::Concrete => WalkCtx::Concrete,
                    WalkCtx::BehindThinPtr | WalkCtx::ByValue => match inner_node {
                        // Only a direct pointer to `Param` or an ADT (whose `AdtParamUse` is
                        // combined below via `combine_adt_ctx`, keeping `ByValue` ADTs at
                        // `WalkCtx::ByValue`) can be `BehindThinPtr`. Pointees that embed `T`
                        // directly by value (`&(u32, T)`, `&[T; N]`, `&[T]`) stay `WalkCtx::ByValue`
                        // so `T` is never substituted with unsized `PNode::Foreign`.
                        PNode::Param(_) | PNode::Adt(_, _) => WalkCtx::BehindThinPtr,
                        _ => WalkCtx::ByValue,
                    },
                };
                if let PNode::Slice(elem) = inner_node {
                    stack.push((elem, next_ctx));
                } else {
                    stack.push((inner, next_ctx));
                }
            }
            PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) => {
                let items = tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                for &child in items {
                    stack.push((child, ctx));
                }
            }
            PNode::Array(elem, len) => {
                stack.push((elem, ctx));
                let len_ctx = if ctx == WalkCtx::Phantom { WalkCtx::Phantom } else { WalkCtx::Concrete };
                stack.push((len, len_ctx));
            }
            PNode::Slice(elem) => stack.push((elem, ctx)),
            PNode::Pat(base, ranges) => {
                stack.push((base, ctx));
                let items = tys.list(ranges).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(ranges)))?;
                for &r in items {
                    stack.push((r, WalkCtx::Concrete));
                }
            }
            PNode::ConstValue { ty: cty, .. } => {
                let c_ctx = if ctx == WalkCtx::Phantom { WalkCtx::Phantom } else { WalkCtx::Concrete };
                stack.push((cty, c_ctx));
            }
            PNode::FnPtr(l, header) => {
                let items = tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                let next_ctx = if ctx == WalkCtx::Phantom {
                    WalkCtx::Phantom
                } else if ctx == WalkCtx::Concrete || header.abi != Abi::Rust || header.c_variadic {
                    WalkCtx::Concrete
                } else {
                    WalkCtx::ByValue
                };
                for &child in items {
                    stack.push((child, next_ctx));
                }
            }
            PNode::Adt(k, l) => {
                let args = tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                if ctx == WalkCtx::Phantom {
                    for &arg in args {
                        stack.push((arg, WalkCtx::Phantom));
                    }
                } else if ctx == WalkCtx::Concrete {
                    for &arg in args {
                        stack.push((arg, WalkCtx::Concrete));
                    }
                } else if facts.phantom_data() == Some(k) {
                    for &arg in args {
                        stack.push((arg, WalkCtx::Phantom));
                    }
                } else if facts.non_null() == Some(k) {
                    for &arg in args {
                        let child_ctx = match tys.node(arg).map_err(|_| PolyError::Ty(TyError::NotInRecord(arg)))? {
                            PNode::Param(_) | PNode::Adt(_, _) => WalkCtx::BehindThinPtr,
                            _ => WalkCtx::ByValue,
                        };
                        stack.push((arg, child_ctx));
                    }
                } else if let Some((param_uses, _)) = graph.and_then(|g| g.get(k)).or_else(|| facts.adt_summary(k)) {
                    if param_uses.len() == args.len() {
                        for (&arg, &pu) in args.iter().zip(param_uses.iter()) {
                            stack.push((arg, combine_adt_ctx(ctx, pu)));
                        }
                    } else {
                        for &arg in args {
                            stack.push((arg, WalkCtx::Concrete));
                        }
                    }
                } else {
                    for &arg in args {
                        stack.push((arg, WalkCtx::Concrete));
                    }
                }
            }
            // Projections, opaques, trait objects, closures, coroutines, fn items, holes, errors:
            // conservatively concrete.
            PNode::FnDef(_, l)
            | PNode::Alias { args: l, .. }
            | PNode::Opaque(_, l)
            | PNode::Closure { args: l, .. }
            | PNode::Coroutine { args: l, .. }
            | PNode::Dynamic(l)
            | PNode::ExTrait(_, l) => {
                let items = tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                for &child in items {
                    stack.push((child, WalkCtx::Concrete));
                }
            }
            PNode::ExProj { args, term, .. } => {
                let items = tys.list(args).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(args)))?;
                for &child in items {
                    stack.push((child, WalkCtx::Concrete));
                }
                stack.push((term, WalkCtx::Concrete));
            }
            PNode::Future(_, a, b) => {
                stack.push((a, WalkCtx::Concrete));
                stack.push((b, WalkCtx::Concrete));
            }
            PNode::ExAuto(_) | PNode::Infer | PNode::Error => {}
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Intrinsic Classification
// ---------------------------------------------------------------------------

/// How a compiler intrinsic uses its generic type arguments.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum IntrinsicClass {
    /// No type-parameter dependence (e.g. `likely`, `assume`, `abort_immediate`, `ub_checks`).
    NoTypeDependence,
    /// Only inspects raw thin pointer bits (`ptr_guaranteed_cmp`, `ptr_mask`).
    OpaquePtr,
    /// Depends only on `size_of` / `align_of` / `!needs_drop` / raw memory copy/move
    /// (`size_of`, `align_of`, `read_via_copy`, `write_via_move`, `copy_nonoverlapping`,
    /// `offset`, `needs_drop`, `forget`, `black_box`, ...).
    LayoutOnly,
    /// Identity or compile-time reflection (`type_id`, `type_name`, `type_info`, `variant_count`,
    /// `blaze_*`). Forces [`ParamUse::REFLECTION`] (`Concrete`).
    Reflection,
    /// Type-specific value, arithmetic, atomic, SIMD, validity, or discriminant operation.
    /// Forces [`ParamUse::VALUE_OP`] (`Concrete`).
    ValueOp,
    /// Unsized pointer metadata manipulation (`ptr_metadata`, `aggregate_raw_ptr`).
    /// Forces [`ParamUse::UNSIZED_META`] (`Concrete`).
    UnsizedMeta,
}

impl IntrinsicClass {
    /// Exhaustively classifies every [`blaze_build::intrinsics::Which`] intrinsic.
    ///
    /// No wildcard arm: adding a new intrinsic forces explicit soundness classification (Rule 73).
    pub const fn of(which: Which) -> IntrinsicClass {
        match which {
            Which::Likely
            | Which::Unlikely
            | Which::Assume
            | Which::ColdPath
            | Which::AllocShimMarker
            | Which::Unreachable
            | Which::AbortImmediate
            | Which::AtomicFence
            | Which::AtomicSingleThreadFence
            | Which::CallerLocation
            | Which::UbChecks
            | Which::OverflowChecks
            | Which::CompareBytes => IntrinsicClass::NoTypeDependence,

            Which::PtrGuaranteedCmp | Which::PtrMask => IntrinsicClass::OpaquePtr,

            Which::SizeOf
            | Which::AlignOf
            | Which::SizeOfVal
            | Which::AlignOfVal
            | Which::NeedsDrop
            | Which::Forget
            | Which::BlackBox
            | Which::Copy
            | Which::CopyNonoverlapping
            | Which::WriteBytes
            | Which::VolatileCopyMemory
            | Which::VolatileCopyNonoverlappingMemory
            | Which::VolatileSetMemory
            | Which::ReadViaCopy
            | Which::WriteViaMove
            | Which::WriteBoxViaMove
            | Which::VolatileLoad
            | Which::VolatileStore
            | Which::UnalignedVolatileLoad
            | Which::UnalignedVolatileStore
            | Which::Offset
            | Which::ArithOffset
            | Which::PtrOffsetFrom
            | Which::PtrOffsetFromUnsigned
            | Which::SliceGetUnchecked => IntrinsicClass::LayoutOnly,

            Which::TypeName
            | Which::TypeId
            | Which::TypeIdTypeOf
            | Which::TypeIdVariants
            | Which::TypeIdFields
            | Which::TypeIdFieldRepresentingType
            | Which::FieldRepresentingTypeActualTypeId
            | Which::FieldRepresentingTypeOffset
            | Which::TypeIdIsSigned
            | Which::TypeIdArrayLen
            | Which::TypeIdElementTy
            | Which::TypeIdSizeOf
            | Which::TypeIdPointsTo
            | Which::TypeIdPointsMutably
            | Which::TypeIdVtable
            | Which::VariantCount
            | Which::BlazeFieldCount
            | Which::BlazeIsEnum
            | Which::BlazeIsUnitEnum
            | Which::BlazeRecordSchemaId
            | Which::BlazeRecordsDisjoint
            | Which::BlazeVariantCount
            | Which::BlazeVariantName
            | Which::BlazeFieldName
            | Which::BlazeTypeSchemaHash
            | Which::BlazeCodeId
            | Which::FieldRepresentingTypeName
            | Which::TypeIdVariantName
            | Which::TypeIdFunctionPtr
            | Which::OffsetOf
            | Which::BlazeTypeNameOf => IntrinsicClass::Reflection,

            Which::PtrMetadata | Which::AggregateRawPtr => IntrinsicClass::UnsizedMeta,

            Which::Transmute
            | Which::TransmuteUnchecked
            | Which::WrappingAdd
            | Which::WrappingSub
            | Which::WrappingMul
            | Which::AddWithOverflow
            | Which::SubWithOverflow
            | Which::MulWithOverflow
            | Which::SaturatingAdd
            | Which::SaturatingSub
            | Which::UncheckedAdd
            | Which::UncheckedSub
            | Which::UncheckedMul
            | Which::UncheckedDiv
            | Which::UncheckedRem
            | Which::ExactDiv
            | Which::UncheckedShl
            | Which::UncheckedShr
            | Which::Ctpop
            | Which::Ctlz
            | Which::CtlzNonzero
            | Which::Cttz
            | Which::CttzNonzero
            | Which::Bswap
            | Which::Bitreverse
            | Which::RotateLeft
            | Which::RotateRight
            | Which::AssertInhabited
            | Which::AssertZeroValid
            | Which::AssertMemUninitializedValid
            | Which::DiscriminantValue
            | Which::AtomicLoad
            | Which::AtomicStore
            | Which::AtomicXchg
            | Which::AtomicXadd
            | Which::AtomicXsub
            | Which::AtomicAnd
            | Which::AtomicNand
            | Which::AtomicOr
            | Which::AtomicXor
            | Which::AtomicMax
            | Which::AtomicMin
            | Which::AtomicUmax
            | Which::AtomicUmin
            | Which::AtomicCxchg
            | Which::AtomicCxchgWeak
            | Which::ConstEvalSelect
            | Which::CatchUnwind
            | Which::ThreeWayCompare
            | Which::FloatToIntUnchecked
            | Which::VaArg
            | Which::RawEq
            | Which::BlazeIntCast
            | Which::Simd(_) => IntrinsicClass::ValueOp,
        }
    }
}

// ---------------------------------------------------------------------------
// Per-Function Body Analysis (`analyze_body`)
// ---------------------------------------------------------------------------

/// Direct call or drop edge from an analyzed function to a callee item with generic arguments.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CallEdge {
    pub callee: ItemKey,
    pub args_start: u32,
    pub args_len: u32,
    /// `true` when this edge comes from dropping an ADT with a custom `Drop` impl.
    pub is_drop_edge: bool,
}

/// Local parameter-usage analysis of one function body before interprocedural propagation.
pub struct FnAnalysis<'a> {
    pub item: ItemKey,
    pub param_count: u32,
    /// Local [`ParamUse`] bitflags per generic parameter `0..param_count`.
    pub local_use: AVec<'a, ParamUse>,
    /// Direct function-item calls, reified fn items, and custom `Drop` impl calls.
    pub call_edges: AVec<'a, CallEdge>,
    /// Flat arena of callee generic argument [`PTy`]s (indexed by [`CallEdge::args_start`] and
    /// [`CallEdge::args_len`]).
    pub edge_args: AVec<'a, PTy>,
}

impl<'a> FnAnalysis<'a> {
    /// Generic arguments passed on `edge`.
    #[inline]
    pub fn edge_arg_slice(&self, edge: &CallEdge) -> &[PTy] {
        let start = edge.args_start as usize;
        let end = start + edge.args_len as usize;
        &self.edge_args[start..end]
    }
}

/// Context during a type tree walk.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum WalkCtx {
    Phantom,
    BehindThinPtr,
    ByValue,
    Concrete,
}

impl WalkCtx {
    #[inline]
    const fn to_adt_use(self) -> AdtParamUse {
        match self {
            WalkCtx::Phantom => AdtParamUse::Unused,
            WalkCtx::BehindThinPtr => AdtParamUse::OpaquePtr,
            WalkCtx::ByValue => AdtParamUse::ByValue,
            WalkCtx::Concrete => AdtParamUse::Concrete,
        }
    }

    #[inline]
    const fn to_param_use(self, layout_flag: ParamUse, concrete_flag: ParamUse) -> ParamUse {
        match self {
            WalkCtx::Phantom => ParamUse::PHANTOM,
            WalkCtx::BehindThinPtr => ParamUse::OPAQUE_PTR,
            WalkCtx::ByValue => layout_flag,
            WalkCtx::Concrete => concrete_flag,
        }
    }
}

#[inline]
const fn combine_adt_ctx(outer: WalkCtx, adt_use: AdtParamUse) -> WalkCtx {
    match (outer, adt_use) {
        (WalkCtx::Phantom, _) => WalkCtx::Phantom,
        (WalkCtx::Concrete, _) => WalkCtx::Concrete,
        (_, AdtParamUse::Unused) => WalkCtx::Phantom,
        (_, AdtParamUse::Concrete) => WalkCtx::Concrete,
        (_, AdtParamUse::OpaquePtr) => WalkCtx::BehindThinPtr,
        // An ADT that embeds `T` by value (e.g. `ReentrantLock<T>`, `Mutex<T>`, `ArcInner<T>`,
        // `Option<T>`) still holds `T` by value when reached behind `&`/`*`/`NonNull` (e.g.
        // `ReentrantLockGuard<'a, T> { lock: &'a ReentrantLock<T> }`): substituting
        // `CanonTy::OpaqueThin` (`PNode::Foreign`) makes the inner ADT unsized (`an extern type
        // held by value: it has no size`) and ignores `align_of::<T>()` in field offsets.
        (WalkCtx::BehindThinPtr | WalkCtx::ByValue, AdtParamUse::ByValue) => WalkCtx::ByValue,
    }
}

/// Analyzes one `blaze_body::BodyRef` to compute local [`ParamUse`] bitflags per generic
/// parameter and collect all transitive callee/drop edges.
///
/// Works directly over `BodyRef` (including overlay types via `BodyRef::ty` / `BodyRef::ty_list`)
/// with zero recursion and explicit `Alloc`.
pub fn analyze_body<'a>(
    item: ItemKey,
    param_count: u32,
    abi: Abi,
    body: BodyRef<'_>,
    tys: PTys<'_>,
    facts: &dyn AnalysisFacts,
    alloc: Alloc<'a>,
) -> Result<FnAnalysis<'a>, PolyError> {
    if param_count > MAX_GENERIC_PARAMS {
        return Err(PolyError::TooManyParams { count: param_count });
    }
    let mut local_use: AVec<'a, ParamUse> = Vec::with_capacity_in(param_count as usize, alloc);
    local_use.resize(param_count as usize, ParamUse::NONE);
    let mut call_edges: AVec<'a, CallEdge> = Vec::new_in(alloc);
    let mut edge_args: AVec<'a, PTy> = Vec::new_in(alloc);
    with alloc = alloc {
        let mut stack = Covariant::new(CapVec::new(), alloc);
        let mut proj_buf = Covariant::new(CapVec::new(), alloc);

        let mut cx = BodyWalkCx {
            body,
            tys,
            facts,
            local_use: local_use.as_mut_slice(),
            call_edges: &mut call_edges,
            edge_args: &mut edge_args,
            stack: &mut stack,
            proj_buf: &mut proj_buf,
        };

        // 1. Walk all locals (return place, arguments, bindings, temporaries).
        let arg_count = body.args();
        for l_idx in 0..body.locals() {
            let decl = body.local(Local(l_idx))?;
            let is_sig_local = l_idx <= arg_count;
            if is_sig_local && abi != Abi::Rust {
                // Non-Rust ABI (e.g. extern "C" AAPCS64 HFA) depends on concrete struct fields.
                cx.walk_ty(decl.ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::NON_RUST_ABI)?;
            } else {
                cx.walk_ty(decl.ty, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
            }
        }

        // 2. Walk all constants declared in the body.
        for c_idx in 0..body.consts() {
            let decl = body.konst(blaze_body::Const(c_idx))?;
            match decl.kind {
                ConstKind::Scalar { .. }
                | ConstKind::Bytes { .. }
                | ConstKind::CStr { .. }
                | ConstKind::StaticAddr(_) => {
                    cx.walk_ty(decl.ty, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                }
                ConstKind::Param(p_idx) => {
                    cx.mark_param(p_idx, ParamUse::CONST_PARAM)?;
                }
                ConstKind::Item { key: _, args } => {
                    // Generic const item (e.g. `<T as Trait>::CONST`): value depends on concrete args.
                    cx.walk_list(args, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::TRAIT_DISPATCH)?;
                }
                ConstKind::FnItem { key, args } => {
                    cx.record_edge(key, args, false)?;
                }
                ConstKind::Promoted(_) | ConstKind::Anon(_) => {
                    // CRITICAL SOUNDNESS GUARD: inline `const { ... }` blocks (e.g. core's
                    // `TypeId::of::<T>()` and `type_name::<T>()`) and promoted constants may mention
                    // ANY generic parameter of the enclosing item even when `decl.ty` does not!
                    cx.mark_all_params(ParamUse::UNANALYZED_CALLEE);
                }
            }
        }

        // 3. Walk all statements and terminators.
        for s_idx in 0..body.stmts() {
            let row = body.stmt(Stmt(s_idx))?;
            match row.kind {
                StmtKind::Assign { dest, value } => {
                    cx.visit_place(dest, PlaceUse::ByValue)?;
                    cx.visit_value(value)?;
                }
                StmtKind::StorageLive(_) | StmtKind::StorageDead(_) | StmtKind::Activate(_) => {}
                StmtKind::FakeRead(place) | StmtKind::Deinit(place) => {
                    cx.visit_place(place, PlaceUse::ProjOnly)?;
                }
                StmtKind::SetDiscriminant { place, .. } => {
                    let pty = cx.visit_place(place, PlaceUse::ProjOnly)?;
                    cx.walk_ty(pty, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                }
                StmtKind::Defer(_)
                | StmtKind::Goto(_)
                | StmtKind::Return
                | StmtKind::Unreachable
                | StmtKind::Resume
                | StmtKind::Terminate
                | StmtKind::Cancelled
                | StmtKind::Suspend { .. } => {}
                StmtKind::Assume(cond) => {
                    cx.visit_operand(cond)?;
                }
                StmtKind::Do { operand, dest, .. } => {
                    let eff_ty = cx.visit_operand(operand)?;
                    cx.walk_ty(eff_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::TRAIT_DISPATCH)?;
                    cx.visit_place(dest, PlaceUse::ByValue)?;
                }
                StmtKind::Switch { on, .. } => {
                    cx.visit_operand(on)?;
                }
                StmtKind::Call { callee, args, dest, .. } => {
                    cx.visit_callee(callee)?;
                    for op_idx in args.start..args.end {
                        let op = body.operand(op_idx)?;
                        cx.visit_operand(op)?;
                    }
                    if let Some(d) = dest {
                        cx.visit_place(d, PlaceUse::ByValue)?;
                    }
                }
                StmtKind::TailCall { callee, args } => {
                    cx.visit_callee(callee)?;
                    for op_idx in args.start..args.end {
                        let op = body.operand(op_idx)?;
                        cx.visit_operand(op)?;
                    }
                }
                StmtKind::Drop { place, .. } => {
                    let pty = cx.visit_place(place, PlaceUse::ProjOnly)?;
                    cx.walk_drop_ty(pty)?;
                }
                StmtKind::Assert { cond, msg, .. } => {
                    cx.visit_operand(cond)?;
                    for op_idx in msg.start..msg.end {
                        let op = body.operand(op_idx)?;
                        cx.visit_operand(op)?;
                    }
                }
                StmtKind::InlineAsm { .. } => {
                    // Inline asm templates/constraints can reference const params or specific registers.
                    cx.mark_all_params(ParamUse::UNANALYZED_CALLEE);
                }
            }
        }
    }

    Ok(FnAnalysis { item, param_count, local_use, call_edges, edge_args })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PlaceUse {
    /// Place value is loaded/stored by value.
    ByValue,
    /// Place is only projected (e.g. borrow, len, drop, discriminant).
    ProjOnly,
}

struct BodyWalkCx<'b, 'r, 'f, 's, 'e> {
    body: BodyRef<'b>,
    tys: PTys<'r>,
    facts: &'f dyn AnalysisFacts,
    local_use: &'s mut [ParamUse],
    call_edges: &'s mut AVec<'e, CallEdge>,
    edge_args: &'s mut AVec<'e, PTy>,
    stack: &'s mut CapVec<(PTy, WalkCtx)>,
    proj_buf: &'s mut CapVec<Proj>,
}

impl<'e> BodyWalkCx<'_, '_, '_, '_, 'e> {
    fn mark_param(&mut self, index: u32, flag: ParamUse) -> Result<(), PolyError> {
        let Some(slot) = self.local_use.get_mut(index as usize) else {
            return Err(PolyError::ParamOutOfRange { index, param_count: self.local_use.len() as u32 });
        };
        *slot |= flag;
        Ok(())
    }

    fn mark_all_params(&mut self, flag: ParamUse) {
        for slot in self.local_use.iter_mut() {
            *slot |= flag;
        }
    }

    fn record_edge(&mut self, callee: ItemKey, args: List, is_drop_edge: bool) -> Result<(), PolyError> {
        let list = self.body.ty_list(&self.tys, args)?;
        let start = self.edge_args.len() as u32;
        for arg in list.iter() {
            self.edge_args.push(arg);
        }
        let len = self.edge_args.len() as u32 - start;
        self.call_edges.push(CallEdge { callee, args_start: start, args_len: len, is_drop_edge });
        Ok(())
    }

    fn walk_list(
        &mut self,
        list: List,
        ctx: WalkCtx,
        layout_flag: ParamUse,
        concrete_flag: ParamUse,
    ) -> Result<(), PolyError> using alloc: Alloc<'_> {
        let items = self.body.ty_list(&self.tys, list)?;
        for t in items.iter() {
            self.walk_ty(t, ctx, layout_flag, concrete_flag)?;
        }
        Ok(())
    }

    fn walk_ty(
        &mut self,
        root: PTy,
        root_ctx: WalkCtx,
        layout_flag: ParamUse,
        concrete_flag: ParamUse,
    ) -> Result<(), PolyError> using alloc: Alloc<'_> {
        self.stack.clear();
        self.stack.push((root, root_ctx));
        let mut visited: usize = 0;
        while let Some((ty, ctx)) = self.stack.pop() {
            visited += 1;
            if visited > MAX_TYPE_WALK_NODES {
                return Err(PolyError::TypeWalkCap { cap: MAX_TYPE_WALK_NODES });
            }
            let node = self.body.ty(&self.tys, ty)?;
            match node {
                PNode::Bool
                | PNode::Char
                | PNode::Int(_)
                | PNode::Uint(_)
                | PNode::Float(_)
                | PNode::Str
                | PNode::Never
                | PNode::Foreign(_) => {}
                PNode::Param(i) => {
                    let flag = ctx.to_param_use(layout_flag, concrete_flag);
                    self.mark_param(i, flag)?;
                }
                PNode::ConstParam(i) => {
                    if ctx != WalkCtx::Phantom {
                        self.mark_param(i, ParamUse::CONST_PARAM)?;
                    }
                }
                PNode::Ref(_, inner) | PNode::OutRef(inner) | PNode::Ptr(_, inner) => {
                    let next_ctx = match ctx {
                        WalkCtx::Phantom => WalkCtx::Phantom,
                        WalkCtx::Concrete => WalkCtx::Concrete,
                        WalkCtx::BehindThinPtr | WalkCtx::ByValue => WalkCtx::BehindThinPtr,
                    };
                    let inner_node = self.body.ty(&self.tys, inner)?;
                    if let PNode::Slice(elem) = inner_node {
                        self.stack.push((elem, next_ctx));
                    } else {
                        self.stack.push((inner, next_ctx));
                    }
                }
                PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) => {
                    let items = self.body.ty_list(&self.tys, l)?;
                    for child in items.iter() {
                        self.stack.push((child, ctx));
                    }
                }
                PNode::Array(elem, len) => {
                    self.stack.push((elem, ctx));
                    let len_ctx = if ctx == WalkCtx::Phantom { WalkCtx::Phantom } else { WalkCtx::Concrete };
                    self.stack.push((len, len_ctx));
                }
                PNode::Slice(elem) => self.stack.push((elem, ctx)),
                PNode::Pat(base, ranges) => {
                    self.stack.push((base, ctx));
                    let items = self.body.ty_list(&self.tys, ranges)?;
                    for r in items.iter() {
                        self.stack.push((r, WalkCtx::Concrete));
                    }
                }
                PNode::ConstValue { ty: cty, .. } => {
                    let c_ctx = if ctx == WalkCtx::Phantom { WalkCtx::Phantom } else { WalkCtx::Concrete };
                    self.stack.push((cty, c_ctx));
                }
                PNode::FnPtr(l, header) => {
                    let items = self.body.ty_list(&self.tys, l)?;
                    let next_ctx = if ctx == WalkCtx::Phantom {
                        WalkCtx::Phantom
                    } else if ctx == WalkCtx::Concrete || header.abi != Abi::Rust || header.c_variadic {
                        WalkCtx::Concrete
                    } else {
                        WalkCtx::ByValue
                    };
                    for child in items.iter() {
                        self.stack.push((child, next_ctx));
                    }
                }
                PNode::Adt(k, l) => {
                    let args = self.body.ty_list(&self.tys, l)?;
                    if ctx == WalkCtx::Phantom {
                        for arg in args.iter() {
                            self.stack.push((arg, WalkCtx::Phantom));
                        }
                    } else if ctx == WalkCtx::Concrete {
                        for arg in args.iter() {
                            self.stack.push((arg, WalkCtx::Concrete));
                        }
                    } else if self.facts.phantom_data() == Some(k) {
                        for arg in args.iter() {
                            self.stack.push((arg, WalkCtx::Phantom));
                        }
                    } else if self.facts.non_null() == Some(k) {
                        for arg in args.iter() {
                            self.stack.push((arg, WalkCtx::BehindThinPtr));
                        }
                    } else if let Some((param_uses, _has_drop)) = self.facts.adt_summary(k) {
                        if param_uses.len() == args.len() {
                            for (i, arg) in args.iter().enumerate() {
                                self.stack.push((arg, combine_adt_ctx(ctx, param_uses[i])));
                            }
                        } else {
                            for arg in args.iter() {
                                self.stack.push((arg, WalkCtx::Concrete));
                            }
                        }
                    } else {
                        for arg in args.iter() {
                            self.stack.push((arg, WalkCtx::Concrete));
                        }
                    }
                }
                PNode::FnDef(k, l) => {
                    if ctx == WalkCtx::Phantom {
                        let items = self.body.ty_list(&self.tys, l)?;
                        for child in items.iter() {
                            self.stack.push((child, WalkCtx::Phantom));
                        }
                    } else if ctx == WalkCtx::Concrete {
                        let items = self.body.ty_list(&self.tys, l)?;
                        for child in items.iter() {
                            self.stack.push((child, WalkCtx::Concrete));
                        }
                    } else {
                        self.record_edge(k, l, false)?;
                    }
                }
                PNode::Alias { args: l, .. } | PNode::Opaque(_, l) | PNode::Dynamic(l) | PNode::ExTrait(_, l) => {
                    let items = self.body.ty_list(&self.tys, l)?;
                    for child in items.iter() {
                        self.stack.push((child, WalkCtx::Concrete));
                    }
                    // Also tag trait-dispatch specifically on params under aliases/dyn.
                    let _ = concrete_flag;
                }
                PNode::Closure { args: l, .. } | PNode::Coroutine { args: l, .. } => {
                    let items = self.body.ty_list(&self.tys, l)?;
                    for child in items.iter() {
                        self.stack.push((child, WalkCtx::Concrete));
                    }
                }
                PNode::ExProj { args, term, .. } => {
                    let items = self.body.ty_list(&self.tys, args)?;
                    for child in items.iter() {
                        self.stack.push((child, WalkCtx::Concrete));
                    }
                    self.stack.push((term, WalkCtx::Concrete));
                }
                PNode::Future(_, a, b) => {
                    self.stack.push((a, WalkCtx::Concrete));
                    self.stack.push((b, WalkCtx::Concrete));
                }
                PNode::ExAuto(_) | PNode::Infer | PNode::Error => {}
            }
        }
        Ok(())
    }

    /// Walks a type that is being dropped (`StmtKind::Drop { place }`), accurately tracking:
    /// - references/raw pointers/fn pointers/primitives: no drop glue;
    /// - `PhantomData` / `ManuallyDrop`: no drop glue;
    /// - `Param(i)`: sets `ParamUse::DROP_GLUE` (canonicalizable iff `!arg.needs_drop`);
    /// - ADTs with `has_drop_impl`: records a drop call edge to `<Adt as Drop>::drop` (or forces
    ///   `Concrete` if unknown);
    /// - ADTs without `has_drop_impl`: drops only `ByValue` params (e.g. `Option<T>` drops `T`,
    ///   `NonNull<T>` does not).
    fn walk_drop_ty(&mut self, root: PTy) -> Result<(), PolyError> using alloc: Alloc<'_> {
        self.stack.clear();
        self.stack.push((root, WalkCtx::ByValue));
        let mut visited: usize = 0;
        while let Some((ty, ctx)) = self.stack.pop() {
            visited += 1;
            if visited > MAX_TYPE_WALK_NODES {
                return Err(PolyError::TypeWalkCap { cap: MAX_TYPE_WALK_NODES });
            }
            let node = self.body.ty(&self.tys, ty)?;
            match node {
                // Dropping a primitive or extern type is a no-op.
                PNode::Bool
                | PNode::Char
                | PNode::Int(_)
                | PNode::Uint(_)
                | PNode::Float(_)
                | PNode::Str
                | PNode::Never
                | PNode::Foreign(_)
                | PNode::ExAuto(_) => {}
                // Dropping `&T` / `*const T` by value is a no-op, but when `ctx == WalkCtx::Concrete`
                // (e.g. a custom `Drop` impl on `Weak<T, &A>`), the pointee type is part of the
                // `Drop` impl's trait resolution and MUST stay concrete!
                PNode::Ref(_, inner) | PNode::OutRef(inner) | PNode::Ptr(_, inner) => {
                    if ctx == WalkCtx::Concrete {
                        self.stack.push((inner, WalkCtx::Concrete));
                    }
                }
                PNode::FnDef(_, l) | PNode::FnPtr(l, _) | PNode::Union(l) => {
                    if ctx == WalkCtx::Concrete {
                        let items = self.body.ty_list(&self.tys, l)?;
                        for child in items.iter() {
                            self.stack.push((child, WalkCtx::Concrete));
                        }
                    }
                }
                PNode::ConstValue { ty: cty, .. } => {
                    if ctx == WalkCtx::Concrete {
                        self.stack.push((cty, WalkCtx::Concrete));
                    }
                }
                PNode::Param(i) => {
                    let flag = if ctx == WalkCtx::Concrete {
                        ParamUse::UNANALYZED_CALLEE | ParamUse::DROP_GLUE
                    } else {
                        ParamUse::DROP_GLUE
                    };
                    self.mark_param(i, flag)?;
                }
                PNode::ConstParam(i) => {
                    self.mark_param(i, ParamUse::CONST_PARAM)?;
                }
                PNode::Tuple(l) | PNode::Record(_, l) => {
                    let items = self.body.ty_list(&self.tys, l)?;
                    for child in items.iter() {
                        self.stack.push((child, ctx));
                    }
                }
                PNode::Array(elem, len) => {
                    if ctx == WalkCtx::Concrete {
                        self.stack.push((elem, WalkCtx::Concrete));
                        self.stack.push((len, WalkCtx::Concrete));
                    } else {
                        // `[T; 0]` has no drop, but if `len` is a `ConstParam` it depends on `N`.
                        match self.body.ty(&self.tys, len)? {
                            PNode::ConstValue { bits: 0, .. } => {}
                            PNode::ConstParam(n) => {
                                self.mark_param(n, ParamUse::CONST_PARAM)?;
                                self.stack.push((elem, ctx));
                            }
                            _ => self.stack.push((elem, ctx)),
                        }
                    }
                }
                PNode::Slice(elem) => self.stack.push((elem, ctx)),
                PNode::Pat(elem, ranges) => {
                    self.stack.push((elem, ctx));
                    if ctx == WalkCtx::Concrete {
                        let items = self.body.ty_list(&self.tys, ranges)?;
                        for r in items.iter() {
                            self.stack.push((r, WalkCtx::Concrete));
                        }
                    }
                }
                PNode::Adt(k, l) => {
                    let args = self.body.ty_list(&self.tys, l)?;
                    if ctx == WalkCtx::Concrete {
                        for arg in args.iter() {
                            self.stack.push((arg, WalkCtx::Concrete));
                        }
                        continue;
                    }
                    if self.facts.phantom_data() == Some(k)
                        || self.facts.manually_drop() == Some(k)
                        || self.facts.non_null() == Some(k)
                    {
                        continue;
                    }
                    if let Some((param_uses, has_drop_impl)) = self.facts.adt_summary(k) {
                        if has_drop_impl {
                            if let Some(drop_fn) = self.facts.adt_drop_fn(k) {
                                // Copy args into a small stack/heap slice via edge_args directly.
                                let start = self.edge_args.len() as u32;
                                for arg in args.iter() {
                                    self.edge_args.push(arg);
                                }
                                let len = self.edge_args.len() as u32 - start;
                                self.call_edges.push(CallEdge {
                                    callee: drop_fn,
                                    args_start: start,
                                    args_len: len,
                                    is_drop_edge: true,
                                });
                            } else {
                                // Custom Drop impl with unknown body: conservatively concrete.
                                for arg in args.iter() {
                                    self.stack.push((arg, WalkCtx::Concrete));
                                }
                            }
                        }
                        // Structural field drops still execute after custom `Drop::drop`!
                        if param_uses.len() == args.len() {
                            for (i, arg) in args.iter().enumerate() {
                                match param_uses[i] {
                                    AdtParamUse::Unused | AdtParamUse::OpaquePtr => {}
                                    AdtParamUse::ByValue => self.stack.push((arg, ctx)),
                                    AdtParamUse::Concrete => self.stack.push((arg, WalkCtx::Concrete)),
                                }
                            }
                        } else {
                            for arg in args.iter() {
                                self.stack.push((arg, WalkCtx::Concrete));
                            }
                        }
                    } else {
                        // Unknown ADT: might have custom Drop impl or structural drop.
                        for arg in args.iter() {
                            self.stack.push((arg, WalkCtx::Concrete));
                        }
                    }
                }
                PNode::Dynamic(l)
                | PNode::ExTrait(_, l)
                | PNode::Alias { args: l, .. }
                | PNode::Opaque(_, l)
                | PNode::Closure { args: l, .. }
                | PNode::Coroutine { args: l, .. } => {
                    let items = self.body.ty_list(&self.tys, l)?;
                    for child in items.iter() {
                        self.stack.push((child, WalkCtx::Concrete));
                    }
                }
                PNode::ExProj { args, term, .. } => {
                    let items = self.body.ty_list(&self.tys, args)?;
                    for child in items.iter() {
                        self.stack.push((child, WalkCtx::Concrete));
                    }
                    self.stack.push((term, WalkCtx::Concrete));
                }
                PNode::Future(_, a, b) => {
                    self.stack.push((a, WalkCtx::Concrete));
                    self.stack.push((b, WalkCtx::Concrete));
                }
                PNode::Infer | PNode::Error => {}
            }
        }
        Ok(())
    }

    /// Resolves `place`'s projection chain, records any layout/stride usage caused by projections
    /// (such as `Proj::Index`, `Proj::Field`, `Proj::Downcast`) and by-value access, and returns
    /// the resulting `PTy` of `place`.
    fn visit_place(&mut self, place: Place, mode: PlaceUse) -> Result<PTy, PolyError> using alloc: Alloc<'_> {
        self.proj_buf.clear();
        let mut cur = place;
        let mut depth: u32 = 0;
        let base_local = loop {
            let row = self.body.place(cur)?;
            match (row.parent, row.proj) {
                (Some(parent), Some(proj)) => {
                    depth += 1;
                    if depth > MAX_PLACE_DEPTH {
                        return Err(PolyError::PlaceDepthCap { cap: MAX_PLACE_DEPTH });
                    }
                    self.proj_buf.push(proj);
                    cur = parent;
                }
                _ => break row.local,
            }
        };

        let mut ty = self.body.local(base_local)?.ty;
        // Walk projections from outermost (base local) to innermost.
        let proj_count = self.proj_buf.len();
        for idx in (0..proj_count).rev() {
            let proj = self.proj_buf[idx];
            match proj {
                Proj::Field { ty: field_ty, .. } => {
                    // Computing field offset depends on the enclosing aggregate's layout.
                    self.walk_ty(ty, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                    ty = field_ty;
                }
                Proj::Downcast(_) => {
                    // Downcasting an enum depends on the enum's layout & niche.
                    self.walk_ty(ty, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                }
                Proj::Deref => {
                    ty = match self.body.ty(&self.tys, ty)? {
                        PNode::Ref(_, inner) | PNode::Ptr(_, inner) => inner,
                        _ => {
                            self.walk_ty(ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                            ty
                        }
                    };
                }
                Proj::DerefBox => {
                    ty = match self.body.ty(&self.tys, ty)? {
                        PNode::Adt(_, args) => {
                            let list = self.body.ty_list(&self.tys, args)?;
                            if let Some(inner) = list.get(0) {
                                inner
                            } else {
                                ty
                            }
                        }
                        PNode::Ref(_, inner) | PNode::Ptr(_, inner) => inner,
                        _ => {
                            self.walk_ty(ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                            ty
                        }
                    };
                }
                Proj::Index(_) | Proj::ConstIndex { .. } | Proj::Subslice { .. } => {
                    // Indexing/subslicing multiplies by `size_of::<elem>()`.
                    let elem = match self.body.ty(&self.tys, ty)? {
                        PNode::Slice(e) | PNode::Array(e, _) => e,
                        _ => {
                            self.walk_ty(ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                            ty
                        }
                    };
                    self.walk_ty(elem, WalkCtx::ByValue, ParamUse::SIZE_ALIGN, ParamUse::UNANALYZED_CALLEE)?;
                    if !matches!(proj, Proj::Subslice { .. }) {
                        ty = elem;
                    }
                }
            }
        }

        if mode == PlaceUse::ByValue {
            self.walk_ty(ty, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
        }
        Ok(ty)
    }

    fn visit_operand(&mut self, op: Operand) -> Result<PTy, PolyError> using alloc: Alloc<'_> {
        match op {
            Operand::Copy(p) | Operand::Move(p) => self.visit_place(p, PlaceUse::ByValue),
            Operand::Const(c) => Ok(self.body.konst(c)?.ty),
        }
    }

    fn visit_value(&mut self, value: Value) -> Result<(), PolyError> using alloc: Alloc<'_> {
        match value {
            Value::Use(op) => {
                let _ = self.visit_operand(op)?;
            }
            Value::Borrow { place, .. } | Value::RawAddr { place, .. } => {
                // Reborrowing `*p` produces a pointer without loading the pointee by value.
                let pty = self.visit_place(place, PlaceUse::ProjOnly)?;
                self.walk_ty(pty, WalkCtx::BehindThinPtr, ParamUse::OPAQUE_PTR, ParamUse::UNANALYZED_CALLEE)?;
            }
            Value::Binary { op, lhs, rhs } | Value::CheckedBinary { op, lhs, rhs } => {
                let lhs_ty = self.visit_operand(lhs)?;
                let _ = self.visit_operand(rhs)?;
                match op {
                    BinOp::Offset => {
                        // Pointer offset adds `delta * size_of::<pointee>()`.
                        if let PNode::Ptr(_, pointee) | PNode::Ref(_, pointee) = self.body.ty(&self.tys, lhs_ty)? {
                            self.walk_ty(pointee, WalkCtx::ByValue, ParamUse::SIZE_ALIGN, ParamUse::UNANALYZED_CALLEE)?;
                        } else {
                            self.walk_ty(lhs_ty, WalkCtx::Concrete, ParamUse::SIZE_ALIGN, ParamUse::VALUE_OP)?;
                        }
                    }
                    // Pointer equality/ordering on thin pointers compares addresses only.
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        match self.body.ty(&self.tys, lhs_ty)? {
                            PNode::Ptr(_, pointee) | PNode::Ref(_, pointee) => {
                                self.walk_ty(pointee, WalkCtx::BehindThinPtr, ParamUse::OPAQUE_PTR, ParamUse::VALUE_OP)?;
                            }
                            _ => {
                                self.walk_ty(lhs_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::VALUE_OP)?;
                            }
                        }
                    }
                    BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::Div
                    | BinOp::Rem
                    | BinOp::BitXor
                    | BinOp::BitAnd
                    | BinOp::BitOr
                    | BinOp::Shl
                    | BinOp::Shr
                    | BinOp::Cmp => {
                        self.walk_ty(lhs_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::VALUE_OP)?;
                    }
                }
            }
            Value::Unary { op, operand } => {
                let op_ty = self.visit_operand(operand)?;
                match op {
                    UnOp::PtrMetadata => {
                        self.walk_ty(op_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNSIZED_META)?;
                    }
                    UnOp::Not | UnOp::Neg => {
                        self.walk_ty(op_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::VALUE_OP)?;
                    }
                }
            }
            Value::Cast { kind, operand, ty: target_ty } => {
                let src_ty = self.visit_operand(operand)?;
                match kind {
                    CastKind::PtrToPtr
                    | CastKind::MutToConstPointer
                    | CastKind::ExposeAddr
                    | CastKind::FromExposedAddr
                    | CastKind::FnPtrToPtr
                    | CastKind::UnsafeFnPointer
                    | CastKind::ArrayToPointer => {
                        self.walk_ty(src_ty, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                        self.walk_ty(target_ty, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                    }
                    CastKind::Unsize => {
                        // Unsizing `&T -> &dyn Tr` builds a vtable for concrete `T`;
                        // `&[T; N] -> &[T]` embeds `N`.
                        self.walk_ty(src_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNSIZED_META)?;
                        self.walk_ty(target_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNSIZED_META)?;
                    }
                    CastKind::ReifyFnPointer => {
                        // Reifying a `FnDef` exports its concrete address; record as callee edge
                        // (or concrete if not a direct FnDef).
                        if let PNode::FnDef(k, args) = self.body.ty(&self.tys, src_ty)? {
                            self.record_edge(k, args, false)?;
                        } else {
                            self.walk_ty(src_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                        }
                        self.walk_ty(target_ty, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                    }
                    CastKind::ClosureFnPointer => {
                        self.walk_ty(src_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                        self.walk_ty(target_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                    }
                    CastKind::Transmute => {
                        self.walk_ty(src_ty, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                        self.walk_ty(target_ty, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                    }
                    CastKind::IntToInt | CastKind::IntToFloat | CastKind::FloatToInt | CastKind::FloatToFloat => {
                        self.walk_ty(src_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::VALUE_OP)?;
                        self.walk_ty(target_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::VALUE_OP)?;
                    }
                }
            }
            Value::Aggregate { kind: _, ty, operands } => {
                self.walk_ty(ty, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                for op_idx in operands.start..operands.end {
                    let op = self.body.operand(op_idx)?;
                    let _ = self.visit_operand(op)?;
                }
            }
            Value::Repeat { operand, count } => {
                let _ = self.visit_operand(operand)?;
                let cdecl = self.body.konst(count)?;
                if let ConstKind::Param(p) = cdecl.kind {
                    self.mark_param(p, ParamUse::CONST_PARAM)?;
                }
            }
            Value::Len(place) => {
                let pty = self.visit_place(place, PlaceUse::ProjOnly)?;
                match self.body.ty(&self.tys, pty)? {
                    PNode::Slice(elem) => {
                        // Reading the length word of `&[T]` never inspects `T`'s layout!
                        self.walk_ty(elem, WalkCtx::BehindThinPtr, ParamUse::OPAQUE_PTR, ParamUse::UNANALYZED_CALLEE)?;
                    }
                    PNode::Array(elem, len) => {
                        // Reading `[T; N].len()` reads `N` (const param -> concrete) but not `T`'s layout.
                        self.walk_ty(elem, WalkCtx::BehindThinPtr, ParamUse::OPAQUE_PTR, ParamUse::UNANALYZED_CALLEE)?;
                        self.walk_ty(len, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::CONST_PARAM)?;
                    }
                    _ => {
                        self.walk_ty(pty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                    }
                }
            }
            Value::Discriminant(place) => {
                let pty = self.visit_place(place, PlaceUse::ProjOnly)?;
                self.walk_ty(pty, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
            }
            Value::SizeOf(ty) | Value::AlignOf(ty) => {
                self.walk_ty(ty, WalkCtx::ByValue, ParamUse::SIZE_ALIGN, ParamUse::UNANALYZED_CALLEE)?;
            }
            Value::OffsetOf { ty, .. } => {
                self.walk_ty(ty, WalkCtx::Concrete, ParamUse::SIZE_ALIGN, ParamUse::VALUE_OP)?;
            }
            Value::FormatArgs { args, .. } => {
                for op_idx in args.start..args.end {
                    let op = self.body.operand(op_idx)?;
                    let op_ty = self.visit_operand(op)?;
                    self.walk_ty(op_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::TRAIT_DISPATCH)?;
                }
            }
            Value::ThreadLocalAddr(_) => {}
        }
        Ok(())
    }

    fn visit_callee(&mut self, callee_id: blaze_body::CalleeId) -> Result<(), PolyError> using alloc: Alloc<'_> {
        match self.body.callee(callee_id)? {
            Callee::FnItem { key, args } => {
                self.record_edge(key, args, false)?;
            }
            Callee::Method { key: _, args } => {
                // Trait method dispatch: impl selection depends on concrete Self and trait args!
                self.walk_list(args, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::TRAIT_DISPATCH)?;
            }
            Callee::Value(op) => {
                let fn_ty = self.visit_operand(op)?;
                // Indirect call through fn pointer or closure: callee body is opaque here.
                self.walk_ty(fn_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
            }
            Callee::Intrinsic { key, args } => match self.facts.intrinsic_which(key) {
                Some(which) => match IntrinsicClass::of(which) {
                    IntrinsicClass::NoTypeDependence => {
                        self.walk_list(args, WalkCtx::Phantom, ParamUse::PHANTOM, ParamUse::VALUE_OP)?;
                    }
                    IntrinsicClass::OpaquePtr => {
                        self.walk_list(args, WalkCtx::BehindThinPtr, ParamUse::OPAQUE_PTR, ParamUse::UNANALYZED_CALLEE)?;
                    }
                    IntrinsicClass::LayoutOnly => {
                        let layout_flag = match which {
                            Which::NeedsDrop => ParamUse::DROP_GLUE | ParamUse::SIZE_ALIGN,
                            Which::SizeOf | Which::AlignOf | Which::SizeOfVal | Which::AlignOfVal => {
                                ParamUse::SIZE_ALIGN
                            }
                            _ => ParamUse::SIZE_ALIGN | ParamUse::BY_VALUE,
                        };
                        self.walk_list(args, WalkCtx::ByValue, layout_flag, ParamUse::UNANALYZED_CALLEE)?;
                    }
                    IntrinsicClass::Reflection => {
                        self.walk_list(args, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::REFLECTION)?;
                    }
                    IntrinsicClass::ValueOp => {
                        self.walk_list(args, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::VALUE_OP)?;
                    }
                    IntrinsicClass::UnsizedMeta => {
                        self.walk_list(args, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNSIZED_META)?;
                    }
                },
                None => {
                    // Unknown intrinsic: conservatively concrete.
                    self.walk_list(args, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                }
            },
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Transitive Call-Graph Fixed-Point Propagation
// ---------------------------------------------------------------------------

/// Flat CSR result of [`propagate_call_graph`]: final transitive [`ParamUse`] per function.
pub struct PropagatedUsage<'a> {
    /// Sorted by `ItemKey`: `(item, start, len)`.
    index: Covariant<'a, CapVec<(ItemKey, u32, u32)>>,
    /// Per-input-function slice range `(start, len)` in `usage`, matching the `analyses` slice order.
    by_order: Covariant<'a, CapVec<(u32, u32)>>,
    /// Flat array of converged [`ParamUse`] values.
    usage: Covariant<'a, CapVec<ParamUse>>,
    /// Iterations taken to reach fixpoint.
    pub iterations: u32,
}

impl<'a> PropagatedUsage<'a> {
    /// Final [`ParamUse`] slice for function `fn_idx` (same index as `analyses[fn_idx]`).
    #[inline]
    pub fn get_index(&self, fn_idx: usize) -> &[ParamUse] {
        let (start, len) = self.by_order[fn_idx];
        &self.usage[start as usize..(start + len) as usize]
    }

    /// Final [`ParamUse`] slice for function `item` in `O(log N)`.
    #[inline]
    pub fn get(&self, item: ItemKey) -> Option<&[ParamUse]> {
        let pos = self.index.binary_search_by_key(&item, |row| row.0).ok()?;
        let (_, start, len) = self.index[pos];
        Some(&self.usage[start as usize..(start + len) as usize])
    }
}

/// Runs monotone fixed-point propagation of [`ParamUse`] across a call graph of analyzed
/// functions.
///
/// Soundness invariant: canonicalizing `F<A>` and `F<B>` to `F<Canon>` is ONLY sound if every
/// callee `G` called by `F` also canonicalizes its corresponding generic arguments compatibly.
/// - If `G` is not present in `analyses` (external / unanalyzed callee), every parameter appearing
///   in `G`'s generic arguments is marked [`ParamUse::UNANALYZED_CALLEE`] (`Concrete`).
/// - If `G` uses its parameter `j` at [`CanonLevel::LayoutOnly`] and `F` passes an ADT `S<T>`
///   where `S` has a custom `Drop` impl (`has_drop_impl == true`), `G<S<T>>` will not canonicalize
///   `S<T>` (since `needs_drop(S<T>) == true`), so `T` in `F` is promoted to `Concrete`!
/// - Handles mutual recursion (`A -> B -> A`) cleanly and terminates within [`MAX_FIXED_POINT_ITERS`].
pub fn propagate_call_graph<'a, 't>(
    analyses: &[FnAnalysis<'_>],
    tys_of: &dyn Fn(usize) -> PTys<'t>,
    facts: &dyn AnalysisFacts,
    alloc: Alloc<'a>,
) -> Result<PropagatedUsage<'a>, PolyError> {
    let mut total_params: usize = 0;
    for a in analyses {
        total_params += a.local_use.len();
    }
    with alloc = alloc {
        let mut usage = Covariant::new(CapVec::with_capacity(total_params), alloc);
        let mut by_order = Covariant::new(CapVec::with_capacity(analyses.len()), alloc);
        let mut index = Covariant::new(CapVec::with_capacity(analyses.len()), alloc);

        for a in analyses {
            let start = usage.len() as u32;
            let len = a.local_use.len() as u32;
            usage.extend_from_slice(a.local_use.as_slice());
            by_order.push((start, len));
            index.push((a.item, start, len));
        }
        index.sort_unstable_by_key(|row| row.0);

        let mut stack = Covariant::new(CapVec::new(), alloc);
        let mut next_caller = Covariant::new(CapVec::new(), alloc);

        for iter in 0..MAX_FIXED_POINT_ITERS {
            let mut changed = false;
            for (caller_idx, caller) in analyses.iter().enumerate() {
                if caller.call_edges.is_empty() {
                    continue;
                }
                let (c_start, c_len) = by_order[caller_idx];
                let c_start = c_start as usize;
                let c_len = c_len as usize;
                next_caller.clear();
                next_caller.extend_from_slice(&usage[c_start..c_start + c_len]);
                let caller_tys = tys_of(caller_idx);

                for edge in caller.call_edges.iter() {
                    let edge_args = caller.edge_arg_slice(edge);
                    let callee_slice = index
                        .binary_search_by_key(&edge.callee, |row| row.0)
                        .ok()
                        .map(|pos| {
                            let (_, s, l) = index[pos];
                            &usage[s as usize..(s + l) as usize]
                        });

                    match callee_slice {
                        None => {
                            // External / unanalyzed callee: every param in its args must stay Concrete.
                            for &arg_ty in edge_args {
                                propagate_arg_ty(
                                    arg_ty,
                                    WalkCtx::Concrete,
                                    false,
                                    ParamUse::BY_VALUE,
                                    ParamUse::UNANALYZED_CALLEE,
                                    caller_tys,
                                    facts,
                                    &mut next_caller,
                                    &mut stack,
                                )?;
                            }
                        }
                        Some(callee_uses) => {
                            if callee_uses.len() != edge_args.len() {
                                for &arg_ty in edge_args {
                                    propagate_arg_ty(
                                        arg_ty,
                                        WalkCtx::Concrete,
                                        false,
                                        ParamUse::BY_VALUE,
                                        ParamUse::UNANALYZED_CALLEE,
                                        caller_tys,
                                        facts,
                                        &mut next_caller,
                                        &mut stack,
                                    )?;
                                }
                                continue;
                            }
                            for (&arg_ty, &callee_u) in edge_args.iter().zip(callee_uses.iter()) {
                                match callee_u.level() {
                                    CanonLevel::Unused => {
                                        // Callee ignores this arg (e.g. PhantomData): does not escalate caller.
                                    }
                                    CanonLevel::OpaquePtr => {
                                        propagate_arg_ty(
                                            arg_ty,
                                            WalkCtx::BehindThinPtr,
                                            false,
                                            ParamUse::OPAQUE_PTR,
                                            ParamUse::UNANALYZED_CALLEE,
                                            caller_tys,
                                            facts,
                                            &mut next_caller,
                                            &mut stack,
                                        )?;
                                    }
                                    CanonLevel::LayoutOnly => {
                                        // Callee requires `!needs_drop(arg_ty)` to canonicalize.
                                        // Therefore any ADT with `has_drop_impl == true` inside `arg_ty`
                                        // (outside pointers) will keep the callee concrete -> promote
                                        // its params to Concrete!
                                        let layout_bits =
                                            ParamUse::from_bits(callee_u.bits() & ParamUse::LAYOUT_MASK.bits());
                                        propagate_arg_ty(
                                            arg_ty,
                                            WalkCtx::ByValue,
                                            true,
                                            if layout_bits.is_empty() { ParamUse::BY_VALUE } else { layout_bits },
                                            ParamUse::UNANALYZED_CALLEE,
                                            caller_tys,
                                            facts,
                                            &mut next_caller,
                                            &mut stack,
                                        )?;
                                    }
                                    CanonLevel::WitnessRef | CanonLevel::WitnessByVal | CanonLevel::Concrete => {
                                        let concrete_bits =
                                            ParamUse::from_bits(callee_u.bits() & ParamUse::CONCRETE_MASK.bits());
                                        let flag = if concrete_bits.is_empty() {
                                            ParamUse::UNANALYZED_CALLEE
                                        } else {
                                            concrete_bits
                                        };
                                        propagate_arg_ty(
                                            arg_ty,
                                            WalkCtx::Concrete,
                                            false,
                                            ParamUse::BY_VALUE,
                                            flag,
                                            caller_tys,
                                            facts,
                                            &mut next_caller,
                                            &mut stack,
                                        )?;
                                    }
                                }
                            }
                        }
                    }
                }

                for i in 0..c_len {
                    if usage[c_start + i].join_assign(next_caller[i]) {
                        changed = true;
                    }
                }
            }
            if !changed {
                return Ok(PropagatedUsage { index, by_order, usage, iterations: iter + 1 });
            }
        }
        Err(PolyError::IterationCap { cap: MAX_FIXED_POINT_ITERS })
    }
}

#[allow(clippy::too_many_arguments)]
fn propagate_arg_ty(
    root: PTy,
    root_ctx: WalkCtx,
    check_drop_adts: bool,
    layout_flag: ParamUse,
    concrete_flag: ParamUse,
    tys: PTys<'_>,
    facts: &dyn AnalysisFacts,
    out: &mut [ParamUse],
    stack: &mut CapVec<(PTy, WalkCtx, bool)>,
) -> Result<(), PolyError> using alloc: Alloc<'_> {
    stack.clear();
    stack.push((root, root_ctx, check_drop_adts));
    let mut visited: usize = 0;
    while let Some((ty, ctx, check_drop)) = stack.pop() {
        visited += 1;
        if visited > MAX_TYPE_WALK_NODES {
            return Err(PolyError::TypeWalkCap { cap: MAX_TYPE_WALK_NODES });
        }
        let node = tys.node(ty).map_err(|_| PolyError::Ty(TyError::NotInRecord(ty)))?;
        match node {
            PNode::Bool
            | PNode::Char
            | PNode::Int(_)
            | PNode::Uint(_)
            | PNode::Float(_)
            | PNode::Str
            | PNode::Never
            | PNode::Foreign(_) => {}
            PNode::Param(i) => {
                let Some(slot) = out.get_mut(i as usize) else {
                    return Err(PolyError::ParamOutOfRange { index: i, param_count: out.len() as u32 });
                };
                slot.join_assign(ctx.to_param_use(layout_flag, concrete_flag));
            }
            PNode::ConstParam(i) => {
                if ctx != WalkCtx::Phantom {
                    let Some(slot) = out.get_mut(i as usize) else {
                        return Err(PolyError::ParamOutOfRange { index: i, param_count: out.len() as u32 });
                    };
                    slot.join_assign(ParamUse::CONST_PARAM);
                }
            }
            PNode::Ref(_, inner) | PNode::OutRef(inner) | PNode::Ptr(_, inner) => {
                // Behind a reference/pointer, `needs_drop(&T)` is always `false`.
                let next_ctx = match ctx {
                    WalkCtx::Phantom => WalkCtx::Phantom,
                    WalkCtx::Concrete => WalkCtx::Concrete,
                    WalkCtx::BehindThinPtr | WalkCtx::ByValue => WalkCtx::BehindThinPtr,
                };
                let inner_node = tys.node(inner).map_err(|_| PolyError::Ty(TyError::NotInRecord(inner)))?;
                if let PNode::Slice(elem) = inner_node {
                    stack.push((elem, next_ctx, false));
                } else {
                    stack.push((inner, next_ctx, false));
                }
            }
            PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) => {
                let items = tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                let child_drop = check_drop && !matches!(node, PNode::Union(_));
                for &child in items {
                    stack.push((child, ctx, child_drop));
                }
            }
            PNode::Array(elem, len) => {
                stack.push((elem, ctx, check_drop));
                let len_ctx = if ctx == WalkCtx::Phantom { WalkCtx::Phantom } else { WalkCtx::Concrete };
                stack.push((len, len_ctx, false));
            }
            PNode::Slice(elem) => stack.push((elem, ctx, check_drop)),
            PNode::Pat(base, ranges) => {
                stack.push((base, ctx, check_drop));
                let items = tys.list(ranges).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(ranges)))?;
                for &r in items {
                    stack.push((r, WalkCtx::Concrete, false));
                }
            }
            PNode::ConstValue { ty: cty, .. } => {
                let c_ctx = if ctx == WalkCtx::Phantom { WalkCtx::Phantom } else { WalkCtx::Concrete };
                stack.push((cty, c_ctx, false));
            }
            PNode::FnPtr(l, header) => {
                let items = tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                let next_ctx = if ctx == WalkCtx::Phantom {
                    WalkCtx::Phantom
                } else if ctx == WalkCtx::Concrete || header.abi != Abi::Rust || header.c_variadic {
                    WalkCtx::Concrete
                } else {
                    WalkCtx::ByValue
                };
                for &child in items {
                    stack.push((child, next_ctx, false));
                }
            }
            PNode::Adt(k, l) => {
                let args = tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                if ctx == WalkCtx::Phantom {
                    for &arg in args {
                        stack.push((arg, WalkCtx::Phantom, false));
                    }
                } else if ctx == WalkCtx::Concrete {
                    for &arg in args {
                        stack.push((arg, WalkCtx::Concrete, false));
                    }
                } else if facts.phantom_data() == Some(k) {
                    for &arg in args {
                        stack.push((arg, WalkCtx::Phantom, false));
                    }
                } else if facts.non_null() == Some(k) {
                    for &arg in args {
                        stack.push((arg, WalkCtx::BehindThinPtr, false));
                    }
                } else if facts.manually_drop() == Some(k) {
                    for &arg in args {
                        stack.push((arg, ctx, false));
                    }
                } else if let Some((param_uses, has_drop_impl)) = facts.adt_summary(k) {
                    if check_drop && has_drop_impl {
                        // Passing a Drop-implementing ADT (e.g. `Vec<T>`, `Box<T>`) by value to a
                        // `LayoutOnly` callee keeps the callee concrete (`needs_drop == true`).
                        for &arg in args {
                            stack.push((arg, WalkCtx::Concrete, false));
                        }
                    } else if param_uses.len() == args.len() {
                        for (&arg, &pu) in args.iter().zip(param_uses.iter()) {
                            let child_drop = check_drop && pu == AdtParamUse::ByValue;
                            stack.push((arg, combine_adt_ctx(ctx, pu), child_drop));
                        }
                    } else {
                        for &arg in args {
                            stack.push((arg, WalkCtx::Concrete, false));
                        }
                    }
                } else {
                    for &arg in args {
                        stack.push((arg, WalkCtx::Concrete, false));
                    }
                }
            }
            PNode::FnDef(_, l)
            | PNode::Alias { args: l, .. }
            | PNode::Opaque(_, l)
            | PNode::Closure { args: l, .. }
            | PNode::Coroutine { args: l, .. }
            | PNode::Dynamic(l)
            | PNode::ExTrait(_, l) => {
                let items = tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                for &child in items {
                    stack.push((child, WalkCtx::Concrete, false));
                }
            }
            PNode::ExProj { args, term, .. } => {
                let items = tys.list(args).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(args)))?;
                for &child in items {
                    stack.push((child, WalkCtx::Concrete, false));
                }
                stack.push((term, WalkCtx::Concrete, false));
            }
            PNode::Future(_, a, b) => {
                stack.push((a, WalkCtx::Concrete, false));
                stack.push((b, WalkCtx::Concrete, false));
            }
            PNode::ExAuto(_) | PNode::Infer | PNode::Error => {}
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Deterministic Canonical Encoding, Symbol Derivation & Ground Representatives
// ---------------------------------------------------------------------------

/// Appends the canonical, machine-independent, table-index-independent byte representation of
/// `(item, canon)` to `out` (Rule 21, Rule 25).
///
/// Any [`CanonTy::Concrete`]`(pty)` arguments are encoded in a single shared post-order forest
/// over `ground` (matching `symbols.rs` form 2: linear in distinct type nodes, zero dependence on
/// `PTy(u32)` table indices).
pub fn encode_canonical_instance(
    item: ItemKey,
    canon: &[CanonTy],
    ground: PTys<'_>,
    scratch: Alloc<'_>,
    out: &mut AVec<'_, u8>,
) -> Result<(), PolyError> {
    with alloc = scratch {
        encode_canonical_instance_in(item, canon, ground, out)
    }
}

// Keep appending to the caller's buffer at the public boundary while symbol hashing uses scratch.
trait CanonicalBytes: core::ops::DerefMut<Target = [u8]> {
    fn append(&mut self, bytes: &[u8], alloc: Alloc<'_>);
}

impl CanonicalBytes for AVec<'_, u8> {
    fn append(&mut self, bytes: &[u8], _alloc: Alloc<'_>) {
        self.extend_from_slice(bytes);
    }
}

impl CanonicalBytes for CapVec<u8> {
    fn append(&mut self, bytes: &[u8], alloc: Alloc<'_>) {
        with alloc = alloc {
            self.extend_from_slice(bytes);
        }
    }
}

fn encode_canonical_instance_in(
    item: ItemKey,
    canon: &[CanonTy],
    ground: PTys<'_>,
    #[blaze::consumes] out: &mut impl CanonicalBytes,
) -> Result<(), PolyError> using alloc: Alloc<'_> {
    out.append(&item.0.to_le_bytes(), alloc);
    out.append(&(canon.len() as u32).to_le_bytes(), alloc);

    // Collect concrete PTys in argument order to share one forest across all concrete args.
    let mut concrete_tys = Covariant::new(CapVec::new(), alloc);
    for &ct in canon {
        match ct {
            CanonTy::Unused => out.append(&[0], alloc),
            CanonTy::OpaqueThin => out.append(&[1], alloc),
            CanonTy::Layout(shape) => {
                out.append(&[2], alloc);
                out.append(&shape.size.to_le_bytes(), alloc);
                out.append(&shape.align.to_le_bytes(), alloc);
                out.append(&[shape.abi as u8], alloc);
                out.append(&[u8::from(shape.uninhabited)], alloc);
                match shape.niche {
                    None => out.append(&[0], alloc),
                    Some(n) => {
                        out.append(&[1], alloc);
                        out.append(&n.offset.to_le_bytes(), alloc);
                        out.append(&[n.scalar_bytes], alloc);
                        out.append(&n.valid_start.to_le_bytes(), alloc);
                        out.append(&n.valid_end.to_le_bytes(), alloc);
                    }
                }
            }
            CanonTy::Concrete(pty) => {
                out.append(&[3], alloc);
                let idx = concrete_tys.len() as u32;
                out.append(&idx.to_le_bytes(), alloc);
                concrete_tys.push(pty);
            }
        }
    }

    if !concrete_tys.is_empty() {
        encode_ground_forest(concrete_tys.as_slice(), ground, out)?;
    }
    Ok(())
}

/// Computes the deterministic canonical [`Symbol`] for `(item, canon)` (Rule 21, Rule 25).
pub fn canonical_fn_symbol(
    item: ItemKey,
    canon: &[CanonTy],
    ground: PTys<'_>,
    scratch: Alloc<'_>,
) -> Result<Symbol, PolyError> {
    with alloc = scratch {
        let mut bytes = Covariant::new(CapVec::new(), alloc);
        encode_canonical_instance_in(item, canon, ground, &mut *bytes)?;
        Ok(canonical_symbol_of_bytes(bytes.as_slice()))
    }
}

/// Computes the [`Symbol`] directly from [`encode_canonical_instance`]'s bytes.
#[inline]
pub fn canonical_symbol_of_bytes(bytes: &[u8]) -> Symbol {
    Symbol(ContentId::of(CANON_FN_DOMAIN, bytes).0)
}

/// Computes the deterministic Rule 21 cache/symbol key for a Phase 2 witness-erased generic body
/// under [`WITNESS_FN_DOMAIN`] (zero collision with monomorphic or witness-free canonical symbols).
pub fn witness_fn_symbol(
    item: ItemKey,
    erased_args: List,
    bounds: &[blaze_build::vtable::PolyWitnessBound],
    ground: PTys<'_>,
    scratch: Alloc<'_>,
) -> Result<Symbol, PolyError> {
    let mut h = Hasher::new(WITNESS_FN_DOMAIN);
    h.update(&item.0.to_le_bytes());
    let arg_slice = ground
        .list(erased_args)
        .map_err(|_| PolyError::NotGround { what: "witness erased_args past ground table" })?;
    with alloc = scratch {
        let mut bytes = Covariant::new(CapVec::new(), alloc);
        if !arg_slice.is_empty() {
            encode_ground_forest(arg_slice, ground, &mut *bytes)?;
        }
        h.update(&(bytes.len() as u64).to_le_bytes()).update(bytes.as_slice());
        h.update(&(bounds.len() as u32).to_le_bytes());
        for b in bounds {
            h.update(&b.param_index.to_le_bytes());
            h.update(&b.principal.0.to_le_bytes());
            let b_args = ground
                .list(b.args)
                .map_err(|_| PolyError::NotGround { what: "witness bound args past ground table" })?;
            bytes.clear();
            if !b_args.is_empty() {
                encode_ground_forest(b_args, ground, &mut *bytes)?;
            }
            h.update(&(bytes.len() as u64).to_le_bytes()).update(bytes.as_slice());
        }
        Ok(Symbol(h.finish().0))
    }
}

/// Computes a deterministic [`ContentId`] digest of a function's [`ParamUse`] summary.
pub fn usage_digest(item: ItemKey, usage: &[ParamUse]) -> ContentId {
    let mut h = Hasher::new("blaze-ladder poly-canon param-use 1");
    h.update(&item.0.to_le_bytes());
    h.update(&(usage.len() as u32).to_le_bytes());
    for &u in usage {
        h.update(&u.bits().to_le_bytes());
    }
    h.finish()
}

/// Interns a concrete representative ground [`PTy`] for a [`CanonTy`] in `ground`, when one
/// exists purely from built-in `PNode`s (requiring no user ADTs):
///
/// - `Unused` -> `()`
/// - `OpaqueThin` -> `PNode::Foreign(OPAQUE_THIN_FOREIGN_KEY)` (thin pointer, no size, no drop)
/// - `Layout(shape)`:
///   - `UNIT` -> `()`, `NEVER` -> `!`
///   - plain scalars -> `u8`/`i8`/`u16`/`i16`/`u32`/`u64`/`u128`/`f16`/`f32`/`f64`/`f128`
///   - `bool`, `char`, non-null thin pointer -> `bool`, `char`, `&()`
///   - wide slice pointers -> `*const [u8]` (no niche) or `&[u8]` (non-null niche)
///   - plain `Indirect` byte-bags with align in `{1, 2, 4, 8, 16}` -> `[u8/u16/u32/u64/u128; N]`
///   - exotic shapes (align > 16, interior niches at offset > 0, `WideDyn`) -> `Ok(None)`
/// - `Concrete(ty)` -> `Ok(Some(ty))`
pub fn canonical_representative_pty(
    ct: CanonTy,
    ground: &mut PortableTys<'_>,
) -> Result<Option<PTy>, PolyError> {
    let full = |_| PolyError::TableFull;
    match ct {
        CanonTy::Concrete(ty) => Ok(Some(ty)),
        CanonTy::Unused => Ok(Some(ground.intern(PNode::Tuple(List::EMPTY)).map_err(full)?)),
        CanonTy::OpaqueThin => Ok(Some(ground.intern(PNode::Foreign(OPAQUE_THIN_FOREIGN_KEY)).map_err(full)?)),
        CanonTy::Layout(shape) => {
            if shape.uninhabited {
                return if shape.size == 0 && shape.align == 1 && shape.abi == AbiClass::Zst && shape.niche.is_none() {
                    Ok(Some(ground.intern(PNode::Never).map_err(full)?))
                } else {
                    Ok(None)
                };
            }
            match (shape.abi, shape.size, shape.align, shape.niche) {
                (AbiClass::Zst, 0, 1, None) => Ok(Some(ground.intern(PNode::Tuple(List::EMPTY)).map_err(full)?)),
                (AbiClass::Int8Zext, 1, 1, None) => Ok(Some(ground.intern(PNode::Uint(UintTy::U8)).map_err(full)?)),
                (AbiClass::Int8Zext, 1, 1, Some(n)) if n == NicheShape::BOOL => {
                    Ok(Some(ground.intern(PNode::Bool).map_err(full)?))
                }
                (AbiClass::Int8Sext, 1, 1, None) => Ok(Some(ground.intern(PNode::Int(IntTy::I8)).map_err(full)?)),
                (AbiClass::Int16Zext, 2, 2, None) => Ok(Some(ground.intern(PNode::Uint(UintTy::U16)).map_err(full)?)),
                (AbiClass::Int16Sext, 2, 2, None) => Ok(Some(ground.intern(PNode::Int(IntTy::I16)).map_err(full)?)),
                (AbiClass::Int32, 4, 4, None) => Ok(Some(ground.intern(PNode::Uint(UintTy::U32)).map_err(full)?)),
                (AbiClass::Int32, 4, 4, Some(n)) if n == NicheShape::CHAR => {
                    Ok(Some(ground.intern(PNode::Char).map_err(full)?))
                }
                (AbiClass::Int64, 8, 8, None) => Ok(Some(ground.intern(PNode::Uint(UintTy::U64)).map_err(full)?)),
                (AbiClass::Ptr64, 8, 8, None) => {
                    let unit = ground.intern(PNode::Tuple(List::EMPTY)).map_err(full)?;
                    Ok(Some(ground.intern(PNode::Ptr(Mutbl::Not, unit)).map_err(full)?))
                }
                (AbiClass::Ptr64, 8, 8, Some(n)) if n == NicheShape::NON_NULL_PTR => {
                    let unit = ground.intern(PNode::Tuple(List::EMPTY)).map_err(full)?;
                    Ok(Some(ground.intern(PNode::Ref(Mutbl::Not, unit)).map_err(full)?))
                }
                (AbiClass::Int128, 16, 16, None) => Ok(Some(ground.intern(PNode::Uint(UintTy::U128)).map_err(full)?)),
                (AbiClass::Float16, 2, 2, None) => Ok(Some(ground.intern(PNode::Float(FloatTy::F16)).map_err(full)?)),
                (AbiClass::Float32, 4, 4, None) => Ok(Some(ground.intern(PNode::Float(FloatTy::F32)).map_err(full)?)),
                (AbiClass::Float64, 8, 8, None) => Ok(Some(ground.intern(PNode::Float(FloatTy::F64)).map_err(full)?)),
                (AbiClass::Float128, 16, 16, None) => Ok(Some(ground.intern(PNode::Float(FloatTy::F128)).map_err(full)?)),
                (AbiClass::WideSlice, 16, 8, None) => {
                    let u8_ty = ground.intern(PNode::Uint(UintTy::U8)).map_err(full)?;
                    let slice = ground.intern(PNode::Slice(u8_ty)).map_err(full)?;
                    Ok(Some(ground.intern(PNode::Ptr(Mutbl::Not, slice)).map_err(full)?))
                }
                (AbiClass::WideSlice, 16, 8, Some(n)) if n == NicheShape::NON_NULL_PTR => {
                    // Use `&[()]` (not `&[u8]`) so `ptr_facts_for_rust_ty` emits only `NONNULL`,
                    // never asserting `NOALIAS | READONLY` on `&mut [T]` or `&[UnsafeCell<T>]`.
                    let unit = ground.intern(PNode::Tuple(List::EMPTY)).map_err(full)?;
                    let slice = ground.intern(PNode::Slice(unit)).map_err(full)?;
                    Ok(Some(ground.intern(PNode::Ref(Mutbl::Not, slice)).map_err(full)?))
                }
                (AbiClass::Indirect, size, align, None) if matches!(align, 1 | 2 | 4 | 8 | 16) && size % align == 0 => {
                    let elem_node = match align {
                        1 => PNode::Uint(UintTy::U8),
                        2 => PNode::Uint(UintTy::U16),
                        4 => PNode::Uint(UintTy::U32),
                        8 => PNode::Uint(UintTy::U64),
                        16 => PNode::Uint(UintTy::U128),
                        _ => unreachable!(),
                    };
                    let elem = ground.intern(elem_node).map_err(full)?;
                    let usize_ty = ground.intern(PNode::Uint(UintTy::Usize)).map_err(full)?;
                    let count = ground
                        .intern(PNode::ConstValue { ty: usize_ty, bits: u128::from(size / align) })
                        .map_err(full)?;
                    Ok(Some(ground.intern(PNode::Array(elem, count)).map_err(full)?))
                }
                _ => Ok(None),
            }
        }
    }
}

/// Canonicalizes a concrete ground instantiation `(item, args)` against `usage` and materializes
/// canonical ground representative [`PTy`]s in `ground` using [`canonical_representative_pty`].
///
/// Returns:
/// - `Ok(None)` if no argument was canonicalized (or every canonicalized argument had an exotic
///   [`LayoutShape`] with no built-in ground representative, or every representative already equals
///   the original `arg.ty`);
/// - `Ok(Some((canon_tys, rep_list)))` when at least one argument strictly changed to its
///   canonical ground representative, ready to be encoded as the canonical `Instance { item, args: rep_list }`.
///
/// Soundness: preserves every guard of [`canonicalize_args`] and [`canonical_representative_pty`]
/// (Rule 4 `superset-of-rust`, Rule 21 `keys-cover-every-input`, Rule 25 `deterministic-output`).
pub fn canonicalize_instance_to_ground<'a>(
    usage: &[ParamUse],
    args: &[ArgInfo],
    ground: &mut PortableTys<'_>,
    scratch: Alloc<'_>,
    alloc: Alloc<'a>,
) -> Result<Option<(AVec<'a, CanonTy>, List)>, PolyError> {
    let canon = canonicalize_args(usage, args, scratch)?;
    if !canon.is_changed() {
        return Ok(None);
    }
    let mut reps = Covariant::new(with alloc = scratch { CapVec::with_capacity(args.len()) }, scratch);
    let mut out_canon: AVec<'a, CanonTy> = Vec::with_capacity_in(args.len(), alloc);
    let mut changed_any = false;
    for (&ct, &orig) in canon.as_slice().iter().zip(args.iter()) {
        if orig.kind == ParamKind::Const {
            // Never replace a const generic argument (`PNode::ConstValue`) with a type node.
            with alloc = scratch { reps.push(orig.ty) }
            out_canon.push(CanonTy::Concrete(orig.ty));
            continue;
        }
        match canonical_representative_pty(ct, ground)? {
            Some(rep) => {
                if rep != orig.ty {
                    changed_any = true;
                }
                with alloc = scratch { reps.push(rep) }
                out_canon.push(ct);
            }
            None => {
                // Exotic layout shape (e.g. align > 16 or interior niche): conservatively keep concrete.
                with alloc = scratch { reps.push(orig.ty) }
                out_canon.push(CanonTy::Concrete(orig.ty));
            }
        }
    }
    if !changed_any {
        return Ok(None);
    }
    let rep_list = ground.intern_list(reps.as_slice()).map_err(|_| PolyError::TableFull)?;
    Ok(Some((out_canon, rep_list)))
}

/// Complete canonical layout-erased identity for one generic instantiation `(item, args)`
/// produced by [`canonicalize_instance_key`].
#[derive(Debug)]
pub struct CanonicalInstance<'a> {
    /// Effective canonical arguments (exotic unrepresentable layouts and const params stay `Concrete`).
    pub canon: AVec<'a, CanonTy>,
    /// Deterministic layout-erased canonical [`Symbol`] used as the sharing cache key (Rules 21, 25).
    pub symbol: Symbol,
    /// Ground representative argument list in `ground` (equals the original list if unchanged).
    pub rep_list: List,
    /// `true` iff at least one parameter collapsed to `Unused`, `OpaqueThin`, or `Layout`.
    pub is_canonicalized: bool,
    /// `true` iff every canonicalized parameter preserves exact LIR `Ty` signatures between the
    /// concrete instantiation and its canonical representative (no `LirTy::PTR` <-> `LirTy::I64`
    /// mismatch for AOT/LTO inlining and verification).
    ///
    /// Always `true` for `Unused`, `OpaqueThin`, and all `Layout` shapes except `AbiClass::Int64`
    /// arguments whose Rust-ABI scalar `LirTy` (`PTR` vs `I64`) differs from their canonical
    /// representative (`u64` = `LirTy::I64` for `niche: None`; `&()` = `LirTy::PTR` for
    /// `niche: Some(NON_NULL_PTR)`).
    pub lir_signature_invariant: bool,
    /// `true` iff `rep_list` strictly differs from the original concrete `args`.
    pub rep_changed: bool,
}

/// Computes the canonical layout-erased sharing key ([`CanonicalInstance::symbol`]) and canonical
/// ground representative ([`CanonicalInstance::rep_list`]) for `(item, args)` under `usage`.
///
/// Unlike [`canonicalize_instance_to_ground`], this returns a [`CanonicalInstance`] EVEN when the
/// input arguments already equal their canonical ground representatives (e.g. `u64` or `&()` or
/// `OpaqueThin`), so a subsequent layout-identical instantiation (e.g. `*const MyStruct` or `&Foo`)
/// computes the EXACT SAME [`CanonicalInstance::symbol`] and hits the shared code entry cache.
pub fn canonicalize_instance_key<'a>(
    item: ItemKey,
    usage: &[ParamUse],
    args: &[ArgInfo],
    ground: &mut PortableTys<'_>,
    scratch: Alloc<'_>,
    alloc: Alloc<'a>,
) -> Result<CanonicalInstance<'a>, PolyError> {
    let raw = canonicalize_args(usage, args, scratch)?;
    let mut reps = Covariant::new(with alloc = scratch { CapVec::with_capacity(args.len()) }, scratch);
    let mut out_canon: AVec<'a, CanonTy> = Vec::with_capacity_in(args.len(), alloc);
    let mut is_canonicalized = false;
    let mut lir_signature_invariant = true;
    let mut rep_changed = false;

    for (&ct, &orig) in raw.as_slice().iter().zip(args.iter()) {
        if orig.kind == ParamKind::Const {
            with alloc = scratch { reps.push(orig.ty) }
            out_canon.push(CanonTy::Concrete(orig.ty));
            continue;
        }
        match canonical_representative_pty(ct, ground)? {
            Some(rep) => {
                if ct.is_canonicalized() {
                    is_canonicalized = true;
                    if let CanonTy::Layout(shape) = ct {
                        match shape.abi {
                            AbiClass::Int64 if orig.lir_ptr_scalar => {
                                lir_signature_invariant = false;
                            }
                            AbiClass::Ptr64 if !orig.lir_ptr_scalar => {
                                lir_signature_invariant = false;
                            }
                            _ => {}
                        }
                    }
                }
                if rep != orig.ty {
                    rep_changed = true;
                }
                with alloc = scratch { reps.push(rep) }
                out_canon.push(ct);
            }
            None => {
                // Exotic layout shape (align > 16 or interior niche): keep concrete.
                with alloc = scratch { reps.push(orig.ty) }
                out_canon.push(CanonTy::Concrete(orig.ty));
            }
        }
    }

    let rep_list = ground.intern_list(reps.as_slice()).map_err(|_| PolyError::TableFull)?;
    let symbol = canonical_fn_symbol(item, out_canon.as_slice(), ground.view(), scratch)?;
    Ok(CanonicalInstance {
        canon: out_canon,
        symbol,
        rep_list,
        is_canonicalized,
        lir_signature_invariant,
        rep_changed,
    })
}

const POLY_TEXT_DOMAIN: &str = "blaze-ladder poly-canon body text sig 4";

/// Computes a deterministic, trivia-free, table-index-independent [`ContentId`] digest covering a
/// generic function's item text (without whitespace or comments), its optional enclosing `impl`
/// header text (for `impl<T>` methods), its resolved signature (`FnSig`), and its declared [`Abi`].
///
/// Used by `ReadKind::PolyBodyText` (Rule 21 `keys-cover-every-input`) so a caller that emitted a
/// call to a canonicalized callee verifies in O(|text|) from the callee's head row alone (zero
/// `check_one` body checks on warm cache hits) and invalidates immediately if the callee's body,
/// enclosing `impl` header, or signature changes. A signature type the table does not hold, or one
/// past the walk's cap, is an error ([`PolyError`]), never a sentinel byte in the digest.
pub fn poly_body_text_digest(
    text: &str,
    impl_header: Option<&str>,
    sig: &blaze_typeck::FnSig<'_>,
    abi: blaze_build::Abi,
    scratch: Alloc<'_>,
) -> Result<ContentId, PolyError> {
    let mut h = Hasher::new(POLY_TEXT_DOMAIN);
    let abi_tag: u8 = match abi {
        blaze_build::Abi::Rust => 0,
        blaze_build::Abi::C => 1,
        blaze_build::Abi::RustCall => 2,
    };
    h.update(&[abi_tag]);
    h.update(&sig.parent_count.to_le_bytes());
    h.update(&sig.own_count.to_le_bytes());
    h.update(&sig.declared_count.to_le_bytes());
    h.update(&[u8::from(sig.self_param), sig.header.bits(), u8::from(sig.c_variadic)]);
    h.update(&(sig.legacy_const_generics.len() as u32).to_le_bytes());
    for &pos in sig.legacy_const_generics {
        h.update(&pos.to_le_bytes());
    }
    // Digest signature input & output types structurally (table-index-independent, Rule 25).
    with alloc = scratch {
        let mut sig_tys = Covariant::new(CapVec::with_capacity(sig.inputs.len() + 1), alloc);
        sig_tys.extend_from_slice(sig.inputs);
        sig_tys.push(sig.output);
        let mut sig_bytes = Covariant::new(CapVec::new(), alloc);
        encode_sig_types_structural(sig_tys.as_slice(), sig.types, &mut sig_bytes)?;
        h.part(sig_bytes.as_slice());
    }

    match impl_header {
        None => {
            h.update(&[0u8]);
        }
        Some(hdr) => {
            h.update(&[1u8]);
            let hdr_lexed = LexedStr::new(Edition::Edition2024, hdr);
            let mut hdr_tokens: u64 = 0;
            for i in 0..hdr_lexed.len() {
                if !hdr_lexed.kind(i).is_trivia() {
                    h.part(hdr_lexed.text(i).as_bytes());
                    hdr_tokens += 1;
                }
            }
            h.update(&hdr_tokens.to_le_bytes());
        }
    }

    let lexed = LexedStr::new(Edition::Edition2024, text);
    let mut tokens: u64 = 0;
    for i in 0..lexed.len() {
        if !lexed.kind(i).is_trivia() {
            h.part(lexed.text(i).as_bytes());
            tokens += 1;
        }
    }
    h.update(&tokens.to_le_bytes());
    Ok(h.finish())
}

/// Maximum non-trivia tokens scanned by [`analyze_witness_free_text`] (Rule 18).
pub const MAX_WITNESS_FREE_TOKENS: usize = 4_096;

#[derive(Clone, Copy, PartialEq, Eq)]
enum SigInputKind {
    Other,
    ThinPtr { param: usize, is_raw: bool },
    Phantom { param: usize },
}

/// Pure, sans-IO, worker-order-independent witness-free polymorphization analysis (`Unused` and
/// `OpaquePtr` only — NEVER `LayoutOnly`) derived strictly from a generic function's immutable
/// resolved signature (`FnSig`), declared [`Abi`], and item source text (`text`).
///
/// Guarantees:
/// - Zero body typechecking (`check_one` / `try_ensure`), zero ADT head queries beyond the fixed
///   `LangItem::PhantomData`, 100% deterministic across parallel workers (Rule 25).
/// - Strictly sound whitelist (Rule 4): any parameter that could be observed by value, deref,
///   auto-deref coercion, trait dispatch, method call, pointer arithmetic, drop glue, macro,
///   closure, `const { .. }`, `inline for`, `asm!`, or reflection stays `CanonLevel::Concrete`.
/// - Every canonicalizable parameter is guaranteed `lir_signature_invariant` (`Unused` -> `()`,
///   `OpaquePtr` -> `Foreign(OPAQUE_THIN_FOREIGN_KEY)` for thin pointees).
pub fn analyze_witness_free_text<'a>(
    sig: &blaze_typeck::FnSig<'_>,
    abi: blaze_build::Abi,
    is_impl_method: bool,
    text: &str,
    phantom_data: Option<ItemKey>,
    scratch: Alloc<'_>,
    alloc: Alloc<'a>,
) -> Result<AVec<'a, ParamUse>, PolyError> {
    let param_count_u32 = sig.parent_count.saturating_add(sig.own_count);
    if param_count_u32 == 0 {
        return Ok(Vec::new_in(alloc));
    }
    if param_count_u32 > MAX_GENERIC_PARAMS {
        return Err(PolyError::TooManyParams { count: param_count_u32 });
    }
    let param_count = param_count_u32 as usize;
    let parent_count = blaze_own::blaze_int::idx(sig.parent_count);
    let own_count = blaze_own::blaze_int::idx(sig.own_count);

    let mut usage: AVec<'a, ParamUse> = Vec::with_capacity_in(param_count, alloc);
    let fill_concrete = |u: &mut AVec<'a, ParamUse>, flag: ParamUse| {
        u.clear();
        for _ in 0..param_count {
            u.push(flag);
        }
    };

    if abi != blaze_build::Abi::Rust || sig.c_variadic || !sig.legacy_const_generics.is_empty() {
        fill_concrete(&mut usage, ParamUse::NON_RUST_ABI);
        return Ok(usage);
    }
    if text.is_empty() || own_count == 0 {
        fill_concrete(&mut usage, ParamUse::UNANALYZED_CALLEE);
        return Ok(usage);
    }

    for i in 0..param_count {
        // Parent generic parameter names live on the enclosing `impl<...>` header, not in the
        // method's `item_text`, so keep parent params conservatively concrete.
        let init = if i < parent_count { ParamUse::UNANALYZED_CALLEE } else { ParamUse::NONE };
        usage.push(init);
    }

    // 1. Walk resolved `FnSig` inputs and output strictly without reading any worker-loaded ADTs.
    let mut input_kinds = Covariant::new(with alloc = scratch { CapVec::with_capacity(sig.inputs.len()) }, scratch);
    for &in_ty in sig.inputs {
        let kind = match sig.types.node(in_ty).map_err(|_| PolyError::Ty(TyError::NotInRecord(in_ty)))? {
            PNode::Ref(_, inner) => match sig.types.node(inner).map_err(|_| PolyError::Ty(TyError::NotInRecord(inner)))? {
                PNode::Param(p) if (p as usize) < param_count => {
                    SigInputKind::ThinPtr { param: p as usize, is_raw: false }
                }
                _ => SigInputKind::Other,
            },
            PNode::Ptr(_, inner) => match sig.types.node(inner).map_err(|_| PolyError::Ty(TyError::NotInRecord(inner)))? {
                PNode::Param(p) if (p as usize) < param_count => {
                    SigInputKind::ThinPtr { param: p as usize, is_raw: true }
                }
                _ => SigInputKind::Other,
            },
            PNode::Adt(k, l) if phantom_data == Some(k) => {
                let args = sig.types.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                if args.len() == 1
                    && let PNode::Param(p) = sig.types.node(args[0]).map_err(|_| PolyError::Ty(TyError::NotInRecord(args[0])))?
                    && (p as usize) < param_count
                {
                    SigInputKind::Phantom { param: p as usize }
                } else {
                    SigInputKind::Other
                }
            }
            _ => SigInputKind::Other,
        };
        with alloc = scratch { input_kinds.push(kind) }
        with alloc = scratch { witness_free_walk_sig_ty(in_ty, sig.types, phantom_data, true, &mut usage) }?;
    }

    let output_thin_ptr: Option<(usize, bool)> =
        match sig.types.node(sig.output).map_err(|_| PolyError::Ty(TyError::NotInRecord(sig.output)))? {
            PNode::Ref(_, inner) => match sig.types.node(inner).map_err(|_| PolyError::Ty(TyError::NotInRecord(inner)))? {
                PNode::Param(p) if (p as usize) < param_count => Some((p as usize, false)),
                _ => None,
            },
            PNode::Ptr(_, inner) => match sig.types.node(inner).map_err(|_| PolyError::Ty(TyError::NotInRecord(inner)))? {
                PNode::Param(p) if (p as usize) < param_count => Some((p as usize, true)),
                _ => None,
            },
            _ => None,
        };
    // Walk `sig.output` with `allow_phantom = false`: returning `PhantomData<T>` can unify a
    // callee's generic type parameter with `T` via return-type inference without naming `T`.
    with alloc = scratch { witness_free_walk_sig_ty(sig.output, sig.types, phantom_data, false, &mut usage) }?;

    if !usage[parent_count..].iter().any(|u| u.level() != CanonLevel::Concrete) {
        return Ok(usage);
    }

    // 2. Lex immutable item text into bounded non-trivia tokens (Rule 18).
    let lexed = LexedStr::new(Edition::Edition2024, text);
    let mut toks = Covariant::new(CapVec::new(), scratch);
    for i in 0..lexed.len() {
        let kind = lexed.kind(i);
        if !kind.is_trivia() {
            if toks.len() >= MAX_WITNESS_FREE_TOKENS {
                fill_concrete(&mut usage, ParamUse::UNANALYZED_CALLEE);
                return Ok(usage);
            }
            with alloc = scratch { toks.push((lexed.text(i), kind)) }
        }
    }
    if toks.len() < 4 || toks.last().map(|(t, _)| *t) != Some("}") {
        fill_concrete(&mut usage, ParamUse::UNANALYZED_CALLEE);
        return Ok(usage);
    }

    // 3. Parse function header (`#[attr]* qualifiers fn name <own_generics>? (params) ... { body }`).
    let mut pos: usize = 0;
    // Skip outer attributes `#[...]`.
    while pos + 1 < toks.len() && toks[pos].0 == "#" && toks[pos + 1].0 == "[" {
        let Some(end) = skip_balanced_delim(toks.as_slice(), pos + 1, "[", "]") else {
            fill_concrete(&mut usage, ParamUse::UNANALYZED_CALLEE);
            return Ok(usage);
        };
        pos = end + 1;
    }
    // Scan fn qualifiers up to `fn`.
    while pos < toks.len() && toks[pos].0 != "fn" {
        match toks[pos].0 {
            "pub" => {
                pos += 1;
                if pos < toks.len() && toks[pos].0 == "(" {
                    let Some(end) = skip_balanced_delim(toks.as_slice(), pos, "(", ")") else {
                        fill_concrete(&mut usage, ParamUse::UNANALYZED_CALLEE);
                        return Ok(usage);
                    };
                    pos = end + 1;
                }
            }
            "default" | "const" | "unsafe" => pos += 1,
            "extern" => {
                pos += 1;
                if pos < toks.len() && toks[pos].1 == SyntaxKind::STRING {
                    pos += 1;
                }
            }
            _ => {
                // Reject `async`, `gen`, or unrecognized qualifiers conservatively.
                fill_concrete(&mut usage, ParamUse::UNANALYZED_CALLEE);
                return Ok(usage);
            }
        }
    }
    if pos + 2 >= toks.len() || toks[pos].0 != "fn" || toks[pos + 1].1 != SyntaxKind::IDENT {
        fill_concrete(&mut usage, ParamUse::UNANALYZED_CALLEE);
        return Ok(usage);
    }
    pos += 2; // past `fn <name>`

    // Extract own generic parameter names, declaration indices, and inline bound spans from `<...>`.
    let mut own_params = Covariant::new(with alloc = scratch { CapVec::with_capacity(own_count) }, scratch);
    let mut gen_span: Option<(usize, usize)> = None;
    if pos < toks.len() && toks[pos].0 == "<" {
        let gen_start = pos;
        let Some(gen_end) = (with alloc = scratch { parse_own_generic_names(toks.as_slice(), gen_start, &mut own_params) }) else {
            fill_concrete(&mut usage, ParamUse::UNANALYZED_CALLEE);
            return Ok(usage);
        };
        gen_span = Some((gen_start, gen_end));
        pos = gen_end + 1;
    }
    if own_params.len() != own_count {
        fill_concrete(&mut usage, ParamUse::UNANALYZED_CALLEE);
        return Ok(usage);
    }
    for (idx, param) in own_params.iter().enumerate() {
        let Some(t_name) = param.name else {
            usage[parent_count + idx] |= ParamUse::CONST_PARAM;
            continue;
        };
        if let Some((gen_start, gen_end)) = gen_span {
            let suffix = &toks[param.decl_idx + 1..param.suffix_end];
            let mentioned_elsewhere = (gen_start + 1..gen_end)
                .any(|k| k != param.decl_idx && toks[k].0 == t_name);
            if mentioned_elsewhere || !is_trivial_inline_bounds(suffix) {
                usage[parent_count + idx] |= ParamUse::TRAIT_DISPATCH;
            }
        }
    }
    if !usage[parent_count..].iter().any(|u| u.level() != CanonLevel::Concrete) {
        return Ok(usage);
    }

    // Parse parameter list `(...)` aligned with `sig.inputs`.
    if pos >= toks.len() || toks[pos].0 != "(" {
        fill_concrete(&mut usage, ParamUse::UNANALYZED_CALLEE);
        return Ok(usage);
    }
    let Some(params_end) = skip_balanced_delim(toks.as_slice(), pos, "(", ")") else {
        fill_concrete(&mut usage, ParamUse::UNANALYZED_CALLEE);
        return Ok(usage);
    };

    let mut param_pats = Covariant::new(with alloc = scratch { CapVec::with_capacity(sig.inputs.len()) }, scratch);
    if !(with alloc = scratch { extract_param_patterns(&toks[pos + 1..params_end], &mut param_pats) }) || param_pats.len() != sig.inputs.len() {
        fill_concrete(&mut usage, ParamUse::UNANALYZED_CALLEE);
        return Ok(usage);
    }
    for (k, &in_kind) in input_kinds.iter().enumerate() {
        if matches!(param_pats[k], WitnessParamPat::Complex) {
            match in_kind {
                SigInputKind::ThinPtr { param, .. } | SigInputKind::Phantom { param } => {
                    usage[param] |= ParamUse::UNANALYZED_CALLEE;
                }
                SigInputKind::Other => {}
            }
        }
    }

    // Find the body `{ ... }` by matching backwards from the final `}` token, and reject any `{`
    // in return type / `where` clause (e.g. `where const { ... }` or const-generic blocks).
    let body_end = toks.len() - 1;
    let Some(body_start) = find_matching_open_brace(toks.as_slice(), body_end) else {
        fill_concrete(&mut usage, ParamUse::UNANALYZED_CALLEE);
        return Ok(usage);
    };
    if body_start <= params_end || toks[params_end + 1..body_start].iter().any(|(t, _)| *t == "{") {
        fill_concrete(&mut usage, ParamUse::UNANALYZED_CALLEE);
        return Ok(usage);
    }
    // Any own type param mentioned in the `where` clause may participate in trait bounds,
    // associated-type projections, or coercion/drop obligations (`I: IntoIterator<Item = P>`,
    // `F: FnOnce() -> C`, `U: Into<T>`, `T: Drop`), so keep it Concrete.
    if let Some(where_rel) = toks[params_end + 1..body_start].iter().position(|(t, _)| *t == "where") {
        let where_toks = &toks[params_end + 1 + where_rel + 1..body_start];
        for (idx, param) in own_params.iter().enumerate() {
            let Some(t_name) = param.name else {
                continue;
            };
            if !where_clause_trivial_for_param(where_toks, t_name) {
                usage[parent_count + idx] |= ParamUse::TRAIT_DISPATCH;
            }
        }
        if !usage[parent_count..].iter().any(|u| u.level() != CanonLevel::Concrete) {
            return Ok(usage);
        }
    }
    let body = &toks[body_start + 1..body_end];

    // 4. Whole-body conservative disqualifiers (macros, const blocks, closures, nested items, etc.).
    for (idx, &(t, _)) in body.iter().enumerate() {
        if t == "!" && body.get(idx + 1).is_some_and(|(n, _)| matches!(*n, "(" | "[" | "{")) {
            fill_concrete(&mut usage, ParamUse::UNANALYZED_CALLEE);
            return Ok(usage);
        }
        if t == "const" && body.get(idx + 1).is_some_and(|(n, _)| *n == "{") {
            fill_concrete(&mut usage, ParamUse::UNANALYZED_CALLEE);
            return Ok(usage);
        }
        if t == "|"
            || (is_impl_method && t == "Self")
            || matches!(
                t,
                "asm"
                    | "global_asm"
                    | "inline"
                    | "dyn"
                    | "impl"
                    | "trait"
                    | "struct"
                    | "enum"
                    | "union"
                    | "fn"
                    | "type"
                    | "static"
                    | "mod"
                    | "use"
                    | "macro_rules"
                    | "async"
                    | "await"
                    | "do"
                    | "defer"
                    | "yield"
                    | "offset_of"
                    | "format_args"
                    | "move"
            )
        {
            fill_concrete(&mut usage, ParamUse::UNANALYZED_CALLEE);
            return Ok(usage);
        }
    }

    // 5a. First pass: verify every type parameter identifier `T_name` in `body` (before checking
    // value-param cast chains so a disqualified `U` is already `Concrete`).
    for p in parent_count..param_count {
        let level = usage[p].level();
        if level == CanonLevel::Concrete {
            continue;
        }
        let Some(t_name) = own_params[p - parent_count].name else {
            usage[p] |= ParamUse::CONST_PARAM;
            continue;
        };
        // Reject if any value parameter shadows `t_name`.
        if param_pats.iter().any(|pat| matches!(pat, WitnessParamPat::Ident(n) if *n == t_name)) {
            usage[p] |= ParamUse::UNANALYZED_CALLEE;
            continue;
        }
        let mut ok = true;
        for (j, &(tok, _)) in body.iter().enumerate() {
            if tok != t_name {
                continue;
            }
            if level == CanonLevel::Unused {
                ok = false;
                break;
            }
            // `OpaquePtr`: `T_name` may ONLY appear in `as * const T_name` / `as * mut T_name`
            // (never followed by `:` or `<`), either continuing into an `as` chain or directly
            // returned to `output_thin_ptr == Some((p, true))` or ignored via `let _ = ... ;`.
            let preceded_by_as_ptr = j >= 3
                && body[j - 3].0 == "as"
                && body[j - 2].0 == "*"
                && matches!(body[j - 1].0, "const" | "mut");
            if !preceded_by_as_ptr {
                ok = false;
                break;
            }
            let next_tok = body.get(j + 1).map(|(t, _)| *t);
            if matches!(next_tok, Some(":" | "<")) {
                ok = false;
                break;
            }
            let valid_after = match next_tok {
                Some("as") => true,
                None => output_thin_ptr == Some((p, true)),
                Some(";") => {
                    (body.first().map(|(t, _)| *t) == Some("return")
                        && j + 2 == body.len()
                        && output_thin_ptr == Some((p, true)))
                        || is_let_discard_prefix(body, j)
                }
                _ => false,
            };
            if !valid_after {
                ok = false;
                break;
            }
        }
        if !ok
            && let Some(slot) = usage.get_mut(p)
        {
            *slot |= ParamUse::UNANALYZED_CALLEE;
        }
    }

    // 5b. Second pass: verify every value parameter bound to each remaining candidate `p`.
    for p in parent_count..param_count {
        let level = usage[p].level();
        if level == CanonLevel::Concrete {
            continue;
        }
        let mut ok = true;
        for (k, &in_kind) in input_kinds.iter().enumerate() {
            let (bound_p, is_phantom, is_raw) = match in_kind {
                SigInputKind::ThinPtr { param, is_raw } => (param, false, is_raw),
                SigInputKind::Phantom { param } => (param, true, false),
                SigInputKind::Other => continue,
            };
            if bound_p != p {
                continue;
            }
            let pname = match param_pats[k] {
                WitnessParamPat::Wildcard => continue,
                WitnessParamPat::Ident(n) => n,
                WitnessParamPat::Complex => {
                    ok = false;
                    break;
                }
            };
            for (idx, &(tok, _)) in body.iter().enumerate() {
                if tok != pname {
                    continue;
                }
                // Field access (`x.p`) or path segment (`foo::p`) is not the variable `pname`.
                if idx > 0
                    && (body[idx - 1].0 == "."
                        || (idx >= 2 && body[idx - 2].0 == ":" && body[idx - 1].0 == ":"))
                {
                    continue;
                }
                if idx > 0
                    && matches!(
                        body[idx - 1].0,
                        "*" | "&" | "mut" | "ref" | "!" | "-" | "let" | "const" | "static" | "fn" | "as"
                    )
                {
                    ok = false;
                    break;
                }
                // Pattern 1: `let _ = pname ;` (or at end of body).
                if is_let_discard_var(body, idx) {
                    continue;
                }
                if is_phantom || level == CanonLevel::Unused {
                    ok = false;
                    break;
                }
                // Pattern 2: direct return of `pname` matching `sig.output` (`&P` / `*const P`).
                if output_thin_ptr.is_some_and(|(out_p, _)| out_p == p)
                    && is_direct_return_var(body, idx)
                {
                    continue;
                }
                // Pattern 3: `pname as ...` pointer-cast chain erasing `T` or returning `*const Q`.
                if is_safe_ptr_cast_chain(
                    body,
                    idx,
                    is_raw,
                    parent_count,
                    own_params.as_slice(),
                    usage.as_slice(),
                    output_thin_ptr,
                ) {
                    continue;
                }
                ok = false;
                break;
            }
            if !ok {
                break;
            }
        }
        if !ok
            && let Some(slot) = usage.get_mut(p)
        {
            *slot |= ParamUse::UNANALYZED_CALLEE;
        }
    }

    // Invariant check: witness-free analysis never emits `LayoutOnly`.
    for u in usage.iter_mut() {
        if u.level() == CanonLevel::LayoutOnly {
            *u |= ParamUse::UNANALYZED_CALLEE;
        }
    }
    Ok(usage)
}

/// Pure, sans-IO, worker-order-independent `Walk`-insertion canonicalization plan derived
/// strictly from a generic function's immutable resolved signature (`FnSig`), declared [`Abi`],
/// and item source text (`text`).
///
/// Unlike [`analyze_witness_free_text`] (which is restricted to `Unused | OpaquePtr` for
/// `SharedLazyFront::poly_witness_free` compatibility), [`analyze_witness_free_plan`] also
/// recognizes:
/// - 100% LIR-signature-invariant `LayoutOnly` pure-move / `core::mem` / `core::ptr` helpers
///   (guaranteed `LirTy`-preserving via [`AbiClass::Ptr64`] vs [`AbiClass::Int64`]);
/// - `core::ptr::drop_in_place` wrapper (`!needs_drop` thin -> `()`, slice/`str` -> `[u8]`);
/// - `core::ptr::metadata` (`13,808 -> 2`: thin -> `()`, slice/`str` -> `[u8]`);
/// - `core::ptr::from_raw_parts(_mut)` & `core::ptr::slice_from_raw_parts(_mut)`;
/// - `core::slice::from_raw_parts(_mut)` (`5,317 -> 2` with `UbChecks::Off`, or `(size, align)`
///   buckets with `UbChecks::On`);
/// - raw-pointer `impl<T> *const/*mut T` trivial identity casts (`cast`, `cast_mut`, `cast_const`).
///
/// Every variant performs ZERO `check_one` / `try_ensure` calls and is 100% deterministic across
/// parallel workers (Rules 4, 21, 25).
#[derive(Clone, PartialEq, Eq)]
pub enum WitnessFreePlan<'a> {
    /// Ordinary parameter usage vector (`Unused`, `OpaquePtr`, `LayoutOnly`, `Concrete`) covering
    /// both `impl<T>` parent params (`0..parent_count`) and own params (`parent_count..total`).
    Usage {
        usage: AVec<'a, ParamUse>,
        /// Generic ADT `ItemKey`s whose `AdtParamUse` informed `usage` (so callers log
        /// `ReadKind::Adt` on canonical rewrite; Rule 21).
        adt_deps: AVec<'a, ItemKey>,
        can_canon: bool,
        /// `true` iff this plan is eligible to be published to `SharedLazyFront::poly_witness_free`.
        shared_witness_eligible: bool,
    },
    /// `core::ptr::drop_in_place<T: PointeeSized>(to_drop: *mut T) { unsafe { drop_glue(&mut *to_drop) } }`.
    DropInPlaceWrapper,
    /// `core::ptr::metadata<T: PointeeSized>(ptr: *const T) -> <T as Pointee>::Metadata { ptr_metadata(ptr) }`.
    PtrMetadata,
    /// `core::ptr::from_raw_parts(_mut)<T: PointeeSized, U: Thin>(data, meta) -> *const/*mut T`.
    PtrFromRawParts { t_param: usize, u_param: Option<usize> },
    /// `core::ptr::slice_from_raw_parts(_mut)<T>(data: *const/*mut T, len: usize) -> *const/*mut [T]`.
    PtrSliceFromRawParts,
    /// `core::slice::from_raw_parts(_mut)<'a, T>(data: *const/*mut T, len: usize) -> &'a (mut) [T]`.
    SliceFromRawParts,
    /// `impl<T> [T]` thin-element slice methods (`len`, `is_empty`, `as_ptr`, `as_mut_ptr`):
    /// canonicalize any thin `T` to `()` so `&[()]` emits `NONNULL` only (zero false
    /// `NOALIAS | READONLY` on `&mut [T]` or `&[UnsafeCell<T>]`).
    SliceThinElem,
}

impl<'a> WitnessFreePlan<'a> {
    /// Copies this plan into allocator `alloc`.
    pub fn clone_in<'b>(&self, alloc: Alloc<'b>) -> WitnessFreePlan<'b> {
        match self {
            WitnessFreePlan::Usage { usage, adt_deps, can_canon, shared_witness_eligible } => {
                let mut u = Vec::with_capacity_in(usage.len(), alloc);
                u.extend_from_slice(usage.as_slice());
                let mut deps = Vec::with_capacity_in(adt_deps.len(), alloc);
                deps.extend_from_slice(adt_deps.as_slice());
                WitnessFreePlan::Usage {
                    usage: u,
                    adt_deps: deps,
                    can_canon: *can_canon,
                    shared_witness_eligible: *shared_witness_eligible,
                }
            }
            WitnessFreePlan::DropInPlaceWrapper => WitnessFreePlan::DropInPlaceWrapper,
            WitnessFreePlan::PtrMetadata => WitnessFreePlan::PtrMetadata,
            WitnessFreePlan::PtrFromRawParts { t_param, u_param } => {
                WitnessFreePlan::PtrFromRawParts { t_param: *t_param, u_param: *u_param }
            }
            WitnessFreePlan::PtrSliceFromRawParts => WitnessFreePlan::PtrSliceFromRawParts,
            WitnessFreePlan::SliceFromRawParts => WitnessFreePlan::SliceFromRawParts,
            WitnessFreePlan::SliceThinElem => WitnessFreePlan::SliceThinElem,
        }
    }
}

/// Computes the worker-order-independent [`WitnessFreePlan`] for a generic function or `impl<T>`
/// method from its immutable `(sig, abi, is_impl_method, text, impl_header)` and ADT-field
/// summaries `facts` alone (zero `check_one`, Rule 25).
#[expect(clippy::too_many_arguments, reason = "pure sans-IO entry taking immutable head facts + scratch/output allocators")]
pub fn analyze_witness_free_plan<'a>(
    sig: &blaze_typeck::FnSig<'_>,
    abi: blaze_build::Abi,
    is_impl_method: bool,
    text: &str,
    impl_header: Option<&str>,
    facts: &dyn AnalysisFacts,
    scratch: Alloc<'_>,
    alloc: Alloc<'a>,
) -> Result<WitnessFreePlan<'a>, PolyError> {
    let param_count_u32 = sig.parent_count.saturating_add(sig.own_count);
    if param_count_u32 == 0 {
        return Ok(WitnessFreePlan::Usage {
            usage: Vec::new_in(alloc),
            adt_deps: Vec::new_in(alloc),
            can_canon: false,
            shared_witness_eligible: true,
        });
    }
    if param_count_u32 > MAX_GENERIC_PARAMS {
        return Err(PolyError::TooManyParams { count: param_count_u32 });
    }
    let param_count = blaze_own::blaze_int::idx(param_count_u32);
    let parent_count = blaze_own::blaze_int::idx(sig.parent_count);
    let own_count = blaze_own::blaze_int::idx(sig.own_count);

    let concrete_plan = |flag: ParamUse| -> WitnessFreePlan<'a> {
        let mut u: AVec<'a, ParamUse> = Vec::with_capacity_in(param_count, alloc);
        for _ in 0..param_count {
            u.push(flag);
        }
        WitnessFreePlan::Usage {
            usage: u,
            adt_deps: Vec::new_in(alloc),
            can_canon: false,
            shared_witness_eligible: true,
        }
    };

    if abi != blaze_build::Abi::Rust || sig.c_variadic || !sig.legacy_const_generics.is_empty() {
        return Ok(concrete_plan(ParamUse::NON_RUST_ABI));
    }
    if text.is_empty() {
        return Ok(concrete_plan(ParamUse::UNANALYZED_CALLEE));
    }

    // 1. Lex immutable item text into bounded non-trivia tokens (Rule 18).
    let lexed = LexedStr::new(Edition::Edition2024, text);
    let mut toks = Covariant::new(CapVec::new(), scratch);
    for i in 0..lexed.len() {
        let kind = lexed.kind(i);
        if !kind.is_trivia() {
            if toks.len() >= MAX_WITNESS_FREE_TOKENS {
                return Ok(concrete_plan(ParamUse::UNANALYZED_CALLEE));
            }
            with alloc = scratch { toks.push((lexed.text(i), kind)) }
        }
    }
    if toks.len() < 4 || toks.last().map(|(t, _)| *t) != Some("}") {
        return Ok(concrete_plan(ParamUse::UNANALYZED_CALLEE));
    }

    // 2. Parse function header (`#[attr]* qualifiers fn name <own_generics>? (params) ... { body }`).
    let tok_slice = toks.as_slice();
    let mut pos: usize = 0;
    while tok_slice.get(pos).map(|(t, _)| *t) == Some("#")
        && tok_slice.get(pos + 1).map(|(t, _)| *t) == Some("[")
    {
        let Some(end) = skip_balanced_delim(tok_slice, pos + 1, "[", "]") else {
            return Ok(concrete_plan(ParamUse::UNANALYZED_CALLEE));
        };
        pos = end + 1;
    }
    while let Some(&(tok, _)) = tok_slice.get(pos) {
        if tok == "fn" {
            break;
        }
        match tok {
            "pub" => {
                pos += 1;
                if tok_slice.get(pos).map(|(t, _)| *t) == Some("(") {
                    let Some(end) = skip_balanced_delim(tok_slice, pos, "(", ")") else {
                        return Ok(concrete_plan(ParamUse::UNANALYZED_CALLEE));
                    };
                    pos = end + 1;
                }
            }
            "default" | "const" | "unsafe" => pos += 1,
            "extern" => {
                pos += 1;
                if tok_slice.get(pos).map(|(_, k)| *k) == Some(SyntaxKind::STRING) {
                    pos += 1;
                }
            }
            _ => return Ok(concrete_plan(ParamUse::UNANALYZED_CALLEE)),
        }
    }
    if tok_slice.get(pos).map(|(t, _)| *t) != Some("fn")
        || tok_slice.get(pos + 1).map(|(_, k)| *k) != Some(SyntaxKind::IDENT)
        || pos + 2 >= tok_slice.len()
    {
        return Ok(concrete_plan(ParamUse::UNANALYZED_CALLEE));
    }
    pos += 2;

    let mut own_params = Covariant::new(with alloc = scratch { CapVec::with_capacity(own_count) }, scratch);
    let mut gen_span: Option<(usize, usize)> = None;
    if tok_slice.get(pos).map(|(t, _)| *t) == Some("<") {
        let gen_start = pos;
        let Some(gen_end) = (with alloc = scratch { parse_own_generic_names(tok_slice, gen_start, &mut own_params) }) else {
            return Ok(concrete_plan(ParamUse::UNANALYZED_CALLEE));
        };
        gen_span = Some((gen_start, gen_end));
        pos = gen_end + 1;
    }
    if tok_slice.get(pos).map(|(t, _)| *t) != Some("(") {
        return Ok(concrete_plan(ParamUse::UNANALYZED_CALLEE));
    }
    let Some(params_end) = skip_balanced_delim(tok_slice, pos, "(", ")") else {
        return Ok(concrete_plan(ParamUse::UNANALYZED_CALLEE));
    };
    let Some(param_toks) = tok_slice.get(pos + 1..params_end) else {
        return Ok(concrete_plan(ParamUse::UNANALYZED_CALLEE));
    };
    let mut param_pats = Covariant::new(with alloc = scratch { CapVec::with_capacity(sig.inputs.len()) }, scratch);
    if !(with alloc = scratch { extract_param_patterns(param_toks, &mut param_pats) }) || param_pats.len() != sig.inputs.len() {
        return Ok(concrete_plan(ParamUse::UNANALYZED_CALLEE));
    }
    let body_end = tok_slice.len() - 1;
    let Some(body_start) = find_matching_open_brace(tok_slice, body_end) else {
        return Ok(concrete_plan(ParamUse::UNANALYZED_CALLEE));
    };
    let Some(header_after_params) = tok_slice.get(params_end + 1..body_start) else {
        return Ok(concrete_plan(ParamUse::UNANALYZED_CALLEE));
    };
    if header_after_params.iter().any(|(t, _)| *t == "{") {
        return Ok(concrete_plan(ParamUse::UNANALYZED_CALLEE));
    }
    let Some(body) = tok_slice.get(body_start + 1..body_end) else {
        return Ok(concrete_plan(ParamUse::UNANALYZED_CALLEE));
    };

    // 2b. Parse optional enclosing `impl<...>` header parent generic parameters (`0..parent_count`).
    let impl_lexed = impl_header
        .filter(|h| !h.is_empty() && parent_count > 0)
        .map(|hdr| LexedStr::new(Edition::Edition2024, hdr));
    let mut impl_toks = Covariant::new(CapVec::new(), scratch);
    let mut parent_params = Covariant::new(with alloc = scratch { CapVec::with_capacity(parent_count) }, scratch);
    let mut impl_gen_span: Option<(usize, usize)> = None;
    let mut impl_where_start: Option<usize> = None;
    if let Some(ref lexed_hdr) = impl_lexed {
        let params = with alloc = scratch {
            parse_impl_header_params(lexed_hdr, parent_count, &mut impl_toks, &mut parent_params)
        };
        if let Some((g_span, w_start)) = params {
            impl_gen_span = g_span;
            impl_where_start = w_start;
        } else {
            impl_toks.clear();
            parent_params.clear();
        }
    }
    let impl_where_toks = impl_where_start.and_then(|s| impl_toks.as_slice().get(s..));

    // 3. Structural recognizers for high-impact pure-layout / pointer-metadata / drop-wrapper /
    //    slice & raw-pointer `impl<T>` helpers.
    if let Some(special) = match_special_witness_free_plan(
        sig,
        is_impl_method,
        parent_params.as_slice(),
        impl_gen_span,
        impl_toks.as_slice(),
        impl_where_toks,
        own_params.as_slice(),
        gen_span,
        toks.as_slice(),
        param_pats.as_slice(),
        header_after_params,
        body,
        alloc,
    )? {
        return Ok(special);
    }

    // 4. Existing free-fn `Unused` / `OpaquePtr` analysis (preserves fast path for `parent_count == 0`).
    let phantom_data = facts.phantom_data();
    if parent_count == 0 {
        let usage = analyze_witness_free_text(sig, abi, is_impl_method, text, phantom_data, scratch, alloc)?;
        let has_wf_canon = usage.iter().any(|u| matches!(u.level(), CanonLevel::Unused | CanonLevel::OpaquePtr));
        if has_wf_canon {
            return Ok(WitnessFreePlan::Usage {
                usage,
                adt_deps: Vec::new_in(alloc),
                can_canon: true,
                shared_witness_eligible: true,
            });
        }
    }

    // 5. Unified 4-tier `impl<T>` parent-param + ADT-aware witness-free analysis (`Unused` /
    //    `OpaquePtr` / `LayoutOnly` / `Concrete`) covering `Idx<Tag>`, `NonNull<T>`, `Vec<T>`,
    //    `Box<T>`, `Arc<T>`, `Option<T>`, `Result<T, E>`, `ManuallyDrop<T>`, `Soa<C>`, and user ADTs.
    if let Some((impl_usage, adt_deps)) = analyze_witness_free_impl_and_adts(
        sig,
        parent_params.as_slice(),
        impl_gen_span,
        impl_toks.as_slice(),
        impl_where_toks,
        own_params.as_slice(),
        gen_span,
        toks.as_slice(),
        param_pats.as_slice(),
        header_after_params,
        body,
        facts,
        scratch,
        alloc,
    )? {
        let can_canon = impl_usage.iter().any(|u| u.level() != CanonLevel::Concrete);
        if can_canon {
            return Ok(WitnessFreePlan::Usage {
                usage: impl_usage,
                adt_deps,
                can_canon: true,
                shared_witness_eligible: true,
            });
        }
    }

    // 6. General pure-move `LayoutOnly` analysis for unbounded own type parameters (e.g.
    //    `fn id<T>(x: T) -> T { x }`, `fn select<T>(c: bool, a: T, b: T) -> T`,
    //    `fn pair<T>(a: T, b: T) -> (T, T)`, `fn read_ptr<T>(p: *const T) -> T { unsafe { *p } }`).
    if own_count > 0 && own_params.len() == own_count {
        if let Some(layout_usage) = analyze_witness_free_pure_layout(
            sig,
            is_impl_method,
            own_params.as_slice(),
            gen_span,
            toks.as_slice(),
            param_pats.as_slice(),
            header_after_params,
            body,
            scratch,
            alloc,
        )? {
            let can_canon = layout_usage.iter().any(|u| u.level() != CanonLevel::Concrete);
            return Ok(WitnessFreePlan::Usage {
                usage: layout_usage,
                adt_deps: Vec::new_in(alloc),
                can_canon,
                shared_witness_eligible: true,
            });
        }
    }

    Ok(concrete_plan(ParamUse::UNANALYZED_CALLEE))
}

/// Strips optional outer `unsafe { ... }` blocks and a single trailing `;` from a token slice.
fn strip_unsafe_and_semi<'t>(mut body: &'t [(&'t str, parser::SyntaxKind)]) -> &'t [(&'t str, parser::SyntaxKind)] {
    loop {
        while let Some((&(";", _), rest)) = body.split_last() {
            body = rest;
        }
        if body.len() >= 3
            && body.first().map(|(t, _)| *t) == Some("unsafe")
            && body.get(1).map(|(t, _)| *t) == Some("{")
            && body.last().map(|(t, _)| *t) == Some("}")
            && skip_balanced_delim(body, 1, "{", "}") == Some(body.len() - 1)
            && let Some(inner) = body.get(2..body.len() - 1)
        {
            body = inner;
            continue;
        }
        break;
    }
    body
}

/// Checks if `toks` is a valid Rust path `<seg>(::<seg>)*` (optionally leading `::`), returning
/// its final segment identifier.
fn path_last_ident<'t>(toks: &[(&'t str, parser::SyntaxKind)]) -> Option<&'t str> {
    use parser::SyntaxKind;
    if toks.is_empty() {
        return None;
    }
    let mut i = 0usize;
    if toks.len() >= 2 && toks[0].0 == ":" && toks[1].0 == ":" {
        i = 2;
    }
    let mut last: Option<&'t str> = None;
    loop {
        let &(seg, kind) = toks.get(i)?;
        if kind != SyntaxKind::IDENT && !matches!(seg, "crate" | "super" | "self") {
            return None;
        }
        last = Some(seg);
        i += 1;
        if i == toks.len() {
            return last;
        }
        if toks.get(i).map(|(t, _)| *t) != Some(":") || toks.get(i + 1).map(|(t, _)| *t) != Some(":") {
            return None;
        }
        i += 2;
    }
}

/// Splits a call expression `<path> ( <args...> )` into `(last_ident, args_slice)`.
fn match_simple_call<'t>(
    toks: &'t [(&'t str, parser::SyntaxKind)],
) -> Option<(&'t str, &'t [(&'t str, parser::SyntaxKind)])> {
    if toks.len() < 3 || toks.last().map(|(t, _)| *t) != Some(")") {
        return None;
    }
    let open = toks.iter().position(|(t, _)| *t == "(")?;
    if skip_balanced_delim(toks, open, "(", ")") != Some(toks.len() - 1) {
        return None;
    }
    let ident = path_last_ident(toks.get(..open)?)?;
    Some((ident, toks.get(open + 1..toks.len() - 1)?))
}

/// Strips a leading `#[cfg(...)]? ub_checks::assert_unsafe_precondition!(...);` statement (if
/// present), verifying that the precondition block mentions no reflection/type-identity tokens.
fn strip_leading_ub_precondition<'t>(
    mut toks: &'t [(&'t str, parser::SyntaxKind)],
) -> Option<&'t [(&'t str, parser::SyntaxKind)]> {
    // Skip optional `#[cfg(...)]` attribute directly preceding the UB precondition macro.
    if toks.len() >= 4
        && toks.first().map(|(t, _)| *t) == Some("#")
        && toks.get(1).map(|(t, _)| *t) == Some("[")
    {
        let attr_end = skip_balanced_delim(toks, 1, "[", "]")?;
        let attr_inner = toks.get(2..attr_end)?;
        if attr_inner.first().map(|(t, _)| *t) == Some("cfg") {
            toks = toks.get(attr_end + 1..)?;
        } else {
            return None;
        }
    }
    let bang = toks.iter().position(|(t, _)| *t == "!")?;
    if path_last_ident(toks.get(..bang)?) != Some("assert_unsafe_precondition") {
        return None;
    }
    let open = bang + 1;
    let (open_ch, close_ch) = match toks.get(open).map(|(t, _)| *t) {
        Some("(") => ("(", ")"),
        Some("{") => ("{", "}"),
        Some("[") => ("[", "]"),
        _ => return None,
    };
    let close = skip_balanced_delim(toks, open, open_ch, close_ch)?;
    // Soundness guard: precondition must never inspect TypeId / type_name / variant_count.
    for &(t, _) in toks.get(open + 1..close)? {
        if matches!(t, "TypeId" | "type_id" | "type_name" | "type_name_of_val" | "variant_count") {
            return None;
        }
    }
    let mut rest = toks.get(close + 1..)?;
    if let Some((&(";", _), after)) = rest.split_first() {
        rest = after;
    }
    Some(rest)
}

fn is_unit_pty(tys: PTys<'_>, ty: PTy) -> bool {
    matches!(tys.node(ty), Ok(PNode::Tuple(l)) if l == List::EMPTY)
}

fn is_usize_pty(tys: PTys<'_>, ty: PTy) -> bool {
    matches!(tys.node(ty), Ok(PNode::Uint(UintTy::Usize)))
}

fn is_ptr_to_param(tys: PTys<'_>, ty: PTy, param: u32) -> bool {
    matches!(tys.node(ty), Ok(PNode::Ptr(_, inner)) if matches!(tys.node(inner), Ok(PNode::Param(p)) if p == param))
}

fn is_mut_ref_to_param(tys: PTys<'_>, ty: PTy, param: u32) -> bool {
    matches!(tys.node(ty), Ok(PNode::Ref(Mutbl::Mut, inner)) if matches!(tys.node(inner), Ok(PNode::Param(p)) if p == param))
}

fn is_ptr_to_slice_param(tys: PTys<'_>, ty: PTy, param: u32) -> bool {
    matches!(
        tys.node(ty),
        Ok(PNode::Ptr(_, inner))
            if matches!(tys.node(inner), Ok(PNode::Slice(elem)) if matches!(tys.node(elem), Ok(PNode::Param(p)) if p == param))
    )
}

fn is_ref_to_slice_param(tys: PTys<'_>, ty: PTy, param: u32) -> bool {
    matches!(
        tys.node(ty),
        Ok(PNode::Ref(_, inner))
            if matches!(tys.node(inner), Ok(PNode::Slice(elem)) if matches!(tys.node(elem), Ok(PNode::Param(p)) if p == param))
    )
}

fn is_param_pty(tys: PTys<'_>, ty: PTy, param: u32) -> bool {
    matches!(tys.node(ty), Ok(PNode::Param(p)) if p == param)
}

fn has_only_trivial_bounds(
    own_params: &[OwnGenericParam<'_>],
    gen_span: Option<(usize, usize)>,
    toks: &[(&str, parser::SyntaxKind)],
    header_after_params: &[(&str, parser::SyntaxKind)],
) -> bool {
    for param in own_params.iter() {
        let Some(t_name) = param.name else {
            return false;
        };
        if let Some((gen_start, gen_end)) = gen_span {
            let Some(suffix) = toks.get(param.decl_idx + 1..param.suffix_end) else {
                return false;
            };
            let mentioned_elsewhere = (gen_start + 1..gen_end)
                .any(|k| k != param.decl_idx && toks.get(k).map(|(t, _)| *t) == Some(t_name));
            if mentioned_elsewhere || !is_trivial_inline_bounds(suffix) {
                return false;
            }
        }
        if let Some(where_rel) = header_after_params.iter().position(|(t, _)| *t == "where")
            && let Some(where_toks) = header_after_params.get(where_rel + 1..)
            && !where_clause_trivial_for_param(where_toks, t_name)
        {
            return false;
        }
    }
    true
}

/// Returns `true` iff `t_name` either does not appear in `where_toks`, or every predicate
/// mentioning `t_name` is strictly `t_name : <trivial_inline_bounds>` (e.g. `where T: PointeeSized`).
fn where_clause_trivial_for_param(where_toks: &[(&str, parser::SyntaxKind)], t_name: &str) -> bool {
    if !where_toks.iter().any(|(t, _)| *t == t_name) {
        return true;
    }
    // Split `where_toks` by top-level `,` into predicates.
    let mut start = 0usize;
    let mut angle = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut i = 0usize;
    while i <= where_toks.len() {
        let tok = where_toks.get(i).map(|(t, _)| *t);
        let at_end = tok.is_none();
        let is_comma = angle == 0 && paren == 0 && bracket == 0 && tok == Some(",");
        if at_end || is_comma {
            let pred = where_toks.get(start..i).unwrap_or(&[]);
            if !pred.is_empty() && pred.iter().any(|(t, _)| *t == t_name) {
                if pred.first().map(|(t, _)| *t) != Some(t_name) || pred.get(1).map(|(t, _)| *t) != Some(":") {
                    return false;
                }
                let rest_after_colon = pred.get(2..).unwrap_or(&[]);
                let bounds_slice = pred.get(1..).unwrap_or(&[]);
                if rest_after_colon.iter().any(|(t, _)| *t == t_name) || !is_trivial_inline_bounds(bounds_slice) {
                    return false;
                }
            }
            start = i + 1;
            i += 1;
            continue;
        }
        match tok {
            Some("<") => angle += 1,
            Some(">") => angle = angle.saturating_sub(1),
            Some("(") => paren += 1,
            Some(")") => paren = paren.saturating_sub(1),
            Some("[") => bracket += 1,
            Some("]") => bracket = bracket.saturating_sub(1),
            _ => {}
        }
        i += 1;
    }
    true
}

#[expect(clippy::too_many_arguments, reason = "pure structural recognizer taking parsed header/body token slices")]
fn match_special_witness_free_plan<'a>(
    sig: &blaze_typeck::FnSig<'_>,
    is_impl_method: bool,
    parent_params: &[OwnGenericParam<'_>],
    impl_gen_span: Option<(usize, usize)>,
    impl_toks: &[(&str, parser::SyntaxKind)],
    impl_where_toks: Option<&[(&str, parser::SyntaxKind)]>,
    own_params: &[OwnGenericParam<'_>],
    gen_span: Option<(usize, usize)>,
    toks: &[(&str, parser::SyntaxKind)],
    param_pats: &[WitnessParamPat<'_>],
    header_after_params: &[(&str, parser::SyntaxKind)],
    body: &[(&str, parser::SyntaxKind)],
    alloc: Alloc<'a>,
) -> Result<Option<WitnessFreePlan<'a>>, PolyError> {
    let parent_count = blaze_own::blaze_int::idx(sig.parent_count);
    let own_count = blaze_own::blaze_int::idx(sig.own_count);
    let param_count = parent_count + own_count;
    let tys = sig.types;
    let inner = strip_unsafe_and_semi(body);

    let mk_usage = |flags: &[ParamUse], shared_ok: bool| -> WitnessFreePlan<'a> {
        let mut u: AVec<'a, ParamUse> = Vec::with_capacity_in(flags.len(), alloc);
        u.extend_from_slice(flags);
        let can_canon = u.iter().any(|p| p.level() != CanonLevel::Concrete);
        WitnessFreePlan::Usage {
            usage: u,
            adt_deps: Vec::new_in(alloc),
            can_canon,
            shared_witness_eligible: shared_ok,
        }
    };

    // Case 0: `impl<T> *const/*mut T` trivial identity casts (`{ self as _ }`, `{ self as usize }`).
    if is_impl_method
        && parent_count == 1
        && own_count <= 1
        && sig.inputs.len() == 1
        && is_ptr_to_param(tys, sig.inputs[0], 0)
    {
        let parent_bounds_ok = parent_params.is_empty()
            || (parent_params.len() == 1
                && has_only_trivial_bounds_with_where(
                    parent_params,
                    impl_gen_span,
                    impl_toks,
                    impl_where_toks,
                    header_after_params,
                ));
        if parent_bounds_ok {
            let is_cast_out = (own_count == 0 && is_ptr_to_param(tys, sig.output, 0))
                || (own_count == 1
                    && own_params.len() == 1
                    && has_only_trivial_bounds(own_params, gen_span, toks, header_after_params)
                    && is_ptr_to_param(tys, sig.output, 1));
            if is_cast_out
                && inner.len() == 3
                && inner[0].0 == "self"
                && inner[1].0 == "as"
                && inner[2].0 == "_"
            {
                if param_count == 1 {
                    return Ok(Some(mk_usage(&[ParamUse::OPAQUE_PTR], true)));
                } else {
                    return Ok(Some(mk_usage(&[ParamUse::OPAQUE_PTR, ParamUse::OPAQUE_PTR], true)));
                }
            }
            if own_count == 0
                && is_usize_pty(tys, sig.output)
                && inner.len() == 3
                && inner[0].0 == "self"
                && inner[1].0 == "as"
                && inner[2].0 == "usize"
            {
                return Ok(Some(mk_usage(&[ParamUse::OPAQUE_PTR], true)));
            }
        }
    }

    // Case 0b: `impl<T> [T]` thin-element slice methods (`len`, `is_empty`, `as_ptr`, `as_mut_ptr`).
    // Maps any thin `T` to `()` so `&[()]` emits `NONNULL` only (zero false `NOALIAS|READONLY`
    // on `&mut [T]` or `&[UnsafeCell<T>]`).
    if is_impl_method
        && parent_count == 1
        && own_count == 0
        && parent_params.len() == 1
        && has_only_trivial_bounds_with_where(
            parent_params,
            impl_gen_span,
            impl_toks,
            impl_where_toks,
            header_after_params,
        )
        && sig.inputs.len() == 1
        && is_ref_to_slice_param(tys, sig.inputs[0], 0)
        && let Some(t_name) = parent_params[0].name
    {
        // `pub const fn len(&self) -> usize { ptr::metadata(self) }`
        if is_usize_pty(tys, sig.output)
            && let Some(("metadata", args)) = match_simple_call(inner)
            && args.len() == 1
            && args[0].0 == "self"
        {
            return Ok(Some(WitnessFreePlan::SliceThinElem));
        }
        // `pub const fn is_empty(&self) -> bool { self.len() == 0 }` (`==` lexes as `=` `=`).
        if matches!(tys.node(sig.output), Ok(PNode::Bool))
            && inner.len() == 8
            && inner[0].0 == "self"
            && inner[1].0 == "."
            && inner[2].0 == "len"
            && inner[3].0 == "("
            && inner[4].0 == ")"
            && inner[5].0 == "="
            && inner[6].0 == "="
            && inner[7].0 == "0"
        {
            return Ok(Some(WitnessFreePlan::SliceThinElem));
        }
        // `pub const fn as_ptr(&self) -> *const T { self as *const [T] as *const T }` (and `_mut`)
        if is_ptr_to_param(tys, sig.output, 0) && is_slice_self_as_ptr(inner, t_name) {
            return Ok(Some(WitnessFreePlan::SliceThinElem));
        }
    }

    if is_impl_method || parent_count != 0 {
        return Ok(None);
    }

    // Case 1: `core::ptr::drop_in_place<T: PointeeSized>(to_drop: *mut T) { unsafe { drop_glue(&mut *to_drop) } }`.
    if own_count == 1
        && sig.inputs.len() == 1
        && is_ptr_to_param(tys, sig.inputs[0], 0)
        && is_unit_pty(tys, sig.output)
        && let WitnessParamPat::Ident(p0) = param_pats[0]
        && let Some(("drop_glue", args)) = match_simple_call(inner)
        && args.len() == 4
        && args[0].0 == "&"
        && args[1].0 == "mut"
        && args[2].0 == "*"
        && args[3].0 == p0
    {
        return Ok(Some(WitnessFreePlan::DropInPlaceWrapper));
    }

    // Case 2: `core::ptr::metadata<T: PointeeSized>(ptr: *const T) -> <T as Pointee>::Metadata { ptr_metadata(ptr) }`.
    if own_count == 1
        && sig.inputs.len() == 1
        && is_ptr_to_param(tys, sig.inputs[0], 0)
        && matches!(tys.node(sig.output), Ok(PNode::Alias { .. }))
        && let WitnessParamPat::Ident(p0) = param_pats[0]
        && let Some(("ptr_metadata", args)) = match_simple_call(inner)
        && args.len() == 1
        && args[0].0 == p0
    {
        return Ok(Some(WitnessFreePlan::PtrMetadata));
    }

    // Case 3: `core::ptr::from_raw_parts(_mut)<T: PointeeSized>(data: *const impl Thin, meta: <T as Pointee>::Metadata) -> *const/*mut T`.
    if (own_count == 1 || own_count == 2)
        && sig.inputs.len() == 2
        && matches!(tys.node(sig.inputs[1]), Ok(PNode::Alias { .. }))
        && is_ptr_to_param(tys, sig.output, 0)
        && let (WitnessParamPat::Ident(p0), WitnessParamPat::Ident(p1)) = (param_pats[0], param_pats[1])
        && let Some(("aggregate_raw_ptr", args)) = match_simple_call(inner)
        && args.len() == 3
        && args[0].0 == p0
        && args[1].0 == ","
        && args[2].0 == p1
    {
        let u_param = if own_count == 2 && is_ptr_to_param(tys, sig.inputs[0], 1) {
            Some(1)
        } else if own_count == 1 && matches!(tys.node(sig.inputs[0]), Ok(PNode::Ptr(_, inner_ty)) if is_unit_pty(tys, inner_ty)) {
            None
        } else {
            return Ok(None);
        };
        return Ok(Some(WitnessFreePlan::PtrFromRawParts { t_param: 0, u_param }));
    }

    // Case 4: `core::ptr::slice_from_raw_parts(_mut)<T>(data: *const/*mut T, len: usize) -> *const/*mut [T]`.
    if own_count == 1
        && own_params.len() == 1
        && has_only_trivial_bounds(own_params, gen_span, toks, header_after_params)
        && sig.inputs.len() == 2
        && is_ptr_to_param(tys, sig.inputs[0], 0)
        && is_usize_pty(tys, sig.inputs[1])
        && is_ptr_to_slice_param(tys, sig.output, 0)
        && let (WitnessParamPat::Ident(p0), WitnessParamPat::Ident(p1)) = (param_pats[0], param_pats[1])
        && let Some((callee_tok, args)) = match_simple_call(inner)
        && super::witness_spellings::classify_witness_callee(callee_tok)
            == Some(super::witness_spellings::WitnessCalleeSpelling::FromRawParts)
        && args.len() == 3
        && args[0].0 == p0
        && args[1].0 == ","
        && args[2].0 == p1
    {
        return Ok(Some(WitnessFreePlan::PtrSliceFromRawParts));
    }

    // Case 5: `core::slice::from_raw_parts(_mut)<'a, T>(data: *const/*mut T, len: usize) -> &'a (mut) [T]`.
    if own_count == 1
        && own_params.len() == 1
        && has_only_trivial_bounds(own_params, gen_span, toks, header_after_params)
        && sig.inputs.len() == 2
        && is_ptr_to_param(tys, sig.inputs[0], 0)
        && is_usize_pty(tys, sig.inputs[1])
        && is_ref_to_slice_param(tys, sig.output, 0)
        && let (WitnessParamPat::Ident(p0), WitnessParamPat::Ident(p1)) = (param_pats[0], param_pats[1])
    {
        let tail = strip_leading_ub_precondition(inner).unwrap_or(inner);
        let deref_call = if tail.len() >= 3 && tail[0].0 == "&" && tail[1].0 == "*" {
            tail.get(2..).map(|rest| (false, rest))
        } else if tail.len() >= 4 && tail[0].0 == "&" && tail[1].0 == "mut" && tail[2].0 == "*" {
            tail.get(3..).map(|rest| (true, rest))
        } else {
            None
        };
        if let Some((is_mut, call_toks)) = deref_call
            && let Some((callee_tok, args)) = match_simple_call(call_toks)
            && matches!(
                (is_mut, super::witness_spellings::classify_witness_callee(callee_tok)),
                (false, Some(super::witness_spellings::WitnessCalleeSpelling::SliceFromRawParts))
                    | (true, Some(super::witness_spellings::WitnessCalleeSpelling::SliceFromRawPartsMut))
            )
            && args.len() == 3
            && args[0].0 == p0
            && args[1].0 == ","
            && args[2].0 == p1
        {
            return Ok(Some(WitnessFreePlan::SliceFromRawParts));
        }
    }

    // Case 6: `core::ptr::null(_mut)` / `without_provenance(_mut)` / `with_exposed_provenance(_mut)` -> `OpaquePtr`.
    if own_count == 1
        && own_params.len() == 1
        && has_only_trivial_bounds(own_params, gen_span, toks, header_after_params)
        && is_ptr_to_param(tys, sig.output, 0)
    {
        // `pub const fn null<T: PointeeSized + Thin>() -> *const T { from_raw_parts(without_provenance::<()>(0), ()) }`
        if sig.inputs.is_empty()
            && let Some((callee_tok, args)) = match_simple_call(inner)
            && super::witness_spellings::classify_witness_callee(callee_tok)
                == Some(super::witness_spellings::WitnessCalleeSpelling::FromRawParts)
            && args.len() >= 5
            && !args.iter().any(|(t, _)| Some(*t) == own_params[0].name)
        {
            return Ok(Some(mk_usage(&[ParamUse::OPAQUE_PTR], true)));
        }
        // `without_provenance(_mut)<T>(addr: usize) -> *const/*mut T { unsafe { mem::transmute(addr) } }`
        if sig.inputs.len() == 1
            && is_usize_pty(tys, sig.inputs[0])
            && let WitnessParamPat::Ident(p0) = param_pats[0]
        {
            if let Some(("transmute", args)) = match_simple_call(inner)
                && args.len() == 1
                && args[0].0 == p0
            {
                return Ok(Some(mk_usage(&[ParamUse::OPAQUE_PTR], true)));
            }
            // `with_exposed_provenance(_mut)<T>(addr: usize) -> *const/*mut T { addr as *const T }`
            if let Some(t_name) = own_params[0].name
                && inner.len() == 5
                && inner[0].0 == p0
                && inner[1].0 == "as"
                && inner[2].0 == "*"
                && matches!(inner[3].0, "const" | "mut")
                && inner[4].0 == t_name
            {
                return Ok(Some(mk_usage(&[ParamUse::OPAQUE_PTR], true)));
            }
        }
    }

    // Case 7: `core::mem::drop<T>(_x: T) where T: [const] Destruct {}` (empty body!).
    if own_count == 1
        && own_params.len() == 1
        && sig.inputs.len() == 1
        && is_param_pty(tys, sig.inputs[0], 0)
        && is_unit_pty(tys, sig.output)
        && inner.is_empty()
    {
        return Ok(Some(mk_usage(&[ParamUse::BY_VALUE | ParamUse::DROP_GLUE], false)));
    }

    // Case 8: `core::mem::forget<T>(t: T) { let _ = ManuallyDrop::new(t); }`.
    if own_count == 1
        && own_params.len() == 1
        && has_only_trivial_bounds(own_params, gen_span, toks, header_after_params)
        && sig.inputs.len() == 1
        && is_param_pty(tys, sig.inputs[0], 0)
        && is_unit_pty(tys, sig.output)
        && let WitnessParamPat::Ident(p0) = param_pats[0]
        && inner.len() >= 6
        && inner[0].0 == "let"
        && inner[1].0 == "_"
        && inner[2].0 == "="
        && let Some(("new", args)) = match_simple_call(&inner[3..])
        && args.len() == 1
        && args[0].0 == p0
        && inner[3..].iter().any(|(t, _)| *t == "ManuallyDrop")
    {
        return Ok(Some(mk_usage(&[ParamUse::BY_VALUE | ParamUse::DROP_GLUE], false)));
    }

    // Case 9: `core::mem::size_of<T>() -> usize`, `align_of<T>() -> usize`, `needs_drop<T: ?Sized>() -> bool`.
    if own_count == 1
        && own_params.len() == 1
        && has_only_trivial_bounds(own_params, gen_span, toks, header_after_params)
        && sig.inputs.is_empty()
        && let Some(t_name) = own_params[0].name
    {
        if is_usize_pty(tys, sig.output) {
            // `<T as SizedTypeProperties>::SIZE` or `::ALIGN` (`::` lexes as two `:` tokens).
            if inner.len() == 8
                && inner[0].0 == "<"
                && inner[1].0 == t_name
                && inner[2].0 == "as"
                && inner[3].0 == "SizedTypeProperties"
                && inner[4].0 == ">"
                && inner[5].0 == ":"
                && inner[6].0 == ":"
                && matches!(inner[7].0, "SIZE" | "ALIGN")
            {
                return Ok(Some(mk_usage(&[ParamUse::SIZE_ALIGN], false)));
            }
            // `intrinsics::size_of::<T>()` or `intrinsics::align_of::<T>()`
            if is_zero_arg_intrinsic_of_param(inner, &["size_of", "align_of"], t_name) {
                return Ok(Some(mk_usage(&[ParamUse::SIZE_ALIGN], false)));
            }
        }
        if matches!(tys.node(sig.output), Ok(PNode::Bool)) {
            let nd_body = if inner.len() >= 3
                && inner[0].0 == "const"
                && inner[1].0 == "{"
                && inner.last().map(|(t, _)| *t) == Some("}")
                && let Some(mid) = inner.get(2..inner.len() - 1)
            {
                mid
            } else {
                inner
            };
            if is_zero_arg_intrinsic_of_param(nd_body, &["needs_drop"], t_name) {
                return Ok(Some(mk_usage(&[ParamUse::DROP_GLUE], false)));
            }
        }
    }

    // Case 10: `core::mem::swap<T>(x: &mut T, y: &mut T)` (`typed_swap_nonoverlapping`).
    if own_count == 1
        && own_params.len() == 1
        && has_only_trivial_bounds(own_params, gen_span, toks, header_after_params)
        && sig.inputs.len() == 2
        && is_mut_ref_to_param(tys, sig.inputs[0], 0)
        && is_mut_ref_to_param(tys, sig.inputs[1], 0)
        && is_unit_pty(tys, sig.output)
        && let (WitnessParamPat::Ident(p0), WitnessParamPat::Ident(p1)) = (param_pats[0], param_pats[1])
        && let Some(("typed_swap_nonoverlapping", args)) = match_simple_call(inner)
        && args.len() == 3
        && args[0].0 == p0
        && args[1].0 == ","
        && args[2].0 == p1
    {
        return Ok(Some(mk_usage(&[ParamUse::BY_VALUE | ParamUse::SIZE_ALIGN | ParamUse::DROP_GLUE], false)));
    }

    // Case 11: `core::mem::replace<T>(dest: &mut T, src: T) -> T` (`read_via_copy` + `write_via_move`).
    if own_count == 1
        && own_params.len() == 1
        && has_only_trivial_bounds(own_params, gen_span, toks, header_after_params)
        && sig.inputs.len() == 2
        && is_mut_ref_to_param(tys, sig.inputs[0], 0)
        && is_param_pty(tys, sig.inputs[1], 0)
        && is_param_pty(tys, sig.output, 0)
        && let (WitnessParamPat::Ident(dest), WitnessParamPat::Ident(src)) = (param_pats[0], param_pats[1])
        && inner.len() >= 10
        && inner[0].0 == "let"
        && inner[2].0 == "="
    {
        let res_ident = inner[1].0;
        if let Some(semi1) = inner.iter().position(|(t, _)| *t == ";")
            && let Some(rhs1) = inner.get(3..semi1)
            && let Some(("read_via_copy", r_args)) = match_simple_call(rhs1)
            && r_args.len() == 1
            && r_args[0].0 == dest
            && let Some(after_semi1) = inner.get(semi1 + 1..)
            && let Some(semi2_rel) = after_semi1.iter().position(|(t, _)| *t == ";")
            && let semi2 = semi1 + 1 + semi2_rel
            && let Some(stmt2) = inner.get(semi1 + 1..semi2)
            && let Some(("write_via_move", w_args)) = match_simple_call(stmt2)
            && w_args.len() == 3
            && w_args[0].0 == dest
            && w_args[1].0 == ","
            && w_args[2].0 == src
            && let Some(&[(tail_ident, _)]) = inner.get(semi2 + 1..)
            && tail_ident == res_ident
        {
            return Ok(Some(mk_usage(&[ParamUse::BY_VALUE | ParamUse::SIZE_ALIGN | ParamUse::DROP_GLUE], false)));
        }
    }

    // Case 12: `core::ptr::read<T>(src: *const T) -> T`, `write<T>(dst: *mut T, src: T)`,
    //          `copy_nonoverlapping<T>`, `copy<T>`, `write_bytes<T>`.
    if own_count == 1
        && own_params.len() == 1
        && has_only_trivial_bounds(own_params, gen_span, toks, header_after_params)
    {
        let tail = strip_leading_ub_precondition(inner).unwrap_or(inner);
        let tail = strip_unsafe_and_semi(tail);
        if sig.inputs.len() == 1
            && is_ptr_to_param(tys, sig.inputs[0], 0)
            && is_param_pty(tys, sig.output, 0)
            && let WitnessParamPat::Ident(p0) = param_pats[0]
            && let Some(("read_via_copy", args)) = match_simple_call(tail)
            && args.len() == 1
            && args[0].0 == p0
        {
            return Ok(Some(mk_usage(&[ParamUse::BY_VALUE | ParamUse::SIZE_ALIGN | ParamUse::DROP_GLUE], false)));
        }
        if sig.inputs.len() == 2
            && is_ptr_to_param(tys, sig.inputs[0], 0)
            && is_param_pty(tys, sig.inputs[1], 0)
            && is_unit_pty(tys, sig.output)
            && let (WitnessParamPat::Ident(p0), WitnessParamPat::Ident(p1)) = (param_pats[0], param_pats[1])
            && let Some(("write_via_move", args)) = match_simple_call(tail)
            && args.len() == 3
            && args[0].0 == p0
            && args[1].0 == ","
            && args[2].0 == p1
        {
            return Ok(Some(mk_usage(&[ParamUse::BY_VALUE | ParamUse::SIZE_ALIGN | ParamUse::DROP_GLUE], false)));
        }
        if sig.inputs.len() == 3
            && is_ptr_to_param(tys, sig.inputs[0], 0)
            && is_usize_pty(tys, sig.inputs[2])
            && is_unit_pty(tys, sig.output)
            && let (
                WitnessParamPat::Ident(p0),
                WitnessParamPat::Ident(p1),
                WitnessParamPat::Ident(p2),
            ) = (param_pats[0], param_pats[1], param_pats[2])
            && let Some((callee_tok, args)) = match_simple_call(tail)
            && ((super::witness_spellings::classify_witness_callee(callee_tok)
                == Some(super::witness_spellings::WitnessCalleeSpelling::CopyPtr)
                && is_ptr_to_param(tys, sig.inputs[1], 0))
                || (super::witness_spellings::classify_witness_callee(callee_tok)
                    == Some(super::witness_spellings::WitnessCalleeSpelling::WriteBytes)
                    && matches!(tys.node(sig.inputs[1]), Ok(PNode::Uint(UintTy::U8)))))
            && args.len() == 5
            && args[0].0 == p0
            && args[1].0 == ","
            && args[2].0 == p1
            && args[3].0 == ","
            && args[4].0 == p2
        {
            return Ok(Some(mk_usage(&[ParamUse::SIZE_ALIGN | ParamUse::DROP_GLUE], false)));
        }
    }

    Ok(None)
}

/// Checks if `toks` is `<path>::<name>::<<t_name>>()` for one of `allowed_names`.
fn is_zero_arg_intrinsic_of_param(
    toks: &[(&str, parser::SyntaxKind)],
    allowed_names: &[&str],
    t_name: &str,
) -> bool {
    let Some((prefix, [(t0, _), (t1, _), (t2, _), (t3, _), (t4, _), (t5, _), (t6, _)])) = toks.split_last_chunk::<7>()
    else {
        return false;
    };
    if *t0 != ":" || *t1 != ":" || *t2 != "<" || *t3 != t_name || *t4 != ">" || *t5 != "(" || *t6 != ")" {
        return false;
    }
    let Some(ident) = path_last_ident(prefix) else {
        return false;
    };
    allowed_names.contains(&ident)
}

/// Pure-move `LayoutOnly` witness-free analysis for general unbounded generic functions
/// (`fn id<T>(x: T) -> T { x }`, `fn select<T>(c: bool, a: T, b: T) -> T`,
/// `fn first<T, U>(a: T, _b: U) -> T`, `fn pair<T>(a: T, b: T) -> (T, T)`,
/// `fn read_raw<T>(p: *const T) -> T { unsafe { *p } }`,
/// `fn write_raw<T>(p: *mut T, v: T) { unsafe { *p = v; } }`).
///
/// Strict soundness:
/// - Rejects any non-trivial bound (inline or `where`), any occurrence of `T_name` in `body`,
///   any macro/const-block/closure/asm/dyn/offset_of/nested item, and any non-whitelisted use of
///   any parameter touching `T`.
/// - Only emits `BY_VALUE | DROP_GLUE` (`LayoutOnly`), which [`canonicalize_args`] restricts to
///   sized `!needs_drop` types and [`AbiClass::Ptr64`] vs [`AbiClass::Int64`] keeps 100%
///   `lir_signature_invariant`.
#[allow(clippy::too_many_arguments)]
fn analyze_witness_free_pure_layout<'a>(
    sig: &blaze_typeck::FnSig<'_>,
    is_impl_method: bool,
    own_params: &[OwnGenericParam<'_>],
    gen_span: Option<(usize, usize)>,
    toks: &[(&str, parser::SyntaxKind)],
    param_pats: &[WitnessParamPat<'_>],
    header_after_params: &[(&str, parser::SyntaxKind)],
    body: &[(&str, parser::SyntaxKind)],
    scratch: Alloc<'_>,
    alloc: Alloc<'a>,
) -> Result<Option<AVec<'a, ParamUse>>, PolyError> {
    let parent_count = blaze_own::blaze_int::idx(sig.parent_count);
    let own_count = blaze_own::blaze_int::idx(sig.own_count);
    let param_count = parent_count + own_count;

    // Reject whole-body disqualifiers immediately.
    for (idx, &(t, _)) in body.iter().enumerate() {
        if t == "!" && body.get(idx + 1).is_some_and(|(n, _)| matches!(*n, "(" | "[" | "{")) {
            return Ok(None);
        }
        if t == "const" && body.get(idx + 1).is_some_and(|(n, _)| *n == "{") {
            return Ok(None);
        }
        if t == "|"
            || (is_impl_method && t == "Self")
            || matches!(
                t,
                "asm"
                    | "global_asm"
                    | "inline"
                    | "dyn"
                    | "impl"
                    | "trait"
                    | "struct"
                    | "enum"
                    | "union"
                    | "fn"
                    | "type"
                    | "static"
                    | "mod"
                    | "use"
                    | "macro_rules"
                    | "async"
                    | "await"
                    | "do"
                    | "defer"
                    | "yield"
                    | "offset_of"
                    | "format_args"
                    | "move"
            )
        {
            return Ok(None);
        }
    }

    let mut usage: AVec<'a, ParamUse> = Vec::with_capacity_in(param_count, alloc);
    for i in 0..param_count {
        usage.push(if i < parent_count { ParamUse::UNANALYZED_CALLEE } else { ParamUse::NONE });
    }

    // Mark inline/where bounds and check whether `T_name` appears anywhere in `body`.
    let where_toks = header_after_params
        .iter()
        .position(|(t, _)| *t == "where")
        .and_then(|rel| header_after_params.get(rel + 1..));
    for (idx, param) in own_params.iter().enumerate() {
        let p = parent_count + idx;
        let Some(t_name) = param.name else {
            if let Some(slot) = usage.get_mut(p) {
                *slot |= ParamUse::CONST_PARAM;
            }
            continue;
        };
        if let Some((gen_start, gen_end)) = gen_span {
            let suffix = toks.get(param.decl_idx + 1..param.suffix_end).unwrap_or(&[]);
            let mentioned_elsewhere = (gen_start + 1..gen_end)
                .any(|k| k != param.decl_idx && toks.get(k).map(|(t, _)| *t) == Some(t_name));
            if mentioned_elsewhere || !is_trivial_inline_bounds(suffix) {
                if let Some(slot) = usage.get_mut(p) {
                    *slot |= ParamUse::TRAIT_DISPATCH;
                }
                continue;
            }
        }
        if let Some(wt) = where_toks
            && !where_clause_trivial_for_param(wt, t_name)
        {
            if let Some(slot) = usage.get_mut(p) {
                *slot |= ParamUse::TRAIT_DISPATCH;
            }
            continue;
        }
        if param_pats.iter().any(|pat| matches!(pat, WitnessParamPat::Ident(n) if *n == t_name))
            || body.iter().any(|(t, _)| *t == t_name)
        {
            if let Some(slot) = usage.get_mut(p) {
                *slot |= ParamUse::UNANALYZED_CALLEE;
            }
        }
    }

    // Walk signature inputs and output to see how each own param appears (direct `Param(p)`,
    // `*const/*mut Param(p)`, or tuple of direct `Param(p)`s). Any other appearance stays Concrete.
    let tys = sig.types;
    let mut input_param = Covariant::new(with alloc = scratch { CapVec::with_capacity(sig.inputs.len()) }, scratch);
    for &in_ty in sig.inputs {
        let kind = match tys.node(in_ty).map_err(|_| PolyError::Ty(TyError::NotInRecord(in_ty)))? {
            PNode::Param(p) => {
                let pi = blaze_own::blaze_int::idx(p);
                if pi >= parent_count && let Some(slot) = usage.get_mut(pi) {
                    *slot |= ParamUse::BY_VALUE | ParamUse::DROP_GLUE;
                    Some((pi, false))
                } else {
                    mark_all_params_in_ty(in_ty, tys, ParamUse::UNANALYZED_CALLEE, &mut usage, scratch)?;
                    None
                }
            }
            PNode::Ptr(_, inner) => match tys.node(inner).map_err(|_| PolyError::Ty(TyError::NotInRecord(inner)))? {
                PNode::Param(p) => {
                    let pi = blaze_own::blaze_int::idx(p);
                    if pi >= parent_count && let Some(slot) = usage.get_mut(pi) {
                        *slot |= ParamUse::BY_VALUE | ParamUse::DROP_GLUE;
                        Some((pi, true))
                    } else {
                        mark_all_params_in_ty(in_ty, tys, ParamUse::UNANALYZED_CALLEE, &mut usage, scratch)?;
                        None
                    }
                }
                _ => {
                    mark_all_params_in_ty(in_ty, tys, ParamUse::UNANALYZED_CALLEE, &mut usage, scratch)?;
                    None
                }
            },
            _ => {
                mark_all_params_in_ty(in_ty, tys, ParamUse::UNANALYZED_CALLEE, &mut usage, scratch)?;
                None
            }
        };
        with alloc = scratch { input_param.push(kind) }
    }
    match tys.node(sig.output).map_err(|_| PolyError::Ty(TyError::NotInRecord(sig.output)))? {
        PNode::Param(p) => {
            let pi = blaze_own::blaze_int::idx(p);
            if pi >= parent_count && let Some(slot) = usage.get_mut(pi) {
                *slot |= ParamUse::BY_VALUE | ParamUse::DROP_GLUE;
            } else {
                mark_all_params_in_ty(sig.output, tys, ParamUse::UNANALYZED_CALLEE, &mut usage, scratch)?;
            }
        }
        PNode::Tuple(l) => {
            let elems = tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
            for &el in elems {
                match tys.node(el).map_err(|_| PolyError::Ty(TyError::NotInRecord(el)))? {
                    PNode::Param(p) => {
                        let pi = blaze_own::blaze_int::idx(p);
                        if pi >= parent_count && let Some(slot) = usage.get_mut(pi) {
                            *slot |= ParamUse::BY_VALUE | ParamUse::DROP_GLUE;
                        } else {
                            mark_all_params_in_ty(el, tys, ParamUse::UNANALYZED_CALLEE, &mut usage, scratch)?;
                        }
                    }
                    _ => mark_all_params_in_ty(el, tys, ParamUse::UNANALYZED_CALLEE, &mut usage, scratch)?,
                }
            }
        }
        _ => mark_all_params_in_ty(sig.output, tys, ParamUse::UNANALYZED_CALLEE, &mut usage, scratch)?,
    }

    let inner = strip_unsafe_and_semi(body);
    // Verify each candidate own param `p` against strictly whitelisted pure-move body shapes.
    for p in parent_count..param_count {
        if usage.get(p).copied().map(ParamUse::level) != Some(CanonLevel::LayoutOnly) {
            continue;
        }
        let Ok(p_u32) = u32::try_from(p) else {
            continue;
        };
        let mut ok = true;
        for (k, &ip) in input_param.iter().enumerate() {
            let Some((bound_p, is_raw_ptr)) = ip else {
                continue;
            };
            if bound_p != p {
                continue;
            }
            let pname = match param_pats.get(k).copied() {
                Some(WitnessParamPat::Wildcard) => continue,
                Some(WitnessParamPat::Ident(n)) => n,
                Some(WitnessParamPat::Complex) | None => {
                    ok = false;
                    break;
                }
            };
            // Check every occurrence of `pname` in `inner`.
            let mut saw_any = false;
            for (idx, &(tok, _)) in inner.iter().enumerate() {
                if tok != pname {
                    continue;
                }
                let prev1 = idx.checked_sub(1).and_then(|j| inner.get(j)).map(|(t, _)| *t);
                let prev2 = idx.checked_sub(2).and_then(|j| inner.get(j)).map(|(t, _)| *t);
                if prev1 == Some(".") || (prev2 == Some(":") && prev1 == Some(":")) {
                    continue;
                }
                saw_any = true;
                if is_let_discard_var(inner, idx) {
                    continue;
                }
                if !is_raw_ptr {
                    // Direct by-value return `{ x }`, `{ return x; }`, `{ if c { a } else { b } }`.
                    if sig.inputs.get(k) == Some(&sig.output) && is_direct_return_var(inner, idx) {
                        continue;
                    }
                    // Direct tuple return `{ (a, b) }` where tuple element types match exact input types.
                    if is_direct_tuple_return_var(inner, idx, param_pats, sig) {
                        continue;
                    }
                    // Direct raw-pointer store `{ unsafe { *dst = src; } }` (2 params: `*mut T`, `T` -> `()`).
                    if sig.inputs.len() == 2
                        && k == 1
                        && is_unit_pty(tys, sig.output)
                        && is_ptr_to_param(tys, sig.inputs[0], p_u32)
                        && let WitnessParamPat::Ident(dst_name) = param_pats[0]
                        && inner.len() == 4
                        && inner[0].0 == "*"
                        && inner[1].0 == dst_name
                        && inner[2].0 == "="
                        && inner[3].0 == pname
                    {
                        continue;
                    }
                } else {
                    // Direct raw-pointer load `{ unsafe { *p } }` (1 param: `*const/*mut T` -> `T`).
                    if sig.inputs.len() == 1
                        && k == 0
                        && is_param_pty(tys, sig.output, p_u32)
                        && inner.len() == 2
                        && inner[0].0 == "*"
                        && inner[1].0 == pname
                    {
                        continue;
                    }
                    // Direct raw-pointer store `{ unsafe { *dst = src; } }`.
                    if sig.inputs.len() == 2
                        && k == 0
                        && is_unit_pty(tys, sig.output)
                        && is_param_pty(tys, sig.inputs[1], p_u32)
                        && let WitnessParamPat::Ident(src_name) = param_pats[1]
                        && inner.len() == 4
                        && inner[0].0 == "*"
                        && inner[1].0 == pname
                        && inner[2].0 == "="
                        && inner[3].0 == src_name
                    {
                        continue;
                    }
                }
                ok = false;
                break;
            }
            if !ok || (!saw_any && is_raw_ptr) {
                ok = false;
                break;
            }
        }
        if !ok
            && let Some(slot) = usage.get_mut(p)
        {
            *slot |= ParamUse::UNANALYZED_CALLEE;
        }
    }

    if usage.iter().any(|u| u.level() != CanonLevel::Concrete) {
        Ok(Some(usage))
    } else {
        Ok(None)
    }
}

/// Parses a lexed enclosing `impl<...>` header (before `{`) to extract its `parent_count`
/// generic parameters (`0..parent_count`), `<...>` token span, and optional `where` clause start.
fn parse_impl_header_params<'t>(
    lexed: &'t parser::LexedStr<'t>,
    parent_count: usize,
    impl_toks: &mut CapVec<(&'t str, parser::SyntaxKind)>,
    parent_params: &mut CapVec<OwnGenericParam<'t>>,
) -> Option<(Option<(usize, usize)>, Option<usize>)> using alloc: Alloc<'_> {
    impl_toks.clear();
    parent_params.clear();
    for i in 0..lexed.len() {
        let kind = lexed.kind(i);
        if !kind.is_trivia() {
            if impl_toks.len() >= MAX_WITNESS_FREE_TOKENS {
                return None;
            }
            let text = lexed.text(i);
            // Reject `where const { ... }` or any block inside the impl header.
            if text == "{" {
                return None;
            }
            impl_toks.push((text, kind));
        }
    }
    let slice = impl_toks.as_slice();
    let mut pos = 0usize;
    while slice.get(pos).map(|(t, _)| *t) == Some("#")
        && slice.get(pos + 1).map(|(t, _)| *t) == Some("[")
    {
        let end = skip_balanced_delim(slice, pos + 1, "[", "]")?;
        pos = end + 1;
    }
    while let Some(&(tok, _)) = slice.get(pos) {
        if tok == "impl" {
            break;
        }
        match tok {
            "unsafe" | "default" | "const" => pos += 1,
            _ => return None,
        }
    }
    if slice.get(pos).map(|(t, _)| *t) != Some("impl") {
        return None;
    }
    pos += 1;
    let mut gen_span: Option<(usize, usize)> = None;
    if slice.get(pos).map(|(t, _)| *t) == Some("<") {
        let gen_start = pos;
        let gen_end = parse_own_generic_names(slice, gen_start, parent_params)?;
        gen_span = Some((gen_start, gen_end));
        pos = gen_end + 1;
    }
    if parent_params.len() != parent_count {
        return None;
    }
    // Locate top-level `where` clause in the impl header, if any.
    let mut where_start: Option<usize> = None;
    let mut angle = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut i = pos;
    while let Some(&(t, _)) = slice.get(i) {
        if angle == 0 && paren == 0 && bracket == 0 && t == "where" {
            where_start = Some(i + 1);
            break;
        }
        match t {
            "<" if paren == 0 && bracket == 0 => angle += 1,
            ">" if paren == 0 && bracket == 0 && (i == 0 || !matches!(slice[i - 1].0, "-" | "=")) => {
                angle = angle.saturating_sub(1);
            }
            "(" => paren += 1,
            ")" => paren = paren.saturating_sub(1),
            "[" => bracket += 1,
            "]" => bracket = bracket.saturating_sub(1),
            _ => {}
        }
        i += 1;
    }
    Some((gen_span, where_start))
}

/// Checks trivial bounds for `params` across their `<...>` span, an optional enclosing `impl`
/// `where` clause, and the method's own `header_after_params`.
fn has_only_trivial_bounds_with_where(
    params: &[OwnGenericParam<'_>],
    gen_span: Option<(usize, usize)>,
    decl_toks: &[(&str, parser::SyntaxKind)],
    impl_where_toks: Option<&[(&str, parser::SyntaxKind)]>,
    header_after_params: &[(&str, parser::SyntaxKind)],
) -> bool {
    let fn_where = header_after_params
        .iter()
        .position(|(t, _)| *t == "where")
        .and_then(|rel| header_after_params.get(rel + 1..));
    for param in params.iter() {
        let Some(t_name) = param.name else {
            return false;
        };
        if let Some((gen_start, gen_end)) = gen_span {
            let Some(suffix) = decl_toks.get(param.decl_idx + 1..param.suffix_end) else {
                return false;
            };
            let mentioned_elsewhere = (gen_start + 1..gen_end)
                .any(|k| k != param.decl_idx && decl_toks.get(k).map(|(t, _)| *t) == Some(t_name));
            if mentioned_elsewhere || !is_trivial_inline_bounds(suffix) {
                return false;
            }
        }
        if let Some(wt) = impl_where_toks
            && !where_clause_trivial_for_param(wt, t_name)
        {
            return false;
        }
        if let Some(wt) = fn_where
            && !where_clause_trivial_for_param(wt, t_name)
        {
            return false;
        }
    }
    true
}

/// Matches `self as *(const|mut) ([T] | _) as *(const|mut) (T | _)` for `[T]::as_ptr(_mut)`.
fn is_slice_self_as_ptr(inner: &[(&str, parser::SyntaxKind)], t_name: &str) -> bool {
    // Form A: `self as *const [T] as *const T` (11 tokens) or `as *mut`
    if inner.len() == 11
        && inner[0].0 == "self"
        && inner[1].0 == "as"
        && inner[2].0 == "*"
        && matches!(inner[3].0, "const" | "mut")
        && inner[4].0 == "["
        && (inner[5].0 == t_name || inner[5].0 == "_")
        && inner[6].0 == "]"
        && inner[7].0 == "as"
        && inner[8].0 == "*"
        && matches!(inner[9].0, "const" | "mut")
        && (inner[10].0 == t_name || inner[10].0 == "_")
    {
        return true;
    }
    // Form B: `self as *const _ as *const T` (9 tokens)
    if inner.len() == 9
        && inner[0].0 == "self"
        && inner[1].0 == "as"
        && inner[2].0 == "*"
        && matches!(inner[3].0, "const" | "mut")
        && inner[4].0 == "_"
        && inner[5].0 == "as"
        && inner[6].0 == "*"
        && matches!(inner[7].0, "const" | "mut")
        && (inner[8].0 == t_name || inner[8].0 == "_")
    {
        return true;
    }
    false
}

enum BodyFormMatch {
    Standard,
    TransmutePtr(usize),
    VecLenAssume { param_idx: usize },
}

/// Unified 4-tier (`Unused` / `OpaquePtr` / `LayoutOnly` / `Concrete`) witness-free analyzer for
/// `impl<T>` methods (`0..parent_count`) and ADT-carrying generic functions using immutable
/// `impl` header tokens + ADT `AdtParamUse` summaries (`facts`).
///
/// Soundness invariants:
/// - Never runs `check_one` / `try_ensure` (100% worker-order independent, Rule 25).
/// - Non-trivial inline or `where` bounds (on `impl` or `fn`), reflection tokens, closures,
///   `const { .. }`, `asm!`, `inline for`, arbitrary calls, or by-value `Drop`-implementing ADTs
///   stay `Concrete`.
/// - `&Adt<T>` where `AdtParamUse::ByValue` (e.g. `&Option<T>`, `&Result<T, E>`,
///   `&ManuallyDrop<T>`) is strictly `LayoutOnly` (never `OpaquePtr`), preserving exact
///   `LayoutShape` (`size`, `align`, `AbiClass`, `NicheShape`, `uninhabited`).
#[expect(clippy::too_many_arguments, reason = "pure sans-IO analyzer taking parsed impl/fn headers, body tokens, and ADT facts")]
fn analyze_witness_free_impl_and_adts<'a>(
    sig: &blaze_typeck::FnSig<'_>,
    parent_params: &[OwnGenericParam<'_>],
    impl_gen_span: Option<(usize, usize)>,
    impl_toks: &[(&str, parser::SyntaxKind)],
    impl_where_toks: Option<&[(&str, parser::SyntaxKind)]>,
    own_params: &[OwnGenericParam<'_>],
    gen_span: Option<(usize, usize)>,
    fn_toks: &[(&str, parser::SyntaxKind)],
    param_pats: &[WitnessParamPat<'_>],
    header_after_params: &[(&str, parser::SyntaxKind)],
    body: &[(&str, parser::SyntaxKind)],
    facts: &dyn AnalysisFacts,
    scratch: Alloc<'_>,
    alloc: Alloc<'a>,
) -> Result<Option<(AVec<'a, ParamUse>, AVec<'a, ItemKey>)>, PolyError> {
    let parent_count = blaze_own::blaze_int::idx(sig.parent_count);
    let own_count = blaze_own::blaze_int::idx(sig.own_count);
    let param_count = parent_count + own_count;
    if param_count == 0 {
        return Ok(None);
    }

    let inner = strip_unsafe_and_semi(body);

    // 1. Whole-body reflection / unsafe-construct disqualifiers.
    let mut has_macro = false;
    for (idx, &(t, _)) in body.iter().enumerate() {
        if matches!(
            t,
            "TypeId"
                | "type_id"
                | "type_name"
                | "type_name_of_val"
                | "variant_count"
                | "asm"
                | "global_asm"
                | "inline"
                | "dyn"
                | "impl"
                | "trait"
                | "struct"
                | "enum"
                | "union"
                | "fn"
                | "type"
                | "static"
                | "mod"
                | "use"
                | "macro_rules"
                | "async"
                | "await"
                | "do"
                | "defer"
                | "yield"
                | "offset_of"
                | "format_args"
                | "move"
                | "|"
        ) {
            return Ok(None);
        }
        if t == "const" && body.get(idx + 1).is_some_and(|(n, _)| *n == "{") {
            return Ok(None);
        }
        if t == "!" && body.get(idx + 1).is_some_and(|(n, _)| matches!(*n, "(" | "[" | "{")) {
            has_macro = true;
        }
    }

    // 2. Collect generic parameter names `0..param_count` and validate header bounds.
    let fn_where_toks = header_after_params
        .iter()
        .position(|(t, _)| *t == "where")
        .and_then(|rel| header_after_params.get(rel + 1..));

    let mut usage: AVec<'a, ParamUse> = Vec::with_capacity_in(param_count, alloc);
    let mut param_names = Covariant::new(with alloc = scratch { CapVec::with_capacity(param_count) }, scratch);
    for p in 0..param_count {
        usage.push(ParamUse::NONE);
        if p < parent_count {
            if let Some(pp) = parent_params.get(p) {
                with alloc = scratch { param_names.push(pp.name) }
                let Some(t_name) = pp.name else {
                    usage[p] |= ParamUse::CONST_PARAM;
                    continue;
                };
                if let Some((gs, ge)) = impl_gen_span {
                    let suffix = impl_toks.get(pp.decl_idx + 1..pp.suffix_end).unwrap_or(&[]);
                    let mentioned_elsewhere = (gs + 1..ge)
                        .any(|k| k != pp.decl_idx && impl_toks.get(k).map(|(t, _)| *t) == Some(t_name));
                    if mentioned_elsewhere || !is_trivial_inline_bounds(suffix) {
                        usage[p] |= ParamUse::TRAIT_DISPATCH;
                        continue;
                    }
                }
                if let Some(wt) = impl_where_toks
                    && !where_clause_trivial_for_param(wt, t_name)
                {
                    usage[p] |= ParamUse::TRAIT_DISPATCH;
                    continue;
                }
                if let Some(wt) = fn_where_toks
                    && !where_clause_trivial_for_param(wt, t_name)
                {
                    usage[p] |= ParamUse::TRAIT_DISPATCH;
                    continue;
                }
                if param_pats.iter().any(|pat| matches!(pat, WitnessParamPat::Ident(n) if *n == t_name)) {
                    usage[p] |= ParamUse::UNANALYZED_CALLEE;
                }
            } else {
                with alloc = scratch { param_names.push(None) }
                usage[p] |= ParamUse::UNANALYZED_CALLEE;
            }
        } else {
            let own_idx = p - parent_count;
            if let Some(op) = own_params.get(own_idx) {
                with alloc = scratch { param_names.push(op.name) }
                let Some(t_name) = op.name else {
                    usage[p] |= ParamUse::CONST_PARAM;
                    continue;
                };
                if let Some((gs, ge)) = gen_span {
                    let suffix = fn_toks.get(op.decl_idx + 1..op.suffix_end).unwrap_or(&[]);
                    let mentioned_elsewhere = (gs + 1..ge)
                        .any(|k| k != op.decl_idx && fn_toks.get(k).map(|(t, _)| *t) == Some(t_name));
                    if mentioned_elsewhere || !is_trivial_inline_bounds(suffix) {
                        usage[p] |= ParamUse::TRAIT_DISPATCH;
                        continue;
                    }
                }
                if let Some(wt) = fn_where_toks
                    && !where_clause_trivial_for_param(wt, t_name)
                {
                    usage[p] |= ParamUse::TRAIT_DISPATCH;
                    continue;
                }
                if param_pats.iter().any(|pat| matches!(pat, WitnessParamPat::Ident(n) if *n == t_name)) {
                    usage[p] |= ParamUse::UNANALYZED_CALLEE;
                }
            } else {
                with alloc = scratch { param_names.push(None) }
                usage[p] |= ParamUse::UNANALYZED_CALLEE;
            }
        }
    }
    // Reject any duplicate generic parameter name shadowing.
    for i in 0..param_count {
        if let Some(ni) = param_names[i] {
            for j in (i + 1)..param_count {
                if param_names[j] == Some(ni) {
                    usage[i] |= ParamUse::UNANALYZED_CALLEE;
                    usage[j] |= ParamUse::UNANALYZED_CALLEE;
                }
            }
        }
    }

    // 3. ADT-aware signature walk over `sig.inputs` (`check_drop = true`) and `sig.output` (`false`).
    let mut adt_deps: AVec<'a, ItemKey> = Vec::new_in(alloc);
    let mut input_adts = Covariant::new(with alloc = scratch { CapVec::with_capacity(sig.inputs.len()) }, scratch);
    for (k, &in_ty) in sig.inputs.iter().enumerate() {
        let adt_info = match sig.types.node(in_ty).map_err(|_| PolyError::Ty(TyError::NotInRecord(in_ty)))? {
            PNode::Adt(adt_k, _) => {
                let has_drop = facts.adt_summary(adt_k).map_or(true, |(_, d)| d);
                Some((adt_k, false, has_drop))
            }
            PNode::Ref(mutbl, inner_ty) => match sig.types.node(inner_ty).map_err(|_| PolyError::Ty(TyError::NotInRecord(inner_ty)))? {
                PNode::Adt(adt_k, _) => {
                    let has_drop = facts.adt_summary(adt_k).map_or(true, |(_, d)| d);
                    Some((adt_k, mutbl == Mutbl::Mut, has_drop))
                }
                _ => None,
            },
            _ => None,
        };
        with alloc = scratch { input_adts.push(adt_info) }
        if matches!(param_pats.get(k), Some(WitnessParamPat::Complex)) {
            mark_all_params_in_ty(in_ty, sig.types, ParamUse::UNANALYZED_CALLEE, &mut usage, scratch)?;
        } else {
            with alloc = scratch { witness_free_walk_sig_ty_with_facts(in_ty, sig.types, true, facts, &mut usage, &mut adt_deps) }?;
        }
    }
    with alloc = scratch { witness_free_walk_sig_ty_with_facts(sig.output, sig.types, false, facts, &mut usage, &mut adt_deps) }?;

    if !usage.iter().any(|u| u.level() != CanonLevel::Concrete) {
        return Ok(None);
    }

    // 4. Verify `inner` against strictly whitelisted zero-arbitrary-callee body forms.
    let matched = if has_macro {
        if is_whitelisted_matches_macro(inner, param_pats, sig) {
            Some(BodyFormMatch::Standard)
        } else {
            None
        }
    } else if let Some(p_idx) = match_nonnull_transmute_as_ptr(inner, param_pats, param_names.as_slice(), sig, facts) {
        Some(BodyFormMatch::TransmutePtr(p_idx))
    } else if let Some(p_idx) = match_vec_len_assume_body(inner, param_pats, param_names.as_slice(), sig) {
        Some(BodyFormMatch::VecLenAssume { param_idx: p_idx })
    } else if is_pure_field_proj_expr(inner, param_pats, param_names.as_slice())
        || is_pure_ctor_expr(inner, param_pats, param_names.as_slice())
        || is_pure_enum_match_expr(inner, param_pats)
        || is_pure_primitive_field_cmp(inner, param_pats, input_adts.as_slice(), sig, facts)
        || is_pure_direct_move_or_empty(inner, param_pats, sig)
    {
        Some(BodyFormMatch::Standard)
    } else if let Some(val_k) = match_pure_field_setter(inner, param_pats, input_adts.as_slice(), sig) {
        if let Some(&val_ty) = sig.inputs.get(val_k) {
            mark_all_params_in_ty(val_ty, sig.types, ParamUse::DROP_GLUE, &mut usage, scratch)?;
        }
        Some(BodyFormMatch::Standard)
    } else {
        None
    };

    let Some(form) = matched else {
        return Ok(None);
    };

    if let BodyFormMatch::VecLenAssume { param_idx } = form
        && let Some(slot) = usage.get_mut(param_idx)
    {
        *slot |= ParamUse::SIZE_ALIGN;
    }

    // 5. Verify every occurrence of any candidate generic type parameter name `t_name` in `inner`.
    for p in 0..param_count {
        let level = usage[p].level();
        if level == CanonLevel::Concrete {
            continue;
        }
        let Some(t_name) = param_names[p] else {
            usage[p] |= ParamUse::CONST_PARAM;
            continue;
        };
        let mut ok = true;
        for (j, &(tok, _)) in inner.iter().enumerate() {
            if tok != t_name {
                continue;
            }
            match form {
                BodyFormMatch::TransmutePtr(tp) if tp == p => {
                    // Only allowed inside `transmute::<Self, *mut/*const T>(self)`.
                    let ok_pos = j >= 2
                        && inner[j - 2].0 == "*"
                        && matches!(inner[j - 1].0, "mut" | "const")
                        && inner.get(j + 1).map(|(t, _)| *t) == Some(">");
                    if !ok_pos {
                        ok = false;
                        break;
                    }
                }
                BodyFormMatch::VecLenAssume { param_idx } if param_idx == p => {
                    // Only allowed as `T::MAX_SLICE_LEN`.
                    let ok_pos = inner.get(j + 1).map(|(t, _)| *t) == Some(":")
                        && inner.get(j + 2).map(|(t, _)| *t) == Some(":")
                        && inner.get(j + 3).map(|(t, _)| *t) == Some("MAX_SLICE_LEN");
                    if !ok_pos {
                        ok = false;
                        break;
                    }
                }
                _ => {
                    if level != CanonLevel::OpaquePtr {
                        ok = false;
                        break;
                    }
                    // `OpaquePtr`: ONLY allowed in `as *const T` / `as *mut T` (never `T:` or `T<`).
                    let preceded_by_as_ptr = j >= 3
                        && inner[j - 3].0 == "as"
                        && inner[j - 2].0 == "*"
                        && matches!(inner[j - 1].0, "const" | "mut");
                    let next_bad = matches!(inner.get(j + 1).map(|(t, _)| *t), Some(":" | "<"));
                    if !preceded_by_as_ptr || next_bad {
                        ok = false;
                        break;
                    }
                }
            }
        }
        if !ok {
            usage[p] |= ParamUse::UNANALYZED_CALLEE;
        }
    }

    if usage.iter().any(|u| u.level() != CanonLevel::Concrete) {
        Ok(Some((usage, adt_deps)))
    } else {
        Ok(None)
    }
}

/// ADT-aware signature type walker for witness-free `impl<T>` analysis.
///
/// Key soundness invariant: `&Adt<T>` where `AdtParamUse::ByValue` (such as `&Option<T>`,
/// `&Result<T, E>`, `&ManuallyDrop<T>`) yields `LayoutOnly` (`BY_VALUE | SIZE_ALIGN`), NEVER
/// `OpaquePtr`, because the method may inspect the enum discriminant/niche or project fields
/// whose offsets depend on `T`'s `LayoutShape`.
fn witness_free_walk_sig_ty_with_facts<'a>(
    root: PTy,
    tys: PTys<'_>,
    root_check_drop: bool,
    facts: &dyn AnalysisFacts,
    usage: &mut [ParamUse],
    adt_deps: &mut AVec<'a, ItemKey>,
) -> Result<(), PolyError> using alloc: Alloc<'_> {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum SigCtx {
        Phantom,
        BehindThinPtr,
        ByValue,
        Concrete,
    }

    let mut stack = Covariant::new(CapVec::with_capacity(16), alloc);
    stack.push((root, SigCtx::ByValue, root_check_drop));
    let mut visited = 0usize;
    let param_count_u32 = blaze_own::blaze_int::Int::saturate::<u32>(usage.len());

    while let Some((ty, ctx, check_drop)) = stack.pop() {
        visited += 1;
        if visited > MAX_TYPE_WALK_NODES {
            return Err(PolyError::TypeWalkCap { cap: MAX_TYPE_WALK_NODES });
        }
        let node = tys.node(ty).map_err(|_| PolyError::Ty(TyError::NotInRecord(ty)))?;
        match node {
            PNode::Bool
            | PNode::Char
            | PNode::Int(_)
            | PNode::Uint(_)
            | PNode::Float(_)
            | PNode::Str
            | PNode::Never
            | PNode::Foreign(_)
            | PNode::ExAuto(_)
            | PNode::Infer
            | PNode::Error => {}
            PNode::Param(i) => {
                let idx = blaze_own::blaze_int::idx(i);
                let Some(slot) = usage.get_mut(idx) else {
                    return Err(PolyError::ParamOutOfRange { index: i, param_count: param_count_u32 });
                };
                let flag = match ctx {
                    SigCtx::Phantom => ParamUse::PHANTOM,
                    SigCtx::BehindThinPtr => ParamUse::OPAQUE_PTR,
                    SigCtx::ByValue => {
                        let base = ParamUse::BY_VALUE | ParamUse::SIZE_ALIGN;
                        if check_drop { base | ParamUse::DROP_GLUE } else { base }
                    }
                    SigCtx::Concrete => ParamUse::UNANALYZED_CALLEE,
                };
                *slot |= flag;
            }
            PNode::ConstParam(i) => {
                let idx = blaze_own::blaze_int::idx(i);
                let Some(slot) = usage.get_mut(idx) else {
                    return Err(PolyError::ParamOutOfRange { index: i, param_count: param_count_u32 });
                };
                *slot |= ParamUse::CONST_PARAM;
            }
            PNode::Ref(_, inner) | PNode::OutRef(inner) | PNode::Ptr(_, inner) => {
                if ctx == SigCtx::Phantom {
                    stack.push((inner, SigCtx::Phantom, false));
                } else if ctx == SigCtx::Concrete {
                    stack.push((inner, SigCtx::Concrete, false));
                } else {
                    match tys.node(inner).map_err(|_| PolyError::Ty(TyError::NotInRecord(inner)))? {
                        PNode::Param(_) => stack.push((inner, SigCtx::BehindThinPtr, false)),
                        PNode::Adt(_, _) => {
                            // Behind `&`/`*`, `check_drop` is `false`, while `ByValue` ADTs
                            // (`&Option<T>`, `&ManuallyDrop<T>`) stay `SigCtx::ByValue` (`LayoutOnly`).
                            stack.push((inner, SigCtx::ByValue, false));
                        }
                        PNode::Slice(_) => stack.push((inner, SigCtx::Concrete, false)),
                        _ => stack.push((inner, SigCtx::ByValue, false)),
                    }
                }
            }
            PNode::Adt(k, l) => {
                let args = tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                if args.is_empty() {
                    continue;
                }
                if ctx == SigCtx::Phantom {
                    for &arg in args {
                        stack.push((arg, SigCtx::Phantom, false));
                    }
                } else if ctx == SigCtx::Concrete {
                    for &arg in args {
                        stack.push((arg, SigCtx::Concrete, false));
                    }
                } else if facts.phantom_data() == Some(k) {
                    for &arg in args {
                        stack.push((arg, SigCtx::Phantom, false));
                    }
                } else if facts.non_null() == Some(k) {
                    for &arg in args {
                        let child_ctx = match tys.node(arg).map_err(|_| PolyError::Ty(TyError::NotInRecord(arg)))? {
                            PNode::Param(_) => SigCtx::BehindThinPtr,
                            PNode::Slice(_) => SigCtx::Concrete,
                            _ => SigCtx::ByValue,
                        };
                        stack.push((arg, child_ctx, false));
                    }
                } else if facts.manually_drop() == Some(k) {
                    for &arg in args {
                        stack.push((arg, SigCtx::ByValue, false));
                    }
                } else if let Some((param_uses, has_drop_impl)) = facts.adt_summary(k) {
                    if !adt_deps.contains(&k) {
                        adt_deps.push(k);
                    }
                    if check_drop && has_drop_impl {
                        // By-value input of a Drop-implementing ADT (e.g. `Vec<T>`, `Box<T>`)
                        // could run custom `Drop::drop` observing `T`: keep Concrete.
                        for &arg in args {
                            stack.push((arg, SigCtx::Concrete, false));
                        }
                    } else if param_uses.len() == args.len() {
                        for (&arg, &pu) in args.iter().zip(param_uses.iter()) {
                            let (child_ctx, child_drop) = match pu {
                                AdtParamUse::Unused => (SigCtx::Phantom, false),
                                AdtParamUse::OpaquePtr => (SigCtx::BehindThinPtr, false),
                                AdtParamUse::ByValue => (SigCtx::ByValue, check_drop),
                                AdtParamUse::Concrete => (SigCtx::Concrete, false),
                            };
                            stack.push((arg, child_ctx, child_drop));
                        }
                    } else {
                        for &arg in args {
                            stack.push((arg, SigCtx::Concrete, false));
                        }
                    }
                } else {
                    for &arg in args {
                        stack.push((arg, SigCtx::Concrete, false));
                    }
                }
            }
            PNode::Tuple(l) | PNode::Record(_, l) => {
                let items = tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                for &child in items {
                    stack.push((child, ctx, check_drop));
                }
            }
            PNode::Union(l) => {
                let items = tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                for &child in items {
                    stack.push((child, ctx, false));
                }
            }
            PNode::Array(elem, len) => {
                stack.push((elem, ctx, check_drop));
                let len_ctx = if ctx == SigCtx::Phantom { SigCtx::Phantom } else { SigCtx::Concrete };
                stack.push((len, len_ctx, false));
            }
            PNode::Slice(elem) => {
                let next_ctx = if ctx == SigCtx::Phantom { SigCtx::Phantom } else { SigCtx::Concrete };
                stack.push((elem, next_ctx, false));
            }
            PNode::Pat(base, ranges) => {
                stack.push((base, ctx, check_drop));
                let items = tys.list(ranges).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(ranges)))?;
                for &r in items {
                    stack.push((r, SigCtx::Concrete, false));
                }
            }
            PNode::ConstValue { ty: cty, .. } => {
                let next_ctx = if ctx == SigCtx::Phantom { SigCtx::Phantom } else { SigCtx::Concrete };
                stack.push((cty, next_ctx, false));
            }
            PNode::FnPtr(l, _)
            | PNode::FnDef(_, l)
            | PNode::Alias { args: l, .. }
            | PNode::Opaque(_, l)
            | PNode::Dynamic(l)
            | PNode::ExTrait(_, l)
            | PNode::Closure { args: l, .. }
            | PNode::Coroutine { args: l, .. } => {
                let items = tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                for &child in items {
                    stack.push((child, SigCtx::Concrete, false));
                }
            }
            PNode::ExProj { args, term, .. } => {
                let items = tys.list(args).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(args)))?;
                for &child in items {
                    stack.push((child, SigCtx::Concrete, false));
                }
                stack.push((term, SigCtx::Concrete, false));
            }
            PNode::Future(_, a, b) => {
                stack.push((a, SigCtx::Concrete, false));
                stack.push((b, SigCtx::Concrete, false));
            }
        }
    }
    Ok(())
}

fn find_param_index(name: &str, param_pats: &[WitnessParamPat<'_>]) -> Option<usize> {
    param_pats
        .iter()
        .position(|pat| matches!(pat, WitnessParamPat::Ident(n) if *n == name))
}

fn is_field_step(tok: (&str, parser::SyntaxKind)) -> bool {
    tok.1 == parser::SyntaxKind::IDENT || tok.1 == parser::SyntaxKind::INT_NUMBER
}

/// Checks `[& [mut]] <param> (. (<ident> | <int>))+ [as <safe_cast>]*`.
fn is_pure_field_proj_expr(
    inner: &[(&str, parser::SyntaxKind)],
    param_pats: &[WitnessParamPat<'_>],
    param_names: &[Option<&str>],
) -> bool {
    if inner.is_empty() {
        return false;
    }
    let mut pos = 0usize;
    if inner.get(pos).map(|(t, _)| *t) == Some("&") {
        pos += 1;
        if inner.get(pos).map(|(t, _)| *t) == Some("mut") {
            pos += 1;
        }
    }
    let Some(&(base, _)) = inner.get(pos) else {
        return false;
    };
    if find_param_index(base, param_pats).is_none() {
        return false;
    }
    pos += 1;
    let mut field_steps = 0usize;
    while inner.get(pos).map(|(t, _)| *t) == Some(".") {
        let Some(&step) = inner.get(pos + 1) else {
            return false;
        };
        if !is_field_step(step) {
            return false;
        }
        // Reject method calls `self.foo(...)`.
        if matches!(inner.get(pos + 2).map(|(t, _)| *t), Some("(" | ":")) {
            return false;
        }
        pos += 2;
        field_steps += 1;
    }
    // Single-hop field projection only (`field_steps == 1`): multi-hop chains like
    // `&self.lock.data` (e.g. `ReentrantLockGuard<'_, T>::deref`) can auto-deref through an
    // `&Inner<T>` field whose `AdtParamUse` is `ByValue` into `Inner<T>`'s field offset, which
    // requires `layout_of(T)` and fails loudly (`Refusal::NoSize`) under `OpaqueThin`.
    if field_steps != 1 {
        return false;
    }
    // Optional safe cast suffix (`as *const T`, `as *mut T`, `as _`, `as usize`, etc.).
    while inner.get(pos).map(|(t, _)| *t) == Some("as") {
        pos += 1;
        if inner.get(pos).map(|(t, _)| *t) == Some("*") {
            if !matches!(inner.get(pos + 1).map(|(t, _)| *t), Some("const" | "mut")) {
                return false;
            }
            pos += 2;
            if inner.get(pos).map(|(t, _)| *t) == Some("(")
                && inner.get(pos + 1).map(|(t, _)| *t) == Some(")")
            {
                pos += 2;
            } else if let Some(&(ty_tok, _)) = inner.get(pos)
                && (ty_tok == "_"
                    || matches!(ty_tok, "u8" | "u16" | "u32" | "u64" | "usize" | "i8" | "i16" | "i32" | "i64" | "isize")
                    || param_names.iter().any(|pn| *pn == Some(ty_tok)))
            {
                pos += 1;
            } else {
                return false;
            }
        } else if let Some(&(ty_tok, _)) = inner.get(pos)
            && matches!(ty_tok, "_" | "usize" | "isize" | "u8" | "u16" | "u32" | "u64" | "i8" | "i16" | "i32" | "i64")
        {
            pos += 1;
        } else {
            return false;
        }
    }
    pos == inner.len()
}

/// Matches `NonNull::as_ptr`: `<path>::transmute [::<Self, *(mut|const) T>] (self)`.
fn match_nonnull_transmute_as_ptr(
    inner: &[(&str, parser::SyntaxKind)],
    param_pats: &[WitnessParamPat<'_>],
    param_names: &[Option<&str>],
    sig: &blaze_typeck::FnSig<'_>,
    facts: &dyn AnalysisFacts,
) -> Option<usize> {
    if sig.inputs.len() != 1 || inner.len() < 4 || inner.last().map(|(t, _)| *t) != Some(")") {
        return None;
    }
    let PNode::Ptr(_, out_inner) = sig.types.node(sig.output).ok()? else {
        return None;
    };
    let PNode::Param(out_p) = sig.types.node(out_inner).ok()? else {
        return None;
    };
    let p_idx = blaze_own::blaze_int::idx(out_p);
    let t_name = (*param_names.get(p_idx)?)?;
    // Input must be an `OpaquePtr` ADT (like `NonNull<T>`).
    let PNode::Adt(adt_k, args_l) = sig.types.node(sig.inputs[0]).ok()? else {
        return None;
    };
    let is_opaque_adt = facts.non_null() == Some(adt_k)
        || facts.adt_summary(adt_k).is_some_and(|(uses, has_drop)| {
            !has_drop
                && sig
                    .types
                    .list(args_l)
                    .ok()
                    .is_some_and(|args| {
                        uses.len() == args.len()
                            && uses.iter().zip(args.iter()).any(|(&u, &a)| {
                                u == AdtParamUse::OpaquePtr
                                    && matches!(sig.types.node(a), Ok(PNode::Param(p)) if p == out_p)
                            })
                    })
        });
    if !is_opaque_adt {
        return None;
    }
    let WitnessParamPat::Ident(p0) = param_pats[0] else {
        return None;
    };
    // Check trailing `(p0)`.
    if inner.len() < 4
        || inner[inner.len() - 3].0 != "("
        || inner[inner.len() - 2].0 != p0
        || inner[inner.len() - 1].0 != ")"
    {
        return None;
    }
    let callee = &inner[..inner.len() - 3];
    // Either `<path>::transmute` or `<path>::transmute::<Self, *(mut|const) T>`.
    if let Some(turbo) = callee.iter().position(|(t, _)| *t == "<") {
        if turbo < 3 || callee[turbo - 1].0 != ":" || callee[turbo - 2].0 != ":" {
            return None;
        }
        if path_last_ident(&callee[..turbo - 2]) != Some("transmute") {
            return None;
        }
        let gen_args = &callee[turbo..];
        if gen_args.len() == 7
            && gen_args[0].0 == "<"
            && gen_args[1].0 == "Self"
            && gen_args[2].0 == ","
            && gen_args[3].0 == "*"
            && matches!(gen_args[4].0, "mut" | "const")
            && gen_args[5].0 == t_name
            && gen_args[6].0 == ">"
        {
            return Some(p_idx);
        }
        None
    } else if path_last_ident(callee) == Some("transmute") {
        Some(p_idx)
    } else {
        None
    }
}

/// Matches `alloc::vec::Vec::len`:
/// `let <id> = self.<field>; unsafe { <path>::assume(<id> <= <T>::MAX_SLICE_LEN) }; <id>`.
fn match_vec_len_assume_body(
    inner: &[(&str, parser::SyntaxKind)],
    param_pats: &[WitnessParamPat<'_>],
    param_names: &[Option<&str>],
    sig: &blaze_typeck::FnSig<'_>,
) -> Option<usize> {
    if sig.inputs.len() != 1 || !is_usize_pty(sig.types, sig.output) {
        return None;
    }
    let WitnessParamPat::Ident(p0) = param_pats[0] else {
        return None;
    };
    // `let id = p0 . field ;`
    if inner.len() < 12
        || inner[0].0 != "let"
        || inner[1].1 != parser::SyntaxKind::IDENT
        || inner[2].0 != "="
        || inner[3].0 != p0
        || inner[4].0 != "."
        || !is_field_step(inner[5])
        || inner[6].0 != ";"
    {
        return None;
    }
    let var_id = inner[1].0;
    if inner.last().map(|(t, _)| *t) != Some(var_id) {
        return None;
    }
    // Middle statement: `unsafe { <path>::assume(var_id <= T::MAX_SLICE_LEN) } ;`
    let mid = inner.get(7..inner.len() - 1)?;
    let mid = strip_unsafe_and_semi(mid);
    let ("assume", args) = match_simple_call(mid)? else {
        return None;
    };
    if args.len() == 7
        && args[0].0 == var_id
        && args[1].0 == "<"
        && args[2].0 == "="
        && args[4].0 == ":"
        && args[5].0 == ":"
        && args[6].0 == "MAX_SLICE_LEN"
    {
        let t_tok = args[3].0;
        return param_names.iter().position(|pn| *pn == Some(t_tok));
    }
    None
}

/// Matches pure struct/tuple constructors: `Self(a, PhantomData)` or `ManuallyDrop { value }`.
fn is_pure_ctor_expr(
    inner: &[(&str, parser::SyntaxKind)],
    param_pats: &[WitnessParamPat<'_>],
    param_names: &[Option<&str>],
) -> bool {
    if inner.len() < 3 {
        return false;
    }
    let last = inner.last().map(|(t, _)| *t);
    let (open_ch, close_ch) = match last {
        Some(")") => ("(", ")"),
        Some("}") => ("{", "}"),
        _ => return false,
    };
    let Some(open_idx) = inner.iter().position(|(t, _)| *t == open_ch) else {
        return false;
    };
    if open_idx == 0 || skip_balanced_delim(inner, open_idx, open_ch, close_ch) != Some(inner.len() - 1) {
        return false;
    }
    // Constructor head must be `Self` or a plain path (no turbofish).
    let head = &inner[..open_idx];
    let head_ok = (head.len() == 1 && head[0].0 == "Self")
        || path_last_ident(head).is_some_and(|id| {
            id.as_bytes().first().is_some_and(u8::is_ascii_uppercase)
        });
    if !head_ok {
        return false;
    }
    let Some(body_inside) = inner.get(open_idx + 1..inner.len() - 1) else {
        return false;
    };
    let is_ctor_atom = |expr: &[(&str, parser::SyntaxKind)]| -> bool {
        if expr.is_empty() {
            return false;
        }
        // Parameter ident (`value`, `raw`, `ptr`)
        if expr.len() == 1 && find_param_index(expr[0].0, param_pats).is_some() {
            return true;
        }
        // Literal (`0`, `true`, `false`)
        if expr.len() == 1
            && (expr[0].1 == parser::SyntaxKind::INT_NUMBER || matches!(expr[0].0, "true" | "false"))
        {
            return true;
        }
        // `PhantomData` / `core::marker::PhantomData`
        if path_last_ident(expr) == Some("PhantomData") {
            return true;
        }
        // Pure field projection (`self.0`, `self.len`, `ptr as *const T`)
        if is_pure_field_proj_expr(expr, param_pats, param_names) {
            return true;
        }
        // `<param> as *(const|mut) (T | _)`
        if expr.len() == 5
            && find_param_index(expr[0].0, param_pats).is_some()
            && expr[1].0 == "as"
            && expr[2].0 == "*"
            && matches!(expr[3].0, "const" | "mut")
            && (expr[4].0 == "_" || param_names.iter().any(|pn| *pn == Some(expr[4].0)))
        {
            return true;
        }
        false
    };

    // Split top-level comma-separated items inside `(...)` or `{...}`.
    let mut start = 0usize;
    let mut i = 0usize;
    while i <= body_inside.len() {
        let at_end = i == body_inside.len();
        let is_comma = !at_end && body_inside[i].0 == ",";
        if at_end || is_comma {
            let item = &body_inside[start..i];
            if !item.is_empty() {
                if open_ch == "{" {
                    // Shorthand `field` (must be param ident) or `field: expr`.
                    if item.len() == 1 {
                        if find_param_index(item[0].0, param_pats).is_none() {
                            return false;
                        }
                    } else if item.len() >= 3
                        && item[0].1 == parser::SyntaxKind::IDENT
                        && item[1].0 == ":"
                    {
                        if !is_ctor_atom(&item[2..]) {
                            return false;
                        }
                    } else {
                        return false;
                    }
                } else if !is_ctor_atom(item) {
                    return false;
                }
            }
            start = i + 1;
        }
        i += 1;
    }
    true
}

/// Matches `[!] matches!([*] <param>, <simple_enum_pat>)` returning `bool`.
fn is_whitelisted_matches_macro(
    inner: &[(&str, parser::SyntaxKind)],
    param_pats: &[WitnessParamPat<'_>],
    sig: &blaze_typeck::FnSig<'_>,
) -> bool {
    if !matches!(sig.types.node(sig.output), Ok(PNode::Bool)) {
        return false;
    }
    let slice = if inner.first().map(|(t, _)| *t) == Some("!") {
        inner.get(1..).unwrap_or(&[])
    } else {
        inner
    };
    if slice.len() < 6
        || slice[0].0 != "matches"
        || slice[1].0 != "!"
        || slice[2].0 != "("
        || slice.last().map(|(t, _)| *t) != Some(")")
        || skip_balanced_delim(slice, 2, "(", ")") != Some(slice.len() - 1)
    {
        return false;
    }
    let Some(args) = slice.get(3..slice.len() - 1) else {
        return false;
    };
    let Some(comma) = args.iter().position(|(t, _)| *t == ",") else {
        return false;
    };
    let scrut = &args[..comma];
    let pat = &args[comma + 1..];
    let scrut_ok = match scrut {
        [(p, _)] => find_param_index(p, param_pats).is_some(),
        [("*", _), (p, _)] => find_param_index(p, param_pats).is_some(),
        _ => false,
    };
    if !scrut_ok {
        return false;
    }
    let mut bound: [&str; 4] = [""; 4];
    let mut bound_len = 0usize;
    parse_simple_enum_pat(pat, &mut bound, &mut bound_len)
}

/// Matches a simple enum variant pattern without guards or literal payload patterns:
/// `_` | `[Path::]Variant [ ( (_ | .. | [ref [mut]] ident),* ) | { .. } ]`.
fn parse_simple_enum_pat<'t>(
    pat: &[(&'t str, parser::SyntaxKind)],
    bound: &mut [&'t str; 4],
    bound_len: &mut usize,
) -> bool {
    if pat.is_empty() {
        return false;
    }
    if pat.len() == 1 && pat[0].0 == "_" {
        return true;
    }
    // Split optional payload `(...)` or `{ .. }` from variant path.
    let (head, payload) = if let Some(open) = pat.iter().position(|(t, _)| matches!(*t, "(" | "{")) {
        let close_ch = if pat[open].0 == "(" { ")" } else { "}" };
        if skip_balanced_delim(pat, open, pat[open].0, close_ch) != Some(pat.len() - 1) {
            return false;
        }
        (&pat[..open], Some((pat[open].0, &pat[open + 1..pat.len() - 1])))
    } else {
        (pat, None)
    };
    let head_ok = path_last_ident(head).is_some_and(|id| {
        id.as_bytes().first().is_some_and(u8::is_ascii_uppercase)
    });
    if !head_ok {
        return false;
    }
    let Some((delim, inside)) = payload else {
        return true;
    };
    if delim == "{" {
        return inside.len() == 2 && inside[0].0 == "." && inside[1].0 == ".";
    }
    let mut start = 0usize;
    let mut i = 0usize;
    while i <= inside.len() {
        let at_end = i == inside.len();
        let is_comma = !at_end && inside[i].0 == ",";
        if at_end || is_comma {
            let elem = &inside[start..i];
            if !elem.is_empty() {
                match elem {
                    [("_", _)] | [(".", _), (".", _)] => {}
                    [(id, parser::SyntaxKind::IDENT)]
                    | [("ref", _), (id, parser::SyntaxKind::IDENT)]
                    | [("ref", _), ("mut", _), (id, parser::SyntaxKind::IDENT)] => {
                        if *bound_len >= bound.len() {
                            return false;
                        }
                        bound[*bound_len] = id;
                        *bound_len += 1;
                    }
                    _ => return false,
                }
            }
            start = i + 1;
        }
        i += 1;
    }
    true
}

/// Matches pure structural enum `match`: `match [*] <param> { <arm>, ... }`.
fn is_pure_enum_match_expr(
    inner: &[(&str, parser::SyntaxKind)],
    param_pats: &[WitnessParamPat<'_>],
) -> bool {
    if inner.len() < 6 || inner[0].0 != "match" || inner.last().map(|(t, _)| *t) != Some("}") {
        return false;
    }
    let (brace_idx, scrut_ok) = if inner.get(1).map(|(t, _)| *t) == Some("*")
        && inner.get(2).is_some_and(|(p, _)| find_param_index(p, param_pats).is_some())
        && inner.get(3).map(|(t, _)| *t) == Some("{")
    {
        (3usize, true)
    } else if inner.get(1).is_some_and(|(p, _)| find_param_index(p, param_pats).is_some())
        && inner.get(2).map(|(t, _)| *t) == Some("{")
    {
        (2usize, true)
    } else {
        (0usize, false)
    };
    if !scrut_ok || skip_balanced_delim(inner, brace_idx, "{", "}") != Some(inner.len() - 1) {
        return false;
    }
    let Some(arms_toks) = inner.get(brace_idx + 1..inner.len() - 1) else {
        return false;
    };
    if arms_toks.is_empty() {
        return false;
    }
    let mut pos = 0usize;
    let mut arm_count = 0usize;
    while pos < arms_toks.len() {
        // Find top-level `=>` (`=` `>`).
        let mut arrow = None;
        let mut depth = 0usize;
        let mut k = pos;
        while k < arms_toks.len() {
            match arms_toks[k].0 {
                "(" | "{" | "[" => depth += 1,
                ")" | "}" | "]" => depth = depth.saturating_sub(1),
                "=" if depth == 0 && arms_toks.get(k + 1).map(|(t, _)| *t) == Some(">") => {
                    arrow = Some(k);
                    break;
                }
                "if" if depth == 0 => return false, // No match guards!
                _ => {}
            }
            k += 1;
        }
        let Some(arrow_idx) = arrow else {
            return false;
        };
        let pat = &arms_toks[pos..arrow_idx];
        let mut bound: [&str; 4] = [""; 4];
        let mut bound_len = 0usize;
        if !parse_simple_enum_pat(pat, &mut bound, &mut bound_len) {
            return false;
        }
        // Find end of arm RHS (top-level `,` or end of `arms_toks`).
        let rhs_start = arrow_idx + 2;
        let mut rhs_end = rhs_start;
        depth = 0;
        while rhs_end < arms_toks.len() {
            match arms_toks[rhs_end].0 {
                "(" | "{" | "[" => depth += 1,
                ")" | "}" | "]" => depth = depth.saturating_sub(1),
                "," if depth == 0 => break,
                _ => {}
            }
            rhs_end += 1;
        }
        let rhs = &arms_toks[rhs_start..rhs_end];
        if !is_pure_match_arm_rhs(rhs, &bound[..bound_len], param_pats) {
            return false;
        }
        arm_count += 1;
        pos = if rhs_end < arms_toks.len() && arms_toks[rhs_end].0 == "," {
            rhs_end + 1
        } else {
            rhs_end
        };
    }
    arm_count > 0
}

fn is_pure_match_arm_rhs(
    rhs: &[(&str, parser::SyntaxKind)],
    bound: &[&str],
    param_pats: &[WitnessParamPat<'_>],
) -> bool {
    if rhs.is_empty() {
        return false;
    }
    let is_val_ident = |tok: &str| {
        bound.contains(&tok) || find_param_index(tok, param_pats).is_some()
    };
    // Bool / int literal or bound/param identifier.
    if rhs.len() == 1 {
        let (t, kind) = rhs[0];
        if matches!(t, "true" | "false")
            || kind == parser::SyntaxKind::INT_NUMBER
            || is_val_ident(t)
        {
            return true;
        }
    }
    // Unit enum variant (`None`, `Option::None`).
    if path_last_ident(rhs).is_some_and(|id| id.as_bytes().first().is_some_and(u8::is_ascii_uppercase)) {
        return true;
    }
    // 1-arg enum variant ctor (`Some(x)`, `Ok(x)`, `Err(e)`).
    if let Some(open) = rhs.iter().position(|(t, _)| *t == "(")
        && open > 0
        && skip_balanced_delim(rhs, open, "(", ")") == Some(rhs.len() - 1)
        && path_last_ident(&rhs[..open]).is_some_and(|id| id.as_bytes().first().is_some_and(u8::is_ascii_uppercase))
        && let Some([(arg_tok, _)]) = rhs.get(open + 1..rhs.len() - 1)
        && is_val_ident(arg_tok)
    {
        return true;
    }
    false
}

/// Matches `<param>.<field> (== | != | < | <= | > | >=) <int_lit>` returning `bool` ONLY when
/// `facts.adt_field_is_primitive(adt_k, field)` proves the field is a built-in primitive.
fn is_pure_primitive_field_cmp(
    inner: &[(&str, parser::SyntaxKind)],
    param_pats: &[WitnessParamPat<'_>],
    input_adts: &[Option<(ItemKey, bool, bool)>],
    sig: &blaze_typeck::FnSig<'_>,
    facts: &dyn AnalysisFacts,
) -> bool {
    if !matches!(sig.types.node(sig.output), Ok(PNode::Bool)) {
        return false;
    }
    let Some(k) = inner.first().and_then(|(t, _)| find_param_index(t, param_pats)) else {
        return false;
    };
    let Some((adt_k, _, _)) = input_adts.get(k).copied().flatten() else {
        return false;
    };
    if inner.get(1).map(|(t, _)| *t) != Some(".")
        || !inner.get(2).copied().is_some_and(is_field_step)
        || !facts.adt_field_is_primitive(adt_k, inner[2].0)
    {
        return false;
    }
    // Single-char ops `<`, `>` (len 5) or two-char ops `==`, `!=`, `<=`, `>=` (len 6).
    let op_and_lit = match inner.get(3..) {
        Some([("<" | ">", _), (_, parser::SyntaxKind::INT_NUMBER)]) => true,
        Some([("=" | "!" | "<" | ">", _), ("=", _), (_, parser::SyntaxKind::INT_NUMBER)]) => true,
        _ => false,
    };
    op_and_lit
}

/// Matches `<mut_ref_adt_param>.<field> = <val_param>` returning `()` on a `!has_drop_impl` ADT.
fn match_pure_field_setter(
    inner: &[(&str, parser::SyntaxKind)],
    param_pats: &[WitnessParamPat<'_>],
    input_adts: &[Option<(ItemKey, bool, bool)>],
    sig: &blaze_typeck::FnSig<'_>,
) -> Option<usize> {
    if !is_unit_pty(sig.types, sig.output) || inner.len() != 5 {
        return None;
    }
    let dst_k = find_param_index(inner[0].0, param_pats)?;
    let (_, is_mut_ref, has_drop) = input_adts.get(dst_k).copied().flatten()?;
    if !is_mut_ref || has_drop {
        return None;
    }
    if inner[1].0 != "." || !is_field_step(inner[2]) || inner[3].0 != "=" {
        return None;
    }
    find_param_index(inner[4].0, param_pats)
}

/// Matches trivial direct move / copy / discard / empty bodies on ADT/impl params.
fn is_pure_direct_move_or_empty(
    inner: &[(&str, parser::SyntaxKind)],
    param_pats: &[WitnessParamPat<'_>],
    sig: &blaze_typeck::FnSig<'_>,
) -> bool {
    if inner.is_empty() {
        return is_unit_pty(sig.types, sig.output);
    }
    // `let _ = <param>`
    if inner.len() == 4
        && inner[0].0 == "let"
        && inner[1].0 == "_"
        && inner[2].0 == "="
        && find_param_index(inner[3].0, param_pats).is_some()
        && is_unit_pty(sig.types, sig.output)
    {
        return true;
    }
    // `<param>` or `return <param>`
    if inner.len() == 1
        && let Some(k) = find_param_index(inner[0].0, param_pats)
        && sig.inputs.get(k) == Some(&sig.output)
    {
        return true;
    }
    if inner.len() == 2
        && inner[0].0 == "return"
        && let Some(k) = find_param_index(inner[1].0, param_pats)
        && sig.inputs.get(k) == Some(&sig.output)
    {
        return true;
    }
    // `*<param>` (e.g. `fn get_copy(&self) -> Self { *self }`)
    if inner.len() == 2
        && inner[0].0 == "*"
        && let Some(k) = find_param_index(inner[1].0, param_pats)
        && let Some(&in_ty) = sig.inputs.get(k)
        && matches!(sig.types.node(in_ty), Ok(PNode::Ref(_, target) | PNode::Ptr(_, target)) if target == sig.output)
    {
        return true;
    }
    false
}

fn is_direct_tuple_return_var(
    inner: &[(&str, parser::SyntaxKind)],
    idx: usize,
    param_pats: &[WitnessParamPat<'_>],
    sig: &blaze_typeck::FnSig<'_>,
) -> bool {
    let Ok(PNode::Tuple(out_list)) = sig.types.node(sig.output) else {
        return false;
    };
    let Ok(out_elems) = sig.types.list(out_list) else {
        return false;
    };
    if out_elems.is_empty() || inner.len() < 3 || inner[0].0 != "(" || inner.last().map(|(t, _)| *t) != Some(")") {
        return false;
    }
    let Some(inside) = inner.get(1..inner.len() - 1) else {
        return false;
    };
    if idx == 0 || idx + 1 >= inner.len() {
        return false;
    }
    // Every element of `(a, b, ...)` must be a plain input parameter ident matching `out_elems[pos]`.
    let mut pos = 0usize;
    let mut elem_i = 0usize;
    while let Some(&(ident, _)) = inside.get(pos) {
        let Some(&out_ty) = out_elems.get(elem_i) else {
            return false;
        };
        let Some(p_idx) = param_pats.iter().position(|pat| matches!(pat, WitnessParamPat::Ident(n) if *n == ident)) else {
            return false;
        };
        if sig.inputs.get(p_idx) != Some(&out_ty) {
            return false;
        }
        elem_i += 1;
        pos += 1;
        if let Some(&(sep, _)) = inside.get(pos) {
            if sep != "," {
                return false;
            }
            pos += 1;
        }
    }
    elem_i == out_elems.len()
}

/// Adapts the capability vector to the portable type table's child visitor.
struct TypeChildren<'a, 'v>(&'v mut CapVec<PTy>, Alloc<'a>);

impl Extend<PTy> for TypeChildren<'_, '_> {
    fn extend<I: IntoIterator<Item = PTy>>(&mut self, iter: I) {
        with alloc = self.1 {
            self.0.extend_from_iter(iter);
        }
    }
}

fn mark_all_params_in_ty(
    root: PTy,
    tys: PTys<'_>,
    flag: ParamUse,
    usage: &mut [ParamUse],
    scratch: Alloc<'_>,
) -> Result<(), PolyError> {
    with alloc = scratch {
        let mut stack = Covariant::new(CapVec::with_capacity(16), alloc);
        let mut children = Covariant::new(CapVec::new(), alloc);
        stack.push(root);
        let mut visited = 0usize;
        let param_count_u32 = blaze_own::blaze_int::Int::saturate::<u32>(usage.len());
        while let Some(ty) = stack.pop() {
            visited += 1;
            if visited > MAX_TYPE_WALK_NODES {
                return Err(PolyError::TypeWalkCap { cap: MAX_TYPE_WALK_NODES });
            }
            let node = tys.node(ty).map_err(|_| PolyError::Ty(TyError::NotInRecord(ty)))?;
            match node {
                PNode::Param(i) => {
                    let idx = blaze_own::blaze_int::idx(i);
                    let Some(slot) = usage.get_mut(idx) else {
                        return Err(PolyError::ParamOutOfRange { index: i, param_count: param_count_u32 });
                    };
                    *slot |= flag;
                }
                PNode::ConstParam(i) => {
                    let idx = blaze_own::blaze_int::idx(i);
                    let Some(slot) = usage.get_mut(idx) else {
                        return Err(PolyError::ParamOutOfRange { index: i, param_count: param_count_u32 });
                    };
                    *slot |= ParamUse::CONST_PARAM;
                }
                _ => {
                    children.clear();
                    if tys.children_of(node, &mut TypeChildren(&mut children, alloc)).is_ok() {
                        for &c in children.iter() {
                            stack.push(c);
                        }
                    }
                }
            }
        }
        Ok(())
    }
    }

fn witness_free_walk_sig_ty(
    root: PTy,
    tys: PTys<'_>,
    phantom_data: Option<ItemKey>,
    allow_phantom: bool,
    usage: &mut [ParamUse],
) -> Result<(), PolyError> using alloc: Alloc<'_> {
    let mut stack = Covariant::new(CapVec::with_capacity(16), alloc);
    stack.push((root, WalkCtx::ByValue));
    let mut visited: usize = 0;
    while let Some((ty, ctx)) = stack.pop() {
        visited += 1;
        if visited > MAX_TYPE_WALK_NODES {
            return Err(PolyError::TypeWalkCap { cap: MAX_TYPE_WALK_NODES });
        }
        let node = tys.node(ty).map_err(|_| PolyError::Ty(TyError::NotInRecord(ty)))?;
        match node {
            PNode::Bool
            | PNode::Char
            | PNode::Int(_)
            | PNode::Uint(_)
            | PNode::Float(_)
            | PNode::Str
            | PNode::Never
            | PNode::Foreign(_)
            | PNode::ExAuto(_)
            | PNode::Infer
            | PNode::Error => {}
            PNode::Param(i) => {
                let idx = i as usize;
                if idx >= usage.len() {
                    return Err(PolyError::ParamOutOfRange { index: i, param_count: usage.len() as u32 });
                }
                let flag = match ctx {
                    WalkCtx::Phantom => ParamUse::PHANTOM,
                    WalkCtx::BehindThinPtr => ParamUse::OPAQUE_PTR,
                    WalkCtx::ByValue | WalkCtx::Concrete => ParamUse::UNANALYZED_CALLEE,
                };
                usage[idx] |= flag;
            }
            PNode::ConstParam(i) => {
                let idx = i as usize;
                if idx >= usage.len() {
                    return Err(PolyError::ParamOutOfRange { index: i, param_count: usage.len() as u32 });
                }
                usage[idx] |= ParamUse::CONST_PARAM;
            }
            PNode::Ref(_, inner) | PNode::OutRef(inner) | PNode::Ptr(_, inner) => {
                let next_ctx = if ctx == WalkCtx::Phantom {
                    WalkCtx::Phantom
                } else if ctx == WalkCtx::ByValue
                    && matches!(tys.node(inner), Ok(PNode::Param(_)))
                {
                    WalkCtx::BehindThinPtr
                } else {
                    WalkCtx::Concrete
                };
                stack.push((inner, next_ctx));
            }
            PNode::Adt(k, l) => {
                let args = tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                let is_direct_phantom = allow_phantom
                    && ctx == WalkCtx::ByValue
                    && phantom_data == Some(k)
                    && args.len() == 1
                    && matches!(tys.node(args[0]), Ok(PNode::Param(_)));
                let next_ctx = if is_direct_phantom {
                    WalkCtx::Phantom
                } else {
                    WalkCtx::Concrete
                };
                for &arg in args {
                    stack.push((arg, next_ctx));
                }
            }
            PNode::Tuple(l)
            | PNode::Record(_, l)
            | PNode::Union(l)
            | PNode::FnPtr(l, _)
            | PNode::FnDef(_, l) => {
                let items = tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                let next_ctx = if ctx == WalkCtx::Phantom { WalkCtx::Phantom } else { WalkCtx::Concrete };
                for &child in items {
                    stack.push((child, next_ctx));
                }
            }
            PNode::Alias { args: l, .. }
            | PNode::Opaque(_, l)
            | PNode::Dynamic(l)
            | PNode::ExTrait(_, l)
            | PNode::Closure { args: l, .. }
            | PNode::Coroutine { args: l, .. } => {
                let items = tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                for &child in items {
                    stack.push((child, WalkCtx::Concrete));
                }
            }
            PNode::Array(elem, len) => {
                let next_ctx = if ctx == WalkCtx::Phantom { WalkCtx::Phantom } else { WalkCtx::Concrete };
                stack.push((elem, next_ctx));
                stack.push((len, next_ctx));
            }
            PNode::Slice(elem) => {
                let next_ctx = if ctx == WalkCtx::Phantom { WalkCtx::Phantom } else { WalkCtx::Concrete };
                stack.push((elem, next_ctx));
            }
            PNode::Pat(base, ranges) => {
                let next_ctx = if ctx == WalkCtx::Phantom { WalkCtx::Phantom } else { WalkCtx::Concrete };
                stack.push((base, next_ctx));
                let items = tys.list(ranges).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(ranges)))?;
                for &r in items {
                    stack.push((r, next_ctx));
                }
            }
            PNode::ConstValue { ty: cty, .. } => {
                let next_ctx = if ctx == WalkCtx::Phantom { WalkCtx::Phantom } else { WalkCtx::Concrete };
                stack.push((cty, next_ctx));
            }
            PNode::ExProj { args, term, .. } => {
                let items = tys.list(args).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(args)))?;
                for &child in items {
                    stack.push((child, WalkCtx::Concrete));
                }
                stack.push((term, WalkCtx::Concrete));
            }
            PNode::Future(_, a, b) => {
                stack.push((a, WalkCtx::Concrete));
                stack.push((b, WalkCtx::Concrete));
            }
        }
    }
    Ok(())
}

fn skip_balanced_delim(
    toks: &[(&str, parser::SyntaxKind)],
    start: usize,
    open: &str,
    close: &str,
) -> Option<usize> {
    if toks.get(start).map(|(t, _)| *t) != Some(open) {
        return None;
    }
    let mut depth: usize = 0;
    for (i, &(t, _)) in toks.iter().enumerate().skip(start) {
        if t == open {
            depth += 1;
        } else if t == close {
            depth = depth.checked_sub(1)?;
            if depth == 0 {
                return Some(i);
            }
        }
    }
    None
}

fn find_matching_open_brace(toks: &[(&str, parser::SyntaxKind)], close_idx: usize) -> Option<usize> {
    if toks.get(close_idx).map(|(t, _)| *t) != Some("}") {
        return None;
    }
    let mut depth: usize = 0;
    for i in (0..=close_idx).rev() {
        match toks[i].0 {
            "}" => depth += 1,
            "{" => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

#[derive(Clone, Copy)]
struct OwnGenericParam<'t> {
    name: Option<&'t str>,
    decl_idx: usize,
    suffix_end: usize,
}

fn is_trivial_inline_bounds(suffix: &[(&str, parser::SyntaxKind)]) -> bool {
    use parser::SyntaxKind;

    if suffix.is_empty() {
        return true;
    }
    if suffix[0].0 != ":" {
        return false;
    }
    let mut i = 1usize;
    let mut saw_bound = false;
    while i < suffix.len() {
        if saw_bound {
            if suffix[i].0 != "+" {
                return false;
            }
            i += 1;
            if i == suffix.len() {
                return true;
            }
        }
        if suffix[i].1 == SyntaxKind::LIFETIME_IDENT {
            i += 1;
            saw_bound = true;
        } else if suffix[i].0 == "?" && suffix.get(i + 1).map(|(t, _)| *t) == Some("Sized") {
            i += 2;
            saw_bound = true;
        } else {
            // Accept pure layout/sizing marker bounds `Sized`, `PointeeSized`, `MetaSized`, `Thin`
            // (plain or `::`-qualified, e.g. `core::marker::PointeeSized`, `ptr::Thin`).
            let start = i;
            let mut j = i;
            if suffix.get(j).map(|(t, _)| *t) == Some(":") && suffix.get(j + 1).map(|(t, _)| *t) == Some(":") {
                j += 2;
            }
            let mut last_ident: Option<&str> = None;
            while let Some(&(tok, kind)) = suffix.get(j) {
                if kind != SyntaxKind::IDENT && !matches!(tok, "crate" | "super" | "self") {
                    break;
                }
                last_ident = Some(tok);
                j += 1;
                if suffix.get(j).map(|(t, _)| *t) == Some(":") && suffix.get(j + 1).map(|(t, _)| *t) == Some(":") {
                    j += 2;
                } else {
                    break;
                }
            }
            if j > start
                && matches!(last_ident, Some("Sized" | "PointeeSized" | "MetaSized" | "Thin"))
                && !matches!(suffix.get(j).map(|(t, _)| *t), Some("<" | "("))
            {
                i = j;
                saw_bound = true;
            } else {
                return false;
            }
        }
    }
    saw_bound
}

fn parse_own_generic_names<'t>(
    toks: &[(&'t str, parser::SyntaxKind)],
    open_angle: usize,
    out: &mut CapVec<OwnGenericParam<'t>>,
) -> Option<usize> using alloc: Alloc<'_> {
    use parser::SyntaxKind;

    if toks.get(open_angle).map(|(t, _)| *t) != Some("<") {
        return None;
    }
    let mut angle_depth: usize = 1;
    let mut paren_depth: usize = 0;
    let mut bracket_depth: usize = 0;
    let mut brace_depth: usize = 0;
    let mut at_param_start = true;
    let mut open_last_param: Option<usize> = None;
    let mut i = open_angle + 1;
    while i < toks.len() {
        let (t, kind) = toks[i];
        if angle_depth == 1 && paren_depth == 0 && bracket_depth == 0 && brace_depth == 0 {
            if t == ">" && !matches!(toks[i - 1].0, "-" | "=") {
                if let Some(idx) = open_last_param.take() {
                    out[idx].suffix_end = i;
                }
                return Some(i);
            }
            if t == "," {
                if let Some(idx) = open_last_param.take() {
                    out[idx].suffix_end = i;
                }
                at_param_start = true;
                i += 1;
                continue;
            }
            if at_param_start {
                if t == "#" && toks.get(i + 1).map(|(n, _)| *n) == Some("[") {
                    let end = skip_balanced_delim(toks, i + 1, "[", "]")?;
                    i = end + 1;
                    continue;
                }
                at_param_start = false;
                if kind == SyntaxKind::LIFETIME_IDENT {
                    i += 1;
                    continue;
                } else if t == "const" {
                    out.push(OwnGenericParam { name: None, decl_idx: i, suffix_end: i });
                    i += 1;
                    continue;
                } else if kind == SyntaxKind::IDENT {
                    let idx = out.len();
                    out.push(OwnGenericParam { name: Some(t), decl_idx: i, suffix_end: i });
                    open_last_param = Some(idx);
                    i += 1;
                    continue;
                } else {
                    return None;
                }
            }
        }
        match t {
            "(" => paren_depth += 1,
            ")" => paren_depth = paren_depth.checked_sub(1)?,
            "[" => bracket_depth += 1,
            "]" => bracket_depth = bracket_depth.checked_sub(1)?,
            "{" => brace_depth += 1,
            "}" => brace_depth = brace_depth.checked_sub(1)?,
            "<" if paren_depth == 0 && bracket_depth == 0 && brace_depth == 0 => angle_depth += 1,
            ">" if paren_depth == 0 && bracket_depth == 0 && brace_depth == 0
                && !matches!(toks[i - 1].0, "-" | "=") =>
            {
                angle_depth = angle_depth.checked_sub(1)?;
                if angle_depth == 0 {
                    if let Some(idx) = open_last_param.take() {
                        out[idx].suffix_end = i;
                    }
                    return Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

#[derive(Clone, Copy)]
enum WitnessParamPat<'t> {
    Wildcard,
    Ident(&'t str),
    Complex,
}

fn extract_param_patterns<'t>(
    params: &[(&'t str, parser::SyntaxKind)],
    out: &mut CapVec<WitnessParamPat<'t>>,
) -> bool using alloc: Alloc<'_> {
    let mut start: usize = 0;
    let mut paren: usize = 0;
    let mut bracket: usize = 0;
    let mut brace: usize = 0;
    let mut angle: usize = 0;
    let mut i: usize = 0;
    while i <= params.len() {
        let at_end = i == params.len();
        let is_comma = !at_end
            && paren == 0
            && bracket == 0
            && brace == 0
            && angle == 0
            && params[i].0 == ",";
        if at_end || is_comma {
            let slice = &params[start..i];
            if !slice.is_empty() {
                out.push(classify_param_slice(slice));
            }
            start = i + 1;
            i += 1;
            continue;
        }
        let t = params[i].0;
        match t {
            "(" => paren += 1,
            ")" => {
                let Some(next) = paren.checked_sub(1) else { return false };
                paren = next;
            }
            "[" => bracket += 1,
            "]" => {
                let Some(next) = bracket.checked_sub(1) else { return false };
                bracket = next;
            }
            "{" => brace += 1,
            "}" => {
                let Some(next) = brace.checked_sub(1) else { return false };
                brace = next;
            }
            "<" if paren == 0 && bracket == 0 && brace == 0 => angle += 1,
            ">" if paren == 0 && bracket == 0 && brace == 0 && (i == 0 || !matches!(params[i - 1].0, "-" | "=")) => {
                angle = angle.saturating_sub(1);
            }
            _ => {}
        }
        i += 1;
    }
    paren == 0 && bracket == 0 && brace == 0
}

fn classify_param_slice<'t>(slice: &[(&'t str, parser::SyntaxKind)]) -> WitnessParamPat<'t> {
    let mut k = 0usize;
    while k + 1 < slice.len() && slice[k].0 == "#" && slice[k + 1].0 == "[" {
        let Some(end) = skip_balanced_delim(slice, k + 1, "[", "]") else {
            return WitnessParamPat::Complex;
        };
        k = end + 1;
    }
    // Recognize shorthand `self` receivers: `self`, `mut self`, `&self`, `&mut self`, `&'a self`, `&'a mut self`.
    if let Some(rest) = slice.get(k..) {
        match rest {
            [("self", _)]
            | [("mut", _), ("self", _)]
            | [("&", _), ("self", _)]
            | [("&", _), ("mut", _), ("self", _)] => return WitnessParamPat::Ident("self"),
            [("&", _), (_, parser::SyntaxKind::LIFETIME_IDENT), ("self", _)]
            | [("&", _), (_, parser::SyntaxKind::LIFETIME_IDENT), ("mut", _), ("self", _)] => {
                return WitnessParamPat::Ident("self");
            }
            _ => {}
        }
    }
    if slice.get(k).map(|(t, _)| *t) == Some("mut") {
        k += 1;
    }
    let Some(&(tok, kind)) = slice.get(k) else {
        return WitnessParamPat::Complex;
    };
    if slice.get(k + 1).map(|(t, _)| *t) != Some(":") {
        return WitnessParamPat::Complex;
    }
    if tok == "_" {
        WitnessParamPat::Wildcard
    } else if tok == "self" || kind == parser::SyntaxKind::IDENT {
        WitnessParamPat::Ident(tok)
    } else {
        WitnessParamPat::Complex
    }
}

fn is_let_discard_var(body: &[(&str, parser::SyntaxKind)], idx: usize) -> bool {
    idx >= 3
        && body[idx - 3].0 == "let"
        && body[idx - 2].0 == "_"
        && body[idx - 1].0 == "="
        && matches!(body.get(idx + 1).map(|(t, _)| *t), None | Some(";"))
}

fn is_let_discard_prefix(body: &[(&str, parser::SyntaxKind)], end_idx: usize) -> bool {
    use parser::SyntaxKind;

    if end_idx >= body.len() {
        return false;
    }
    // Walk backwards over a strict cast chain `<path> (as (* (const | mut))? <path>)*`
    // and require it to begin immediately after a statement-leading `let _ =`.
    let mut k = end_idx;
    loop {
        if body[k].1 != SyntaxKind::IDENT {
            return false;
        }
        while k >= 3
            && body[k - 1].0 == ":"
            && body[k - 2].0 == ":"
            && body[k - 3].1 == SyntaxKind::IDENT
        {
            k -= 3;
        }
        if k >= 2 && body[k - 1].0 == ":" && body[k - 2].0 == ":" {
            k -= 2;
        }
        if k >= 3 && body[k - 3].0 == "let" && body[k - 2].0 == "_" && body[k - 1].0 == "=" {
            return k == 3 || matches!(body[k - 4].0, ";" | "{" | "}");
        }
        if k >= 4
            && body[k - 3].0 == "as"
            && body[k - 2].0 == "*"
            && matches!(body[k - 1].0, "const" | "mut")
        {
            k -= 4;
        } else if k >= 2 && body[k - 1].0 == "as" {
            k -= 2;
        } else {
            return false;
        }
    }
}

fn is_direct_return_var(body: &[(&str, parser::SyntaxKind)], idx: usize) -> bool {
    // 1. Sole tail expression `{ p }`.
    if body.len() == 1 && idx == 0 {
        return true;
    }
    // 2. `{ return p }` or `{ return p ; }`.
    if idx == 1
        && body[0].0 == "return"
        && (body.len() == 2 || (body.len() == 3 && body[2].0 == ";"))
    {
        return true;
    }
    // 3. `{ if <cond> { a } else { b } }` where `idx` is the sole token in the `then` or `else` block.
    if body.first().map(|(t, _)| *t) == Some("if")
        && idx >= 2
        && body.get(idx - 1).map(|(t, _)| *t) == Some("{")
        && body.get(idx + 1).map(|(t, _)| *t) == Some("}")
    {
        // Confirm top-level `if <cond> { x } else { y }` spans the entire body cleanly.
        let then_open = body.iter().position(|(t, _)| *t == "{");
        if let Some(to) = then_open
            && to + 7 == body.len()
            && body[to + 2].0 == "}"
            && body[to + 3].0 == "else"
            && body[to + 4].0 == "{"
            && body[to + 6].0 == "}"
            && (idx == to + 1 || idx == to + 5)
        {
            return true;
        }
    }
    false
}

fn is_safe_ptr_cast_chain(
    body: &[(&str, parser::SyntaxKind)],
    var_idx: usize,
    start_is_raw: bool,
    parent_count: usize,
    own_params: &[OwnGenericParam<'_>],
    usage: &[ParamUse],
    output_thin_ptr: Option<(usize, bool)>,
) -> bool {
    let mut pos = var_idx;
    let mut is_raw = start_is_raw;
    let mut target_param: Option<usize> = None;
    let mut saw_any_as = false;

    while body.get(pos + 1).map(|(t, _)| *t) == Some("as") {
        saw_any_as = true;
        let Some(&(next, _)) = body.get(pos + 2) else {
            return false;
        };
        if matches!(next, "usize" | "isize") {
            if !is_raw {
                return false;
            }
            // Cast to integer address completely erases `T`!
            return true;
        }
        if next != "*" {
            return false;
        }
        let Some(&(qual, _)) = body.get(pos + 3) else {
            return false;
        };
        if !matches!(qual, "const" | "mut") {
            return false;
        }
        let Some(&(pt, _)) = body.get(pos + 4) else {
            return false;
        };
        if pt == "(" && body.get(pos + 5).map(|(t, _)| *t) == Some(")") {
            // `*const ()` / `*mut ()`: completely erases `T`!
            return true;
        }
        if matches!(
            pt,
            "u8" | "i8"
                | "u16"
                | "i16"
                | "u32"
                | "i32"
                | "u64"
                | "i64"
                | "usize"
                | "isize"
                | "bool"
                | "char"
                | "f32"
                | "f64"
        ) {
            // Concrete primitive raw pointer: completely erases `T`!
            return true;
        }
        // Check if `pt` is a non-Concrete candidate own type param of this function.
        let found_param = own_params
            .iter()
            .enumerate()
            .find_map(|(idx, p)| (p.name == Some(pt)).then_some(parent_count + idx));
        let Some(qp) = found_param else {
            return false;
        };
        if usage[qp].level() == CanonLevel::Concrete {
            return false;
        }
        if matches!(body.get(pos + 5).map(|(t, _)| *t), Some(":" | "<")) {
            return false;
        }
        pos += 4;
        is_raw = true;
        target_param = Some(qp);
    }

    if !saw_any_as {
        return false;
    }
    // Cast chain ended at `*const Q` / `*mut Q`: only sound when directly returned to matching
    // raw-pointer return type `output_thin_ptr == Some((Q, true))` or discarded via `let _ = ...;`.
    let Some(qp) = target_param else {
        return false;
    };
    match body.get(pos + 1).map(|(t, _)| *t) {
        None => output_thin_ptr == Some((qp, true)),
        Some(";") => {
            (body.first().map(|(t, _)| *t) == Some("return")
                && pos + 2 == body.len()
                && output_thin_ptr == Some((qp, true)))
                || is_let_discard_prefix(body, pos)
        }
        _ => false,
    }
}

/// Appends a deterministic, table-index-independent structural pre-order encoding of `roots` in
/// `tys` (including generic `Param`/`ConstParam`/`Alias`/`Opaque` nodes) to `out`. A walk past
/// [`MAX_TYPE_WALK_NODES`] or a node or list the table does not hold is an error: never a
/// truncated or sentinel encoding, which would give two signatures one digest (rule 21).
fn encode_sig_types_structural(
    roots: &[PTy],
    tys: PTys<'_>,
    out: &mut CapVec<u8>,
) -> Result<(), PolyError> using alloc: Alloc<'_> {
    let roots_len = u32::try_from(roots.len()).map_err(|_| PolyError::TypeWalkCap { cap: MAX_TYPE_WALK_NODES })?;
    out.extend_from_slice(&roots_len.to_le_bytes());
    let mut stack = Covariant::new(CapVec::with_capacity(roots.len()), alloc);
    for &r in roots.iter().rev() {
        stack.push(r);
    }
    let mut visited: usize = 0;
    while let Some(ty) = stack.pop() {
        visited += 1;
        if visited > MAX_TYPE_WALK_NODES {
            return Err(PolyError::TypeWalkCap { cap: MAX_TYPE_WALK_NODES });
        }
        let node = tys.node(ty).map_err(|_| PolyError::Ty(TyError::NotInRecord(ty)))?;
        match node {
            PNode::Bool => out.push(0),
            PNode::Char => out.push(1),
            PNode::Int(i) => out.extend_from_slice(&[2, i as u8]),
            PNode::Uint(u) => out.extend_from_slice(&[3, u as u8]),
            PNode::Float(x) => out.extend_from_slice(&[4, x as u8]),
            PNode::Str => out.push(5),
            PNode::Never => out.push(6),
            PNode::Tuple(l) => {
                out.push(7);
                push_sig_list(l, tys, &mut stack, out)?;
            }
            PNode::Ref(m, inner) => {
                out.extend_from_slice(&[8, m as u8]);
                stack.push(inner);
            }
            PNode::OutRef(inner) => {
                out.push(27);
                stack.push(inner);
            }
            PNode::Ptr(m, inner) => {
                out.extend_from_slice(&[9, m as u8]);
                stack.push(inner);
            }
            PNode::Array(elem, len) => {
                out.push(10);
                stack.push(len);
                stack.push(elem);
            }
            PNode::Slice(elem) => {
                out.push(11);
                stack.push(elem);
            }
            PNode::Adt(k, l) => {
                out.push(12);
                out.extend_from_slice(&k.0.to_le_bytes());
                push_sig_list(l, tys, &mut stack, out)?;
            }
            PNode::FnDef(k, l) => {
                out.push(13);
                out.extend_from_slice(&k.0.to_le_bytes());
                push_sig_list(l, tys, &mut stack, out)?;
            }
            PNode::ConstValue { ty: cty, bits } => {
                out.push(14);
                out.extend_from_slice(&bits.to_le_bytes());
                stack.push(cty);
            }
            PNode::Pat(base, l) => {
                out.push(15);
                push_sig_list(l, tys, &mut stack, out)?;
                stack.push(base);
            }
            PNode::Dynamic(l) => {
                out.push(16);
                push_sig_list(l, tys, &mut stack, out)?;
            }
            PNode::ExTrait(k, l) => {
                out.push(17);
                out.extend_from_slice(&k.0.to_le_bytes());
                push_sig_list(l, tys, &mut stack, out)?;
            }
            PNode::ExProj { trait_, name, args, term } => {
                out.push(18);
                out.extend_from_slice(&trait_.0.to_le_bytes());
                out.extend_from_slice(&name.0.to_le_bytes());
                stack.push(term);
                push_sig_list(args, tys, &mut stack, out)?;
            }
            PNode::ExAuto(k) => {
                out.push(19);
                out.extend_from_slice(&k.0.to_le_bytes());
            }
            PNode::Closure { owner, ordinal, args } => {
                out.push(20);
                out.extend_from_slice(&owner.0.to_le_bytes());
                out.extend_from_slice(&ordinal.to_le_bytes());
                push_sig_list(args, tys, &mut stack, out)?;
            }
            PNode::FnPtr(l, header) => {
                out.extend_from_slice(&[21, header.bits()]);
                push_sig_list(l, tys, &mut stack, out)?;
            }
            PNode::Future(expr, a, b) => {
                out.push(22);
                out.extend_from_slice(&expr.0.to_le_bytes());
                stack.push(b);
                stack.push(a);
            }
            PNode::Coroutine { owner, ordinal, args } => {
                out.push(23);
                out.extend_from_slice(&owner.0.to_le_bytes());
                out.extend_from_slice(&ordinal.to_le_bytes());
                push_sig_list(args, tys, &mut stack, out)?;
            }
            PNode::Foreign(k) => {
                out.push(24);
                out.extend_from_slice(&k.0.to_le_bytes());
            }
            PNode::Record(s, l) => {
                out.push(25);
                out.extend_from_slice(&s.0.to_le_bytes());
                push_sig_list(l, tys, &mut stack, out)?;
            }
            PNode::Union(l) => {
                out.push(26);
                push_sig_list(l, tys, &mut stack, out)?;
            }
            PNode::Param(i) => {
                out.push(27);
                out.extend_from_slice(&i.to_le_bytes());
            }
            PNode::ConstParam(i) => {
                out.push(28);
                out.extend_from_slice(&i.to_le_bytes());
            }
            PNode::Alias { trait_, name, args } => {
                out.push(29);
                out.extend_from_slice(&trait_.0.to_le_bytes());
                out.extend_from_slice(&name.0.to_le_bytes());
                push_sig_list(args, tys, &mut stack, out)?;
            }
            PNode::Opaque(k, l) => {
                out.push(30);
                out.extend_from_slice(&k.0.to_le_bytes());
                push_sig_list(l, tys, &mut stack, out)?;
            }
            PNode::Infer => out.push(31),
            PNode::Error => out.push(32),
        }
    }
    Ok(())
}

/// A list unread is an error, never a sentinel length in the key (rule 21: a sentinel made two
/// different signatures one digest).
fn push_sig_list(l: List, tys: PTys<'_>, stack: &mut CapVec<PTy>, out: &mut CapVec<u8>) -> Result<(), PolyError> using alloc: Alloc<'_> {
    let items = tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
    let len = u32::try_from(items.len()).map_err(|_| PolyError::TypeWalkCap { cap: MAX_TYPE_WALK_NODES })?;
    out.extend_from_slice(&len.to_le_bytes());
    for &child in items.iter().rev() {
        stack.push(child);
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Per-Function Checked-HIR Body Analysis (`analyze_checked_body`)
// ---------------------------------------------------------------------------

/// Analyzes a type-checked HIR body (`blaze_typeck::BodyView` + `blaze_typeck::Checked` +
/// `blaze_typeck::FnSig`), the exact representation lowered by `blaze_build::build`, to compute
/// local [`ParamUse`] bitflags per generic parameter and collect direct generic call/drop edges
/// for [`propagate_call_graph`].
///
/// Iterative with zero recursion and explicit `Alloc` (Rules 11, 14, 18).
///
/// Every soundness invariant of [`analyze_body`] is preserved:
/// - Non-Rust ABI, C-variadic, legacy const generics, `inline for`, `async fn`, closures,
///   promoteds, inline `const { .. }` blocks, inline `asm!`, `format_args!`, default field values,
///   and `impl Trait` opaque definers conservatively mark all generic parameters concrete.
/// - `Unsize` coercions (`&T -> &dyn Tr`, `&[T; N] -> &[T]`), `ReifyFnPointer`,
///   `ClosureFnPointer`, overloaded `Deref`, trait method calls, associated type projections,
///   generic const items, arithmetic/bitwise value ops, and reflection intrinsics (`TypeId::of`,
///   `type_name`, `blaze_*`) force `CanonLevel::Concrete`.
/// - Every local, parameter, return type, and expression type is walked for implicit drop glue
///   (`ParamUse::DROP_GLUE`), so `T: Drop` stays concrete while `!needs_drop` types canonicalize
///   cleanly and `&T`/`*const T`/`&[T]` stay `OpaquePtr`.
pub fn analyze_checked_body<'a>(
    item: ItemKey,
    sig: &blaze_typeck::FnSig<'_>,
    abi: blaze_build::Abi,
    view: &blaze_typeck::BodyView<'_>,
    checked: &blaze_typeck::Checked<'_>,
    has_inline_for: bool,
    facts: &dyn AnalysisFacts,
    alloc: Alloc<'a>,
) -> Result<FnAnalysis<'a>, PolyError> {
    let param_count = sig.parent_count.saturating_add(sig.own_count);
    if param_count > MAX_GENERIC_PARAMS {
        return Err(PolyError::TooManyParams { count: param_count });
    }
    let mut local_use: AVec<'a, ParamUse> = Vec::with_capacity_in(param_count as usize, alloc);
    local_use.resize(param_count as usize, ParamUse::NONE);
    let mut call_edges: AVec<'a, CallEdge> = Vec::new_in(alloc);
    let mut edge_args: AVec<'a, PTy> = Vec::new_in(alloc);

    if param_count == 0 {
        return Ok(FnAnalysis { item, param_count, local_use, call_edges, edge_args });
    }

    // Fast conservative whole-body soundness guards.
    if abi != blaze_build::Abi::Rust || sig.c_variadic || !sig.legacy_const_generics.is_empty() {
        for slot in local_use.iter_mut() {
            *slot |= ParamUse::NON_RUST_ABI;
        }
        return Ok(FnAnalysis { item, param_count, local_use, call_edges, edge_args });
    }
    if has_inline_for {
        for slot in local_use.iter_mut() {
            *slot |= ParamUse::REFLECTION;
        }
        return Ok(FnAnalysis { item, param_count, local_use, call_edges, edge_args });
    }
    if view.coroutine.is_some()
        || !checked.closures.is_empty()
        || !checked.hidden.is_empty()
        || !checked.awaited.is_empty()
        || !checked.promoted.is_empty()
        || !checked.default_fields.is_empty()
    {
        for slot in local_use.iter_mut() {
            *slot |= ParamUse::UNANALYZED_CALLEE;
        }
        return Ok(FnAnalysis { item, param_count, local_use, call_edges, edge_args });
    }

    with alloc = alloc {
        let mut stack = Covariant::new(CapVec::new(), alloc);
        let checked_tys = checked.types.view();

        // 1. Walk signature inputs & output (in `sig.types`) for layout and implicit drop glue.
        {
            let mut sig_cx = CheckedWalkCx {
                tys: sig.types,
                facts,
                local_use: local_use.as_mut_slice(),
                call_edges: &mut call_edges,
                edge_args: &mut edge_args,
                stack: &mut stack,
                record_edges: false,
            };
            for &inp in sig.inputs {
                sig_cx.walk_ty(inp, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                sig_cx.walk_drop_ty(inp)?;
            }
            sig_cx.walk_ty(sig.output, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
            sig_cx.walk_drop_ty(sig.output)?;
        }

        let mut cx = CheckedWalkCx {
            tys: checked_tys,
            facts,
            local_use: local_use.as_mut_slice(),
            call_edges: &mut call_edges,
            edge_args: &mut edge_args,
            stack: &mut stack,
            record_edges: true,
        };

        // 2. Walk every local binding, pattern, and expression type (layout + implicit drop glue).
        for &ty in checked.local_ty.iter() {
            cx.walk_ty(ty, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
            cx.walk_drop_ty(ty)?;
        }
        for &ty in checked.pat_ty.iter() {
            cx.walk_ty(ty, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
            cx.walk_drop_ty(ty)?;
        }
        for &ty in checked.expr_ty.iter() {
            cx.walk_ty(ty, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
            cx.walk_drop_ty(ty)?;
        }

        // 3. Walk every HIR expression for value ops, casts, indexing, offset_of, const blocks, asm, etc.
        for (idx, &expr) in view.exprs.iter().enumerate() {
            let expr_ty = checked.expr_ty.get(idx).copied();
            match expr {
                blaze_typeck::Expr::ConstBlock { .. }
                | blaze_typeck::Expr::Asm { .. }
                | blaze_typeck::Expr::Closure { .. }
                | blaze_typeck::Expr::AsyncBlock { .. }
                | blaze_typeck::Expr::Await(_)
                | blaze_typeck::Expr::Do(_)
                | blaze_typeck::Expr::Defer(_) => {
                    cx.mark_all_params(ParamUse::UNANALYZED_CALLEE);
                }
                blaze_typeck::Expr::FormatArgs { .. } => {
                    cx.mark_all_params(ParamUse::TRAIT_DISPATCH);
                }
                blaze_typeck::Expr::Binary { op, lhs, .. } | blaze_typeck::Expr::AssignOp { op, lhs, .. } => {
                    if let Some(&lhs_ty) = checked.expr_ty.get(lhs.ix()) {
                        let is_ptr_cmp = matches!(
                            op,
                            blaze_typeck::BinOp::Eq
                                | blaze_typeck::BinOp::Ne
                                | blaze_typeck::BinOp::Lt
                                | blaze_typeck::BinOp::Le
                                | blaze_typeck::BinOp::Gt
                                | blaze_typeck::BinOp::Ge
                        ) && matches!(checked_tys.node(lhs_ty), Ok(PNode::Ptr(..) | PNode::Ref(..)));
                        if is_ptr_cmp {
                            if let Ok(PNode::Ptr(_, pointee) | PNode::Ref(_, pointee)) = checked_tys.node(lhs_ty) {
                                cx.walk_ty(pointee, WalkCtx::BehindThinPtr, ParamUse::OPAQUE_PTR, ParamUse::VALUE_OP)?;
                            }
                        } else {
                            cx.walk_ty(lhs_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::VALUE_OP)?;
                        }
                    }
                }
                blaze_typeck::Expr::Unary { op, operand } => {
                    if let Some(&op_ty) = checked.expr_ty.get(operand.ix()) {
                        match op {
                            blaze_typeck::UnOp::Neg | blaze_typeck::UnOp::Not => {
                                cx.walk_ty(op_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::VALUE_OP)?;
                            }
                            blaze_typeck::UnOp::Deref => {
                                if !matches!(checked_tys.node(op_ty), Ok(PNode::Ptr(..) | PNode::Ref(..))) {
                                    cx.walk_ty(op_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::TRAIT_DISPATCH)?;
                                }
                            }
                        }
                    }
                }
                blaze_typeck::Expr::Cast { operand, .. } => {
                    let src_ty = checked.expr_ty.get(operand.ix()).copied();
                    let is_ptr_or_addr = |t: PTy| {
                        matches!(
                            checked_tys.node(t),
                            Ok(PNode::Ptr(..) | PNode::Ref(..) | PNode::FnPtr(..) | PNode::Uint(UintTy::Usize) | PNode::Int(IntTy::Isize))
                        )
                    };
                    if let (Some(src), Some(dst)) = (src_ty, expr_ty) {
                        if is_ptr_or_addr(src) && is_ptr_or_addr(dst) {
                            cx.walk_ty(src, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                            cx.walk_ty(dst, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                        } else {
                            cx.walk_ty(src, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::VALUE_OP)?;
                            cx.walk_ty(dst, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::VALUE_OP)?;
                        }
                    }
                }
                blaze_typeck::Expr::Index { base, .. } => {
                    if let Some(&base_ty) = checked.expr_ty.get(base.ix()) {
                        match checked_tys.node(base_ty) {
                            Ok(PNode::Slice(elem) | PNode::Array(elem, _)) => {
                                cx.walk_ty(elem, WalkCtx::ByValue, ParamUse::SIZE_ALIGN, ParamUse::UNANALYZED_CALLEE)?;
                            }
                            _ => {
                                cx.walk_ty(base_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::TRAIT_DISPATCH)?;
                            }
                        }
                    }
                }
                blaze_typeck::Expr::OffsetOf { .. } => {
                    cx.mark_all_params(ParamUse::UNANALYZED_CALLEE);
                }
                blaze_typeck::Expr::Repeat { len, .. } => {
                    if let Ok(PNode::ConstParam(p)) = view.types.node(len) {
                        cx.mark_param(p, ParamUse::CONST_PARAM)?;
                    } else if !matches!(view.types.node(len), Ok(PNode::ConstValue { .. })) {
                        cx.mark_all_params(ParamUse::CONST_PARAM);
                    }
                }
                blaze_typeck::Expr::Call { callee, .. } => {
                    if let Some(&callee_ty) = checked.expr_ty.get(callee.ix())
                        && !matches!(checked_tys.node(callee_ty), Ok(PNode::FnDef(..)))
                    {
                        cx.walk_ty(callee_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                    }
                }
                blaze_typeck::Expr::Missing
                | blaze_typeck::Expr::Lit(_)
                | blaze_typeck::Expr::Local(_)
                | blaze_typeck::Expr::Path(_)
                | blaze_typeck::Expr::Paren(_)
                | blaze_typeck::Expr::Block { .. }
                | blaze_typeck::Expr::If { .. }
                | blaze_typeck::Expr::Let { .. }
                | blaze_typeck::Expr::Match { .. }
                | blaze_typeck::Expr::Loop { .. }
                | blaze_typeck::Expr::Break { .. }
                | blaze_typeck::Expr::Continue { .. }
                | blaze_typeck::Expr::Return { .. }
                | blaze_typeck::Expr::Become { .. }
                | blaze_typeck::Expr::MethodCall { .. }
                | blaze_typeck::Expr::Field { .. }
                | blaze_typeck::Expr::TupleField { .. }
                | blaze_typeck::Expr::Assign { .. }
                | blaze_typeck::Expr::Ref { .. }
                | blaze_typeck::Expr::OutRef { .. }
                | blaze_typeck::Expr::RawRef { .. }
                | blaze_typeck::Expr::Tuple { .. }
                | blaze_typeck::Expr::Array { .. }
                | blaze_typeck::Expr::Struct { .. }
                | blaze_typeck::Expr::Record { .. }
                | blaze_typeck::Expr::Underscore => {}
            }
        }

        // 4. Walk adjustments (`Unsize`, overloaded `Deref`, fn-ptr reification, etc.).
        {
            let adj_exprs = checked.adjusts.column::<0>();
            let adj_kinds = checked.adjusts.column::<1>();
            let adj_tys = checked.adjusts.column::<2>();
            for row in 0..checked.adjusts.len() {
                let e = adj_exprs[row];
                let kind = adj_kinds[row];
                let dst = adj_tys[row];
                match kind {
                    blaze_typeck::AdjustKind::Unsize => {
                        if let Some(&src) = checked.expr_ty.get(e.ix()) {
                            cx.walk_ty(src, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNSIZED_META)?;
                        }
                        cx.walk_ty(dst, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNSIZED_META)?;
                    }
                    blaze_typeck::AdjustKind::Deref { overloaded: Some(_) } => {
                        if let Some(&src) = checked.expr_ty.get(e.ix()) {
                            cx.walk_ty(src, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::TRAIT_DISPATCH)?;
                        }
                        cx.walk_ty(dst, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::TRAIT_DISPATCH)?;
                    }
                    blaze_typeck::AdjustKind::ReifyFnPointer | blaze_typeck::AdjustKind::ClosureFnPointer => {
                        if let Some(&src) = checked.expr_ty.get(e.ix()) {
                            cx.walk_ty(src, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                        }
                        cx.walk_ty(dst, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                    }
                    blaze_typeck::AdjustKind::Deref { overloaded: None } => {
                        // Builtin `&T -> *const T`, `&mut T -> &T`, and `&Box<T> -> &T` coercions
                        // lower as one or more `Deref(None)` adjustments immediately followed by
                        // `Borrow` on the same expression: pure pointer dereference/reborrow that
                        // never loads `T` by value.
                        let mut scan = row + 1;
                        while scan < checked.adjusts.len()
                            && adj_exprs[scan] == e
                            && matches!(adj_kinds[scan], blaze_typeck::AdjustKind::Deref { overloaded: None })
                        {
                            scan += 1;
                        }
                        let followed_by_borrow = scan < checked.adjusts.len()
                            && adj_exprs[scan] == e
                            && matches!(adj_kinds[scan], blaze_typeck::AdjustKind::Borrow { .. });
                        if followed_by_borrow {
                            cx.walk_ty(dst, WalkCtx::BehindThinPtr, ParamUse::OPAQUE_PTR, ParamUse::UNANALYZED_CALLEE)?;
                        } else {
                            cx.walk_ty(dst, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                        }
                    }
                    blaze_typeck::AdjustKind::NeverToAny
                    | blaze_typeck::AdjustKind::Borrow { .. }
                    | blaze_typeck::AdjustKind::UnsafeFnPointer
                    | blaze_typeck::AdjustKind::MutToConstPointer
                    | blaze_typeck::AdjustKind::UnionInject { .. }
                    | blaze_typeck::AdjustKind::UnionWiden
                    | blaze_typeck::AdjustKind::RecordProject
                    | blaze_typeck::AdjustKind::UniformityWiden => {
                        cx.walk_ty(dst, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                    }
                }
            }
        }

        // 5. Walk associated type projections and non-Sized trait obligations (`checked.selected`).
        for proj in checked.selected.iter() {
            if proj.name.is_some() || !proj.global_env {
                cx.walk_list(proj.args, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::TRAIT_DISPATCH)?;
            }
        }

        // 6. Walk generic const arguments (`checked.const_args`, `checked.pat_const_args`).
        for &list in checked.const_args.column::<1>() {
            cx.walk_list(list, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::TRAIT_DISPATCH)?;
        }
        for &list in checked.pat_const_args.column::<1>() {
            cx.walk_list(list, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::TRAIT_DISPATCH)?;
        }

        // 7. Walk resolved callees (`checked.callees`): classify intrinsics, flag trait methods,
        //    record direct generic calls for interprocedural propagation.
        {
            let items = checked.callees.column::<1>();
            let arg_lists = checked.callees.column::<2>();
            for row in 0..checked.callees.len() {
                cx.visit_callee_item(items[row], arg_lists[row])?;
            }
        }
    }

    Ok(FnAnalysis { item, param_count, local_use, call_edges, edge_args })
}

struct CheckedWalkCx<'r, 'f, 's, 'e> {
    tys: PTys<'r>,
    facts: &'f dyn AnalysisFacts,
    local_use: &'s mut [ParamUse],
    call_edges: &'s mut AVec<'e, CallEdge>,
    edge_args: &'s mut AVec<'e, PTy>,
    stack: &'s mut CapVec<(PTy, WalkCtx)>,
    record_edges: bool,
}

impl<'e> CheckedWalkCx<'_, '_, '_, 'e> {
    fn mark_param(&mut self, index: u32, flag: ParamUse) -> Result<(), PolyError> {
        let Some(slot) = self.local_use.get_mut(index as usize) else {
            return Err(PolyError::ParamOutOfRange { index, param_count: self.local_use.len() as u32 });
        };
        *slot |= flag;
        Ok(())
    }

    fn mark_all_params(&mut self, flag: ParamUse) {
        for slot in self.local_use.iter_mut() {
            *slot |= flag;
        }
    }

    fn record_edge(&mut self, callee: ItemKey, args: List, is_drop_edge: bool) -> Result<(), PolyError> using alloc: Alloc<'_> {
        let list = self.tys.list(args).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(args)))?;
        if list.is_empty() {
            return Ok(());
        }
        if !self.record_edges {
            // Signature-only walk (types from `sig.types`, not `checked.types`): conservatively
            // mark params concrete rather than mixing `PTys` tables in `edge_args`.
            for &arg in list {
                self.walk_ty(arg, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
            }
            return Ok(());
        }
        // Avoid pushing identical duplicate edges from both `expr_ty(FnDef)` and `checked.callees`.
        for existing in self.call_edges.iter() {
            if existing.callee == callee
                && existing.is_drop_edge == is_drop_edge
                && existing.args_len as usize == list.len()
                && &self.edge_args[existing.args_start as usize..(existing.args_start + existing.args_len) as usize] == list
            {
                return Ok(());
            }
        }
        let start = self.edge_args.len() as u32;
        self.edge_args.extend_from_slice(list);
        let len = self.edge_args.len() as u32 - start;
        self.call_edges.push(CallEdge { callee, args_start: start, args_len: len, is_drop_edge });
        Ok(())
    }

    fn visit_callee_item(&mut self, key: ItemKey, args: List) -> Result<(), PolyError> using alloc: Alloc<'_> {
        if let Some(which) = self.facts.intrinsic_which(key) {
            match IntrinsicClass::of(which) {
                IntrinsicClass::NoTypeDependence => {
                    self.walk_list(args, WalkCtx::Phantom, ParamUse::PHANTOM, ParamUse::VALUE_OP)?;
                }
                IntrinsicClass::OpaquePtr => {
                    self.walk_list(args, WalkCtx::BehindThinPtr, ParamUse::OPAQUE_PTR, ParamUse::UNANALYZED_CALLEE)?;
                }
                IntrinsicClass::LayoutOnly => {
                    let layout_flag = match which {
                        Which::NeedsDrop => ParamUse::DROP_GLUE | ParamUse::SIZE_ALIGN,
                        Which::SizeOf | Which::AlignOf | Which::SizeOfVal | Which::AlignOfVal => ParamUse::SIZE_ALIGN,
                        _ => ParamUse::SIZE_ALIGN | ParamUse::BY_VALUE,
                    };
                    self.walk_list(args, WalkCtx::ByValue, layout_flag, ParamUse::UNANALYZED_CALLEE)?;
                }
                IntrinsicClass::Reflection => {
                    self.walk_list(args, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::REFLECTION)?;
                }
                IntrinsicClass::ValueOp => {
                    self.walk_list(args, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::VALUE_OP)?;
                }
                IntrinsicClass::UnsizedMeta => {
                    self.walk_list(args, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNSIZED_META)?;
                }
            }
        } else if self.facts.is_trait_method(key) {
            self.walk_list(args, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::TRAIT_DISPATCH)?;
        } else {
            self.record_edge(key, args, false)?;
        }
        Ok(())
    }

    fn walk_list(
        &mut self,
        list: List,
        ctx: WalkCtx,
        layout_flag: ParamUse,
        concrete_flag: ParamUse,
    ) -> Result<(), PolyError> using alloc: Alloc<'_> {
        let items = self.tys.list(list).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(list)))?;
        for &t in items {
            self.walk_ty(t, ctx, layout_flag, concrete_flag)?;
        }
        Ok(())
    }

    fn walk_ty(
        &mut self,
        root: PTy,
        root_ctx: WalkCtx,
        layout_flag: ParamUse,
        concrete_flag: ParamUse,
    ) -> Result<(), PolyError> using alloc: Alloc<'_> {
        self.stack.clear();
        self.stack.push((root, root_ctx));
        let mut visited: usize = 0;
        while let Some((ty, ctx)) = self.stack.pop() {
            visited += 1;
            if visited > MAX_TYPE_WALK_NODES {
                return Err(PolyError::TypeWalkCap { cap: MAX_TYPE_WALK_NODES });
            }
            let node = self.tys.node(ty).map_err(|_| PolyError::Ty(TyError::NotInRecord(ty)))?;
            match node {
                PNode::Bool
                | PNode::Char
                | PNode::Int(_)
                | PNode::Uint(_)
                | PNode::Float(_)
                | PNode::Str
                | PNode::Never
                | PNode::Foreign(_) => {}
                PNode::Param(i) => {
                    let flag = ctx.to_param_use(layout_flag, concrete_flag);
                    self.mark_param(i, flag)?;
                }
                PNode::ConstParam(i) => {
                    if ctx != WalkCtx::Phantom {
                        self.mark_param(i, ParamUse::CONST_PARAM)?;
                    }
                }
                PNode::Ref(_, inner) | PNode::OutRef(inner) | PNode::Ptr(_, inner) => {
                    let next_ctx = match ctx {
                        WalkCtx::Phantom => WalkCtx::Phantom,
                        WalkCtx::Concrete => WalkCtx::Concrete,
                        WalkCtx::BehindThinPtr | WalkCtx::ByValue => WalkCtx::BehindThinPtr,
                    };
                    let inner_node = self.tys.node(inner).map_err(|_| PolyError::Ty(TyError::NotInRecord(inner)))?;
                    if let PNode::Slice(elem) = inner_node {
                        self.stack.push((elem, next_ctx));
                    } else {
                        self.stack.push((inner, next_ctx));
                    }
                }
                PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) => {
                    let items = self.tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                    for &child in items {
                        self.stack.push((child, ctx));
                    }
                }
                PNode::Array(elem, len) => {
                    self.stack.push((elem, ctx));
                    let len_ctx = if ctx == WalkCtx::Phantom { WalkCtx::Phantom } else { WalkCtx::Concrete };
                    self.stack.push((len, len_ctx));
                }
                PNode::Slice(elem) => self.stack.push((elem, ctx)),
                PNode::Pat(base, ranges) => {
                    self.stack.push((base, ctx));
                    let items = self.tys.list(ranges).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(ranges)))?;
                    for &r in items {
                        self.stack.push((r, WalkCtx::Concrete));
                    }
                }
                PNode::ConstValue { ty: cty, .. } => {
                    let c_ctx = if ctx == WalkCtx::Phantom { WalkCtx::Phantom } else { WalkCtx::Concrete };
                    self.stack.push((cty, c_ctx));
                }
                PNode::FnPtr(l, header) => {
                    let items = self.tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                    let next_ctx = if ctx == WalkCtx::Phantom {
                        WalkCtx::Phantom
                    } else if ctx == WalkCtx::Concrete || header.abi != Abi::Rust || header.c_variadic {
                        WalkCtx::Concrete
                    } else {
                        WalkCtx::ByValue
                    };
                    for &child in items {
                        self.stack.push((child, next_ctx));
                    }
                }
                PNode::Adt(k, l) => {
                    let args = self.tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                    if ctx == WalkCtx::Phantom {
                        for &arg in args {
                            self.stack.push((arg, WalkCtx::Phantom));
                        }
                    } else if ctx == WalkCtx::Concrete {
                        for &arg in args {
                            self.stack.push((arg, WalkCtx::Concrete));
                        }
                    } else if self.facts.phantom_data() == Some(k) {
                        for &arg in args {
                            self.stack.push((arg, WalkCtx::Phantom));
                        }
                    } else if self.facts.non_null() == Some(k) {
                        for &arg in args {
                            self.stack.push((arg, WalkCtx::BehindThinPtr));
                        }
                    } else if let Some((param_uses, _has_drop)) = self.facts.adt_summary(k) {
                        if param_uses.len() == args.len() {
                            for (&arg, &pu) in args.iter().zip(param_uses.iter()) {
                                self.stack.push((arg, combine_adt_ctx(ctx, pu)));
                            }
                        } else {
                            for &arg in args {
                                self.stack.push((arg, WalkCtx::Concrete));
                            }
                        }
                    } else {
                        for &arg in args {
                            self.stack.push((arg, WalkCtx::Concrete));
                        }
                    }
                }
                PNode::FnDef(k, l) => {
                    if ctx == WalkCtx::Phantom {
                        let items = self.tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                        for &child in items {
                            self.stack.push((child, WalkCtx::Phantom));
                        }
                    } else if ctx == WalkCtx::Concrete {
                        let items = self.tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                        for &child in items {
                            self.stack.push((child, WalkCtx::Concrete));
                        }
                    } else {
                        // Save outer stack while classifying callee (visit_callee_item reuses `self.stack`
                        // only via `walk_list`, so classify intrinsics/trait methods directly on `self.stack`
                        // to preserve outer traversal!).
                        let items = self.tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                        if let Some(which) = self.facts.intrinsic_which(k) {
                            let child_ctx = match IntrinsicClass::of(which) {
                                IntrinsicClass::NoTypeDependence => WalkCtx::Phantom,
                                IntrinsicClass::OpaquePtr => WalkCtx::BehindThinPtr,
                                IntrinsicClass::LayoutOnly => WalkCtx::ByValue,
                                IntrinsicClass::Reflection
                                | IntrinsicClass::ValueOp
                                | IntrinsicClass::UnsizedMeta => WalkCtx::Concrete,
                            };
                            for &child in items {
                                self.stack.push((child, child_ctx));
                            }
                        } else if self.facts.is_trait_method(k) {
                            for &child in items {
                                self.stack.push((child, WalkCtx::Concrete));
                            }
                        } else if !items.is_empty() {
                            if self.record_edges {
                                self.record_edge(k, l, false)?;
                            } else {
                                for &child in items {
                                    self.stack.push((child, WalkCtx::Concrete));
                                }
                            }
                        }
                    }
                }
                PNode::Alias { args: l, .. }
                | PNode::Opaque(_, l)
                | PNode::Dynamic(l)
                | PNode::ExTrait(_, l)
                | PNode::Closure { args: l, .. }
                | PNode::Coroutine { args: l, .. } => {
                    let items = self.tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                    for &child in items {
                        self.stack.push((child, WalkCtx::Concrete));
                    }
                }
                PNode::ExProj { args, term, .. } => {
                    let items = self.tys.list(args).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(args)))?;
                    for &child in items {
                        self.stack.push((child, WalkCtx::Concrete));
                    }
                    self.stack.push((term, WalkCtx::Concrete));
                }
                PNode::Future(_, a, b) => {
                    self.stack.push((a, WalkCtx::Concrete));
                    self.stack.push((b, WalkCtx::Concrete));
                }
                PNode::ExAuto(_) | PNode::Infer | PNode::Error => {}
            }
        }
        Ok(())
    }

    fn walk_drop_ty(&mut self, root: PTy) -> Result<(), PolyError> using alloc: Alloc<'_> {
        self.stack.clear();
        self.stack.push((root, WalkCtx::ByValue));
        let mut visited: usize = 0;
        while let Some((ty, ctx)) = self.stack.pop() {
            visited += 1;
            if visited > MAX_TYPE_WALK_NODES {
                return Err(PolyError::TypeWalkCap { cap: MAX_TYPE_WALK_NODES });
            }
            let node = self.tys.node(ty).map_err(|_| PolyError::Ty(TyError::NotInRecord(ty)))?;
            match node {
                PNode::Bool
                | PNode::Char
                | PNode::Int(_)
                | PNode::Uint(_)
                | PNode::Float(_)
                | PNode::Str
                | PNode::Never
                | PNode::Foreign(_)
                | PNode::ExAuto(_) => {}
                // Dropping `&T` / `*const T` by value is a no-op, but under `WalkCtx::Concrete`
                // (e.g. a custom `Drop` impl on `Weak<T, &A>`), the pointee type participates in
                // the `Drop` impl's trait resolution and MUST stay concrete!
                PNode::Ref(_, inner) | PNode::OutRef(inner) | PNode::Ptr(_, inner) => {
                    if ctx == WalkCtx::Concrete {
                        self.stack.push((inner, WalkCtx::Concrete));
                    }
                }
                PNode::FnDef(_, l) | PNode::FnPtr(l, _) | PNode::Union(l) => {
                    if ctx == WalkCtx::Concrete {
                        let items = self.tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                        for &child in items {
                            self.stack.push((child, WalkCtx::Concrete));
                        }
                    }
                }
                PNode::ConstValue { ty: cty, .. } => {
                    if ctx == WalkCtx::Concrete {
                        self.stack.push((cty, WalkCtx::Concrete));
                    }
                }
                PNode::Param(i) => {
                    let flag = if ctx == WalkCtx::Concrete {
                        ParamUse::UNANALYZED_CALLEE | ParamUse::DROP_GLUE
                    } else {
                        ParamUse::DROP_GLUE
                    };
                    self.mark_param(i, flag)?;
                }
                PNode::ConstParam(i) => {
                    self.mark_param(i, ParamUse::CONST_PARAM)?;
                }
                PNode::Tuple(l) | PNode::Record(_, l) => {
                    let items = self.tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                    for &child in items {
                        self.stack.push((child, ctx));
                    }
                }
                PNode::Array(elem, len) => {
                    if ctx == WalkCtx::Concrete {
                        self.stack.push((elem, WalkCtx::Concrete));
                        self.stack.push((len, WalkCtx::Concrete));
                    } else {
                        match self.tys.node(len).map_err(|_| PolyError::Ty(TyError::NotInRecord(len)))? {
                            PNode::ConstValue { bits: 0, .. } => {}
                            PNode::ConstParam(n) => {
                                self.mark_param(n, ParamUse::CONST_PARAM)?;
                                self.stack.push((elem, ctx));
                            }
                            _ => self.stack.push((elem, ctx)),
                        }
                    }
                }
                PNode::Slice(elem) => self.stack.push((elem, ctx)),
                PNode::Pat(elem, ranges) => {
                    self.stack.push((elem, ctx));
                    if ctx == WalkCtx::Concrete {
                        let items = self.tys.list(ranges).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(ranges)))?;
                        for &r in items {
                            self.stack.push((r, WalkCtx::Concrete));
                        }
                    }
                }
                PNode::Adt(k, l) => {
                    let args = self.tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                    if ctx == WalkCtx::Concrete {
                        for &arg in args {
                            self.stack.push((arg, WalkCtx::Concrete));
                        }
                        continue;
                    }
                    if self.facts.phantom_data() == Some(k)
                        || self.facts.manually_drop() == Some(k)
                        || self.facts.non_null() == Some(k)
                    {
                        continue;
                    }
                    if let Some((param_uses, has_drop_impl)) = self.facts.adt_summary(k) {
                        if has_drop_impl {
                            if self.record_edges
                                && let Some(drop_fn) = self.facts.adt_drop_fn(k)
                            {
                                self.record_edge(drop_fn, l, true)?;
                            } else {
                                for &arg in args {
                                    self.stack.push((arg, WalkCtx::Concrete));
                                }
                            }
                        }
                        if param_uses.len() == args.len() {
                            for (&arg, &pu) in args.iter().zip(param_uses.iter()) {
                                match pu {
                                    AdtParamUse::Unused | AdtParamUse::OpaquePtr => {}
                                    AdtParamUse::ByValue => self.stack.push((arg, ctx)),
                                    AdtParamUse::Concrete => self.stack.push((arg, WalkCtx::Concrete)),
                                }
                            }
                        } else {
                            for &arg in args {
                                self.stack.push((arg, WalkCtx::Concrete));
                            }
                        }
                    } else {
                        for &arg in args {
                            self.stack.push((arg, WalkCtx::Concrete));
                        }
                    }
                }
                PNode::Dynamic(l)
                | PNode::ExTrait(_, l)
                | PNode::Alias { args: l, .. }
                | PNode::Opaque(_, l)
                | PNode::Closure { args: l, .. }
                | PNode::Coroutine { args: l, .. } => {
                    let items = self.tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                    for &child in items {
                        self.stack.push((child, WalkCtx::Concrete));
                    }
                }
                PNode::ExProj { args, term, .. } => {
                    let items = self.tys.list(args).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(args)))?;
                    for &child in items {
                        self.stack.push((child, WalkCtx::Concrete));
                    }
                    self.stack.push((term, WalkCtx::Concrete));
                }
                PNode::Future(_, a, b) => {
                    self.stack.push((a, WalkCtx::Concrete));
                    self.stack.push((b, WalkCtx::Concrete));
                }
                PNode::Infer | PNode::Error => {}
            }
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Phase 2: Reference/Box Witness-Table Generic Analysis (`analyze_witness_plan`)
// ---------------------------------------------------------------------------

/// One witness bound discovered by [`analyze_witness_plan`] in `checked.types`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct WitnessBoundSpec {
    /// Generic parameter index (`PNode::Param(param_index)`) erased to `OpaqueThin`.
    pub param_index: u32,
    /// Principal trait whose vtable/witness table supplies the dispatched methods.
    pub trait_: ItemKey,
    /// Start offset into [`WitnessPlan::bound_arg_tys`] for this trait's ground arguments after `Self`.
    pub args_start: u32,
    /// Number of trait arguments after `Self` (`0` for non-generic traits).
    pub args_len: u32,
    /// Bitmask of `Shape::words` method slots actually invoked by this generic body (`slot < 64`).
    /// Witness vtable materialization uses this mask so dead trait methods & supertraits are never
    /// resolved, declared reachable, or compiled as unbuilt stubs.
    pub slot_mask: u64,
}

/// Deterministic Phase 2 witness-passing plan for one generic function body.
pub struct WitnessPlan<'a> {
    /// Per generic parameter `0..param_count`: `CanonLevel::WitnessRef` iff witness-erased.
    pub levels: AVec<'a, CanonLevel>,
    /// Deduplicated witness bounds in deterministic encounter order (`1..=MAX_WITNESS_BOUNDS`).
    pub bounds: AVec<'a, WitnessBoundSpec>,
    /// Flat backing storage for trait arguments after `Self` (types of `checked.types`, strictly ground).
    pub bound_arg_tys: AVec<'a, PTy>,
    /// All traits whose `ObjectTrait` shapes were consulted (for Rule 21 read logging).
    pub traits: AVec<'a, ItemKey>,
}

impl WitnessPlan<'_> {
    /// Returns the ground trait arguments after `Self` (in `checked.types`) for `bound`.
    #[inline]
    pub fn bound_args(&self, bound: WitnessBoundSpec) -> &[PTy] {
        let start = bound.args_start as usize;
        let end = start + bound.args_len as usize;
        &self.bound_arg_tys[start..end]
    }
}

/// Returns `true` iff `root` in `tys` is strictly ground (contains no `Param`, `ConstParam`,
/// `Alias`, `Opaque`, `Infer`, `Error`, `Future`, or `Closure`).
fn is_strictly_ground_ty(tys: PTys<'_>, root: PTy, stack: &mut AVec<'_, PTy>) -> Result<bool, PolyError> {
    stack.clear();
    stack.push(root);
    let mut visited: usize = 0;
    while let Some(ty) = stack.pop() {
        visited += 1;
        if visited > MAX_TYPE_WALK_NODES {
            return Err(PolyError::TypeWalkCap { cap: MAX_TYPE_WALK_NODES });
        }
        let node = tys.node(ty).map_err(|_| PolyError::Ty(TyError::NotInRecord(ty)))?;
        match node {
            PNode::Param(_)
            | PNode::ConstParam(_)
            | PNode::Alias { .. }
            | PNode::Opaque(..)
            | PNode::Infer
            | PNode::Error
            | PNode::Future(..)
            | PNode::Closure { .. }
            | PNode::Coroutine { .. } => return Ok(false),
            PNode::Bool
            | PNode::Char
            | PNode::Int(_)
            | PNode::Uint(_)
            | PNode::Float(_)
            | PNode::Str
            | PNode::Never
            | PNode::Foreign(_)
            | PNode::ExAuto(_) => {}
            PNode::Ref(_, inner)
            | PNode::OutRef(inner)
            | PNode::Ptr(_, inner)
            | PNode::Slice(inner)
            | PNode::ConstValue { ty: inner, .. } => stack.push(inner),
            PNode::Array(elem, len) => {
                stack.push(elem);
                stack.push(len);
            }
            PNode::Pat(elem, ranges) => {
                stack.push(elem);
                let items = tys.list(ranges).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(ranges)))?;
                stack.extend_from_slice(items);
            }
            PNode::Tuple(l)
            | PNode::Record(_, l)
            | PNode::Union(l)
            | PNode::Adt(_, l)
            | PNode::FnDef(_, l)
            | PNode::FnPtr(l, _)
            | PNode::Dynamic(l)
            | PNode::ExTrait(_, l) => {
                let items = tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                stack.extend_from_slice(items);
            }
            PNode::ExProj { args, term, .. } => {
                let items = tys.list(args).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(args)))?;
                stack.extend_from_slice(items);
                stack.push(term);
            }
        }
    }
    Ok(true)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum WitnessEnumPayload {
    Empty,
    Parameter(u32),
    Concrete,
}

fn witness_enum_is_single_payload(
    tys: PTys<'_>, args: &[PTy], payloads: [WitnessEnumPayload; 2], facts: &dyn AnalysisFacts,
) -> bool {
    payloads.iter().filter(|&&payload| match payload {
        WitnessEnumPayload::Empty => true,
        WitnessEnumPayload::Parameter(i) => args.get(i as usize).is_some_and(|&arg| match tys.node(arg) {
            Ok(PNode::Tuple(List::EMPTY)) => true,
            Ok(PNode::Adt(k, List::EMPTY)) => facts.witness_trivial_zst(k),
            _ => false,
        }),
        WitnessEnumPayload::Concrete => false,
    }).count() == 1
}

/// Layout operations must observe the concrete layout. The internal representation of a
/// multi-payload enum is suitable only for operations that transfer or drop the value itself.
fn witness_layout_arguments(
    cx: &mut CheckedWalkCx<'_, '_, '_, '_>,
    args: List,
    allow_multi: bool,
    strip_ptr: bool,
) -> Result<(), PolyError> using alloc: Alloc<'_> {
    for &arg in cx.tys.list(args).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(args)))? {
        let target = if strip_ptr {
            match cx.tys.node(arg).map_err(|_| PolyError::Ty(TyError::NotInRecord(arg)))? {
                PNode::Ptr(_, p) | PNode::Ref(_, p) => p,
                _ => arg,
            }
        } else {
            arg
        };
        let supported = match cx.tys.node(target).map_err(|_| PolyError::Ty(TyError::NotInRecord(target)))? {
            PNode::Param(_) => true,
            PNode::Adt(k, l) => {
                let inner = cx.tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                cx.facts.witness_enum(k).is_some_and(|payloads| {
                    allow_multi || witness_enum_is_single_payload(cx.tys, inner, payloads, cx.facts)
                })
            }
            _ => false,
        };
        let ctx = if supported { WalkCtx::ByValue } else { WalkCtx::Concrete };
        cx.walk_ty(target, ctx, ParamUse::SIZE_ALIGN | ParamUse::WITNESS_REF, ParamUse::UNANALYZED_CALLEE)?;
    }
    Ok(())
}

/// Marks compounds whose locations or ABI depend on an erased parameter. A single-payload
/// enum can live at a concrete address, while a multi-payload enum needs an owned trampoline
/// boundary or an internal reference to its canonical storage.
fn mark_compound_embedded_params(
    tys: PTys<'_>,
    root: PTy,
    facts: &dyn AnalysisFacts,
    local_use: &mut [ParamUse],
    stack: &mut AVec<'_, (PTy, bool, bool)>,
    external: bool,
) -> Result<(), PolyError> {
    stack.clear();
    stack.push((root, false, true));
    let mut visited: usize = 0;
    while let Some((ty, embedded, allow_multi)) = stack.pop() {
        visited += 1;
        if visited > MAX_TYPE_WALK_NODES {
            return Err(PolyError::TypeWalkCap { cap: MAX_TYPE_WALK_NODES });
        }
        let node = tys.node(ty).map_err(|_| PolyError::Ty(TyError::NotInRecord(ty)))?;
        match node {
            PNode::Param(p) => {
                if embedded && let Some(slot) = local_use.get_mut(p as usize) {
                    slot.join_assign(ParamUse::COMPOUND_EMBED);
                }
            }
            PNode::Bool
            | PNode::Char
            | PNode::Int(_)
            | PNode::Uint(_)
            | PNode::Float(_)
            | PNode::Str
            | PNode::Never
            | PNode::Foreign(_)
            | PNode::ConstParam(_)
            | PNode::Infer
            | PNode::Error
            | PNode::ExAuto(_) => {}
            PNode::Ref(_, inner) | PNode::OutRef(inner) | PNode::Ptr(_, inner) => {
                // Behind a thin pointer: bare `T`, `Box<T>`, `NonNull<T>`, `PhantomData<T>` are
                // un-embedded; `Slice(T)` (`&[T]`) or `Tuple`/`Adt` IS compound-embedded.
                if let Ok(PNode::Slice(elem)) = tys.node(inner) {
                    stack.push((elem, true, false));
                } else {
                    stack.push((inner, embedded, allow_multi && !external && !matches!(node, PNode::Ptr(..))));
                }
            }
            PNode::Adt(k, l) => {
                if facts.phantom_data() == Some(k) {
                    continue;
                }
                let args = tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                let pointer_wrapper = facts.non_null() == Some(k)
                    || facts.adt_summary(k).is_some_and(|(pu, _)| {
                        pu.len() == args.len()
                            && pu.iter().all(|&u| matches!(u, AdtParamUse::Unused | AdtParamUse::OpaquePtr))
                    });
                if !embedded
                    && let Some(payloads) = facts.witness_enum(k)
                    && (allow_multi || witness_enum_is_single_payload(tys, args, payloads, facts))
                {
                    let mut payloads_ok = true;
                    for &payload in payloads.iter() {
                        if let WitnessEnumPayload::Parameter(idx) = payload {
                            let Some(&arg) = args.get(blaze_own::blaze_int::idx(idx)) else {
                                payloads_ok = false;
                                break;
                            };
                            match tys.node(arg).map_err(|_| PolyError::Ty(TyError::NotInRecord(arg)))? {
                                PNode::Never | PNode::Str | PNode::Slice(..) | PNode::Dynamic(..) | PNode::Foreign(..) => {
                                    payloads_ok = false;
                                    break;
                                }
                                PNode::Adt(ak, _) if facts.witness_uninhabited_adt(ak) => {
                                    payloads_ok = false;
                                    break;
                                }
                                _ => {}
                            }
                        }
                    }
                    if payloads_ok {
                        for (i, &arg) in args.iter().enumerate() {
                            if payloads.contains(&WitnessEnumPayload::Parameter(i as u32)) {
                                if let Ok(PNode::Param(p)) = tys.node(arg)
                                    && let Some(slot) = local_use.get_mut(p as usize)
                                {
                                    slot.join_assign(ParamUse::WITNESS_REF | ParamUse::BY_VALUE);
                                } else {
                                    // The lowering only recognizes a bare erased payload. It cannot
                                    // embed another runtime layout inside this enum.
                                    stack.push((arg, true, false));
                                }
                            }
                        }
                        continue;
                    }
                }
                let next_embedded = embedded || !pointer_wrapper;
                for &arg in args {
                    stack.push((arg, next_embedded, false));
                }
            }
            PNode::Tuple(l)
            | PNode::Record(_, l)
            | PNode::Union(l)
            | PNode::FnDef(_, l)
            | PNode::FnPtr(l, _)
            | PNode::Dynamic(l)
            | PNode::ExTrait(_, l)
            | PNode::Alias { args: l, .. }
            | PNode::Opaque(_, l)
            | PNode::Closure { args: l, .. }
            | PNode::Coroutine { args: l, .. } => {
                let items = tys.list(l).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(l)))?;
                for &child in items {
                    stack.push((child, true, false));
                }
            }
            PNode::Future(_, a, b) => {
                stack.push((a, true, false));
                stack.push((b, true, false));
            }
            PNode::Array(elem, len) => {
                stack.push((elem, true, false));
                stack.push((len, true, false));
            }
            PNode::Slice(elem) | PNode::ConstValue { ty: elem, .. } => {
                stack.push((elem, true, false));
            }
            PNode::Pat(base, ranges) => {
                stack.push((base, true, false));
                let items = tys.list(ranges).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(ranges)))?;
                for &r in items {
                    stack.push((r, true, false));
                }
            }
            PNode::ExProj { args, term, .. } => {
                let items = tys.list(args).map_err(|_| PolyError::Ty(TyError::ListNotInRecord(args)))?;
                for &child in items {
                    stack.push((child, true, false));
                }
                stack.push((term, true, false));
            }
        }
    }
    Ok(())
}

/// Analyzes a checked generic function body for Phase 2 (`CanonLevel::WitnessRef`) and Phase 3
/// (`CanonLevel::WitnessByVal`) witness-table generics.
///
/// Soundness invariants (Rule 4 `superset-of-rust`):
/// - Keeps any parameter `Concrete` whenever it observes `REFLECTION` (`TypeId::of`, `type_name`,
///   `variant_count`, `inline for`), `CONST_PARAM`, `NON_RUST_ABI`, `asm!`, `BY_VALUE`,
///   `SIZE_ALIGN`, `DROP_GLUE`, `VALUE_OP`, `UNSIZED_META`, `UNANALYZED_CALLEE`, associated-type
///   projections, `ByValueShim`, `MethodDispatch::None`, `#[track_caller]`, `using` params, or
///   forwarding `T` to another generic free function.
/// - Returns `Ok(Some(plan))` ONLY when at least one generic parameter achieves
///   `CanonLevel::WitnessRef` with `1..=MAX_WITNESS_BOUNDS` verified direct-dispatch witness tables.
#[expect(clippy::too_many_arguments, reason = "pure checked-body witness-plan analysis over signature, HIR view, typeck record, and world facts")]
pub fn analyze_witness_plan<'a>(
    item: ItemKey,
    sig: &blaze_typeck::FnSig<'_>,
    abi: blaze_build::Abi,
    tracked: bool,
    view: &blaze_typeck::BodyView<'_>,
    checked: &blaze_typeck::Checked<'_>,
    has_inline_for: bool,
    facts: &dyn AnalysisFacts,
    alloc: Alloc<'a>,
) -> Result<Option<WitnessPlan<'a>>, PolyError> {
    let _ = item;
    let param_count = sig.parent_count.saturating_add(sig.own_count);
    if param_count == 0 || param_count > MAX_GENERIC_PARAMS {
        return Ok(None);
    }
    // Whole-body soundness guards.
    if abi != blaze_build::Abi::Rust
        || tracked
        || sig.c_variadic
        || !sig.legacy_const_generics.is_empty()
        || !sig.using_params.is_empty()
        || has_inline_for
        || view.coroutine.is_some()
        || !checked.closures.is_empty()
        || !checked.hidden.is_empty()
        || !checked.awaited.is_empty()
        || !checked.promoted.is_empty()
        || !checked.default_fields.is_empty()
    {
        return Ok(None);
    }
    for &expr in view.exprs.iter() {
        if matches!(
            expr,
            blaze_typeck::Expr::ConstBlock { .. }
                | blaze_typeck::Expr::Asm { .. }
                | blaze_typeck::Expr::Closure { .. }
                | blaze_typeck::Expr::AsyncBlock { .. }
                | blaze_typeck::Expr::Await(_)
                | blaze_typeck::Expr::Do(_)
                | blaze_typeck::Expr::Defer(_)
                | blaze_typeck::Expr::FormatArgs { .. }
                | blaze_typeck::Expr::OffsetOf { .. }
        ) {
            return Ok(None);
        }
    }

    let mut local_use: AVec<'a, ParamUse> = Vec::with_capacity_in(param_count as usize, alloc);
    local_use.resize(param_count as usize, ParamUse::NONE);
    let mut call_edges: AVec<'a, CallEdge> = Vec::new_in(alloc);
    let mut edge_args: AVec<'a, PTy> = Vec::new_in(alloc);
    let mut embed_stack: AVec<'_, (PTy, bool, bool)> = Vec::new_in(alloc);
    let mut ground_stack: AVec<'_, PTy> = Vec::new_in(alloc);
    let mut raw_bounds: AVec<'a, WitnessBoundSpec> = Vec::new_in(alloc);
    let mut bound_arg_tys: AVec<'a, PTy> = Vec::new_in(alloc);
    let mut consulted_traits: AVec<'a, ItemKey> = Vec::new_in(alloc);
    let checked_tys = checked.types.view();

    with alloc = alloc {
        let mut stack = Covariant::new(CapVec::new(), alloc);

        // 1. Walk signature inputs & output (`sig.types`).
        {
            for &inp in sig.inputs {
                mark_compound_embedded_params(sig.types, inp, facts, local_use.as_mut_slice(), &mut embed_stack, true)?;
            }
            mark_compound_embedded_params(sig.types, sig.output, facts, local_use.as_mut_slice(), &mut embed_stack, true)?;
            let mut sig_cx = CheckedWalkCx {
                tys: sig.types,
                facts,
                local_use: local_use.as_mut_slice(),
                call_edges: &mut call_edges,
                edge_args: &mut edge_args,
                stack: &mut stack,
                record_edges: false,
            };
            for &inp in sig.inputs {
                sig_cx.walk_ty(inp, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                sig_cx.walk_drop_ty(inp)?;
            }
            sig_cx.walk_ty(sig.output, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
            sig_cx.walk_drop_ty(sig.output)?;
        }

        // Collect direct `Expr::Call { callee, .. }` `(call_expr, callee_expr)` pairs so `FnDef`
        // types of directly called methods/builtins/ctors are validated by the witness callee pass
        // rather than treated as escaped fn-item values, while keeping each call's own `ExprId`
        // so its argument and return types are also checked for witness ABI crossings.
        let mut direct_calls: AVec<'_, (blaze_typeck::ExprId, blaze_typeck::ExprId)> = Vec::new_in(alloc);
        let mut direct_call_callees: AVec<'_, u32> = Vec::new_in(alloc);
        for (idx, &expr) in view.exprs.iter().enumerate() {
            if let blaze_typeck::Expr::Call { callee, .. } = expr {
                let idx_u32 = u32::try_from(idx).map_err(|_| PolyError::TypeWalkCap { cap: MAX_TYPE_WALK_NODES })?;
                direct_calls.push((blaze_typeck::ExprId(idx_u32), callee));
                direct_call_callees.push(callee.0);
            }
        }
        direct_call_callees.sort_unstable();
        direct_call_callees.dedup();

        // 2. Walk locals, patterns, and non-callee expression types.
        for &ty in checked.local_ty.iter() {
            mark_compound_embedded_params(checked_tys, ty, facts, local_use.as_mut_slice(), &mut embed_stack, false)?;
        }
        for &ty in checked.pat_ty.iter() {
            mark_compound_embedded_params(checked_tys, ty, facts, local_use.as_mut_slice(), &mut embed_stack, false)?;
        }
        for (idx, &ty) in checked.expr_ty.iter().enumerate() {
            let is_direct_callee = direct_call_callees.binary_search(&(idx as u32)).is_ok();
            if is_direct_callee && matches!(checked_tys.node(ty), Ok(PNode::FnDef(..))) {
                continue;
            }
            mark_compound_embedded_params(checked_tys, ty, facts, local_use.as_mut_slice(), &mut embed_stack, false)?;
        }
        for &ty in checked.adjusts.column::<2>().iter() {
            mark_compound_embedded_params(checked_tys, ty, facts, local_use.as_mut_slice(), &mut embed_stack, false)?;
        }
        let mut cx = CheckedWalkCx {
            tys: checked_tys,
            facts,
            local_use: local_use.as_mut_slice(),
            call_edges: &mut call_edges,
            edge_args: &mut edge_args,
            stack: &mut stack,
            record_edges: false,
        };

        for &ty in checked.local_ty.iter() {
            cx.walk_ty(ty, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
            cx.walk_drop_ty(ty)?;
        }
        for &ty in checked.pat_ty.iter() {
            cx.walk_ty(ty, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
            cx.walk_drop_ty(ty)?;
        }
        for (idx, &ty) in checked.expr_ty.iter().enumerate() {
            let is_direct_callee = direct_call_callees.binary_search(&(idx as u32)).is_ok();
            if is_direct_callee && matches!(checked_tys.node(ty), Ok(PNode::FnDef(..))) {
                continue;
            }
            cx.walk_ty(ty, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
            cx.walk_drop_ty(ty)?;
        }

        // 3. Walk HIR expressions for value ops, casts, indexing, repeats, non-FnDef calls.
        for (idx, &expr) in view.exprs.iter().enumerate() {
            let expr_ty = checked.expr_ty.get(idx).copied();
            match expr {
                blaze_typeck::Expr::Binary { op, lhs, .. } | blaze_typeck::Expr::AssignOp { op, lhs, .. } => {
                    if let Some(&lhs_ty) = checked.expr_ty.get(lhs.ix()) {
                        let is_ptr_cmp = matches!(
                            op,
                            blaze_typeck::BinOp::Eq
                                | blaze_typeck::BinOp::Ne
                                | blaze_typeck::BinOp::Lt
                                | blaze_typeck::BinOp::Le
                                | blaze_typeck::BinOp::Gt
                                | blaze_typeck::BinOp::Ge
                        ) && matches!(checked_tys.node(lhs_ty), Ok(PNode::Ptr(..) | PNode::Ref(..)));
                        if is_ptr_cmp {
                            if let Ok(PNode::Ptr(_, pointee) | PNode::Ref(_, pointee)) = checked_tys.node(lhs_ty) {
                                cx.walk_ty(pointee, WalkCtx::BehindThinPtr, ParamUse::OPAQUE_PTR, ParamUse::VALUE_OP)?;
                            }
                        } else {
                            cx.walk_ty(lhs_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::VALUE_OP)?;
                        }
                    }
                }
                blaze_typeck::Expr::Unary { op, operand } => {
                    if let Some(&op_ty) = checked.expr_ty.get(operand.ix()) {
                        match op {
                            blaze_typeck::UnOp::Neg | blaze_typeck::UnOp::Not => {
                                cx.walk_ty(op_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::VALUE_OP)?;
                            }
                            blaze_typeck::UnOp::Deref => {
                                if !matches!(checked_tys.node(op_ty), Ok(PNode::Ptr(..) | PNode::Ref(..))) {
                                    cx.walk_ty(op_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::TRAIT_DISPATCH)?;
                                }
                            }
                        }
                    }
                }
                blaze_typeck::Expr::Cast { operand, .. } => {
                    let src_ty = checked.expr_ty.get(operand.ix()).copied();
                    let is_ptr_or_addr = |t: PTy| {
                        matches!(
                            checked_tys.node(t),
                            Ok(PNode::Ptr(..) | PNode::Ref(..) | PNode::FnPtr(..) | PNode::Uint(UintTy::Usize) | PNode::Int(IntTy::Isize))
                        )
                    };
                    if let (Some(src), Some(dst)) = (src_ty, expr_ty) {
                        if is_ptr_or_addr(src) && is_ptr_or_addr(dst) {
                            cx.walk_ty(src, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                            cx.walk_ty(dst, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                        } else {
                            cx.walk_ty(src, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::VALUE_OP)?;
                            cx.walk_ty(dst, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::VALUE_OP)?;
                        }
                    }
                }
                blaze_typeck::Expr::Index { base, .. } => {
                    if let Some(&base_ty) = checked.expr_ty.get(base.ix()) {
                        match checked_tys.node(base_ty) {
                            Ok(PNode::Slice(elem) | PNode::Array(elem, _)) => {
                                cx.walk_ty(elem, WalkCtx::ByValue, ParamUse::SIZE_ALIGN, ParamUse::UNANALYZED_CALLEE)?;
                            }
                            _ => {
                                cx.walk_ty(base_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::TRAIT_DISPATCH)?;
                            }
                        }
                    }
                }
                blaze_typeck::Expr::Repeat { len, .. } => {
                    if let Ok(PNode::ConstParam(p)) = view.types.node(len) {
                        cx.mark_param(p, ParamUse::CONST_PARAM)?;
                    } else if !matches!(view.types.node(len), Ok(PNode::ConstValue { .. })) {
                        cx.mark_all_params(ParamUse::CONST_PARAM);
                    }
                }
                blaze_typeck::Expr::Call { callee, args } => {
                    if let Some(&callee_ty) = checked.expr_ty.get(callee.ix())
                        && !matches!(checked_tys.node(callee_ty), Ok(PNode::FnDef(..)))
                    {
                        cx.walk_ty(callee_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                        if let Some(ret_ty) = expr_ty {
                            cx.walk_ty(ret_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                        }
                        if let Some(arg_exprs) = view.expr_lists.get(args.range()) {
                            for &arg in arg_exprs {
                                if let Some(&arg_ty) = checked.expr_ty.get(arg.ix()) {
                                    cx.walk_ty(arg_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        // 4. Walk adjustments (`Unsize`, overloaded `Deref`, fn-ptr reification, `Deref -> Borrow`).
        {
            let adj_exprs = checked.adjusts.column::<0>();
            let adj_kinds = checked.adjusts.column::<1>();
            let adj_tys = checked.adjusts.column::<2>();
            for row in 0..checked.adjusts.len() {
                let e = adj_exprs[row];
                let kind = adj_kinds[row];
                let dst = adj_tys[row];
                match kind {
                    blaze_typeck::AdjustKind::Unsize => {
                        if let Some(&src) = checked.expr_ty.get(e.ix()) {
                            cx.walk_ty(src, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNSIZED_META)?;
                        }
                        cx.walk_ty(dst, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNSIZED_META)?;
                    }
                    blaze_typeck::AdjustKind::Deref { overloaded: Some(_) } => {
                        if let Some(&src) = checked.expr_ty.get(e.ix()) {
                            cx.walk_ty(src, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::TRAIT_DISPATCH)?;
                        }
                        cx.walk_ty(dst, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::TRAIT_DISPATCH)?;
                    }
                    blaze_typeck::AdjustKind::ReifyFnPointer | blaze_typeck::AdjustKind::ClosureFnPointer => {
                        if let Some(&src) = checked.expr_ty.get(e.ix()) {
                            cx.walk_ty(src, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                        }
                        cx.walk_ty(dst, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                    }
                    blaze_typeck::AdjustKind::Deref { overloaded: None } => {
                        let mut scan = row + 1;
                        while scan < checked.adjusts.len()
                            && adj_exprs[scan] == e
                            && matches!(adj_kinds[scan], blaze_typeck::AdjustKind::Deref { overloaded: None })
                        {
                            scan += 1;
                        }
                        let followed_by_borrow = scan < checked.adjusts.len()
                            && adj_exprs[scan] == e
                            && matches!(adj_kinds[scan], blaze_typeck::AdjustKind::Borrow { .. });
                        if followed_by_borrow {
                            cx.walk_ty(dst, WalkCtx::BehindThinPtr, ParamUse::OPAQUE_PTR, ParamUse::UNANALYZED_CALLEE)?;
                        } else {
                            cx.walk_ty(dst, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                        }
                    }
                    blaze_typeck::AdjustKind::NeverToAny
                    | blaze_typeck::AdjustKind::Borrow { .. }
                    | blaze_typeck::AdjustKind::UnsafeFnPointer
                    | blaze_typeck::AdjustKind::MutToConstPointer
                    | blaze_typeck::AdjustKind::UnionInject { .. }
                    | blaze_typeck::AdjustKind::UnionWiden
                    | blaze_typeck::AdjustKind::RecordProject
                    | blaze_typeck::AdjustKind::UniformityWiden => {
                        cx.walk_ty(dst, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                    }
                }
            }
        }

        // 5. Associated-type projections (`proj.name.is_some()`) force Concrete because the projected
        //    type can vary per concrete instantiation; plain trait-bound checks (`proj.name.is_none()`)
        //    are validated by the callee walk below.
        for proj in checked.selected.iter() {
            if proj.name.is_some() {
                cx.walk_list(proj.args, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::TRAIT_DISPATCH)?;
            }
        }

        // 6. Generic const arguments force Concrete.
        for &list in checked.const_args.column::<1>() {
            cx.walk_list(list, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::TRAIT_DISPATCH)?;
        }
        for &list in checked.pat_const_args.column::<1>() {
            cx.walk_list(list, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::TRAIT_DISPATCH)?;
        }

        // Helper: marks every concrete value argument and return type of call expression
        // `call_expr` as `Concrete` (skipping the receiver when `skip_receiver` is `true` for a
        // verified direct witness trait call). Prevents witness-erased parameters (`WitnessByVal`)
        // from crossing concrete call ABI boundaries (e.g. `Option::map<U, F>` calling concrete
        // `FnOnce::call_once::<F, (T,)>` whose return type is `U` via associated type projection).
        let walk_call_boundary = |cx: &mut CheckedWalkCx<'_, '_, '_, '_>,
                                  call_expr: blaze_typeck::ExprId,
                                  overloaded_call: bool,
                                  skip_receiver: bool|
         -> Result<(), PolyError> {
            with alloc = alloc {
                let adj_exprs = checked.adjusts.column::<0>();
                let adj_tys = checked.adjusts.column::<2>();
                let mut mark_expr_concrete = |cx: &mut CheckedWalkCx<'_, '_, '_, '_>, e: blaze_typeck::ExprId| -> Result<(), PolyError> {
                    if let Some(&ty) = checked.expr_ty.get(e.ix()) {
                        cx.walk_ty(ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                    }
                    for (&ae, &adj_ty) in adj_exprs.iter().zip(adj_tys.iter()) {
                        if ae == e {
                            cx.walk_ty(adj_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                        }
                    }
                    Ok(())
                };
                // Return type of the call expression itself.
                if let Some(&ret_ty) = checked.expr_ty.get(call_expr.ix()) {
                    cx.walk_ty(ret_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                }
                let Some(&expr) = view.exprs.get(call_expr.ix()) else {
                    return Ok(());
                };
                match expr {
                    blaze_typeck::Expr::Call { callee, args } => {
                        let arg_exprs = view.expr_lists.get(args.range()).unwrap_or(&[]);
                        if overloaded_call {
                            if !skip_receiver {
                                mark_expr_concrete(cx, callee)?;
                            }
                            for &arg in arg_exprs {
                                mark_expr_concrete(cx, arg)?;
                            }
                        } else {
                            let start = usize::from(skip_receiver);
                            for &arg in arg_exprs.iter().skip(start) {
                                mark_expr_concrete(cx, arg)?;
                            }
                        }
                    }
                    blaze_typeck::Expr::MethodCall { receiver, args, .. } => {
                        if !skip_receiver {
                            mark_expr_concrete(cx, receiver)?;
                        }
                        if let Some(arg_exprs) = view.expr_lists.get(args.range()) {
                            for &arg in arg_exprs {
                                mark_expr_concrete(cx, arg)?;
                            }
                        }
                    }
                    blaze_typeck::Expr::Binary { lhs, rhs, .. }
                    | blaze_typeck::Expr::AssignOp { lhs, rhs, .. } => {
                        if !skip_receiver {
                            mark_expr_concrete(cx, lhs)?;
                        }
                        mark_expr_concrete(cx, rhs)?;
                    }
                    blaze_typeck::Expr::Unary { operand, .. } => {
                        if !skip_receiver {
                            mark_expr_concrete(cx, operand)?;
                        }
                    }
                    blaze_typeck::Expr::Index { base, index } => {
                        if !skip_receiver {
                            mark_expr_concrete(cx, base)?;
                        }
                        mark_expr_concrete(cx, index)?;
                    }
                    _ => {}
                }
                Ok(())
            }
        };

        // 7. Classify every callee (`checked.callees` + direct `Expr::Call` `FnDef`s).
        let mut visit_witness_callee = |cx: &mut CheckedWalkCx<'_, '_, '_, '_>,
                                        call_expr: blaze_typeck::ExprId,
                                        overloaded_call: bool,
                                        callee_item: ItemKey,
                                        arg_list: List|
         -> Result<(), PolyError> {
            with alloc = alloc {
                if let Some(builtin) = facts.witness_builtin(callee_item) {
                    let allow_multi = matches!(
                        builtin,
                        blaze_build::WitnessBuiltin::Drop | blaze_build::WitnessBuiltin::Forget
                    );
                    return witness_layout_arguments(cx, arg_list, allow_multi, false);
                }
                if let Some(which) = facts.intrinsic_which(callee_item) {
                    return match which {
                        Which::Offset | Which::ArithOffset => witness_layout_arguments(cx, arg_list, false, true),
                        Which::SizeOf | Which::AlignOf | Which::SizeOfVal | Which::AlignOfVal
                        | Which::Copy | Which::CopyNonoverlapping | Which::WriteBytes
                        | Which::ReadViaCopy | Which::WriteViaMove
                        | Which::PtrOffsetFrom | Which::PtrOffsetFromUnsigned
                        | Which::VolatileCopyMemory | Which::VolatileCopyNonoverlappingMemory
                        | Which::VolatileSetMemory => witness_layout_arguments(cx, arg_list, false, false),
                        Which::Forget => witness_layout_arguments(cx, arg_list, true, false),
                        _ if IntrinsicClass::of(which) == IntrinsicClass::LayoutOnly => {
                            cx.walk_list(arg_list, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::VALUE_OP)
                        }
                        _ => cx.visit_callee_item(callee_item, arg_list),
                    };
                }
                if facts.witness_constructor(callee_item) {
                    return Ok(());
                }
                let items = checked_tys
                    .list(arg_list)
                    .map_err(|_| PolyError::Ty(TyError::ListNotInRecord(arg_list)))?;
                if items.is_empty() {
                    walk_call_boundary(cx, call_expr, overloaded_call, false)?;
                    return Ok(());
                }
                if let Some(trait_key) = facts.trait_of_method(callee_item) {
                    let mut witness_ok = false;
                    if facts.trait_method_direct_witness_ok(callee_item)
                        && let Ok(PNode::Param(p)) = checked_tys.node(items[0])
                        && (p as usize) < param_count as usize
                    {
                        let mut tail_ground = true;
                        for &tail_ty in items.iter().skip(1) {
                            if !is_strictly_ground_ty(checked_tys, tail_ty, &mut ground_stack)? {
                                tail_ground = false;
                                break;
                            }
                        }
                        if tail_ground
                            && let Ok(shape) = blaze_build::vtable::Shape::of(trait_key, |t| facts.object_trait(t), alloc)
                            && let Some((slot, false)) = shape.slot_info(callee_item)
                            && slot < 64
                        {
                            let slot_bit = 1u64 << slot;
                            if !consulted_traits.contains(&trait_key) {
                                consulted_traits.push(trait_key);
                            }
                            let tail = &items[1..];
                            if let Some(existing) = raw_bounds.iter_mut().find(|b| {
                                b.param_index == p
                                    && b.trait_ == trait_key
                                    && b.args_len as usize == tail.len()
                                    && &bound_arg_tys[b.args_start as usize..(b.args_start + b.args_len) as usize] == tail
                            }) {
                                existing.slot_mask |= slot_bit;
                            } else {
                                let start = bound_arg_tys.len() as u32;
                                bound_arg_tys.extend_from_slice(tail);
                                raw_bounds.push(WitnessBoundSpec {
                                    param_index: p,
                                    trait_: trait_key,
                                    args_start: start,
                                    args_len: tail.len() as u32,
                                    slot_mask: slot_bit,
                                });
                            }
                            cx.mark_param(p, ParamUse::WITNESS_REF)?;
                            witness_ok = true;
                        }
                    }
                    if !witness_ok {
                        cx.walk_list(arg_list, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::TRAIT_DISPATCH)?;
                    }
                    walk_call_boundary(cx, call_expr, overloaded_call, witness_ok)?;
                    return Ok(());
                }
                // Any non-trait generic callee whose args mention a generic param conservatively stays Concrete.
                cx.walk_list(arg_list, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                walk_call_boundary(cx, call_expr, overloaded_call, false)?;
                Ok(())
            }
        };

        {
            let call_exprs = checked.callees.column::<0>();
            let items = checked.callees.column::<1>();
            let arg_lists = checked.callees.column::<2>();
            for ((&call_expr, &item), &arg_list) in call_exprs.iter().zip(items.iter()).zip(arg_lists.iter()) {
                visit_witness_callee(&mut cx, call_expr, true, item, arg_list)?;
            }
            for &(call_expr, callee_expr) in direct_calls.iter() {
                if let Some(&ty) = checked.expr_ty.get(callee_expr.ix())
                    && let Ok(PNode::FnDef(k, l)) = checked_tys.node(ty)
                {
                    visit_witness_callee(&mut cx, call_expr, false, k, l)?;
                }
            }
        }
    }

    // 8. Finalize per-parameter levels and retain witness bounds for `WitnessRef` and `WitnessByVal`.
    let mut levels: AVec<'a, CanonLevel> = Vec::with_capacity_in(param_count as usize, alloc);
    let mut has_witness_param = false;
    for &u in local_use.iter() {
        let lvl = u.level();
        if matches!(lvl, CanonLevel::WitnessRef | CanonLevel::WitnessByVal) {
            has_witness_param = true;
            levels.push(lvl);
        } else {
            levels.push(CanonLevel::Concrete);
        }
    }
    if !has_witness_param {
        return Ok(None);
    }

    let mut bounds: AVec<'a, WitnessBoundSpec> = Vec::with_capacity_in(raw_bounds.len(), alloc);
    for &b in raw_bounds.iter() {
        if matches!(
            levels.get(b.param_index as usize).copied(),
            Some(CanonLevel::WitnessRef | CanonLevel::WitnessByVal)
        ) {
            bounds.push(b);
        }
    }
    for (param_index, &level) in levels.iter().enumerate() {
        if level == CanonLevel::WitnessByVal && !bounds.iter().any(|b| b.param_index as usize == param_index) {
            bounds.push(WitnessBoundSpec {
                param_index: param_index as u32,
                trait_: blaze_build::vtable::WITNESS_LAYOUT_PRINCIPAL,
                args_start: 0,
                args_len: 0,
                slot_mask: 0,
            });
        }
    }
    if bounds.is_empty() || bounds.len() > blaze_build::vtable::MAX_WITNESS_BOUNDS {
        return Ok(None);
    }

    Ok(Some(WitnessPlan {
        levels,
        bounds,
        bound_arg_tys,
        traits: consulted_traits,
    }))
}

// ---------------------------------------------------------------------------
// Deduplication Table & Statistics
// ---------------------------------------------------------------------------

/// Summary statistics from deduplicating monomorphized instances via [`CanonTable`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct CanonStats {
    /// Total concrete instances submitted.
    pub total_instances: usize,
    /// Distinct canonical instances remaining after polymorphization.
    pub unique_canonical: usize,
    /// Instances that hit an existing canonical instance (compile work saved!).
    pub deduplicated_instances: usize,
    /// Total generic arguments canonicalized away from concrete.
    pub collapsed_params: usize,
}

impl CanonStats {
    /// Deduplication ratio scaled by 100 (e.g. `400` = `4.00x` reduction, `100` = `1.00x`).
    pub const fn dedup_ratio_x100(&self) -> usize {
        if self.unique_canonical == 0 {
            100
        } else {
            (self.total_instances * 100) / self.unique_canonical
        }
    }
}

/// Sans-IO canonical instance deduplication table (explicit `Alloc`, deterministic open
/// addressing keyed by canonical [`Symbol`]).
pub struct CanonTable<'a> {
    alloc: Alloc<'a>,
    symbols: Covariant<'a, CapVec<Symbol>>,
    /// Open-addressing slots over `symbols`: `0` empty, else `row + 1`.
    slots: Covariant<'a, CapVec<u32>>,
    stats: CanonStats,
}

impl<'a> CanonTable<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> CanonTable<'a> {
        CanonTable { alloc, symbols: Covariant::new(CapVec::new(), alloc), slots: Covariant::new(CapVec::new(), alloc), stats: CanonStats::default() }
    }

    /// Canonicalizes `(item, args)` under `usage` and interns its canonical [`Symbol`].
    /// Returns `(symbol, is_new)` where `is_new == false` means this instance collapsed into a
    /// previously compiled canonical instance.
    pub fn intern(
        &mut self,
        item: ItemKey,
        usage: &[ParamUse],
        args: &[ArgInfo],
        ground: PTys<'_>,
        scratch: Alloc<'_>,
    ) -> Result<(Symbol, bool), PolyError> {
        let canon = canonicalize_args(usage, args, scratch)?;
        let sym = canonical_fn_symbol(item, canon.as_slice(), ground, scratch)?;
        self.stats.total_instances += 1;
        self.stats.collapsed_params += canon.canonicalized_count();
        let is_new = with alloc = self.alloc { self.insert_symbol(sym) };
        if is_new {
            self.stats.unique_canonical += 1;
        } else {
            self.stats.deduplicated_instances += 1;
        }
        Ok((sym, is_new))
    }

    #[inline]
    pub fn stats(&self) -> CanonStats {
        self.stats
    }

    #[inline]
    pub fn unique_count(&self) -> usize {
        self.symbols.len()
    }

    fn insert_symbol(&mut self, sym: Symbol) -> bool using alloc: Alloc<'_> {
        if (self.symbols.len() + 1) * 2 > self.slots.len() {
            let new_len = (self.slots.len() * 2).max(16);
            self.slots.clear();
            self.slots.resize(new_len, 0);
            let mask = new_len - 1;
            for (row, s) in self.symbols.iter().enumerate() {
                let mut at = sym_slot(*s, mask);
                while self.slots[at] != 0 {
                    at = (at + 1) & mask;
                }
                self.slots[at] = row as u32 + 1;
            }
        }
        let mask = self.slots.len() - 1;
        let mut at = sym_slot(sym, mask);
        loop {
            match self.slots[at] {
                0 => {
                    let row = self.symbols.len() as u32;
                    self.symbols.push(sym);
                    self.slots[at] = row + 1;
                    return true;
                }
                n if self.symbols[n as usize - 1] == sym => return false,
                _ => at = (at + 1) & mask,
            }
        }
    }

    #[allow(dead_code)]
    fn alloc(&self) -> Alloc<'a> {
        self.alloc
    }
}

#[inline]
fn sym_slot(s: Symbol, mask: usize) -> usize {
    let h = u64::from_le_bytes([s.0[0], s.0[1], s.0[2], s.0[3], s.0[4], s.0[5], s.0[6], s.0[7]]);
    (h as usize) & mask
}

// ---------------------------------------------------------------------------
// Internal Shared-Forest Encoder for Concrete PTy Arguments (Rule 25)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct ForestFrame {
    ty: PTy,
    node: PNode,
    kids_at: u32,
    kids_len: u32,
    done_at: u32,
}

fn encode_ground_forest(
    top: &[PTy],
    ground: PTys<'_>,
    #[blaze::consumes] out: &mut impl CanonicalBytes,
) -> Result<(), PolyError> using alloc: Alloc<'_> {
    out.append(&(top.len() as u32).to_le_bytes(), alloc);
    let count_at = out.len();
    out.append(&0u32.to_le_bytes(), alloc);
    let base = out.len();

    let mut spans = Covariant::new(CapVec::new(), alloc);
    let mut by_bytes = Covariant::new(CapVec::new(), alloc);
    let mut memo = Covariant::new(CapVec::new(), alloc);
    let mut by_ty = Covariant::new(CapVec::new(), alloc);
    let mut node_buf = Covariant::new(CapVec::new(), alloc);
    let mut frames = Covariant::new(CapVec::new(), alloc);
    let mut kids = Covariant::new(CapVec::new(), alloc);
    let mut done = Covariant::new(CapVec::new(), alloc);
    let mut refs = Covariant::new(CapVec::with_capacity(top.len()), alloc);

    for &root in top {
        if let Some(existing) = lookup_memo(&memo, &by_ty, root) {
            refs.push(existing);
            continue;
        }
        open_forest_node(root, ground, &mut node_buf, &mut frames, &mut kids, &done)?;
        let mut last = 0u32;
        while let Some(&f) = frames.last() {
            let have = done.len() - f.done_at as usize;
            if have < f.kids_len as usize {
                let child = kids[f.kids_at as usize + have];
                match lookup_memo(&memo, &by_ty, child) {
                    Some(id) => done.push(id),
                    None => open_forest_node(child, ground, &mut node_buf, &mut frames, &mut kids, &done)?,
                }
                continue;
            }
            node_buf.clear();
            encode_pnode_head(f.node, &mut node_buf)?;
            node_buf.extend_from_slice(&f.kids_len.to_le_bytes());
            for i in f.done_at as usize..done.len() {
                node_buf.extend_from_slice(&done[i].to_le_bytes());
            }
            let id = write_forest_node(&mut spans, &mut by_bytes, node_buf.as_slice(), out, base)?;
            insert_memo(&mut memo, &mut by_ty, f.ty, id);
            kids.truncate(f.kids_at as usize);
            done.truncate(f.done_at as usize);
            frames.pop();
            if !frames.is_empty() {
                done.push(id);
            }
            last = id;
        }
        refs.push(last);
    }

    let count = spans.len() as u32;
    out[count_at..count_at + 4].copy_from_slice(&count.to_le_bytes());
    for &r in refs.iter() {
        out.append(&r.to_le_bytes(), alloc);
    }
    Ok(())
}

fn open_forest_node(
    ty: PTy,
    ground: PTys<'_>,
    node_buf: &mut CapVec<u8>,
    frames: &mut CapVec<ForestFrame>,
    kids: &mut CapVec<PTy>,
    done: &CapVec<u32>,
) -> Result<(), PolyError> using alloc: Alloc<'_> {
    let node = ground.node(ty).map_err(|_| PolyError::NotGround { what: "a type past the ground table" })?;
    node_buf.clear();
    encode_pnode_head(node, node_buf)?;
    let kids_at = kids.len();
    ground.children_of(node, &mut TypeChildren(kids, alloc)).map_err(|_| PolyError::NotGround { what: "a type's list past the ground table" })?;
    let kids_len = kids.len() - kids_at;
    frames.push(ForestFrame {
        ty,
        node,
        kids_at: kids_at as u32,
        kids_len: kids_len as u32,
        done_at: done.len() as u32,
    });
    Ok(())
}

fn encode_pnode_head(node: PNode, out: &mut CapVec<u8>) -> Result<(), PolyError> using alloc: Alloc<'_> {
    match node {
        PNode::Bool => out.push(0),
        PNode::Char => out.push(1),
        PNode::Int(i) => out.extend_from_slice(&[2, i as u8]),
        PNode::Uint(u) => out.extend_from_slice(&[3, u as u8]),
        PNode::Float(x) => out.extend_from_slice(&[4, x as u8]),
        PNode::Str => out.push(5),
        PNode::Never => out.push(6),
        PNode::Tuple(_) => out.push(7),
        PNode::Ref(m, _) => out.extend_from_slice(&[8, m as u8]),
        PNode::OutRef(_) => out.push(27),
        PNode::Ptr(m, _) => out.extend_from_slice(&[9, m as u8]),
        PNode::Array(..) => out.push(10),
        PNode::Slice(_) => out.push(11),
        PNode::Adt(k, _) => {
            out.push(12);
            out.extend_from_slice(&k.0.to_le_bytes());
        }
        PNode::FnDef(k, _) => {
            out.push(13);
            out.extend_from_slice(&k.0.to_le_bytes());
        }
        PNode::ConstValue { bits, .. } => {
            out.push(14);
            out.extend_from_slice(&bits.to_le_bytes());
        }
        PNode::Pat(..) => out.push(15),
        PNode::Dynamic(_) => out.push(16),
        PNode::ExTrait(k, _) => {
            out.push(17);
            out.extend_from_slice(&k.0.to_le_bytes());
        }
        PNode::ExProj { trait_, name, .. } => {
            out.push(18);
            out.extend_from_slice(&trait_.0.to_le_bytes());
            out.extend_from_slice(&name.0.to_le_bytes());
        }
        PNode::ExAuto(k) => {
            out.push(19);
            out.extend_from_slice(&k.0.to_le_bytes());
        }
        PNode::Closure { owner, ordinal, .. } => {
            out.push(20);
            out.extend_from_slice(&owner.0.to_le_bytes());
            out.extend_from_slice(&ordinal.to_le_bytes());
        }
        PNode::FnPtr(_, header) => out.extend_from_slice(&[21, header.bits()]),
        PNode::Coroutine { owner, ordinal, .. } => {
            out.push(23);
            out.extend_from_slice(&owner.0.to_le_bytes());
            out.extend_from_slice(&ordinal.to_le_bytes());
        }
        PNode::Foreign(k) => {
            out.push(24);
            out.extend_from_slice(&k.0.to_le_bytes());
        }
        PNode::Record(s, _) => {
            out.push(25);
            out.extend_from_slice(&s.0.to_le_bytes());
        }
        PNode::Union(_) => out.push(26),
        PNode::Future(..) => return Err(PolyError::NotGround { what: "async block future" }),
        PNode::Param(_) => return Err(PolyError::NotGround { what: "generic type parameter" }),
        PNode::ConstParam(_) => return Err(PolyError::NotGround { what: "const generic parameter" }),
        PNode::Alias { .. } => return Err(PolyError::NotGround { what: "unnormalized projection" }),
        PNode::Opaque(..) => return Err(PolyError::NotGround { what: "opaque type" }),
        PNode::Infer => return Err(PolyError::NotGround { what: "inference hole" }),
        PNode::Error => return Err(PolyError::NotGround { what: "error type" }),
    }
    Ok(())
}

#[inline]
fn fnv1a(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

#[inline]
fn pty_hash(t: PTy) -> u64 {
    u64::from(t.0).wrapping_mul(0x9e37_79b9_7f4a_7c15)
}

#[inline]
fn hash_slot(h: u64, len: usize) -> usize {
    ((h ^ (h >> 31)) as usize) & (len - 1)
}

fn ensure_slots(slots: &mut CapVec<u32>, rows: usize, hash_of: impl Fn(usize) -> u64) using alloc: Alloc<'_> {
    if (rows + 1) * 2 <= slots.len() {
        return;
    }
    let mut len = slots.len().max(16);
    while (rows + 1) * 2 > len {
        len *= 2;
    }
    slots.clear();
    slots.resize(len, 0);
    let mask = len - 1;
    for row in 0..rows {
        let mut at = hash_slot(hash_of(row), len);
        while slots[at] != 0 {
            at = (at + 1) & mask;
        }
        slots[at] = row as u32 + 1;
    }
}

fn lookup_memo(memo: &[(PTy, u32)], by_ty: &[u32], ty: PTy) -> Option<u32> {
    if by_ty.is_empty() {
        return None;
    }
    let mask = by_ty.len() - 1;
    let mut at = hash_slot(pty_hash(ty), by_ty.len());
    loop {
        match by_ty[at] {
            0 => return None,
            n if memo[n as usize - 1].0 == ty => return Some(memo[n as usize - 1].1),
            _ => at = (at + 1) & mask,
        }
    }
}

fn insert_memo(memo: &mut CapVec<(PTy, u32)>, by_ty: &mut CapVec<u32>, ty: PTy, id: u32) using alloc: Alloc<'_> {
    ensure_slots(by_ty, memo.len(), |row| pty_hash(memo[row].0));
    let mask = by_ty.len() - 1;
    let mut at = hash_slot(pty_hash(ty), by_ty.len());
    loop {
        match by_ty[at] {
            0 => {
                by_ty[at] = memo.len() as u32 + 1;
                memo.push((ty, id));
                return;
            }
            n if memo[n as usize - 1].0 == ty => return,
            _ => at = (at + 1) & mask,
        }
    }
}

fn write_forest_node(
    spans: &mut CapVec<(u32, u32)>,
    by_bytes: &mut CapVec<u32>,
    node_bytes: &[u8],
    #[blaze::consumes] out: &mut impl CanonicalBytes,
    base: usize,
) -> Result<u32, PolyError> using alloc: Alloc<'_> {
    let found = {
        let written = &out[base..];
        let rows = spans.as_slice();
        let at = move |row: usize| {
            let (s, l) = rows[row];
            &written[s as usize..(s + l) as usize]
        };
        ensure_slots(by_bytes, rows.len(), |row| fnv1a(at(row)));
        let mask = by_bytes.len() - 1;
        let mut slot = hash_slot(fnv1a(node_bytes), by_bytes.len());
        loop {
            match by_bytes[slot] {
                0 => break Err(slot),
                n if at(n as usize - 1) == node_bytes => break Ok(n - 1),
                _ => slot = (slot + 1) & mask,
            }
        }
    };
    match found {
        Ok(id) => Ok(id),
        Err(slot) => {
            let row = spans.len();
            let start = out.len() - base;
            if row as u32 >= NAME_MOST_NODES || start + node_bytes.len() > NAME_MOST_BYTES {
                return Err(PolyError::ForestTooLarge { nodes: row as u32 + 1, bytes: start + node_bytes.len() });
            }
            out.append(node_bytes, alloc);
            spans.push((start as u32, node_bytes.len() as u32));
            by_bytes[slot] = row as u32 + 1;
            Ok(row as u32)
        }
    }
}

// ---------------------------------------------------------------------------
// Thorough Unit Tests & Soundness Controls (Rule 23)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    use blaze_body::{BlockKind, BodyBuilder, ConstDecl, LocalDecl, LocalKind, Span, Unwind};
    use blaze_build::layout::{LayoutCx, LayoutFacts, Layouts, Missing, ReprAttrs, ValidRange};
    use blaze_typeck::{Adt, ExprId, Name};

    const PHANTOM_DATA: ItemKey = ItemKey(0xA001);
    const NON_NULL: ItemKey = ItemKey(0xA002);
    const UNIQUE: ItemKey = ItemKey(0xA003);
    const RAW_VEC: ItemKey = ItemKey(0xA004);
    const VEC: ItemKey = ItemKey(0xA005);
    const OPTION: ItemKey = ItemKey(0xA006);
    const MANUALLY_DROP: ItemKey = ItemKey(0xA007);
    const WITH_ASSOC: ItemKey = ItemKey(0xA008);
    const LOG_ON_DROP: ItemKey = ItemKey(0xA009);
    const FOO: ItemKey = ItemKey(0xB001);
    const BAR: ItemKey = ItemKey(0xB002);
    const BAZ: ItemKey = ItemKey(0xB003);
    const STRING_ADT: ItemKey = ItemKey(0xB004);

    const TRAIT_DISPLAY_FMT: ItemKey = ItemKey(0xC001);
    const TRAIT_ITERATOR: ItemKey = ItemKey(0xC002);

    const INTRINSIC_TYPE_ID: ItemKey = ItemKey(0xD001);
    const INTRINSIC_TYPE_NAME: ItemKey = ItemKey(0xD002);
    const INTRINSIC_READ_VIA_COPY: ItemKey = ItemKey(0xD003);
    const INTRINSIC_WRITE_VIA_MOVE: ItemKey = ItemKey(0xD004);
    const INTRINSIC_SIZE_OF: ItemKey = ItemKey(0xD005);
    const INTRINSIC_NEEDS_DROP: ItemKey = ItemKey(0xD006);
    const INTRINSIC_PTR_MASK: ItemKey = ItemKey(0xD007);

    const FN_LOG_DROP: ItemKey = ItemKey(0xE001);
    const FN_VEC_DROP: ItemKey = ItemKey(0xE002);

    struct TestFacts<'a> {
        adt_graph: Option<&'a AdtGraphSummary<'a>>,
    }

    impl AnalysisFacts for TestFacts<'_> {
        fn phantom_data(&self) -> Option<ItemKey> {
            Some(PHANTOM_DATA)
        }
        fn non_null(&self) -> Option<ItemKey> {
            Some(NON_NULL)
        }
        fn manually_drop(&self) -> Option<ItemKey> {
            Some(MANUALLY_DROP)
        }
        fn adt_summary(&self, adt: ItemKey) -> Option<(&[AdtParamUse], bool)> {
            if let Some(g) = self.adt_graph {
                if let Some(res) = g.get(adt) {
                    return Some(res);
                }
            }
            match adt {
                PHANTOM_DATA => Some((&[AdtParamUse::Unused], false)),
                NON_NULL => Some((&[AdtParamUse::OpaquePtr], false)),
                OPTION => Some((&[AdtParamUse::ByValue], false)),
                MANUALLY_DROP => Some((&[AdtParamUse::ByValue], false)),
                VEC => Some((&[AdtParamUse::OpaquePtr], true)),
                LOG_ON_DROP => Some((&[AdtParamUse::ByValue], true)),
                WITH_ASSOC => Some((&[AdtParamUse::Concrete], false)),
                FOO | BAR | BAZ => Some((&[], false)),
                STRING_ADT => Some((&[], true)),
                _ => None,
            }
        }
        fn adt_drop_fn(&self, adt: ItemKey) -> Option<ItemKey> {
            match adt {
                LOG_ON_DROP => Some(FN_LOG_DROP),
                VEC => Some(FN_VEC_DROP),
                _ => None,
            }
        }
        fn intrinsic_which(&self, item: ItemKey) -> Option<Which> {
            match item {
                INTRINSIC_TYPE_ID => Some(Which::TypeId),
                INTRINSIC_TYPE_NAME => Some(Which::TypeName),
                INTRINSIC_READ_VIA_COPY => Some(Which::ReadViaCopy),
                INTRINSIC_WRITE_VIA_MOVE => Some(Which::WriteViaMove),
                INTRINSIC_SIZE_OF => Some(Which::SizeOf),
                INTRINSIC_NEEDS_DROP => Some(Which::NeedsDrop),
                INTRINSIC_PTR_MASK => Some(Which::PtrMask),
                _ => None,
            }
        }
    }

    fn test_frame() -> blaze_mem::Frame {
        blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer).expect("test frame")
    }

    fn zero_span() -> Span {
        Span { lo: 0, hi: 0 }
    }

    /// Verifies that the ADT fixed-point analyzer automatically discovers:
    /// - `PhantomData<T>` -> `Unused`
    /// - `NonNull<T>` -> `OpaquePtr`
    /// - `Unique<T>` (contains `NonNull<T>` + `PhantomData<T>`) -> `OpaquePtr`
    /// - `RawVec<T>` (contains `Unique<T>` + `usize`) -> `OpaquePtr`
    /// - `Vec<T>` (contains `RawVec<T>` + `usize`) -> `OpaquePtr` (with `has_drop_impl = true`)
    /// - `Option<T>` -> `ByValue`
    /// - `WithAssoc<T>` (contains `<T as Iterator>::Item`) -> `Concrete`!
    #[test]
    fn adt_graph_discovers_vec_opaque_ptr_and_assoc_concrete() {
        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let mut tys = PortableTys::new_in(alloc);
        let t0 = tys.intern(PNode::Param(0)).unwrap();
        let usize_ty = tys.intern(PNode::Uint(UintTy::Usize)).unwrap();
        let t0_list = tys.intern_list(&[t0]).unwrap();
        let phantom_t = tys.intern(PNode::Adt(PHANTOM_DATA, t0_list)).unwrap();
        let non_null_t = tys.intern(PNode::Adt(NON_NULL, t0_list)).unwrap();
        let unique_t = tys.intern(PNode::Adt(UNIQUE, t0_list)).unwrap();
        let raw_vec_t = tys.intern(PNode::Adt(RAW_VEC, t0_list)).unwrap();
        let assoc_t = tys.intern(PNode::Alias { trait_: TRAIT_ITERATOR, name: Name(1), args: t0_list }).unwrap();

        let view = tys.view();
        let defs = [
            AdtDefInput { key: PHANTOM_DATA, param_count: 1, field_tys: &[], has_drop_impl: false, tys: view },
            AdtDefInput { key: NON_NULL, param_count: 1, field_tys: &[], has_drop_impl: false, tys: view },
            AdtDefInput {
                key: UNIQUE,
                param_count: 1,
                field_tys: &[non_null_t, phantom_t],
                has_drop_impl: false,
                tys: view,
            },
            AdtDefInput {
                key: RAW_VEC,
                param_count: 1,
                field_tys: &[unique_t, usize_ty],
                has_drop_impl: true,
                tys: view,
            },
            AdtDefInput {
                key: VEC,
                param_count: 1,
                field_tys: &[raw_vec_t, usize_ty],
                has_drop_impl: true,
                tys: view,
            },
            AdtDefInput { key: OPTION, param_count: 1, field_tys: &[t0], has_drop_impl: false, tys: view },
            AdtDefInput { key: WITH_ASSOC, param_count: 1, field_tys: &[assoc_t], has_drop_impl: false, tys: view },
        ];

        let facts = TestFacts { adt_graph: None };
        let summary = analyze_adt_graph(&defs, &facts, alloc).unwrap();

        assert_eq!(summary.get(PHANTOM_DATA), Some((&[AdtParamUse::Unused][..], false)));
        assert_eq!(summary.get(NON_NULL), Some((&[AdtParamUse::OpaquePtr][..], false)));
        assert_eq!(summary.get(UNIQUE), Some((&[AdtParamUse::OpaquePtr][..], false)));
        assert_eq!(summary.get(RAW_VEC), Some((&[AdtParamUse::OpaquePtr][..], true)));
        assert_eq!(summary.get(VEC), Some((&[AdtParamUse::OpaquePtr][..], true)));
        assert_eq!(summary.get(OPTION), Some((&[AdtParamUse::ByValue][..], false)));
        assert_eq!(summary.get(WITH_ASSOC), Some((&[AdtParamUse::Concrete][..], false)));
    }

    /// Positive control 1: `PhantomData<T>` unused marker param collapses to `CanonTy::Unused`
    /// even for `Drop` or unsized types!
    #[test]
    fn positive_phantom_data_unused_param_collapses() {
        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let mut tys = PortableTys::new_in(alloc);
        let t0 = tys.intern(PNode::Param(0)).unwrap();
        let usize_ty = tys.intern(PNode::Uint(UintTy::Usize)).unwrap();
        let t0_list = tys.intern_list(&[t0]).unwrap();
        let phantom_t = tys.intern(PNode::Adt(PHANTOM_DATA, t0_list)).unwrap();

        // fn marker_id<T>(_p: PhantomData<T>) -> usize { 42 }
        let mut b = BodyBuilder::new_with_types_in(tys.view(), alloc);
        let ret = b.new_local(LocalDecl { ty: usize_ty, kind: LocalKind::Return, mutbl: Mutbl::Mut });
        let _arg = b.new_local(LocalDecl { ty: phantom_t, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
        let c42 = b.new_const(ConstDecl { kind: ConstKind::Scalar { bits: 42 }, ty: usize_ty });
        let bb0 = b.new_block(BlockKind::Normal);
        b.start(bb0);
        let ret_p = b.local_place(ret);
        b.push(StmtKind::Assign { dest: ret_p, value: Value::Use(Operand::Const(c42)) }, zero_span());
        b.terminate(StmtKind::Return, zero_span());
        let body = b.finish().unwrap();

        let fn_key = ItemKey(0x1001);
        let facts = TestFacts { adt_graph: None };
        let analysis = analyze_body(fn_key, 1, Abi::Rust, body.view(), tys.view(), &facts, alloc).unwrap();
        assert_eq!(analysis.local_use[0].level(), CanonLevel::Unused);
        assert!(analysis.local_use[0].contains(ParamUse::PHANTOM));

        // Ground instantiations: u64, String (Drop!), str (unsized!) ALL collapse to ONE symbol!
        let mut ground = PortableTys::new_in(alloc);
        let g_u64 = ground.intern(PNode::Uint(UintTy::U64)).unwrap();
        let g_string = ground.intern(PNode::Adt(STRING_ADT, List::EMPTY)).unwrap();
        let g_str = ground.intern(PNode::Str).unwrap();

        let c_u64 = canonicalize_args(&analysis.local_use, &[ArgInfo::sized(g_u64, LayoutShape::INT64, false)], alloc).unwrap();
        let c_string = canonicalize_args(&analysis.local_use, &[ArgInfo::sized(g_string, LayoutShape::plain(24, 8, AbiClass::Indirect), true)], alloc).unwrap();
        let c_str = canonicalize_args(&analysis.local_use, &[ArgInfo::unsized_ty(g_str, false)], alloc).unwrap();

        assert_eq!(c_u64.as_slice(), &[CanonTy::Unused]);
        assert_eq!(c_string.as_slice(), &[CanonTy::Unused]);
        assert_eq!(c_str.as_slice(), &[CanonTy::Unused]);

        let s_u64 = canonical_fn_symbol(fn_key, c_u64.as_slice(), ground.view(), alloc).unwrap();
        let s_string = canonical_fn_symbol(fn_key, c_string.as_slice(), ground.view(), alloc).unwrap();
        let s_str = canonical_fn_symbol(fn_key, c_str.as_slice(), ground.view(), alloc).unwrap();
        assert_eq!(s_u64, s_string);
        assert_eq!(s_u64, s_str);
    }

    /// Positive control 2: `Option<&Foo>::is_some` == `Option<&Bar>::is_some`, AND negative
    /// control: `Option<u64>::is_some` (no niche!) MUST NOT collide with `Option<&Foo>::is_some`!
    #[test]
    fn positive_option_ref_is_some_and_negative_niche_control() {
        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let mut tys = PortableTys::new_in(alloc);
        let t0 = tys.intern(PNode::Param(0)).unwrap();
        let bool_ty = tys.intern(PNode::Bool).unwrap();
        let u8_ty = tys.intern(PNode::Uint(UintTy::U8)).unwrap();
        let t0_list = tys.intern_list(&[t0]).unwrap();
        let opt_t = tys.intern(PNode::Adt(OPTION, t0_list)).unwrap();
        let ref_opt_t = tys.intern(PNode::Ref(Mutbl::Not, opt_t)).unwrap();

        // fn is_some<T>(self: &Option<T>) -> bool { discriminant(*self) == 1 }
        let mut b = BodyBuilder::new_with_types_in(tys.view(), alloc);
        let ret = b.new_local(LocalDecl { ty: bool_ty, kind: LocalKind::Return, mutbl: Mutbl::Mut });
        let self_arg = b.new_local(LocalDecl { ty: ref_opt_t, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
        let discr = b.new_local(LocalDecl { ty: u8_ty, kind: LocalKind::Temp(ExprId(0), blaze_body::Role::Value), mutbl: Mutbl::Mut });
        let self_p = b.local_place(self_arg);
        let deref_self = b.project(self_p, Proj::Deref);
        let discr_p = b.local_place(discr);
        let ret_p = b.local_place(ret);
        let c1 = b.new_const(ConstDecl { kind: ConstKind::Scalar { bits: 1 }, ty: u8_ty });

        let bb0 = b.new_block(BlockKind::Normal);
        b.start(bb0);
        b.push(StmtKind::Assign { dest: discr_p, value: Value::Discriminant(deref_self) }, zero_span());
        b.push(
            StmtKind::Assign {
                dest: ret_p,
                value: Value::Binary { op: BinOp::Eq, lhs: Operand::Copy(discr_p), rhs: Operand::Const(c1) },
            },
            zero_span(),
        );
        b.terminate(StmtKind::Return, zero_span());
        let body = b.finish().unwrap();

        let fn_key = ItemKey(0x1002);
        let facts = TestFacts { adt_graph: None };
        let analysis = analyze_body(fn_key, 1, Abi::Rust, body.view(), tys.view(), &facts, alloc).unwrap();
        assert_eq!(analysis.local_use[0].level(), CanonLevel::LayoutOnly);

        let mut ground = PortableTys::new_in(alloc);
        let g_foo = ground.intern(PNode::Adt(FOO, List::EMPTY)).unwrap();
        let g_bar = ground.intern(PNode::Adt(BAR, List::EMPTY)).unwrap();
        let g_ref_foo = ground.intern(PNode::Ref(Mutbl::Not, g_foo)).unwrap();
        let g_ref_bar = ground.intern(PNode::Ref(Mutbl::Not, g_bar)).unwrap();
        let g_u64 = ground.intern(PNode::Uint(UintTy::U64)).unwrap();
        let g_bool = ground.intern(PNode::Bool).unwrap();
        let g_u8 = ground.intern(PNode::Uint(UintTy::U8)).unwrap();
        let g_never = ground.intern(PNode::Never).unwrap();
        let g_unit = ground.intern(PNode::Tuple(List::EMPTY)).unwrap();

        let c_ref_foo = canonicalize_args(&analysis.local_use, &[ArgInfo::sized(g_ref_foo, LayoutShape::NON_NULL_PTR, false)], alloc).unwrap();
        let c_ref_bar = canonicalize_args(&analysis.local_use, &[ArgInfo::sized(g_ref_bar, LayoutShape::NON_NULL_PTR, false)], alloc).unwrap();
        let c_u64 = canonicalize_args(&analysis.local_use, &[ArgInfo::sized(g_u64, LayoutShape::INT64, false)], alloc).unwrap();
        let c_bool = canonicalize_args(&analysis.local_use, &[ArgInfo::sized(g_bool, LayoutShape::with_niche(1, 1, AbiClass::Int8Zext, NicheShape::BOOL), false)], alloc).unwrap();
        let nz_u8_niche = NicheShape { offset: 0, scalar_bytes: 1, valid_start: 1, valid_end: 255 };
        let c_nz_u8 = canonicalize_args(&analysis.local_use, &[ArgInfo::sized(g_u8, LayoutShape::with_niche(1, 1, AbiClass::Int8Zext, nz_u8_niche), false)], alloc).unwrap();
        let c_never = canonicalize_args(&analysis.local_use, &[ArgInfo::sized(g_never, LayoutShape::NEVER, false)], alloc).unwrap();
        let c_unit = canonicalize_args(&analysis.local_use, &[ArgInfo::sized(g_unit, LayoutShape::UNIT, false)], alloc).unwrap();

        let sym = |c: &CanonicalArgs<'_>| canonical_fn_symbol(fn_key, c.as_slice(), ground.view(), alloc).unwrap();
        // Positive: Option<&Foo>::is_some == Option<&Bar>::is_some!
        assert_eq!(sym(&c_ref_foo), sym(&c_ref_bar));
        // Negative controls:
        // 1. Niche vs no-niche (`&Foo` vs `u64`): Option<&Foo> is 8B, Option<u64> is 16B!
        assert_ne!(sym(&c_ref_foo), sym(&c_u64));
        // 2. Incompatible niches (`bool` None=2 vs `NonZero<u8>` None=0)!
        assert_ne!(sym(&c_bool), sym(&c_nz_u8));
        // 3. Uninhabited `!` vs inhabited `()`!
        assert_ne!(sym(&c_never), sym(&c_unit));
    }

    /// Positive control 3: `Vec<*const A>::len` == `Vec<*const B>::len` == `Vec<u64>::len`,
    /// AND `Vec<*const Foo>::as_ptr` == `Vec<*const Bar>::as_ptr` == `Vec<u64>::as_ptr`!
    #[test]
    fn positive_vec_len_and_as_ptr_collapse_to_opaque_thin() {
        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let mut tys = PortableTys::new_in(alloc);
        let t0 = tys.intern(PNode::Param(0)).unwrap();
        let usize_ty = tys.intern(PNode::Uint(UintTy::Usize)).unwrap();
        let ptr_t = tys.intern(PNode::Ptr(Mutbl::Not, t0)).unwrap();
        let t0_list = tys.intern_list(&[t0]).unwrap();
        let vec_t = tys.intern(PNode::Adt(VEC, t0_list)).unwrap();
        let ref_vec_t = tys.intern(PNode::Ref(Mutbl::Not, vec_t)).unwrap();

        // fn Vec::len<T>(self: &Vec<T>) -> usize { (*self).1 }
        let mut b_len = BodyBuilder::new_with_types_in(tys.view(), alloc);
        let ret = b_len.new_local(LocalDecl { ty: usize_ty, kind: LocalKind::Return, mutbl: Mutbl::Mut });
        let self_arg = b_len.new_local(LocalDecl { ty: ref_vec_t, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
        let self_p = b_len.local_place(self_arg);
        let deref_self = b_len.project(self_p, Proj::Deref);
        let len_field = b_len.project(deref_self, Proj::Field { index: 1, ty: usize_ty });
        let ret_p = b_len.local_place(ret);
        let bb0 = b_len.new_block(BlockKind::Normal);
        b_len.start(bb0);
        b_len.push(StmtKind::Assign { dest: ret_p, value: Value::Use(Operand::Copy(len_field)) }, zero_span());
        b_len.terminate(StmtKind::Return, zero_span());
        let body_len = b_len.finish().unwrap();

        // fn Vec::as_ptr<T>(self: &Vec<T>) -> *const T { (*self).0 }
        let mut b_ptr = BodyBuilder::new_with_types_in(tys.view(), alloc);
        let ret2 = b_ptr.new_local(LocalDecl { ty: ptr_t, kind: LocalKind::Return, mutbl: Mutbl::Mut });
        let self_arg2 = b_ptr.new_local(LocalDecl { ty: ref_vec_t, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
        let self_p2 = b_ptr.local_place(self_arg2);
        let deref_self2 = b_ptr.project(self_p2, Proj::Deref);
        let ptr_field = b_ptr.project(deref_self2, Proj::Field { index: 0, ty: ptr_t });
        let ret_p2 = b_ptr.local_place(ret2);
        let bb0_2 = b_ptr.new_block(BlockKind::Normal);
        b_ptr.start(bb0_2);
        b_ptr.push(StmtKind::Assign { dest: ret_p2, value: Value::Use(Operand::Copy(ptr_field)) }, zero_span());
        b_ptr.terminate(StmtKind::Return, zero_span());
        let body_ptr = b_ptr.finish().unwrap();

        let fn_len = ItemKey(0x1003);
        let fn_as_ptr = ItemKey(0x1004);
        let facts = TestFacts { adt_graph: None };

        let a_len = analyze_body(fn_len, 1, Abi::Rust, body_len.view(), tys.view(), &facts, alloc).unwrap();
        let a_ptr = analyze_body(fn_as_ptr, 1, Abi::Rust, body_ptr.view(), tys.view(), &facts, alloc).unwrap();
        assert_eq!(a_len.local_use[0].level(), CanonLevel::OpaquePtr);
        assert_eq!(a_ptr.local_use[0].level(), CanonLevel::OpaquePtr);

        let mut ground = PortableTys::new_in(alloc);
        let g_foo = ground.intern(PNode::Adt(FOO, List::EMPTY)).unwrap();
        let g_bar = ground.intern(PNode::Adt(BAR, List::EMPTY)).unwrap();
        let g_ptr_foo = ground.intern(PNode::Ptr(Mutbl::Not, g_foo)).unwrap();
        let g_ptr_bar = ground.intern(PNode::Ptr(Mutbl::Not, g_bar)).unwrap();
        let g_u64 = ground.intern(PNode::Uint(UintTy::U64)).unwrap();
        let g_str = ground.intern(PNode::Str).unwrap();

        let args_ptr_foo = [ArgInfo::sized(g_ptr_foo, LayoutShape::INT64, false)];
        let args_ptr_bar = [ArgInfo::sized(g_ptr_bar, LayoutShape::INT64, false)];
        let args_u64 = [ArgInfo::sized(g_u64, LayoutShape::INT64, false)];
        let args_str = [ArgInfo::unsized_ty(g_str, false)];

        for (fn_k, usage) in [(fn_len, &a_len.local_use), (fn_as_ptr, &a_ptr.local_use)] {
            let c1 = canonicalize_args(usage, &args_ptr_foo, alloc).unwrap();
            let c2 = canonicalize_args(usage, &args_ptr_bar, alloc).unwrap();
            let c3 = canonicalize_args(usage, &args_u64, alloc).unwrap();
            let c_unsized = canonicalize_args(usage, &args_str, alloc).unwrap();

            assert_eq!(c1.as_slice(), &[CanonTy::OpaqueThin]);
            assert_eq!(c2.as_slice(), &[CanonTy::OpaqueThin]);
            assert_eq!(c3.as_slice(), &[CanonTy::OpaqueThin]);
            // Negative control: unsized `str` MUST NOT become `OpaqueThin`!
            assert_eq!(c_unsized.as_slice(), &[CanonTy::Concrete(g_str)]);

            let s1 = canonical_fn_symbol(fn_k, c1.as_slice(), ground.view(), alloc).unwrap();
            let s2 = canonical_fn_symbol(fn_k, c2.as_slice(), ground.view(), alloc).unwrap();
            let s3 = canonical_fn_symbol(fn_k, c3.as_slice(), ground.view(), alloc).unwrap();
            let s_unsized = canonical_fn_symbol(fn_k, c_unsized.as_slice(), ground.view(), alloc).unwrap();
            assert_eq!(s1, s2);
            assert_eq!(s1, s3);
            assert_ne!(s1, s_unsized);
        }
    }

    /// Positive control 4: `swap::<u64>` == `swap::<*const u8>` (same `(8, 8, Int64)`, no Drop),
    /// AND negative controls:
    /// - `swap::<T: Drop>` MUST NOT collapse with `u64`!
    /// - `swap::<f64>` (float register ABI) MUST NOT collapse with `swap::<u64>` (GPR ABI)!
    /// - `swap::<i8>` (Sext) MUST NOT collapse with `swap::<u8>` (Zext)!
    /// - `swap::<NonTransparentStruct(u64)>` (Indirect) MUST NOT collapse with `swap::<u64>` (Int64)!
    #[test]
    fn positive_swap_u64_ptr_and_negative_drop_and_abi_controls() {
        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let mut tys = PortableTys::new_in(alloc);
        let t0 = tys.intern(PNode::Param(0)).unwrap();
        let unit = tys.intern(PNode::Tuple(List::EMPTY)).unwrap();
        let mut_ref_t = tys.intern(PNode::Ref(Mutbl::Mut, t0)).unwrap();
        let t0_list = tys.intern_list(&[t0]).unwrap();

        // fn swap<T>(x: &mut T, y: &mut T) { let tmp = read_via_copy::<T>(x); write_via_move::<T>(x, read_via_copy::<T>(y)); write_via_move::<T>(y, tmp); }
        let mut b = BodyBuilder::new_with_types_in(tys.view(), alloc);
        let _ret = b.new_local(LocalDecl { ty: unit, kind: LocalKind::Return, mutbl: Mutbl::Mut });
        let x = b.new_local(LocalDecl { ty: mut_ref_t, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
        let y = b.new_local(LocalDecl { ty: mut_ref_t, kind: LocalKind::Arg(1), mutbl: Mutbl::Not });
        let tmp = b.new_local(LocalDecl { ty: t0, kind: LocalKind::Temp(ExprId(0), blaze_body::Role::Value), mutbl: Mutbl::Mut });

        let read_c = b.callee(Callee::Intrinsic { key: INTRINSIC_READ_VIA_COPY, args: t0_list });
        let write_c = b.callee(Callee::Intrinsic { key: INTRINSIC_WRITE_VIA_MOVE, args: t0_list });
        let xp = b.local_place(x);
        let yp = b.local_place(y);
        let tmpp = b.local_place(tmp);
        let read_ops = b.operands(&[Operand::Copy(xp)]);
        let write_ops = b.operands(&[Operand::Copy(yp), Operand::Move(tmpp)]);

        let bb0 = b.new_block(BlockKind::Normal);
        let bb1 = b.new_block(BlockKind::Normal);
        let bb2 = b.new_block(BlockKind::Normal);
        b.start(bb0);
        b.terminate(
            StmtKind::Call { callee: read_c, args: read_ops, dest: Some(tmpp), target: Some(bb1), unwind: Unwind::Unreachable },
            zero_span(),
        );
        b.start(bb1);
        b.terminate(
            StmtKind::Call { callee: write_c, args: write_ops, dest: None, target: Some(bb2), unwind: Unwind::Unreachable },
            zero_span(),
        );
        b.start(bb2);
        b.terminate(StmtKind::Return, zero_span());
        let body = b.finish().unwrap();

        let fn_swap = ItemKey(0x1005);
        let facts = TestFacts { adt_graph: None };
        let analysis = analyze_body(fn_swap, 1, Abi::Rust, body.view(), tys.view(), &facts, alloc).unwrap();
        assert_eq!(analysis.local_use[0].level(), CanonLevel::LayoutOnly);

        let mut ground = PortableTys::new_in(alloc);
        let g_u64 = ground.intern(PNode::Uint(UintTy::U64)).unwrap();
        let g_u8 = ground.intern(PNode::Uint(UintTy::U8)).unwrap();
        let g_i8 = ground.intern(PNode::Int(IntTy::I8)).unwrap();
        let g_ptr_u8 = ground.intern(PNode::Ptr(Mutbl::Not, g_u8)).unwrap();
        let g_f64 = ground.intern(PNode::Float(FloatTy::F64)).unwrap();
        let g_drop_u64 = ground.intern(PNode::Adt(STRING_ADT, List::EMPTY)).unwrap();
        let g_struct_u64 = ground.intern(PNode::Adt(FOO, List::EMPTY)).unwrap();

        let c_u64 = canonicalize_args(&analysis.local_use, &[ArgInfo::sized(g_u64, LayoutShape::INT64, false)], alloc).unwrap();
        let c_ptr = canonicalize_args(&analysis.local_use, &[ArgInfo::sized(g_ptr_u8, LayoutShape::INT64, false)], alloc).unwrap();
        let c_f64 = canonicalize_args(&analysis.local_use, &[ArgInfo::sized(g_f64, LayoutShape::FLOAT64, false)], alloc).unwrap();
        let c_drop = canonicalize_args(&analysis.local_use, &[ArgInfo::sized(g_drop_u64, LayoutShape::INT64, true)], alloc).unwrap();
        let c_i8 = canonicalize_args(&analysis.local_use, &[ArgInfo::sized(g_i8, LayoutShape::plain(1, 1, AbiClass::Int8Sext), false)], alloc).unwrap();
        let c_u8 = canonicalize_args(&analysis.local_use, &[ArgInfo::sized(g_u8, LayoutShape::plain(1, 1, AbiClass::Int8Zext), false)], alloc).unwrap();
        let c_struct = canonicalize_args(&analysis.local_use, &[ArgInfo::sized(g_struct_u64, LayoutShape::plain(8, 8, AbiClass::Indirect), false)], alloc).unwrap();

        let sym = |c: &CanonicalArgs<'_>| canonical_fn_symbol(fn_swap, c.as_slice(), ground.view(), alloc).unwrap();

        // Positive: swap::<u64> == swap::<*const u8>!
        assert_eq!(c_u64.as_slice(), &[CanonTy::Layout(LayoutShape::INT64)]);
        assert_eq!(c_ptr.as_slice(), &[CanonTy::Layout(LayoutShape::INT64)]);
        assert_eq!(sym(&c_u64), sym(&c_ptr));

        // Negative control 1: T: Drop MUST stay Concrete and NOT collapse with non-Drop u64!
        assert_eq!(c_drop.as_slice(), &[CanonTy::Concrete(g_drop_u64)]);
        assert_ne!(sym(&c_drop), sym(&c_u64));

        // Negative control 2: f64 (FPR ABI) MUST NOT collapse with u64 (GPR ABI)!
        assert_eq!(c_f64.as_slice(), &[CanonTy::Layout(LayoutShape::FLOAT64)]);
        assert_ne!(sym(&c_f64), sym(&c_u64));

        // Negative control 3: i8 (Sext) MUST NOT collapse with u8 (Zext)!
        assert_ne!(sym(&c_i8), sym(&c_u8));

        // Negative control 4: ordinary struct(u64) (Indirect) MUST NOT collapse with u64 (Int64)!
        assert_ne!(sym(&c_struct), sym(&c_u64));
    }

    /// Negative controls: `TypeId::of::<T>()`, `type_name::<T>()`, inline `const { ... }` block,
    /// `T: Display` trait dispatch, `&T as &dyn Tr` unsizing, `extern "C"` ABI, and `asm!`
    /// ALL MUST force `CanonLevel::Concrete` and NEVER collapse!
    #[test]
    fn negative_soundness_controls_force_concrete() {
        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let mut tys = PortableTys::new_in(alloc);
        let t0 = tys.intern(PNode::Param(0)).unwrap();
        let unit = tys.intern(PNode::Tuple(List::EMPTY)).unwrap();
        let u128_ty = tys.intern(PNode::Uint(UintTy::U128)).unwrap();
        let ref_t = tys.intern(PNode::Ref(Mutbl::Not, t0)).unwrap();
        let str_ty = tys.intern(PNode::Str).unwrap();
        let ref_str = tys.intern(PNode::Ref(Mutbl::Not, str_ty)).unwrap();
        let dyn_pred = tys.intern(PNode::ExTrait(TRAIT_DISPLAY_FMT, List::EMPTY)).unwrap();
        let dyn_list = tys.intern_list(&[dyn_pred]).unwrap();
        let dyn_ty = tys.intern(PNode::Dynamic(dyn_list)).unwrap();
        let ref_dyn = tys.intern(PNode::Ref(Mutbl::Not, dyn_ty)).unwrap();
        let t0_list = tys.intern_list(&[t0]).unwrap();

        let facts = TestFacts { adt_graph: None };

        // 1. Direct `intrinsics::type_id::<T>()`
        {
            let mut b = BodyBuilder::new_with_types_in(tys.view(), alloc);
            let ret = b.new_local(LocalDecl { ty: u128_ty, kind: LocalKind::Return, mutbl: Mutbl::Mut });
            let c = b.callee(Callee::Intrinsic { key: INTRINSIC_TYPE_ID, args: t0_list });
            let ops = b.operands(&[]);
            let ret_p = b.local_place(ret);
            let bb0 = b.new_block(BlockKind::Normal);
            let bb1 = b.new_block(BlockKind::Normal);
            b.start(bb0);
            b.terminate(StmtKind::Call { callee: c, args: ops, dest: Some(ret_p), target: Some(bb1), unwind: Unwind::Unreachable }, zero_span());
            b.start(bb1);
            b.terminate(StmtKind::Return, zero_span());
            let body = b.finish().unwrap();
            let a = analyze_body(ItemKey(0x2001), 1, Abi::Rust, body.view(), tys.view(), &facts, alloc).unwrap();
            assert_eq!(a.local_use[0].level(), CanonLevel::Concrete);
            assert!(a.local_use[0].contains(ParamUse::REFLECTION));
        }

        // 2. Direct `intrinsics::type_name::<T>()`
        {
            let mut b = BodyBuilder::new_with_types_in(tys.view(), alloc);
            let ret = b.new_local(LocalDecl { ty: ref_str, kind: LocalKind::Return, mutbl: Mutbl::Mut });
            let c = b.callee(Callee::Intrinsic { key: INTRINSIC_TYPE_NAME, args: t0_list });
            let ops = b.operands(&[]);
            let ret_p = b.local_place(ret);
            let bb0 = b.new_block(BlockKind::Normal);
            let bb1 = b.new_block(BlockKind::Normal);
            b.start(bb0);
            b.terminate(StmtKind::Call { callee: c, args: ops, dest: Some(ret_p), target: Some(bb1), unwind: Unwind::Unreachable }, zero_span());
            b.start(bb1);
            b.terminate(StmtKind::Return, zero_span());
            let body = b.finish().unwrap();
            let a = analyze_body(ItemKey(0x2002), 1, Abi::Rust, body.view(), tys.view(), &facts, alloc).unwrap();
            assert_eq!(a.local_use[0].level(), CanonLevel::Concrete);
            assert!(a.local_use[0].contains(ParamUse::REFLECTION));
        }

        // 3. Inline `const { type_id::<T>() }` (ConstKind::Anon whose type does NOT mention T!)
        {
            let mut b = BodyBuilder::new_with_types_in(tys.view(), alloc);
            let ret = b.new_local(LocalDecl { ty: u128_ty, kind: LocalKind::Return, mutbl: Mutbl::Mut });
            let anon_c = b.new_const(ConstDecl { kind: ConstKind::Anon(ExprId(7)), ty: u128_ty });
            let ret_p = b.local_place(ret);
            let bb0 = b.new_block(BlockKind::Normal);
            b.start(bb0);
            b.push(StmtKind::Assign { dest: ret_p, value: Value::Use(Operand::Const(anon_c)) }, zero_span());
            b.terminate(StmtKind::Return, zero_span());
            let body = b.finish().unwrap();
            let a = analyze_body(ItemKey(0x2003), 1, Abi::Rust, body.view(), tys.view(), &facts, alloc).unwrap();
            assert_eq!(a.local_use[0].level(), CanonLevel::Concrete);
        }

        // 4. `T: Display` trait method dispatch (`Callee::Method`)
        {
            let mut b = BodyBuilder::new_with_types_in(tys.view(), alloc);
            let _ret = b.new_local(LocalDecl { ty: unit, kind: LocalKind::Return, mutbl: Mutbl::Mut });
            let x = b.new_local(LocalDecl { ty: ref_t, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
            let c = b.callee(Callee::Method { key: TRAIT_DISPLAY_FMT, args: t0_list });
            let xp = b.local_place(x);
            let ops = b.operands(&[Operand::Copy(xp)]);
            let bb0 = b.new_block(BlockKind::Normal);
            let bb1 = b.new_block(BlockKind::Normal);
            b.start(bb0);
            b.terminate(StmtKind::Call { callee: c, args: ops, dest: None, target: Some(bb1), unwind: Unwind::Continue }, zero_span());
            b.start(bb1);
            b.terminate(StmtKind::Return, zero_span());
            let body = b.finish().unwrap();
            let a = analyze_body(ItemKey(0x2004), 1, Abi::Rust, body.view(), tys.view(), &facts, alloc).unwrap();
            assert_eq!(a.local_use[0].level(), CanonLevel::Concrete);
            assert!(a.local_use[0].contains(ParamUse::TRAIT_DISPATCH));
        }

        // 5. Unsizing coercion `&T as &dyn Display` (builds concrete vtable!)
        {
            let mut b = BodyBuilder::new_with_types_in(tys.view(), alloc);
            let ret = b.new_local(LocalDecl { ty: ref_dyn, kind: LocalKind::Return, mutbl: Mutbl::Mut });
            let x = b.new_local(LocalDecl { ty: ref_t, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
            let xp = b.local_place(x);
            let ret_p = b.local_place(ret);
            let bb0 = b.new_block(BlockKind::Normal);
            b.start(bb0);
            b.push(
                StmtKind::Assign { dest: ret_p, value: Value::Cast { kind: CastKind::Unsize, operand: Operand::Copy(xp), ty: ref_dyn } },
                zero_span(),
            );
            b.terminate(StmtKind::Return, zero_span());
            let body = b.finish().unwrap();
            let a = analyze_body(ItemKey(0x2005), 1, Abi::Rust, body.view(), tys.view(), &facts, alloc).unwrap();
            assert_eq!(a.local_use[0].level(), CanonLevel::Concrete);
            assert!(a.local_use[0].contains(ParamUse::UNSIZED_META));
        }

        // 6. Non-Rust ABI (`extern "C" fn f<T>(x: T) -> T { x }`) -> Concrete (HFA safety!)
        {
            let mut b = BodyBuilder::new_with_types_in(tys.view(), alloc);
            let ret = b.new_local(LocalDecl { ty: t0, kind: LocalKind::Return, mutbl: Mutbl::Mut });
            let x = b.new_local(LocalDecl { ty: t0, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
            let xp = b.local_place(x);
            let ret_p = b.local_place(ret);
            let bb0 = b.new_block(BlockKind::Normal);
            b.start(bb0);
            b.push(StmtKind::Assign { dest: ret_p, value: Value::Use(Operand::Move(xp)) }, zero_span());
            b.terminate(StmtKind::Return, zero_span());
            let body = b.finish().unwrap();
            let a = analyze_body(ItemKey(0x2006), 1, Abi::C, body.view(), tys.view(), &facts, alloc).unwrap();
            assert_eq!(a.local_use[0].level(), CanonLevel::Concrete);
            assert!(a.local_use[0].contains(ParamUse::NON_RUST_ABI));
        }
    }

    /// Transitive callee propagation tests:
    /// 1. Mutually recursive `OPAQUE_PTR` functions stay `OPAQUE_PTR`!
    /// 2. Caller of a function that transitively calls `TypeId::of::<T>()` becomes `Concrete`!
    /// 3. Caller dropping `LogOnDrop<T>` (whose `Drop::drop` dispatches `Display`) becomes `Concrete`!
    /// 4. Caller of an unanalyzed external callee becomes `Concrete`!
    #[test]
    fn transitive_call_graph_propagation_and_drop_edge_soundness() {
        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let mut tys = PortableTys::new_in(alloc);
        let t0 = tys.intern(PNode::Param(0)).unwrap();
        let ptr_t = tys.intern(PNode::Ptr(Mutbl::Not, t0)).unwrap();
        let ref_t = tys.intern(PNode::Ref(Mutbl::Not, t0)).unwrap();
        let unit = tys.intern(PNode::Tuple(List::EMPTY)).unwrap();
        let u128_ty = tys.intern(PNode::Uint(UintTy::U128)).unwrap();
        let t0_list = tys.intern_list(&[t0]).unwrap();
        let log_drop_t = tys.intern(PNode::Adt(LOG_ON_DROP, t0_list)).unwrap();
        let ref_log_drop_t = tys.intern(PNode::Ref(Mutbl::Mut, log_drop_t)).unwrap();

        let fn_rec_a = ItemKey(0x3001);
        let fn_rec_b = ItemKey(0x3002);
        let fn_caller_id = ItemKey(0x3003);
        let fn_callee_id = ItemKey(0x3004);
        let fn_drop_caller = ItemKey(0x3005);
        let fn_ext_caller = ItemKey(0x3006);
        let fn_ext_unknown = ItemKey(0x3099);

        let facts = TestFacts { adt_graph: None };

        // Helper: build `fn f<T>(p: *const T) -> *const T { g::<T>(p) }`
        let make_ptr_forward = |callee: ItemKey| {
            let mut b = BodyBuilder::new_with_types_in(tys.view(), alloc);
            let ret = b.new_local(LocalDecl { ty: ptr_t, kind: LocalKind::Return, mutbl: Mutbl::Mut });
            let arg = b.new_local(LocalDecl { ty: ptr_t, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
            let c = b.callee(Callee::FnItem { key: callee, args: t0_list });
            let arg_p = b.local_place(arg);
            let ret_p = b.local_place(ret);
            let ops = b.operands(&[Operand::Copy(arg_p)]);
            let bb0 = b.new_block(BlockKind::Normal);
            let bb1 = b.new_block(BlockKind::Normal);
            b.start(bb0);
            b.terminate(StmtKind::Call { callee: c, args: ops, dest: Some(ret_p), target: Some(bb1), unwind: Unwind::Unreachable }, zero_span());
            b.start(bb1);
            b.terminate(StmtKind::Return, zero_span());
            b.finish().unwrap()
        };

        let body_rec_a = make_ptr_forward(fn_rec_b);
        let body_rec_b = make_ptr_forward(fn_rec_a);
        let body_ext_caller = make_ptr_forward(fn_ext_unknown);

        // fn caller_id<T>(p: *const T) -> u128 { callee_id::<T>() }
        let body_caller_id = {
            let mut b = BodyBuilder::new_with_types_in(tys.view(), alloc);
            let ret = b.new_local(LocalDecl { ty: u128_ty, kind: LocalKind::Return, mutbl: Mutbl::Mut });
            let _arg = b.new_local(LocalDecl { ty: ptr_t, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
            let c = b.callee(Callee::FnItem { key: fn_callee_id, args: t0_list });
            let ops = b.operands(&[]);
            let ret_p = b.local_place(ret);
            let bb0 = b.new_block(BlockKind::Normal);
            let bb1 = b.new_block(BlockKind::Normal);
            b.start(bb0);
            b.terminate(StmtKind::Call { callee: c, args: ops, dest: Some(ret_p), target: Some(bb1), unwind: Unwind::Unreachable }, zero_span());
            b.start(bb1);
            b.terminate(StmtKind::Return, zero_span());
            b.finish().unwrap()
        };

        // fn callee_id<T>() -> u128 { type_id::<T>() }
        let body_callee_id = {
            let mut b = BodyBuilder::new_with_types_in(tys.view(), alloc);
            let ret = b.new_local(LocalDecl { ty: u128_ty, kind: LocalKind::Return, mutbl: Mutbl::Mut });
            let c = b.callee(Callee::Intrinsic { key: INTRINSIC_TYPE_ID, args: t0_list });
            let ops = b.operands(&[]);
            let ret_p = b.local_place(ret);
            let bb0 = b.new_block(BlockKind::Normal);
            let bb1 = b.new_block(BlockKind::Normal);
            b.start(bb0);
            b.terminate(StmtKind::Call { callee: c, args: ops, dest: Some(ret_p), target: Some(bb1), unwind: Unwind::Unreachable }, zero_span());
            b.start(bb1);
            b.terminate(StmtKind::Return, zero_span());
            b.finish().unwrap()
        };

        // fn drop_caller<T>(x: LogOnDrop<T>) { drop(x); }
        let body_drop_caller = {
            let mut b = BodyBuilder::new_with_types_in(tys.view(), alloc);
            let _ret = b.new_local(LocalDecl { ty: unit, kind: LocalKind::Return, mutbl: Mutbl::Mut });
            let x = b.new_local(LocalDecl { ty: log_drop_t, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
            let xp = b.local_place(x);
            let bb0 = b.new_block(BlockKind::Normal);
            let bb1 = b.new_block(BlockKind::Normal);
            b.start(bb0);
            b.terminate(StmtKind::Drop { place: xp, target: bb1, unwind: Unwind::Continue }, zero_span());
            b.start(bb1);
            b.terminate(StmtKind::Return, zero_span());
            b.finish().unwrap()
        };

        // impl<T: Display> Drop for LogOnDrop<T> { fn drop(&mut self) { Display::fmt(&self.0); } }
        let body_log_drop = {
            let mut b = BodyBuilder::new_with_types_in(tys.view(), alloc);
            let _ret = b.new_local(LocalDecl { ty: unit, kind: LocalKind::Return, mutbl: Mutbl::Mut });
            let _s = b.new_local(LocalDecl { ty: ref_log_drop_t, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
            let _r = b.new_local(LocalDecl { ty: ref_t, kind: LocalKind::Temp(ExprId(0), blaze_body::Role::Value), mutbl: Mutbl::Not });
            let c = b.callee(Callee::Method { key: TRAIT_DISPLAY_FMT, args: t0_list });
            let ops = b.operands(&[]);
            let bb0 = b.new_block(BlockKind::Normal);
            let bb1 = b.new_block(BlockKind::Normal);
            b.start(bb0);
            b.terminate(StmtKind::Call { callee: c, args: ops, dest: None, target: Some(bb1), unwind: Unwind::Continue }, zero_span());
            b.start(bb1);
            b.terminate(StmtKind::Return, zero_span());
            b.finish().unwrap()
        };

        let analyses = [
            analyze_body(fn_rec_a, 1, Abi::Rust, body_rec_a.view(), tys.view(), &facts, alloc).unwrap(),
            analyze_body(fn_rec_b, 1, Abi::Rust, body_rec_b.view(), tys.view(), &facts, alloc).unwrap(),
            analyze_body(fn_caller_id, 1, Abi::Rust, body_caller_id.view(), tys.view(), &facts, alloc).unwrap(),
            analyze_body(fn_callee_id, 1, Abi::Rust, body_callee_id.view(), tys.view(), &facts, alloc).unwrap(),
            analyze_body(fn_drop_caller, 1, Abi::Rust, body_drop_caller.view(), tys.view(), &facts, alloc).unwrap(),
            analyze_body(FN_LOG_DROP, 1, Abi::Rust, body_log_drop.view(), tys.view(), &facts, alloc).unwrap(),
            analyze_body(fn_ext_caller, 1, Abi::Rust, body_ext_caller.view(), tys.view(), &facts, alloc).unwrap(),
        ];

        // Before propagation, `fn_caller_id` and `fn_drop_caller` look non-concrete locally:
        assert_eq!(analyses[2].local_use[0].level(), CanonLevel::OpaquePtr);
        assert_eq!(analyses[4].local_use[0].level(), CanonLevel::LayoutOnly);

        let prop = propagate_call_graph(&analyses, &|_| tys.view(), &facts, alloc).unwrap();

        // 1. Mutually recursive OpaquePtr stays OpaquePtr!
        assert_eq!(prop.get(fn_rec_a).unwrap()[0].level(), CanonLevel::OpaquePtr);
        assert_eq!(prop.get(fn_rec_b).unwrap()[0].level(), CanonLevel::OpaquePtr);
        // 2. Transitive TypeId taints caller to Concrete!
        assert_eq!(prop.get(fn_caller_id).unwrap()[0].level(), CanonLevel::Concrete);
        assert!(prop.get(fn_caller_id).unwrap()[0].contains(ParamUse::REFLECTION));
        // 3. Dropping LogOnDrop<T> follows Drop::drop edge and taints caller to Concrete!
        assert_eq!(prop.get(fn_drop_caller).unwrap()[0].level(), CanonLevel::Concrete);
        assert!(prop.get(fn_drop_caller).unwrap()[0].contains(ParamUse::TRAIT_DISPATCH));
        // 4. Unanalyzed external callee taints caller to Concrete!
        assert_eq!(prop.get(fn_ext_caller).unwrap()[0].level(), CanonLevel::Concrete);
        assert!(prop.get(fn_ext_caller).unwrap()[0].contains(ParamUse::UNANALYZED_CALLEE));
    }

    struct MiniLayoutFacts;
    impl LayoutFacts for MiniLayoutFacts {
        fn adt(&self, _key: ItemKey) -> Option<Adt<'_>> {
            None
        }
        fn repr(&self, key: ItemKey) -> Result<ReprAttrs, Missing> {
            Err(Missing { item: key })
        }
        fn discriminant(&self, key: ItemKey, _variant: u32) -> Result<Option<i128>, Missing> {
            Err(Missing { item: key })
        }
        fn valid_range(&self, key: ItemKey) -> Result<ValidRange, Missing> {
            Err(Missing { item: key })
        }
    }

    /// Determinism & idempotency tests:
    /// 1. `canonicalize(canonicalize(x)) == canonicalize(x)` for all 4 lattice levels & concrete args.
    /// 2. Two `PortableTys` tables with completely different `PTy(u32)` indices produce byte-identical
    ///    canonical encodings and identical canonical `Symbol`s (Rule 25).
    /// 3. `LayoutShape::from_layout` integrates natively with `blaze_build::layout::Layouts`!
    #[test]
    fn determinism_idempotency_and_native_blaze_layout_integration() {
        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        // Build two ground tables with different insertion order (different PTy ids).
        let mut g1 = PortableTys::new_in(alloc);
        let u64_1 = g1.intern(PNode::Uint(UintTy::U64)).unwrap();
        let foo_1 = g1.intern(PNode::Adt(FOO, List::EMPTY)).unwrap();
        let pair_1_list = g1.intern_list(&[foo_1, u64_1]).unwrap();
        let pair_1 = g1.intern(PNode::Tuple(pair_1_list)).unwrap();

        let mut g2 = PortableTys::new_in(alloc);
        // Insert unrelated noise types first so every PTy index differs!
        let _ = g2.intern(PNode::Bool).unwrap();
        let _ = g2.intern(PNode::Char).unwrap();
        let _ = g2.intern(PNode::Float(FloatTy::F32)).unwrap();
        let _ = g2.intern(PNode::Str).unwrap();
        let foo_2 = g2.intern(PNode::Adt(FOO, List::EMPTY)).unwrap();
        let u64_2 = g2.intern(PNode::Uint(UintTy::U64)).unwrap();
        let pair_2_list = g2.intern_list(&[foo_2, u64_2]).unwrap();
        let pair_2 = g2.intern(PNode::Tuple(pair_2_list)).unwrap();
        assert_ne!(pair_1, pair_2);

        let usage = [ParamUse::NONE, ParamUse::OPAQUE_PTR, ParamUse::BY_VALUE, ParamUse::TRAIT_DISPATCH];
        let args_1 = [
            ArgInfo::sized(u64_1, LayoutShape::INT64, false),
            ArgInfo::sized(foo_1, LayoutShape::plain(16, 8, AbiClass::Indirect), false),
            ArgInfo::sized(u64_1, LayoutShape::INT64, false),
            ArgInfo::sized(pair_1, LayoutShape::plain(24, 8, AbiClass::Indirect), false),
        ];
        let args_2 = [
            ArgInfo::sized(u64_2, LayoutShape::INT64, false),
            ArgInfo::sized(foo_2, LayoutShape::plain(16, 8, AbiClass::Indirect), false),
            ArgInfo::sized(u64_2, LayoutShape::INT64, false),
            ArgInfo::sized(pair_2, LayoutShape::plain(24, 8, AbiClass::Indirect), false),
        ];

        let fn_key = ItemKey(0x4001);
        let c1 = canonicalize_args(&usage, &args_1, alloc).unwrap();
        let c2 = canonicalize_args(&usage, &args_2, alloc).unwrap();

        // 1. Determinism across distinct PortableTys tables (Rule 25).
        let mut bytes1: AVec<'_, u8> = Vec::new_in(alloc);
        let mut bytes2 = Covariant::new(CapVec::new(), alloc);
        encode_canonical_instance(fn_key, c1.as_slice(), g1.view(), alloc, &mut bytes1).unwrap();
        with alloc = alloc {
            encode_canonical_instance_in(fn_key, c2.as_slice(), g2.view(), &mut *bytes2).unwrap();
        }
        assert_eq!(bytes1.as_slice(), bytes2.as_slice());
        assert_eq!(canonical_symbol_of_bytes(&bytes1), canonical_symbol_of_bytes(&bytes2));

        // 2. Idempotency: canonicalize_canon(u, canonicalize_args(u, args)) == canonicalize_args(u, args)
        let c1_again = canonicalize_canon(&usage, c1.as_slice(), alloc).unwrap();
        assert_eq!(c1.as_slice(), c1_again.as_slice());

        // AND idempotency via ArgInfo::from_canon round-trip!
        let lifted: [ArgInfo; 4] = core::array::from_fn(|i| ArgInfo::from_canon(c1.as_slice()[i], u64_1));
        let c1_lifted = canonicalize_args(&usage, &lifted, alloc).unwrap();
        assert_eq!(c1.as_slice(), c1_lifted.as_slice());

        // 3. Native integration with `blaze_build::layout::Layouts::of` + `canonical_representative_pty`!
        let mut layouts = Layouts::new_in(alloc);
        let mut g3 = PortableTys::new_in(alloc);
        let l_u64 = g3.intern(PNode::Uint(UintTy::U64)).unwrap();
        let l_f64 = g3.intern(PNode::Float(FloatTy::F64)).unwrap();
        let l_ptr = g3.intern(PNode::Ptr(Mutbl::Not, l_u64)).unwrap();
        let l_ref = g3.intern(PNode::Ref(Mutbl::Not, l_u64)).unwrap();
        let l_str = g3.intern(PNode::Str).unwrap();
        let l_ref_str = g3.intern(PNode::Ref(Mutbl::Not, l_str)).unwrap();

        let lf = MiniLayoutFacts;
        let shape_of = |g: &mut PortableTys<'_>, ls: &mut Layouts<Alloc<'_>>, ty: PTy| {
            let mut cx = LayoutCx { ground: g, facts: &lf, scratch: alloc };
            let id = ls.of(ty, &mut cx).unwrap();
            LayoutShape::from_layout(ls.get(id), cx.ground.view())
        };

        let sh_u64 = shape_of(&mut g3, &mut layouts, l_u64).unwrap();
        let sh_ptr = shape_of(&mut g3, &mut layouts, l_ptr).unwrap();
        let sh_f64 = shape_of(&mut g3, &mut layouts, l_f64).unwrap();
        let sh_ref = shape_of(&mut g3, &mut layouts, l_ref).unwrap();
        let sh_ref_str = shape_of(&mut g3, &mut layouts, l_ref_str).unwrap();

        bstd::test::assert_eq!(sh_u64, LayoutShape::INT64);
        bstd::test::assert_eq!(sh_ptr, LayoutShape::PTR64);
        bstd::test::assert_eq!(sh_f64, LayoutShape::FLOAT64);
        bstd::test::assert_eq!(sh_ref, LayoutShape::NON_NULL_PTR);
        bstd::test::assert_eq!(sh_ref_str.abi, AbiClass::WideSlice);
        bstd::test::assert_eq!(sh_ref_str.niche, Some(NicheShape::NON_NULL_PTR));

        // Representative PTy round-trips back to the exact same LayoutShape!
        for sh in [sh_u64, sh_ptr, sh_f64, sh_ref, sh_ref_str, LayoutShape::plain(24, 8, AbiClass::Indirect)] {
            let rep = canonical_representative_pty(CanonTy::Layout(sh), &mut g3).unwrap().unwrap();
            let rep_sh = shape_of(&mut g3, &mut layouts, rep).unwrap();
            assert_eq!(rep_sh, sh, "canonical representative PTy must preserve LayoutShape identically");
        }
    }

    /// Wave 26 realistic deduplication measurement: simulates a typical generic std/collection
    /// workload (`Vec::len`, `Vec::as_ptr`, `Option::is_some`, `swap`, `slice::len`,
    /// `PhantomData` marker, plus concrete `Display::fmt` & `Drop` types) across 50 distinct
    /// user structs/pointers and measures exact deduplication ratio via `CanonTable`.
    #[test]
    fn wave26_dedup_table_collapses_monomorphization_blowup() {
        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let mut ground = PortableTys::new_in(alloc);
        let mut table = CanonTable::new_in(alloc);

        let fn_vec_len = ItemKey(0x5001);
        let fn_vec_as_ptr = ItemKey(0x5002);
        let fn_opt_is_some = ItemKey(0x5003);
        let fn_swap = ItemKey(0x5004);
        let fn_slice_len = ItemKey(0x5005);
        let fn_marker = ItemKey(0x5006);
        let fn_display = ItemKey(0x5007);

        let n_types: u128 = 50;
        for i in 0..n_types {
            let adt = ground.intern(PNode::Adt(ItemKey(0x9000 + i), List::EMPTY)).unwrap();
            let ptr = ground.intern(PNode::Ptr(Mutbl::Not, adt)).unwrap();
            let rf = ground.intern(PNode::Ref(Mutbl::Not, adt)).unwrap();
            let info_ptr = ArgInfo::sized(ptr, LayoutShape::INT64, false);
            let info_ref = ArgInfo::sized(rf, LayoutShape::NON_NULL_PTR, false);
            let info_val = ArgInfo::sized(adt, LayoutShape::plain(24, 8, AbiClass::Indirect), false);

            // 50 instantiations each of 6 polymorphizable functions + 1 concrete trait-dispatched fn:
            table.intern(fn_vec_len, &[ParamUse::OPAQUE_PTR], &[info_val], ground.view(), alloc).unwrap();
            table.intern(fn_vec_as_ptr, &[ParamUse::OPAQUE_PTR], &[info_ptr], ground.view(), alloc).unwrap();
            table.intern(fn_opt_is_some, &[ParamUse::BY_VALUE], &[info_ref], ground.view(), alloc).unwrap();
            table.intern(fn_swap, &[ParamUse::BY_VALUE], &[info_ptr], ground.view(), alloc).unwrap();
            table.intern(fn_slice_len, &[ParamUse::OPAQUE_PTR], &[info_val], ground.view(), alloc).unwrap();
            table.intern(fn_marker, &[ParamUse::PHANTOM], &[info_val], ground.view(), alloc).unwrap();
            table.intern(fn_display, &[ParamUse::TRAIT_DISPATCH], &[info_val], ground.view(), alloc).unwrap();
        }

        let st = table.stats();
        assert_eq!(st.total_instances, 350);
        // 6 canonicalized functions collapse to 1 each (6 total) + 50 concrete Display::fmt = 56!
        assert_eq!(st.unique_canonical, 56);
        assert_eq!(st.deduplicated_instances, 294);
        assert!(st.dedup_ratio_x100() >= 600, "expected >= 6.0x dedup ratio, got {}", st.dedup_ratio_x100());
    }

    /// Soundness test for `slice::len` (`OPAQUE_PTR`) vs `slice::index` (`LAYOUT_ONLY`):
    /// `slice::len::<T>` collapses for all sized `T`, while `slice::index::<T>` computes stride
    /// `size_of::<T>()` so `u8` and `u64` MUST NOT collapse!
    #[test]
    fn slice_len_is_opaque_ptr_while_slice_index_is_layout_only() {
        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let mut tys = PortableTys::new_in(alloc);
        let t0 = tys.intern(PNode::Param(0)).unwrap();
        let usize_ty = tys.intern(PNode::Uint(UintTy::Usize)).unwrap();
        let slice_t = tys.intern(PNode::Slice(t0)).unwrap();
        let ref_slice_t = tys.intern(PNode::Ref(Mutbl::Not, slice_t)).unwrap();
        let ref_t = tys.intern(PNode::Ref(Mutbl::Not, t0)).unwrap();

        // fn slice_len<T>(s: &[T]) -> usize { len(*s) }
        let body_len = {
            let mut b = BodyBuilder::new_with_types_in(tys.view(), alloc);
            let ret = b.new_local(LocalDecl { ty: usize_ty, kind: LocalKind::Return, mutbl: Mutbl::Mut });
            let s = b.new_local(LocalDecl { ty: ref_slice_t, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
            let sp = b.local_place(s);
            let deref_s = b.project(sp, Proj::Deref);
            let ret_p = b.local_place(ret);
            let bb0 = b.new_block(BlockKind::Normal);
            b.start(bb0);
            b.push(StmtKind::Assign { dest: ret_p, value: Value::Len(deref_s) }, zero_span());
            b.terminate(StmtKind::Return, zero_span());
            b.finish().unwrap()
        };

        // fn slice_index<T>(s: &[T], i: usize) -> &T { &(*s)[i] }
        let body_index = {
            let mut b = BodyBuilder::new_with_types_in(tys.view(), alloc);
            let ret = b.new_local(LocalDecl { ty: ref_t, kind: LocalKind::Return, mutbl: Mutbl::Mut });
            let s = b.new_local(LocalDecl { ty: ref_slice_t, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
            let idx = b.new_local(LocalDecl { ty: usize_ty, kind: LocalKind::Arg(1), mutbl: Mutbl::Not });
            let sp = b.local_place(s);
            let deref_s = b.project(sp, Proj::Deref);
            let elem_p = b.project(deref_s, Proj::Index(idx));
            let ret_p = b.local_place(ret);
            let orig = b.origin(false);
            let bb0 = b.new_block(BlockKind::Normal);
            b.start(bb0);
            b.borrow(ret_p, blaze_body::BorrowKind::Shared, elem_p, orig, zero_span());
            b.terminate(StmtKind::Return, zero_span());
            b.finish().unwrap()
        };

        let facts = TestFacts { adt_graph: None };
        let a_len = analyze_body(ItemKey(0x6001), 1, Abi::Rust, body_len.view(), tys.view(), &facts, alloc).unwrap();
        let a_idx = analyze_body(ItemKey(0x6002), 1, Abi::Rust, body_index.view(), tys.view(), &facts, alloc).unwrap();

        assert_eq!(a_len.local_use[0].level(), CanonLevel::OpaquePtr);
        assert_eq!(a_idx.local_use[0].level(), CanonLevel::LayoutOnly);
        assert!(a_idx.local_use[0].contains(ParamUse::SIZE_ALIGN));

        let mut ground = PortableTys::new_in(alloc);
        let g_u8 = ground.intern(PNode::Uint(UintTy::U8)).unwrap();
        let g_u64 = ground.intern(PNode::Uint(UintTy::U64)).unwrap();
        let info_u8 = ArgInfo::sized(g_u8, LayoutShape::plain(1, 1, AbiClass::Int8Zext), false);
        let info_u64 = ArgInfo::sized(g_u64, LayoutShape::INT64, false);

        // slice_len::<u8> == slice_len::<u64>!
        let c_len_u8 = canonicalize_args(&a_len.local_use, &[info_u8], alloc).unwrap();
        let c_len_u64 = canonicalize_args(&a_len.local_use, &[info_u64], alloc).unwrap();
        assert_eq!(c_len_u8.as_slice(), c_len_u64.as_slice());

        // slice_index::<u8> != slice_index::<u64> (different stride: 1 vs 8)!
        let c_idx_u8 = canonicalize_args(&a_idx.local_use, &[info_u8], alloc).unwrap();
        let c_idx_u64 = canonicalize_args(&a_idx.local_use, &[info_u64], alloc).unwrap();
        assert_ne!(c_idx_u8.as_slice(), c_idx_u64.as_slice());
    }

    /// Soundness test: passing a `Drop`-implementing ADT (`Vec<T>`) by value to a `LayoutOnly`
    /// callee MUST promote caller's `T` to `Concrete` (because `needs_drop(Vec<T>) == true`, so
    /// the callee cannot canonicalize `Vec<T>`).
    #[test]
    fn passing_drop_adt_to_layout_only_callee_promotes_to_concrete() {
        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let mut tys = PortableTys::new_in(alloc);
        let t0 = tys.intern(PNode::Param(0)).unwrap();
        let unit = tys.intern(PNode::Tuple(List::EMPTY)).unwrap();
        let t0_list = tys.intern_list(&[t0]).unwrap();
        let vec_t = tys.intern(PNode::Adt(VEC, t0_list)).unwrap();
        let vec_t_list = tys.intern_list(&[vec_t]).unwrap();

        let fn_caller = ItemKey(0x7001);
        let fn_drop_u = ItemKey(0x7002);

        // fn drop_u<U>(u: U) { drop(u); } -> LayoutOnly (DROP_GLUE)
        let body_drop_u = {
            let mut b = BodyBuilder::new_with_types_in(tys.view(), alloc);
            let _ret = b.new_local(LocalDecl { ty: unit, kind: LocalKind::Return, mutbl: Mutbl::Mut });
            let u = b.new_local(LocalDecl { ty: t0, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
            let up = b.local_place(u);
            let bb0 = b.new_block(BlockKind::Normal);
            let bb1 = b.new_block(BlockKind::Normal);
            b.start(bb0);
            b.terminate(StmtKind::Drop { place: up, target: bb1, unwind: Unwind::Continue }, zero_span());
            b.start(bb1);
            b.terminate(StmtKind::Return, zero_span());
            b.finish().unwrap()
        };

        // fn caller<T>(v: Vec<T>) { drop_u::<Vec<T>>(v); }
        let body_caller = {
            let mut b = BodyBuilder::new_with_types_in(tys.view(), alloc);
            let _ret = b.new_local(LocalDecl { ty: unit, kind: LocalKind::Return, mutbl: Mutbl::Mut });
            let v = b.new_local(LocalDecl { ty: vec_t, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
            let vp = b.local_place(v);
            let c = b.callee(Callee::FnItem { key: fn_drop_u, args: vec_t_list });
            let ops = b.operands(&[Operand::Move(vp)]);
            let bb0 = b.new_block(BlockKind::Normal);
            let bb1 = b.new_block(BlockKind::Normal);
            b.start(bb0);
            b.terminate(StmtKind::Call { callee: c, args: ops, dest: None, target: Some(bb1), unwind: Unwind::Continue }, zero_span());
            b.start(bb1);
            b.terminate(StmtKind::Return, zero_span());
            b.finish().unwrap()
        };

        let facts = TestFacts { adt_graph: None };
        let analyses = [
            analyze_body(fn_caller, 1, Abi::Rust, body_caller.view(), tys.view(), &facts, alloc).unwrap(),
            analyze_body(fn_drop_u, 1, Abi::Rust, body_drop_u.view(), tys.view(), &facts, alloc).unwrap(),
        ];
        // Locally, `fn_caller` only holds `Vec<T>` (OpaquePtr layout) and passes it to `fn_drop_u`.
        assert_eq!(analyses[0].local_use[0].level(), CanonLevel::OpaquePtr);
        assert_eq!(analyses[1].local_use[0].level(), CanonLevel::LayoutOnly);

        // After propagation: `fn_drop_u` is `LayoutOnly`, and `Vec<T>` has `has_drop_impl = true`,
        // so `fn_caller`'s `T` MUST be promoted to `Concrete`!
        let prop = propagate_call_graph(&analyses, &|_| tys.view(), &facts, alloc).unwrap();
        assert_eq!(prop.get(fn_caller).unwrap()[0].level(), CanonLevel::Concrete);
    }

    /// Tests `PtrMask` (`OpaquePtr`), `SizeOf` (`LayoutOnly`), `NeedsDrop` (`LayoutOnly` +
    /// `DROP_GLUE`), and `ConstParam` (`Concrete`).
    #[test]
    fn intrinsic_and_const_param_classification() {
        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let mut tys = PortableTys::new_in(alloc);
        let t0 = tys.intern(PNode::Param(0)).unwrap();
        let c1 = tys.intern(PNode::ConstParam(1)).unwrap();
        let usize_ty = tys.intern(PNode::Uint(UintTy::Usize)).unwrap();
        let bool_ty = tys.intern(PNode::Bool).unwrap();
        let ptr_t = tys.intern(PNode::Ptr(Mutbl::Not, t0)).unwrap();
        let arr_t_n = tys.intern(PNode::Array(t0, c1)).unwrap();
        let t0_list = tys.intern_list(&[t0]).unwrap();
        let facts = TestFacts { adt_graph: None };

        // 1. `ptr_mask::<T>` -> OpaquePtr
        {
            let mut b = BodyBuilder::new_with_types_in(tys.view(), alloc);
            let ret = b.new_local(LocalDecl { ty: ptr_t, kind: LocalKind::Return, mutbl: Mutbl::Mut });
            let p = b.new_local(LocalDecl { ty: ptr_t, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
            let m = b.new_local(LocalDecl { ty: usize_ty, kind: LocalKind::Arg(1), mutbl: Mutbl::Not });
            let c = b.callee(Callee::Intrinsic { key: INTRINSIC_PTR_MASK, args: t0_list });
            let pp = b.local_place(p);
            let mp = b.local_place(m);
            let ret_p = b.local_place(ret);
            let ops = b.operands(&[Operand::Copy(pp), Operand::Copy(mp)]);
            let bb0 = b.new_block(BlockKind::Normal);
            let bb1 = b.new_block(BlockKind::Normal);
            b.start(bb0);
            b.terminate(StmtKind::Call { callee: c, args: ops, dest: Some(ret_p), target: Some(bb1), unwind: Unwind::Unreachable }, zero_span());
            b.start(bb1);
            b.terminate(StmtKind::Return, zero_span());
            let body = b.finish().unwrap();
            let a = analyze_body(ItemKey(0x8001), 1, Abi::Rust, body.view(), tys.view(), &facts, alloc).unwrap();
            assert_eq!(a.local_use[0].level(), CanonLevel::OpaquePtr);
        }

        // 2. `size_of::<T>()` -> LayoutOnly (SIZE_ALIGN)
        {
            let mut b = BodyBuilder::new_with_types_in(tys.view(), alloc);
            let ret = b.new_local(LocalDecl { ty: usize_ty, kind: LocalKind::Return, mutbl: Mutbl::Mut });
            let c = b.callee(Callee::Intrinsic { key: INTRINSIC_SIZE_OF, args: t0_list });
            let ops = b.operands(&[]);
            let ret_p = b.local_place(ret);
            let bb0 = b.new_block(BlockKind::Normal);
            let bb1 = b.new_block(BlockKind::Normal);
            b.start(bb0);
            b.terminate(StmtKind::Call { callee: c, args: ops, dest: Some(ret_p), target: Some(bb1), unwind: Unwind::Unreachable }, zero_span());
            b.start(bb1);
            b.terminate(StmtKind::Return, zero_span());
            let body = b.finish().unwrap();
            let a = analyze_body(ItemKey(0x8002), 1, Abi::Rust, body.view(), tys.view(), &facts, alloc).unwrap();
            assert_eq!(a.local_use[0].level(), CanonLevel::LayoutOnly);
            assert!(a.local_use[0].contains(ParamUse::SIZE_ALIGN));
        }

        // 3. `needs_drop::<T>()` -> LayoutOnly (DROP_GLUE)
        {
            let mut b = BodyBuilder::new_with_types_in(tys.view(), alloc);
            let ret = b.new_local(LocalDecl { ty: bool_ty, kind: LocalKind::Return, mutbl: Mutbl::Mut });
            let c = b.callee(Callee::Intrinsic { key: INTRINSIC_NEEDS_DROP, args: t0_list });
            let ops = b.operands(&[]);
            let ret_p = b.local_place(ret);
            let bb0 = b.new_block(BlockKind::Normal);
            let bb1 = b.new_block(BlockKind::Normal);
            b.start(bb0);
            b.terminate(StmtKind::Call { callee: c, args: ops, dest: Some(ret_p), target: Some(bb1), unwind: Unwind::Unreachable }, zero_span());
            b.start(bb1);
            b.terminate(StmtKind::Return, zero_span());
            let body = b.finish().unwrap();
            let a = analyze_body(ItemKey(0x8003), 1, Abi::Rust, body.view(), tys.view(), &facts, alloc).unwrap();
            assert_eq!(a.local_use[0].level(), CanonLevel::LayoutOnly);
            assert!(a.local_use[0].contains(ParamUse::DROP_GLUE));
        }

        // 4. `fn arr_id<T, const N: usize>(x: [T; N]) -> [T; N] { x }`: T is LayoutOnly, N is Concrete!
        {
            let mut b = BodyBuilder::new_with_types_in(tys.view(), alloc);
            let ret = b.new_local(LocalDecl { ty: arr_t_n, kind: LocalKind::Return, mutbl: Mutbl::Mut });
            let x = b.new_local(LocalDecl { ty: arr_t_n, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
            let xp = b.local_place(x);
            let ret_p = b.local_place(ret);
            let bb0 = b.new_block(BlockKind::Normal);
            b.start(bb0);
            b.push(StmtKind::Assign { dest: ret_p, value: Value::Use(Operand::Move(xp)) }, zero_span());
            b.terminate(StmtKind::Return, zero_span());
            let body = b.finish().unwrap();
            let a = analyze_body(ItemKey(0x8004), 2, Abi::Rust, body.view(), tys.view(), &facts, alloc).unwrap();
            assert_eq!(a.local_use[0].level(), CanonLevel::LayoutOnly);
            assert_eq!(a.local_use[1].level(), CanonLevel::Concrete);
            assert!(a.local_use[1].contains(ParamUse::CONST_PARAM));
        }
    }

    /// Soundness test: `BinOp::Offset` on `*const T` depends on `size_of::<T>()`, so it MUST
    /// upgrade `T` from `OpaquePtr` to `LayoutOnly` (`SIZE_ALIGN`): `u8` and `u64` MUST NOT
    /// collapse, while `u64` and `*const u8` DO collapse!
    #[test]
    fn pointer_offset_upgrades_opaque_ptr_to_layout_only() {
        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let mut tys = PortableTys::new_in(alloc);
        let t0 = tys.intern(PNode::Param(0)).unwrap();
        let isize_ty = tys.intern(PNode::Int(IntTy::Isize)).unwrap();
        let ptr_t = tys.intern(PNode::Ptr(Mutbl::Not, t0)).unwrap();

        let mut b = BodyBuilder::new_with_types_in(tys.view(), alloc);
        let ret = b.new_local(LocalDecl { ty: ptr_t, kind: LocalKind::Return, mutbl: Mutbl::Mut });
        let p = b.new_local(LocalDecl { ty: ptr_t, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
        let n = b.new_local(LocalDecl { ty: isize_ty, kind: LocalKind::Arg(1), mutbl: Mutbl::Not });
        let pp = b.local_place(p);
        let np = b.local_place(n);
        let ret_p = b.local_place(ret);
        let bb0 = b.new_block(BlockKind::Normal);
        b.start(bb0);
        b.push(
            StmtKind::Assign {
                dest: ret_p,
                value: Value::Binary { op: BinOp::Offset, lhs: Operand::Copy(pp), rhs: Operand::Copy(np) },
            },
            zero_span(),
        );
        b.terminate(StmtKind::Return, zero_span());
        let body = b.finish().unwrap();

        let facts = TestFacts { adt_graph: None };
        let fn_key = ItemKey(0x8101);
        let a = analyze_body(fn_key, 1, Abi::Rust, body.view(), tys.view(), &facts, alloc).unwrap();
        assert_eq!(a.local_use[0].level(), CanonLevel::LayoutOnly);
        assert!(a.local_use[0].contains(ParamUse::SIZE_ALIGN));

        let mut ground = PortableTys::new_in(alloc);
        let g_u8 = ground.intern(PNode::Uint(UintTy::U8)).unwrap();
        let g_u64 = ground.intern(PNode::Uint(UintTy::U64)).unwrap();
        let g_ptr_u8 = ground.intern(PNode::Ptr(Mutbl::Not, g_u8)).unwrap();

        let c_u8 = canonicalize_args(&a.local_use, &[ArgInfo::sized(g_u8, LayoutShape::plain(1, 1, AbiClass::Int8Zext), false)], alloc).unwrap();
        let c_u64 = canonicalize_args(&a.local_use, &[ArgInfo::sized(g_u64, LayoutShape::INT64, false)], alloc).unwrap();
        let c_ptr = canonicalize_args(&a.local_use, &[ArgInfo::sized(g_ptr_u8, LayoutShape::INT64, false)], alloc).unwrap();

        assert_ne!(c_u8.as_slice(), c_u64.as_slice());
        assert_eq!(c_u64.as_slice(), c_ptr.as_slice());
    }

    /// Soundness test: `StmtKind::InlineAsm` and an ADT with an associated-type field
    /// (`WithAssoc<T>`) both conservatively force `CanonLevel::Concrete`!
    #[test]
    fn inline_asm_and_with_assoc_adt_force_concrete() {
        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let mut tys = PortableTys::new_in(alloc);
        let t0 = tys.intern(PNode::Param(0)).unwrap();
        let unit = tys.intern(PNode::Tuple(List::EMPTY)).unwrap();
        let t0_list = tys.intern_list(&[t0]).unwrap();
        let with_assoc_t = tys.intern(PNode::Adt(WITH_ASSOC, t0_list)).unwrap();
        let ref_with_assoc = tys.intern(PNode::Ref(Mutbl::Not, with_assoc_t)).unwrap();
        let facts = TestFacts { adt_graph: None };

        // 1. Inline asm conservatively marks all params Concrete.
        {
            let mut b = BodyBuilder::new_with_types_in(tys.view(), alloc);
            let _ret = b.new_local(LocalDecl { ty: unit, kind: LocalKind::Return, mutbl: Mutbl::Mut });
            let asm_id = b.new_asm(blaze_body::AsmArch::Aarch64, 0, "", &[], &[]);
            let ops = b.operands(&[]);
            let bb0 = b.new_block(BlockKind::Normal);
            let bb1 = b.new_block(BlockKind::Normal);
            b.start(bb0);
            b.terminate(StmtKind::InlineAsm { asm: asm_id, operands: ops, target: Some(bb1), unwind: Unwind::Unreachable }, zero_span());
            b.start(bb1);
            b.terminate(StmtKind::Return, zero_span());
            let body = b.finish().unwrap();
            let a = analyze_body(ItemKey(0x8201), 1, Abi::Rust, body.view(), tys.view(), &facts, alloc).unwrap();
            assert_eq!(a.local_use[0].level(), CanonLevel::Concrete);
        }

        // 2. Even behind `&WithAssoc<T>`, an associated-type field may be unsized depending on `T`
        //    -> MUST force `Concrete`!
        {
            let mut b = BodyBuilder::new_with_types_in(tys.view(), alloc);
            let ret = b.new_local(LocalDecl { ty: ref_with_assoc, kind: LocalKind::Return, mutbl: Mutbl::Mut });
            let x = b.new_local(LocalDecl { ty: ref_with_assoc, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
            let xp = b.local_place(x);
            let ret_p = b.local_place(ret);
            let bb0 = b.new_block(BlockKind::Normal);
            b.start(bb0);
            b.push(StmtKind::Assign { dest: ret_p, value: Value::Use(Operand::Copy(xp)) }, zero_span());
            b.terminate(StmtKind::Return, zero_span());
            let body = b.finish().unwrap();
            let a = analyze_body(ItemKey(0x8202), 1, Abi::Rust, body.view(), tys.view(), &facts, alloc).unwrap();
            assert_eq!(a.local_use[0].level(), CanonLevel::Concrete);
        }
    }

    /// Scalability & determinism test: a doubling DAG `(t, t)` nested 40 times (2^41 - 1 tree
    /// nodes!) encodes linearly in ~41 shared forest nodes and produces byte-identical canonical
    /// keys across two differently-ordered `PortableTys` tables (Rule 25).
    #[test]
    fn doubling_dag_concrete_type_encodes_linearly() {
        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let build_dag = |g: &mut PortableTys<'_>, depth: u32, noise: bool| {
            if noise {
                let _ = g.intern(PNode::Bool).unwrap();
                let _ = g.intern(PNode::Char).unwrap();
                let _ = g.intern(PNode::Str).unwrap();
            }
            let mut t = g.intern(PNode::Uint(UintTy::U8)).unwrap();
            for _ in 0..depth {
                let pair = g.intern_list(&[t, t]).unwrap();
                t = g.intern(PNode::Tuple(pair)).unwrap();
            }
            t
        };

        let mut g1 = PortableTys::new_in(alloc);
        let mut g2 = PortableTys::new_in(alloc);
        let d40_a = build_dag(&mut g1, 40, false);
        let d40_b = build_dag(&mut g2, 40, true);
        assert_ne!(d40_a, d40_b);

        let fn_key = ItemKey(0x8301);
        let mut out_a = Covariant::new(CapVec::new(), alloc);
        let mut out_b = Covariant::new(CapVec::new(), alloc);
        with alloc = alloc {
            encode_canonical_instance_in(fn_key, &[CanonTy::Concrete(d40_a)], g1.view(), &mut *out_a).unwrap();
            encode_canonical_instance_in(fn_key, &[CanonTy::Concrete(d40_b)], g2.view(), &mut *out_b).unwrap();
        }

        assert_eq!(out_a.as_slice(), out_b.as_slice());
        assert_eq!(canonical_symbol_of_bytes(&out_a), canonical_symbol_of_bytes(&out_b));
        // 41 nodes * ~13 bytes + small header << 1 KiB (vs 2^41 tree nodes!).
        assert!(out_a.len() < 1024, "expected linear shared-forest encoding, got {} bytes", out_a.len());
    }

    #[test]
    fn canonicalize_instance_to_ground_refs_and_guards() {
        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let mut g = PortableTys::new_in(alloc);
        let t_u8 = g.intern(PNode::Uint(UintTy::U8)).unwrap();
        let t_u32 = g.intern(PNode::Uint(UintTy::U32)).unwrap();
        let t_u64 = g.intern(PNode::Uint(UintTy::U64)).unwrap();
        let t_usize = g.intern(PNode::Uint(UintTy::Usize)).unwrap();
        let ref_u32 = g.intern(PNode::Ref(Mutbl::Not, t_u32)).unwrap();
        let ref_u64 = g.intern(PNode::Ref(Mutbl::Not, t_u64)).unwrap();
        let const_7 = g.intern(PNode::ConstValue { ty: t_usize, bits: 7 }).unwrap();

        let layout_use = [ParamUse::BY_VALUE];
        let opaque_use = [ParamUse::OPAQUE_PTR];
        let unused_use = [ParamUse::NONE];

        // `&u32` and `&u64` share identical canonical ground representative `&()`.
        let (c1, l1) = canonicalize_instance_to_ground(
            &layout_use,
            &[ArgInfo::sized(ref_u32, LayoutShape::NON_NULL_PTR, false)],
            &mut g,
            alloc,
            alloc,
        )
        .unwrap()
        .expect("&u32 should canonicalize to &()");
        let (c2, l2) = canonicalize_instance_to_ground(
            &layout_use,
            &[ArgInfo::sized(ref_u64, LayoutShape::NON_NULL_PTR, false)],
            &mut g,
            alloc,
            alloc,
        )
        .unwrap()
        .expect("&u64 should canonicalize to &()");
        assert_eq!(c1.as_slice(), c2.as_slice());
        assert_eq!(l1, l2);

        // `u32` and `u64` are already canonical representatives (no change, distinct).
        assert!(
            canonicalize_instance_to_ground(
                &layout_use,
                &[ArgInfo::sized(t_u32, LayoutShape::plain(4, 4, AbiClass::Int32), false)],
                &mut g,
                alloc,
                alloc,
            )
            .unwrap()
            .is_none()
        );
        assert!(
            canonicalize_instance_to_ground(
                &layout_use,
                &[ArgInfo::sized(t_u64, LayoutShape::INT64, false)],
                &mut g,
                alloc,
                alloc,
            )
            .unwrap()
            .is_none()
        );

        // `Drop` type stays concrete.
        assert!(
            canonicalize_instance_to_ground(
                &layout_use,
                &[ArgInfo::sized(ref_u32, LayoutShape::NON_NULL_PTR, true)],
                &mut g,
                alloc,
                alloc,
            )
            .unwrap()
            .is_none()
        );

        // Exotic alignment (`align = 32`) stays concrete.
        assert!(
            canonicalize_instance_to_ground(
                &layout_use,
                &[ArgInfo::sized(t_u64, LayoutShape::plain(32, 32, AbiClass::Indirect), false)],
                &mut g,
                alloc,
                alloc,
            )
            .unwrap()
            .is_none()
        );

        // Const generic arg is never replaced with a type node even when `Unused`.
        assert!(
            canonicalize_instance_to_ground(&unused_use, &[ArgInfo::const_arg(const_7)], &mut g, alloc, alloc)
                .unwrap()
                .is_none()
        );

        // `OpaquePtr` maps both `u8` and `u64` to the single `OpaqueThin` foreign marker.
        let (_, op1) = canonicalize_instance_to_ground(
            &opaque_use,
            &[ArgInfo::sized(t_u8, LayoutShape::plain(1, 1, AbiClass::Int8Zext), false)],
            &mut g,
            alloc,
            alloc,
        )
        .unwrap()
        .expect("u8 behind thin ptr canonicalizes to OpaqueThin");
        let (_, op2) = canonicalize_instance_to_ground(
            &opaque_use,
            &[ArgInfo::sized(t_u64, LayoutShape::INT64, false)],
            &mut g,
            alloc,
            alloc,
        )
        .unwrap()
        .expect("u64 behind thin ptr canonicalizes to OpaqueThin");
        assert_eq!(op1, op2);
        let &[rep_ty] = g.view().list(op1).unwrap() else { panic!("single arg") };
        assert_eq!(g.view().node(rep_ty).unwrap(), PNode::Foreign(OPAQUE_THIN_FOREIGN_KEY));
    }

    #[test]
    fn poly_body_text_digest_trivia_free_and_table_independent() {
        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let mut t1 = PortableTys::new_in(alloc);
        let p0_a = t1.intern(PNode::Param(0)).unwrap();
        let sig_a = blaze_typeck::FnSig {
            types: t1.view(),
            parent_count: 0,
            own_count: 1,
            declared_count: 1,
            self_param: false,
            inputs: &[p0_a],
            output: p0_a,
            header: blaze_typeck::FnPtrHeader::RUST,
            c_variadic: false,
            legacy_const_generics: &[],
            using_params: &[],
            explicit_empty_using: false,
            return_region: None,
            return_regions: &[],
            param_regions: &[],
            param_views: &[],
        };

        // Second PortableTys with extra noise nodes so Param(0) gets a different PTy index.
        let mut t2 = PortableTys::new_in(alloc);
        let _ = t2.intern(PNode::Bool).unwrap();
        let _ = t2.intern(PNode::Char).unwrap();
        let p0_b = t2.intern(PNode::Param(0)).unwrap();
        let u64_b = t2.intern(PNode::Uint(UintTy::U64)).unwrap();
        assert_ne!(p0_a, p0_b);
        let sig_b = blaze_typeck::FnSig {
            types: t2.view(),
            parent_count: 0,
            own_count: 1,
            declared_count: 1,
            self_param: false,
            inputs: &[p0_b],
            output: p0_b,
            header: blaze_typeck::FnPtrHeader::RUST,
            c_variadic: false,
            legacy_const_generics: &[],
            using_params: &[],
            explicit_empty_using: false,
            return_region: None,
            return_regions: &[],
            param_regions: &[],
            param_views: &[],
        };
        let sig_diff = blaze_typeck::FnSig { output: u64_b, ..sig_b };

        let d1 = poly_body_text_digest("fn id<T>(x: T) -> T { x }", None, &sig_a, blaze_build::Abi::Rust, alloc).expect("a signature the table holds");
        let d2 = poly_body_text_digest("fn id<T>(x: T) -> T {\n    // comment!\n    x\n}", None, &sig_b, blaze_build::Abi::Rust, alloc).expect("a signature the table holds");
        let d_body_edit = poly_body_text_digest("fn id<T>(x: T) -> T { let _ = type_name::<T>(); x }", None, &sig_a, blaze_build::Abi::Rust, alloc).expect("a signature the table holds");
        let d_sig_edit = poly_body_text_digest("fn id<T>(x: T) -> T { x }", None, &sig_diff, blaze_build::Abi::Rust, alloc).expect("a signature the table holds");
        let d_abi_edit = poly_body_text_digest("fn id<T>(x: T) -> T { x }", None, &sig_a, blaze_build::Abi::C, alloc).expect("a signature the table holds");
        let d_impl_hdr = poly_body_text_digest("fn id<T>(x: T) -> T { x }", Some("impl<T> Wrap<T>"), &sig_a, blaze_build::Abi::Rust, alloc).expect("a signature the table holds");
        let d_impl_hdr_bound = poly_body_text_digest("fn id<T>(x: T) -> T { x }", Some("impl<T: Debug> Wrap<T>"), &sig_a, blaze_build::Abi::Rust, alloc).expect("a signature the table holds");

        assert_eq!(d1, d2, "trivia & PTy table order must not change digest");
        assert_ne!(d1, d_body_edit, "body token edit must change digest");
        assert_ne!(d1, d_sig_edit, "signature type edit must change digest");
        assert_ne!(d1, d_abi_edit, "ABI edit must change digest");
        assert_ne!(d1, d_impl_hdr, "enclosing impl header must change digest");
        assert_ne!(d_impl_hdr, d_impl_hdr_bound, "impl header bound edit must invalidate digest (Rule 21)");

        // A signature type its table does not hold is refused, never digested with a sentinel
        // (the cause: remove the unheld handle and the digest comes back, as `d1` above).
        let sig_unheld = blaze_typeck::FnSig { inputs: &[p0_b], output: p0_b, ..sig_a };
        let unheld = poly_body_text_digest("fn id<T>(x: T) -> T { x }", None, &sig_unheld, blaze_build::Abi::Rust, alloc);
        assert_eq!(unheld, Err(PolyError::Ty(TyError::NotInRecord(p0_b))), "an unheld signature type must be an error");
    }

    #[test]
    fn custom_drop_ref_and_concrete_phantom_stay_concrete() {
        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        // Lattice check: `WalkCtx::Concrete` must NEVER be downgraded to `Phantom` by an unused
        // ADT parameter (e.g. `<Marker<T> as Trait>::f()` or `TypeId::of::<Marker<T>>()`).
        assert_eq!(combine_adt_ctx(WalkCtx::Concrete, AdtParamUse::Unused), WalkCtx::Concrete);
        assert_eq!(combine_adt_ctx(WalkCtx::Concrete, AdtParamUse::OpaquePtr), WalkCtx::Concrete);
        assert_eq!(combine_adt_ctx(WalkCtx::Phantom, AdtParamUse::Concrete), WalkCtx::Phantom);

        // Regression for `Arc<T, A>::drop_slow`: builds & drops `Weak<T, &A>` where `Weak` has a
        // custom `Drop` impl (`impl<T, A: Allocator> Drop for Weak<T, A>`). `A` appears only behind
        // `&A`, so `walk_drop_ty` MUST recurse through `PNode::Ref` when `ctx == WalkCtx::Concrete`!
        let mut tys = PortableTys::new_in(alloc);
        let t0 = tys.intern(PNode::Param(0)).unwrap();
        let a1 = tys.intern(PNode::Param(1)).unwrap();
        let ref_a1 = tys.intern(PNode::Ref(Mutbl::Not, a1)).unwrap();
        let unit = tys.intern(PNode::Tuple(List::EMPTY)).unwrap();
        let weak_k = ItemKey(0xCAFE_1001);
        let weak_args = tys.intern_list(&[t0, ref_a1]).unwrap();
        let weak_ty = tys.intern(PNode::Adt(weak_k, weak_args)).unwrap();
        let ref_t0 = tys.intern(PNode::Ref(Mutbl::Not, t0)).unwrap();
        let ref_a_in = tys.intern(PNode::Ref(Mutbl::Not, a1)).unwrap();

        let adts = [AdtDefInput {
            key: weak_k,
            param_count: 2,
            field_tys: &[ref_t0, a1],
            has_drop_impl: true,
            tys: tys.view(),
        }];
        let adt_graph = analyze_adt_graph(&adts, &NoFacts, alloc).unwrap();
        struct WeakFacts<'a> {
            graph: &'a AdtGraphSummary<'a>,
        }
        impl AnalysisFacts for WeakFacts<'_> {
            fn adt_summary(&self, adt: ItemKey) -> Option<(&[AdtParamUse], bool)> {
                self.graph.get(adt)
            }
        }
        let facts = WeakFacts { graph: &adt_graph };

        let mut b = BodyBuilder::new_with_types_in(tys.view(), alloc);
        let _ret = b.new_local(LocalDecl { ty: unit, kind: LocalKind::Return, mutbl: Mutbl::Mut });
        let _p_a = b.new_local(LocalDecl { ty: ref_a_in, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
        let w = b.new_local(LocalDecl { ty: weak_ty, kind: LocalKind::Arg(1), mutbl: Mutbl::Not });
        let pw = b.local_place(w);
        let bb0 = b.new_block(BlockKind::Normal);
        let bb1 = b.new_block(BlockKind::Normal);
        b.start(bb0);
        b.terminate(StmtKind::Drop { place: pw, target: bb1, unwind: Unwind::Continue }, zero_span());
        b.start(bb1);
        b.terminate(StmtKind::Return, zero_span());
        let body = b.finish().unwrap();

        let analysis = analyze_body(ItemKey(0xCAFE_2001), 2, Abi::Rust, body.view(), tys.view(), &facts, alloc).unwrap();
        assert_eq!(analysis.local_use[0].level(), CanonLevel::Concrete, "T in Weak<T, &A> must stay Concrete");
        assert_eq!(
            analysis.local_use[1].level(),
            CanonLevel::Concrete,
            "A behind &A in custom-Drop Weak<T, &A> must stay Concrete (never canonicalized to ())"
        );
    }

    #[test]
    fn canonicalize_instance_key_shares_layout_identical_ptrs_and_guards_soundness() {
        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        // 1. Analyze `fn ptr_addr<T>(p: *const T) -> usize { p as usize }` (BodyRef).
        let mut body_tys = PortableTys::new_in(alloc);
        let t0 = body_tys.intern(PNode::Param(0)).expect("intern T");
        let ptr_t0 = body_tys.intern(PNode::Ptr(Mutbl::Not, t0)).expect("intern *const T");
        let usize_ty = body_tys.intern(PNode::Uint(UintTy::Usize)).expect("intern usize");

        let mut b = BodyBuilder::new_with_types_in(body_tys.view(), alloc);
        let ret = b.new_local(LocalDecl { ty: usize_ty, kind: LocalKind::Return, mutbl: Mutbl::Mut });
        let p_arg = b.new_local(LocalDecl { ty: ptr_t0, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
        let p_ret = b.local_place(ret);
        let p_in = b.local_place(p_arg);
        let bb0 = b.new_block(BlockKind::Normal);
        b.start(bb0);
        b.push(
            StmtKind::Assign {
                dest: p_ret,
                value: Value::Cast {
                    kind: CastKind::ExposeAddr,
                    operand: Operand::Copy(p_in),
                    ty: usize_ty,
                },
            },
            zero_span(),
        );
        b.terminate(StmtKind::Return, zero_span());
        let ptr_body = b.finish().expect("valid body");

        let fn_ptr_addr = ItemKey(0xF00D_0001);
        let ptr_analysis =
            analyze_body(fn_ptr_addr, 1, Abi::Rust, ptr_body.view(), body_tys.view(), &NoFacts, alloc)
                .expect("analyze ptr_addr");
        assert_eq!(ptr_analysis.local_use[0].level(), CanonLevel::OpaquePtr);

        // Ground types: u8, u64, struct A, struct B, Option<&A>, Option<&B>, NonNull<A>, NonNull<B>,
        // HasDropA, HasDropB, Box<A>, Box<B>.
        let mut g = PortableTys::new_in(alloc);
        let g_u8 = g.intern(PNode::Uint(UintTy::U8)).expect("u8");
        let g_u64 = g.intern(PNode::Uint(UintTy::U64)).expect("u64");
        let g_f64 = g.intern(PNode::Float(FloatTy::F64)).expect("f64");
        let g_adt_a = g.intern(PNode::Adt(ItemKey(0xAA01), List::EMPTY)).expect("A");
        let g_adt_b = g.intern(PNode::Adt(ItemKey(0xAA02), List::EMPTY)).expect("B");
        let g_ref_a = g.intern(PNode::Ref(Mutbl::Not, g_adt_a)).expect("&A");
        let g_ref_b = g.intern(PNode::Ref(Mutbl::Not, g_adt_b)).expect("&B");
        let g_mut_a = g.intern(PNode::Ref(Mutbl::Mut, g_adt_a)).expect("&mut A");
        let g_ptr_a = g.intern(PNode::Ptr(Mutbl::Not, g_adt_a)).expect("*const A");
        let g_ptr_b = g.intern(PNode::Ptr(Mutbl::Mut, g_adt_b)).expect("*mut B");
        let g_opt_k = ItemKey(0xBB01);
        let g_opt_ref_a_args = g.intern_list(&[g_ref_a]).expect("list &A");
        let g_opt_ref_b_args = g.intern_list(&[g_ref_b]).expect("list &B");
        let g_opt_ref_a = g.intern(PNode::Adt(g_opt_k, g_opt_ref_a_args)).expect("Option<&A>");
        let g_opt_ref_b = g.intern(PNode::Adt(g_opt_k, g_opt_ref_b_args)).expect("Option<&B>");
        let g_nn_k = ItemKey(0xBB02);
        let g_a_list = g.intern_list(&[g_adt_a]).expect("list A");
        let g_b_list = g.intern_list(&[g_adt_b]).expect("list B");
        let g_nn_a = g.intern(PNode::Adt(g_nn_k, g_a_list)).expect("NonNull<A>");
        let g_nn_b = g.intern(PNode::Adt(g_nn_k, g_b_list)).expect("NonNull<B>");
        let g_box_k = ItemKey(0xBB03);
        let g_box_a = g.intern(PNode::Adt(g_box_k, g_a_list)).expect("Box<A>");
        let g_box_b = g.intern(PNode::Adt(g_box_k, g_b_list)).expect("Box<B>");
        let g_drop_a = g.intern(PNode::Adt(ItemKey(0xDD01), List::EMPTY)).expect("HasDropA");
        let g_drop_b = g.intern(PNode::Adt(ItemKey(0xDD02), List::EMPTY)).expect("HasDropB");

        // 2. `fn ptr_addr<T>(p: *const T) -> usize` for `T = u8` vs `T = u64` vs `T = Box<A>` -> SAME canonical key!
        let k_ptr_u8 = canonicalize_instance_key(
            fn_ptr_addr,
            &ptr_analysis.local_use,
            &[ArgInfo::sized(g_u8, LayoutShape::plain(1, 1, AbiClass::Int8Zext), false)],
            &mut g,
            alloc,
            alloc,
        )
        .expect("canon ptr u8");
        let k_ptr_u64 = canonicalize_instance_key(
            fn_ptr_addr,
            &ptr_analysis.local_use,
            &[ArgInfo::sized(g_u64, LayoutShape::INT64, false)],
            &mut g,
            alloc,
            alloc,
        )
        .expect("canon ptr u64");
        let k_ptr_box_a = canonicalize_instance_key(
            fn_ptr_addr,
            &ptr_analysis.local_use,
            &[ArgInfo::sized(g_box_a, LayoutShape::NON_NULL_PTR, true)],
            &mut g,
            alloc,
            alloc,
        )
        .expect("canon ptr Box<A>");
        assert!(k_ptr_u8.is_canonicalized && k_ptr_u8.lir_signature_invariant);
        assert_eq!(k_ptr_u8.symbol, k_ptr_u64.symbol, "*const u8 and *const u64 MUST share canonical symbol");
        assert_eq!(k_ptr_u8.rep_list, k_ptr_u64.rep_list, "*const u8 and *const u64 MUST share ground rep");
        assert_eq!(
            k_ptr_u8.symbol, k_ptr_box_a.symbol,
            "*const Box<A> behind opaque ptr never drops Box<A> and shares OpaqueThin"
        );

        // 3. Layout-only generic `fn id<T>(x: T) -> T`:
        //    - `&A`, `&B`, `&mut A`, `NonNull<A>`, `NonNull<B>` share `NON_NULL_PTR`!
        //    - `Option<&A>`, `Option<&B>`, `*const A`, `*mut B`, `u64` share `INT64`!
        let fn_id = ItemKey(0xF00D_0002);
        let layout_usage = [ParamUse::BY_VALUE | ParamUse::DROP_GLUE];

        let k_ref_a = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_ref_a, LayoutShape::NON_NULL_PTR, false)],
            &mut g,
            alloc,
            alloc,
        )
        .expect("canon &A");
        let k_ref_b = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_ref_b, LayoutShape::NON_NULL_PTR, false)],
            &mut g,
            alloc,
            alloc,
        )
        .expect("canon &B");
        let k_mut_a = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_mut_a, LayoutShape::NON_NULL_PTR, false)],
            &mut g,
            alloc,
            alloc,
        )
        .expect("canon &mut A");
        let k_nn_a = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_nn_a, LayoutShape::NON_NULL_PTR, false)],
            &mut g,
            alloc,
            alloc,
        )
        .expect("canon NonNull<A>");
        let k_nn_b = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_nn_b, LayoutShape::NON_NULL_PTR, false)],
            &mut g,
            alloc,
            alloc,
        )
        .expect("canon NonNull<B>");
        assert_eq!(k_ref_a.symbol, k_ref_b.symbol, "&A and &B MUST share canonical symbol");
        assert_eq!(k_ref_a.symbol, k_mut_a.symbol, "&A and &mut A MUST share canonical symbol");
        assert_eq!(k_ref_a.symbol, k_nn_a.symbol, "&A and NonNull<A> MUST share canonical symbol");
        assert_eq!(k_nn_a.symbol, k_nn_b.symbol, "NonNull<A> and NonNull<B> MUST share canonical symbol");

        let k_opt_a = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_opt_ref_a, LayoutShape::INT64, false)],
            &mut g,
            alloc,
            alloc,
        )
        .expect("canon Option<&A>");
        let k_opt_b = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_opt_ref_b, LayoutShape::INT64, false)],
            &mut g,
            alloc,
            alloc,
        )
        .expect("canon Option<&B>");
        let k_raw_a = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_ptr_a, LayoutShape::INT64, false)],
            &mut g,
            alloc,
            alloc,
        )
        .expect("canon *const A");
        let k_raw_b = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_ptr_b, LayoutShape::INT64, false)],
            &mut g,
            alloc,
            alloc,
        )
        .expect("canon *mut B");
        let k_u64 = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_u64, LayoutShape::INT64, false)],
            &mut g,
            alloc,
            alloc,
        )
        .expect("canon u64");
        assert_eq!(k_opt_a.symbol, k_opt_b.symbol, "Option<&A> and Option<&B> MUST share canonical symbol");
        assert_eq!(k_opt_a.symbol, k_raw_a.symbol, "Option<&A> and *const A share nullable 8B Int64");
        assert_eq!(k_raw_a.symbol, k_raw_b.symbol, "*const A and *mut B share nullable 8B Int64");
        assert_eq!(k_opt_a.symbol, k_u64.symbol, "u64 representative shares canonical key with Option<&A>");
        assert_ne!(
            k_opt_a.symbol, k_ref_a.symbol,
            "nullable Option<&A> (no niche) MUST stay distinct from non-null &A (NON_NULL_PTR niche)"
        );

        // 4. Soundness guards: Drop (including Box<A> vs Box<B> by value), TypeId/reflection,
        //    and differing sizes/ABIs MUST stay STRICTLY distinct!
        let k_box_a_val = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_box_a, LayoutShape::NON_NULL_PTR, true)],
            &mut g,
            alloc,
            alloc,
        )
        .expect("canon Box<A> by value");
        let k_box_b_val = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_box_b, LayoutShape::NON_NULL_PTR, true)],
            &mut g,
            alloc,
            alloc,
        )
        .expect("canon Box<B> by value");
        assert!(!k_box_a_val.is_canonicalized);
        assert_ne!(k_box_a_val.symbol, k_box_b_val.symbol, "Box<A> and Box<B> (needs_drop) MUST stay distinct");
        assert_ne!(k_box_a_val.symbol, k_ref_a.symbol, "Box<A> (needs_drop) MUST NOT alias &A");

        let k_drop_a = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_drop_a, LayoutShape::INT64, true)],
            &mut g,
            alloc,
            alloc,
        )
        .expect("canon HasDropA");
        let k_drop_b = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_drop_b, LayoutShape::INT64, true)],
            &mut g,
            alloc,
            alloc,
        )
        .expect("canon HasDropB");
        assert_ne!(k_drop_a.symbol, k_drop_b.symbol, "HasDropA and HasDropB MUST stay distinct");

        let k_u8_val = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_u8, LayoutShape::plain(1, 1, AbiClass::Int8Zext), false)],
            &mut g,
            alloc,
            alloc,
        )
        .expect("canon u8");
        let k_f64_val = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_f64, LayoutShape::FLOAT64, false)],
            &mut g,
            alloc,
            alloc,
        )
        .expect("canon f64");
        assert_ne!(k_u8_val.symbol, k_u64.symbol, "differing sizes u8 vs u64 MUST stay distinct");
        assert_ne!(k_f64_val.symbol, k_u64.symbol, "differing ABI classes f64 vs u64 MUST stay distinct");

        let fn_type_id = ItemKey(0xF00D_0003);
        let refl_usage = [ParamUse::OPAQUE_PTR | ParamUse::REFLECTION];
        let k_tid_u8 = canonicalize_instance_key(
            fn_type_id,
            &refl_usage,
            &[ArgInfo::sized(g_u8, LayoutShape::plain(1, 1, AbiClass::Int8Zext), false)],
            &mut g,
            alloc,
            alloc,
        )
        .expect("canon type_id u8");
        let k_tid_u64 = canonicalize_instance_key(
            fn_type_id,
            &refl_usage,
            &[ArgInfo::sized(g_u64, LayoutShape::INT64, false)],
            &mut g,
            alloc,
            alloc,
        )
        .expect("canon type_id u64");
        assert!(!k_tid_u8.is_canonicalized);
        assert_ne!(k_tid_u8.symbol, k_tid_u64.symbol, "TypeId/type_name reflection MUST stay strictly distinct");

        // 5. Planted-bug controls (Rule 23): prove removing any guard produces unsound aliasing
        //    that our assertions immediately catch!
        //    (a) Dropping `needs_drop` guard unsafely aliases HasDropA == HasDropB:
        let planted_drop_a = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_drop_a, LayoutShape::INT64, false)],
            &mut g,
            alloc,
            alloc,
        )
        .expect("planted drop A");
        let planted_drop_b = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_drop_b, LayoutShape::INT64, false)],
            &mut g,
            alloc,
            alloc,
        )
        .expect("planted drop B");
        assert_eq!(
            planted_drop_a.symbol, planted_drop_b.symbol,
            "planted-bug control: clearing needs_drop WOULD alias HasDropA and HasDropB"
        );
        assert_ne!(
            k_drop_a.symbol, planted_drop_a.symbol,
            "real needs_drop guard MUST produce a strictly different key from the planted-bug key"
        );

        //    (b) Dropping `REFLECTION` bit unsafely aliases TypeId<u8> == TypeId<u64>:
        let planted_refl_u8 = canonicalize_instance_key(
            fn_type_id,
            &[ParamUse::OPAQUE_PTR],
            &[ArgInfo::sized(g_u8, LayoutShape::plain(1, 1, AbiClass::Int8Zext), false)],
            &mut g,
            alloc,
            alloc,
        )
        .expect("planted refl u8");
        let planted_refl_u64 = canonicalize_instance_key(
            fn_type_id,
            &[ParamUse::OPAQUE_PTR],
            &[ArgInfo::sized(g_u64, LayoutShape::INT64, false)],
            &mut g,
            alloc,
            alloc,
        )
        .expect("planted refl u64");
        assert_eq!(
            planted_refl_u8.symbol, planted_refl_u64.symbol,
            "planted-bug control: clearing REFLECTION bit WOULD alias TypeId<u8> and TypeId<u64>"
        );
        assert_ne!(
            k_tid_u8.symbol, planted_refl_u8.symbol,
            "real REFLECTION guard MUST produce a strictly different key from the planted-bug key"
        );
    }

    #[test]
    fn lir_signature_invariant_allows_matching_layouts_and_blocks_ptr_i64_mismatch() {
        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let mut g = PortableTys::new_in(alloc);
        let g_u64 = g.intern(PNode::Uint(UintTy::U64)).unwrap();
        let g_i64 = g.intern(PNode::Int(IntTy::I64)).unwrap();
        let g_adt_a = g.intern(PNode::Adt(ItemKey(0xAA11), List::EMPTY)).unwrap();
        let g_adt_b = g.intern(PNode::Adt(ItemKey(0xAA12), List::EMPTY)).unwrap();
        let g_ref_a = g.intern(PNode::Ref(Mutbl::Not, g_adt_a)).unwrap();
        let g_ref_b = g.intern(PNode::Ref(Mutbl::Not, g_adt_b)).unwrap();
        let g_ptr_a = g.intern(PNode::Ptr(Mutbl::Not, g_adt_a)).unwrap();
        let g_nz_u64 = g.intern(PNode::Adt(ItemKey(0xAA13), List::EMPTY)).unwrap();
        let g_zst_a = g.intern(PNode::Adt(ItemKey(0xAA14), List::EMPTY)).unwrap();
        let g_zst_b = g.intern(PNode::Adt(ItemKey(0xAA15), List::EMPTY)).unwrap();

        let fn_id = ItemKey(0xF00D_0100);
        let layout_usage = [ParamUse::BY_VALUE | ParamUse::DROP_GLUE];

        // 1. Plain 16B Indirect structs (`Pass::Ref` -> `[u64; 2]` `Pass::Ref`): LIR-invariant!
        let k_a = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_adt_a, LayoutShape::plain(16, 8, AbiClass::Indirect), false)],
            &mut g,
            alloc,
            alloc,
        )
        .unwrap();
        let k_b = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_adt_b, LayoutShape::plain(16, 8, AbiClass::Indirect), false)],
            &mut g,
            alloc,
            alloc,
        )
        .unwrap();
        assert!(k_a.is_canonicalized && k_a.lir_signature_invariant);
        assert_eq!(k_a.symbol, k_b.symbol);

        // 2. Non-null references (`LirTy::PTR` -> `&()` `LirTy::PTR`): LIR-invariant!
        let k_ref_a = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_ref_a, LayoutShape::NON_NULL_PTR, false).with_lir_ptr_scalar(true)],
            &mut g,
            alloc,
            alloc,
        )
        .unwrap();
        let k_ref_b = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_ref_b, LayoutShape::NON_NULL_PTR, false).with_lir_ptr_scalar(true)],
            &mut g,
            alloc,
            alloc,
        )
        .unwrap();
        assert!(k_ref_a.is_canonicalized && k_ref_a.lir_signature_invariant);
        assert_eq!(k_ref_a.symbol, k_ref_b.symbol);

        // 3. Plain 64-bit integer scalars (`u64` / `i64`, `LirTy::I64` -> `u64` `LirTy::I64`): LIR-invariant!
        let k_u64 = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_u64, LayoutShape::INT64, false).with_lir_ptr_scalar(false)],
            &mut g,
            alloc,
            alloc,
        )
        .unwrap();
        let k_i64 = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_i64, LayoutShape::INT64, false).with_lir_ptr_scalar(false)],
            &mut g,
            alloc,
            alloc,
        )
        .unwrap();
        assert!(k_u64.is_canonicalized && k_u64.lir_signature_invariant);
        assert!(k_i64.is_canonicalized && k_i64.lir_signature_invariant);
        assert_eq!(k_u64.symbol, k_i64.symbol);

        // 4. ZST structs (`Pass::Ignore` -> `()` `Pass::Ignore`): LIR-invariant!
        let k_zst_a = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_zst_a, LayoutShape::UNIT, false)],
            &mut g,
            alloc,
            alloc,
        )
        .unwrap();
        let k_zst_b = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_zst_b, LayoutShape::UNIT, false)],
            &mut g,
            alloc,
            alloc,
        )
        .unwrap();
        assert!(k_zst_a.is_canonicalized && k_zst_a.lir_signature_invariant);
        assert_eq!(k_zst_a.symbol, k_zst_b.symbol);

        // 5. Nullable raw pointer `*const A` (`LirTy::PTR` -> rep `u64` `LirTy::I64`):
        //    shares machine-code key in JIT, MUST flag `lir_signature_invariant == false` for AOT!
        let k_ptr_a = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_ptr_a, LayoutShape::INT64, false).with_lir_ptr_scalar(true)],
            &mut g,
            alloc,
            alloc,
        )
        .unwrap();
        assert!(k_ptr_a.is_canonicalized);
        assert!(
            !k_ptr_a.lir_signature_invariant,
            "*const A (LirTy::PTR) -> u64 (LirTy::I64) MUST NOT claim lir_signature_invariant"
        );

        // 6. `NonZero<u64>` (`LirTy::I64` with NON_NULL_PTR niche -> rep `&()` `LirTy::PTR`):
        //    MUST flag `lir_signature_invariant == false` for AOT!
        let k_nz_u64 = canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_nz_u64, LayoutShape::NON_NULL_PTR, false).with_lir_ptr_scalar(false)],
            &mut g,
            alloc,
            alloc,
        )
        .unwrap();
        assert!(k_nz_u64.is_canonicalized);
        assert!(
            !k_nz_u64.lir_signature_invariant,
            "NonZero<u64> (LirTy::I64) -> &() (LirTy::PTR) MUST NOT claim lir_signature_invariant"
        );
    }

    #[test]
    fn witness_free_text_analysis_soundness_and_adversarial_controls() {
        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let phantom_k = ItemKey(0xFACE_0001);
        let mut t = PortableTys::new_in(alloc);
        let p0 = t.intern(PNode::Param(0)).unwrap();
        let p1 = t.intern(PNode::Param(1)).unwrap();
        let p3 = t.intern(PNode::Param(3)).unwrap();
        let ref_p0 = t.intern(PNode::Ref(Mutbl::Not, p0)).unwrap();
        let ref_p1 = t.intern(PNode::Ref(Mutbl::Not, p1)).unwrap();
        let ptr_p0 = t.intern(PNode::Ptr(Mutbl::Not, p0)).unwrap();
        let ptr_p1 = t.intern(PNode::Ptr(Mutbl::Not, p1)).unwrap();
        let u64_ty = t.intern(PNode::Uint(UintTy::U64)).unwrap();
        let usize_ty = t.intern(PNode::Uint(UintTy::Usize)).unwrap();
        let u8_ty = t.intern(PNode::Uint(UintTy::U8)).unwrap();
        let ref_u8 = t.intern(PNode::Ref(Mutbl::Not, u8_ty)).unwrap();
        let bool_ty = t.intern(PNode::Bool).unwrap();
        let p0_list = t.intern_list(&[p0]).unwrap();
        let phantom_p0 = t.intern(PNode::Adt(phantom_k, p0_list)).unwrap();
        let ptr_p0_list = t.intern_list(&[ptr_p0]).unwrap();
        let phantom_ptr_p0 = t.intern(PNode::Adt(phantom_k, ptr_p0_list)).unwrap();

        let t_view = t.view();
        fn mk_sig<'a>(
            types: PTys<'a>,
            parent_count: u32,
            own_count: u32,
            inputs: &'a [PTy],
            output: PTy,
        ) -> blaze_typeck::FnSig<'a> {
            blaze_typeck::FnSig {
                types,
                parent_count,
                own_count,
                declared_count: own_count,
                self_param: false,
                inputs,
                output,
                header: blaze_typeck::FnPtrHeader::RUST,
                c_variadic: false,
                legacy_const_generics: &[],
                using_params: &[],
                explicit_empty_using: false,
                return_region: None,
                return_regions: &[],
                param_regions: &[],
                param_views: &[],
            }
        }

        // Positive cases: Unused and OpaquePtr.
        use blaze_build::Abi;
        let in_tag = [u64_ty];
        let s_tag = mk_sig(t_view, 0, 1, &in_tag, u64_ty);
        let u_tag = analyze_witness_free_text(
            &s_tag,
            Abi::Rust,
            false,
            "fn tag<T>(x: u64) -> u64 { x + 1 }",
            Some(phantom_k),
            alloc,
            alloc,
        )
        .unwrap();
        assert_eq!(u_tag[0].level(), CanonLevel::Unused);

        let in_mark = [phantom_p0, u64_ty];
        let s_mark = mk_sig(t_view, 0, 1, &in_mark, u64_ty);
        let u_mark = analyze_witness_free_text(
            &s_mark,
            Abi::Rust,
            false,
            "fn mark<T>(_: PhantomData<T>, x: u64) -> u64 { x + 1 }",
            Some(phantom_k),
            alloc,
            alloc,
        )
        .unwrap();
        assert_eq!(u_mark[0].level(), CanonLevel::Unused);

        let in_ptr_addr = [ref_p0];
        let s_ptr_addr = mk_sig(t_view, 0, 1, &in_ptr_addr, usize_ty);
        let u_ptr_addr = analyze_witness_free_text(
            &s_ptr_addr,
            Abi::Rust,
            false,
            "#[inline(never)]\nfn ptr_addr<T>(p: &T) -> usize { p as *const T as usize }",
            Some(phantom_k),
            alloc,
            alloc,
        )
        .unwrap();
        assert_eq!(u_ptr_addr[0].level(), CanonLevel::OpaquePtr);

        let in_raw = [ptr_p0];
        let s_raw = mk_sig(t_view, 0, 1, &in_raw, usize_ty);
        let u_raw = analyze_witness_free_text(
            &s_raw,
            Abi::Rust,
            false,
            "fn raw_addr<T>(p: *const T) -> usize { p as usize }",
            Some(phantom_k),
            alloc,
            alloc,
        )
        .unwrap();
        assert_eq!(u_raw[0].level(), CanonLevel::OpaquePtr);

        let in_cast = [ptr_p0];
        let s_cast = mk_sig(t_view, 0, 2, &in_cast, ptr_p1);
        let u_cast = analyze_witness_free_text(
            &s_cast,
            Abi::Rust,
            false,
            "fn cast<T, U>(p: *const T) -> *const U { p as *const U }",
            Some(phantom_k),
            alloc,
            alloc,
        )
        .unwrap();
        assert_eq!(u_cast[0].level(), CanonLevel::OpaquePtr);
        assert_eq!(u_cast[1].level(), CanonLevel::OpaquePtr);

        let in_id_ref = [ref_p0];
        let s_id_ref = mk_sig(t_view, 0, 1, &in_id_ref, ref_p0);
        let u_id_ref = analyze_witness_free_text(
            &s_id_ref,
            Abi::Rust,
            false,
            "fn id_ref<T>(p: &T) -> &T { p }",
            Some(phantom_k),
            alloc,
            alloc,
        )
        .unwrap();
        assert_eq!(u_id_ref[0].level(), CanonLevel::OpaquePtr);

        let in_select = [bool_ty, ref_p0, ref_p0];
        let s_select = mk_sig(t_view, 0, 1, &in_select, ref_p0);
        let u_select = analyze_witness_free_text(
            &s_select,
            Abi::Rust,
            false,
            "fn select_ref<T>(c: bool, a: &T, b: &T) -> &T { if c { a } else { b } }",
            Some(phantom_k),
            alloc,
            alloc,
        )
        .unwrap();
        assert_eq!(u_select[0].level(), CanonLevel::OpaquePtr);

        let in_pair = [ref_p0, ref_p1];
        let s_pair = mk_sig(t_view, 0, 2, &in_pair, usize_ty);
        let u_pair = analyze_witness_free_text(
            &s_pair,
            Abi::Rust,
            false,
            "fn pair_first<T, U>(a: &T, _b: &U) -> usize { ptr_addr(a) }",
            Some(phantom_k),
            alloc,
            alloc,
        )
        .unwrap();
        assert_eq!(u_pair[0].level(), CanonLevel::Concrete, "a passed to unknown callee stays Concrete");
        assert_eq!(u_pair[1].level(), CanonLevel::OpaquePtr, "unused _b: &U is OpaquePtr");

        // Adversarial controls (MUST ALL stay Concrete!).
        let bad_ref_cases = [
            "fn f<T>(_: &T) -> usize { const { type_name::<T>() }; 0 }",
            "fn f<T>(_: &T) -> usize { size_of::<T>() }",
            "fn f<T: Tag>(p: &T) -> usize { p.tag() }",
            "fn f<T>(p: &T) -> usize { helper(p) }",
            "fn f<T>(p: &T) -> usize { secret_macro!(p) }",
            "fn f<T>(p: &T) -> usize { let q = p; q as *const T as usize }",
            "fn f<T>(&x: &T) -> usize { x as usize }",
            "fn f<T>(p: &T) -> usize { p as *const T == infer_call() }",
            "fn f<T>(p: &T) -> usize { let c = || p.tag(); c() }",
        ];
        for src in bad_ref_cases {
            let u = analyze_witness_free_text(&s_ptr_addr, Abi::Rust, false, src, Some(phantom_k), alloc, alloc).unwrap();
            assert_eq!(u[0].level(), CanonLevel::Concrete, "adversarial case MUST stay Concrete: {src}");
        }

        // Deref coercion `&T -> &u8` MUST stay Concrete!
        let in_deref = [ref_p0];
        let s_deref_coerce = mk_sig(t_view, 0, 1, &in_deref, ref_u8);
        let u_deref = analyze_witness_free_text(
            &s_deref_coerce,
            Abi::Rust,
            false,
            "fn deref_coerce<T: Deref<Target = u8>>(p: &T) -> &u8 { p }",
            Some(phantom_k),
            alloc,
            alloc,
        )
        .unwrap();
        assert_eq!(u_deref[0].level(), CanonLevel::Concrete, "auto-deref coercion must stay Concrete");

        // Sneaky PhantomData<T> passed to generic helper MUST stay Concrete!
        let u_sneaky_phantom = analyze_witness_free_text(
            &s_mark,
            Abi::Rust,
            false,
            "fn sneaky<T>(p: PhantomData<T>, x: u64) -> u64 { reflect(p); x }",
            Some(phantom_k),
            alloc,
            alloc,
        )
        .unwrap();
        assert_eq!(u_sneaky_phantom[0].level(), CanonLevel::Concrete, "PhantomData param passed to callee must stay Concrete");

        // Pointer arithmetic `p.add(1)` MUST stay Concrete!
        let u_ptr_add = analyze_witness_free_text(
            &s_raw,
            Abi::Rust,
            false,
            "fn add_one<T>(p: *const T) -> usize { unsafe { p.add(1) as usize } }",
            Some(phantom_k),
            alloc,
            alloc,
        )
        .unwrap();
        assert_eq!(u_ptr_add[0].level(), CanonLevel::Concrete, "pointer arithmetic must stay Concrete");

        // `T` used by value in signature MUST stay Concrete in witness-free mode (never LayoutOnly)!
        let in_byval = [p0];
        let s_byval = mk_sig(t_view, 0, 1, &in_byval, p0);
        let u_byval = analyze_witness_free_text(
            &s_byval,
            Abi::Rust,
            false,
            "fn id<T>(x: T) -> T { x }",
            Some(phantom_k),
            alloc,
            alloc,
        )
        .unwrap();
        assert_eq!(u_byval[0].level(), CanonLevel::Concrete, "by-value param is not witness-free");

        // Regression 1: Inline assoc-type bound (`B` bound inline & referenced in `I`'s bound).
        let in_exact = [p1];
        let s_exact = mk_sig(t_view, 0, 2, &in_exact, u64_ty);
        let u_exact = analyze_witness_free_text(
            &s_exact,
            Abi::Rust,
            false,
            "fn exact<B: AsRef<[u8]>, I: IntoIterator<Item = B>>(it: I) -> u64 { helper(it) }",
            Some(phantom_k),
            alloc,
            alloc,
        )
        .unwrap();
        assert_eq!(u_exact[0].level(), CanonLevel::Concrete, "inline-bounded B must stay Concrete");
        assert_eq!(u_exact[1].level(), CanonLevel::Concrete, "inline-bounded I must stay Concrete");

        // Regression 2: Unbounded `B` referenced in another param's inline bound (`Item = B`).
        let u_exact2 = analyze_witness_free_text(
            &s_exact,
            Abi::Rust,
            false,
            "fn exact2<B, I: IntoIterator<Item = B>>(it: I) -> u64 { helper(it) }",
            Some(phantom_k),
            alloc,
            alloc,
        )
        .unwrap();
        assert_eq!(u_exact2[0].level(), CanonLevel::Concrete, "B referenced in I's inline bound must stay Concrete");
        assert_eq!(u_exact2[1].level(), CanonLevel::Concrete, "I with inline bound must stay Concrete");

        // Regression 3: `where`-clause assoc-type bound (`I: IntoIterator<Item = P>, P: AsRef<[u8]>`).
        let in_compile = [p0];
        let s_compile = mk_sig(t_view, 0, 2, &in_compile, u64_ty);
        let u_compile = analyze_witness_free_text(
            &s_compile,
            Abi::Rust,
            false,
            "fn compile<I, P>(patterns: I) -> u64 where I: IntoIterator<Item = P>, P: AsRef<[u8]> { build_trie(patterns) }",
            Some(phantom_k),
            alloc,
            alloc,
        )
        .unwrap();
        assert_eq!(u_compile[0].level(), CanonLevel::Concrete, "where-bounded I must stay Concrete");
        assert_eq!(u_compile[1].level(), CanonLevel::Concrete, "where-bounded P must stay Concrete");

        // Regression 4: `where`-clause `FnOnce() -> C` on an impl method (`parent_count = 2`).
        let in_with_ctx = [p0, p3];
        let mut s_with_ctx = mk_sig(t_view, 2, 2, &in_with_ctx, u64_ty);
        s_with_ctx.self_param = true;
        let u_with_ctx = analyze_witness_free_text(
            &s_with_ctx,
            Abi::Rust,
            true,
            "fn with_context<C, F>(self, context: F) -> u64 where C: Display + Send + Sync + 'static, F: FnOnce() -> C { ext_context(context()) }",
            Some(phantom_k),
            alloc,
            alloc,
        )
        .unwrap();
        assert_eq!(u_with_ctx[2].level(), CanonLevel::Concrete, "where-bounded C in FnOnce() -> C must stay Concrete");
        assert_eq!(u_with_ctx[3].level(), CanonLevel::Concrete, "where-bounded F must stay Concrete");

        // Regression 5: `OpaquePtr` + inline `Deref<Target = T>` coercion and `where U: Into<T>, T: Drop`.
        let in_deref_sel = [bool_ty, ref_p0, ref_p1];
        let s_deref_sel = mk_sig(t_view, 0, 2, &in_deref_sel, ref_p0);
        let u_deref_sel = analyze_witness_free_text(
            &s_deref_sel,
            Abi::Rust,
            false,
            "fn f<T, U: Deref<Target = T>>(c: bool, p: &T, q: &U) -> &T { if c { p } else { q } }",
            Some(phantom_k),
            alloc,
            alloc,
        )
        .unwrap();
        assert_eq!(u_deref_sel[0].level(), CanonLevel::Concrete, "T referenced in U: Deref<Target = T> must stay Concrete");
        assert_eq!(u_deref_sel[1].level(), CanonLevel::Concrete, "U: Deref<Target = T> must stay Concrete");

        let in_where_drop = [ref_p0, p1];
        let s_where_drop = mk_sig(t_view, 0, 2, &in_where_drop, usize_ty);
        let u_where_drop = analyze_witness_free_text(
            &s_where_drop,
            Abi::Rust,
            false,
            "fn f<T, U>(p: &T, u: U) -> usize where U: Into<T>, T: Drop { let _ = u.into(); p as *const T as usize }",
            Some(phantom_k),
            alloc,
            alloc,
        )
        .unwrap();
        assert_eq!(u_where_drop[0].level(), CanonLevel::Concrete, "T in where U: Into<T>, T: Drop must stay Concrete");
        assert_eq!(u_where_drop[1].level(), CanonLevel::Concrete, "U in where U: Into<T> must stay Concrete");

        // Regression 6: Nested `PhantomData<*const T>` passed to callee must stay Concrete.
        let in_nested_phantom = [phantom_ptr_p0, u64_ty];
        let s_nested_phantom = mk_sig(t_view, 0, 1, &in_nested_phantom, u64_ty);
        let u_nested_phantom = analyze_witness_free_text(
            &s_nested_phantom,
            Abi::Rust,
            false,
            "fn sneaky_nested<T>(p: PhantomData<*const T>, x: u64) -> u64 { reflect(p); x }",
            Some(phantom_k),
            alloc,
            alloc,
        )
        .unwrap();
        assert_eq!(
            u_nested_phantom[0].level(),
            CanonLevel::Concrete,
            "nested PhantomData<*const T> must stay Concrete"
        );

        // Regression 7: `let _ = q == p as *const T;` must not be accepted as a discard cast chain.
        let u_let_eq = analyze_witness_free_text(
            &s_ptr_addr,
            Abi::Rust,
            false,
            "fn f<T>(p: &T) -> usize { let _ = q == p as *const T; 0 }",
            Some(phantom_k),
            alloc,
            alloc,
        )
        .unwrap();
        assert_eq!(u_let_eq[0].level(), CanonLevel::Concrete, "let _ = q == p as *const T must stay Concrete");

        // Regression 8 (positive control): trivial `?Sized` bound still canonicalizes to `OpaquePtr`.
        let u_unsized = analyze_witness_free_text(
            &s_ptr_addr,
            Abi::Rust,
            false,
            "fn ptr_addr_unsized<T: ?Sized>(p: &T) -> usize { p as *const T as usize }",
            Some(phantom_k),
            alloc,
            alloc,
        )
        .unwrap();
        assert_eq!(u_unsized[0].level(), CanonLevel::OpaquePtr, "trivial T: ?Sized bound must stay OpaquePtr");
    }

    #[test]
    fn witness_free_plan_covers_layout_only_ptr_metadata_slice_raw_and_blocks_reflection() {
        use blaze_build::Abi;

        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let phantom_k = ItemKey(0xFACE_0001);
        let mut t = PortableTys::new_in(alloc);
        let p0 = t.intern(PNode::Param(0)).unwrap();
        let p1 = t.intern(PNode::Param(1)).unwrap();
        let unit = t.intern(PNode::Tuple(List::EMPTY)).unwrap();
        let usize_ty = t.intern(PNode::Uint(UintTy::Usize)).unwrap();
        let bool_ty = t.intern(PNode::Bool).unwrap();
        let ptr_const_p0 = t.intern(PNode::Ptr(Mutbl::Not, p0)).unwrap();
        let ptr_mut_p0 = t.intern(PNode::Ptr(Mutbl::Mut, p0)).unwrap();
        let ptr_const_p1 = t.intern(PNode::Ptr(Mutbl::Not, p1)).unwrap();
        let ref_p0 = t.intern(PNode::Ref(Mutbl::Not, p0)).unwrap();
        let ref_mut_p0 = t.intern(PNode::Ref(Mutbl::Mut, p0)).unwrap();
        let slice_p0 = t.intern(PNode::Slice(p0)).unwrap();
        let ptr_slice_p0 = t.intern(PNode::Ptr(Mutbl::Not, slice_p0)).unwrap();
        let ref_slice_p0 = t.intern(PNode::Ref(Mutbl::Not, slice_p0)).unwrap();
        let p0_list = t.intern_list(&[p0]).unwrap();
        let meta_alias = t
            .intern(PNode::Alias {
                trait_: ItemKey(0xDEAD_0001),
                name: blaze_typeck::Name(1),
                args: p0_list,
            })
            .unwrap();
        let t_view = t.view();

        fn mk_sig<'a>(
            types: PTys<'a>,
            parent_count: u32,
            own_count: u32,
            inputs: &'a [PTy],
            output: PTy,
        ) -> blaze_typeck::FnSig<'a> {
            blaze_typeck::FnSig {
                types,
                parent_count,
                own_count,
                declared_count: own_count,
                self_param: false,
                inputs,
                output,
                header: blaze_typeck::FnPtrHeader::RUST,
                c_variadic: false,
                legacy_const_generics: &[],
                using_params: &[],
                explicit_empty_using: false,
                return_region: None,
                return_regions: &[],
                param_regions: &[],
                param_views: &[],
            }
        }

        struct PhantomOnlyFacts(ItemKey);
        impl AnalysisFacts for PhantomOnlyFacts {
            fn phantom_data(&self) -> Option<ItemKey> {
                Some(self.0)
            }
        }
        let wf_facts = PhantomOnlyFacts(phantom_k);

        // 1. `core::ptr::drop_in_place` wrapper -> DropInPlaceWrapper
        let in_dip = [ptr_mut_p0];
        let s_dip = mk_sig(t_view, 0, 1, &in_dip, unit);
        let plan_dip = analyze_witness_free_plan(
            &s_dip,
            Abi::Rust,
            false,
            "pub const unsafe fn drop_in_place<T: PointeeSized>(to_drop: *mut T) where T: [const] Destruct { unsafe { drop_glue(&mut *to_drop) } }",
            None,
            &wf_facts,
            alloc,
            alloc,
        )
        .unwrap();
        assert!(plan_dip == WitnessFreePlan::DropInPlaceWrapper);

        // 2. `core::ptr::metadata` -> PtrMetadata
        let in_meta = [ptr_const_p0];
        let s_meta = mk_sig(t_view, 0, 1, &in_meta, meta_alias);
        let plan_meta = analyze_witness_free_plan(
            &s_meta,
            Abi::Rust,
            false,
            "pub const fn metadata<T: PointeeSized>(ptr: *const T) -> <T as Pointee>::Metadata { ptr_metadata(ptr) }",
            None,
            &wf_facts,
            alloc,
            alloc,
        )
        .unwrap();
        assert!(plan_meta == WitnessFreePlan::PtrMetadata);

        // 3. `core::ptr::from_raw_parts` -> PtrFromRawParts
        let in_frp = [ptr_const_p1, meta_alias];
        let s_frp = mk_sig(t_view, 0, 2, &in_frp, ptr_const_p0);
        let plan_frp = analyze_witness_free_plan(
            &s_frp,
            Abi::Rust,
            false,
            "pub const fn from_raw_parts<T: PointeeSized, U: Thin>(data_pointer: *const U, metadata: <T as Pointee>::Metadata) -> *const T { aggregate_raw_ptr(data_pointer, metadata) }",
            None,
            &wf_facts,
            alloc,
            alloc,
        )
        .unwrap();
        assert!(plan_frp == WitnessFreePlan::PtrFromRawParts { t_param: 0, u_param: Some(1) });

        // 4. `core::ptr::slice_from_raw_parts` -> PtrSliceFromRawParts
        let in_sfrp = [ptr_const_p0, usize_ty];
        let s_sfrp = mk_sig(t_view, 0, 1, &in_sfrp, ptr_slice_p0);
        let plan_sfrp = analyze_witness_free_plan(
            &s_sfrp,
            Abi::Rust,
            false,
            "pub const fn slice_from_raw_parts<T>(data: *const T, len: usize) -> *const [T] { from_raw_parts(data, len) }",
            None,
            &wf_facts,
            alloc,
            alloc,
        )
        .unwrap();
        assert!(plan_sfrp == WitnessFreePlan::PtrSliceFromRawParts);

        // 5. `core::slice::from_raw_parts` -> SliceFromRawParts
        let s_slice_raw = mk_sig(t_view, 0, 1, &in_sfrp, ref_slice_p0);
        let plan_slice_raw = analyze_witness_free_plan(
            &s_slice_raw,
            Abi::Rust,
            false,
            "pub const unsafe fn from_raw_parts<'a, T>(data: *const T, len: usize) -> &'a [T] { unsafe { ub_checks::assert_unsafe_precondition!(check_language_ub, \"msg\", (size: usize = size_of::<T>(), align: usize = align_of::<T>()) => true); &*ptr::slice_from_raw_parts(data, len) } }",
            None,
            &wf_facts,
            alloc,
            alloc,
        )
        .unwrap();
        assert!(plan_slice_raw == WitnessFreePlan::SliceFromRawParts);

        // 6. `core::ptr::from_ref<T: PointeeSized>` & `(*const T)::cast_mut` -> OpaquePtr
        let in_from_ref = [ref_p0];
        let s_from_ref = mk_sig(t_view, 0, 1, &in_from_ref, ptr_const_p0);
        let WitnessFreePlan::Usage { usage: u_from_ref, can_canon: c_from_ref, .. } = analyze_witness_free_plan(
            &s_from_ref,
            Abi::Rust,
            false,
            "pub const fn from_ref<T: PointeeSized>(r: &T) -> *const T { r }",
            None,
            &wf_facts,
            alloc,
            alloc,
        )
        .unwrap()
        else {
            panic!("from_ref must yield Usage");
        };
        assert!(c_from_ref && u_from_ref[0].level() == CanonLevel::OpaquePtr);

        let in_cast_mut = [ptr_const_p0];
        let s_cast_mut = mk_sig(t_view, 1, 0, &in_cast_mut, ptr_mut_p0);
        let WitnessFreePlan::Usage { usage: u_cm, can_canon: c_cm, .. } = analyze_witness_free_plan(
            &s_cast_mut,
            Abi::Rust,
            true,
            "pub const fn cast_mut(self) -> *mut T { self as _ }",
            Some("impl<T: ?Sized> *const T"),
            &wf_facts,
            alloc,
            alloc,
        )
        .unwrap()
        else {
            panic!("cast_mut must yield Usage");
        };
        assert!(c_cm && u_cm[0].level() == CanonLevel::OpaquePtr);

        // 7. Pure-layout generic `fn id<T>(x: T) -> T { x }` & `mem::replace` & `ptr::read` -> LayoutOnly!
        let in_id = [p0];
        let s_id = mk_sig(t_view, 0, 1, &in_id, p0);
        let WitnessFreePlan::Usage { usage: u_id, can_canon: c_id, .. } = analyze_witness_free_plan(
            &s_id,
            Abi::Rust,
            false,
            "fn id<T>(x: T) -> T { x }",
            None,
            &wf_facts,
            alloc,
            alloc,
        )
        .unwrap()
        else {
            panic!("id must yield Usage");
        };
        assert!(c_id && u_id[0].level() == CanonLevel::LayoutOnly);

        let in_repl = [ref_mut_p0, p0];
        let s_repl = mk_sig(t_view, 0, 1, &in_repl, p0);
        let WitnessFreePlan::Usage { usage: u_repl, can_canon: c_repl, .. } = analyze_witness_free_plan(
            &s_repl,
            Abi::Rust,
            false,
            "pub const fn replace<T>(dest: &mut T, src: T) -> T { unsafe { let result = crate::intrinsics::read_via_copy(dest); crate::intrinsics::write_via_move(dest, src); result } }",
            None,
            &wf_facts,
            alloc,
            alloc,
        )
        .unwrap()
        else {
            panic!("replace must yield Usage");
        };
        assert!(c_repl && u_repl[0].level() == CanonLevel::LayoutOnly);

        let in_read = [ptr_const_p0];
        let s_read = mk_sig(t_view, 0, 1, &in_read, p0);
        let WitnessFreePlan::Usage { usage: u_read, can_canon: c_read, .. } = analyze_witness_free_plan(
            &s_read,
            Abi::Rust,
            false,
            "pub const unsafe fn read<T>(src: *const T) -> T { unsafe { crate::intrinsics::read_via_copy(src) } }",
            None,
            &wf_facts,
            alloc,
            alloc,
        )
        .unwrap()
        else {
            panic!("read must yield Usage");
        };
        assert!(c_read && u_read[0].level() == CanonLevel::LayoutOnly);

        // 8. `AbiClass::Ptr64` makes `*const A` and `*const B` LIR-signature-invariant (`*const ()`)!
        let mut g = PortableTys::new_in(alloc);
        let a_ty = g.intern(PNode::Adt(ItemKey(0xAA01), List::EMPTY)).unwrap();
        let b_ty = g.intern(PNode::Adt(ItemKey(0xAA02), List::EMPTY)).unwrap();
        let pa = g.intern(PNode::Ptr(Mutbl::Not, a_ty)).unwrap();
        let pb = g.intern(PNode::Ptr(Mutbl::Not, b_ty)).unwrap();
        let k_pa = canonicalize_instance_key(
            ItemKey(0xCAFE_0001),
            u_id.as_slice(),
            &[ArgInfo::sized(pa, LayoutShape::PTR64, false)],
            &mut g,
            alloc,
            alloc,
        )
        .unwrap();
        let k_pb = canonicalize_instance_key(
            ItemKey(0xCAFE_0001),
            u_id.as_slice(),
            &[ArgInfo::sized(pb, LayoutShape::PTR64, false)],
            &mut g,
            alloc,
            alloc,
        )
        .unwrap();
        assert!(k_pa.is_canonicalized && k_pa.lir_signature_invariant);
        bstd::test::assert_eq!(k_pa.symbol, k_pb.symbol);
        bstd::test::assert_eq!(k_pa.rep_list, k_pb.rep_list);

        // 9. Adversarial controls: TypeId::of / type_name / arithmetic MUST stay Concrete!
        let in_empty: [PTy; 0] = [];
        let s_tid = mk_sig(t_view, 0, 1, &in_empty, usize_ty);
        for bad in [
            "fn tid<T>() -> usize { type_id::<T>() as usize }",
            "fn tname<T>() -> usize { type_name::<T>().len() }",
            "fn vcnt<T>() -> usize { variant_count::<T>() }",
        ] {
            let WitnessFreePlan::Usage { can_canon, .. } =
                analyze_witness_free_plan(&s_tid, Abi::Rust, false, bad, None, &wf_facts, alloc, alloc).unwrap()
            else {
                panic!("reflection fn must stay Concrete: {bad}");
            };
            assert!(!can_canon, "reflection fn MUST NOT canonicalize: {bad}");
        }
        let in_add = [p0, p0];
        let s_add = mk_sig(t_view, 0, 1, &in_add, p0);
        let WitnessFreePlan::Usage { can_canon: c_add, .. } = analyze_witness_free_plan(
            &s_add,
            Abi::Rust,
            false,
            "fn add<T: Add<Output = T>>(a: T, b: T) -> T { a + b }",
            None,
            &wf_facts,
            alloc,
            alloc,
        )
        .unwrap()
        else {
            panic!("add must stay Concrete");
        };
        assert!(!c_add, "arithmetic generic MUST NOT canonicalize");
        let _ = bool_ty;
    }

    const UNUSED_1: [AdtParamUse; 1] = [AdtParamUse::Unused];
    const OPAQUE_1: [AdtParamUse; 1] = [AdtParamUse::OpaquePtr];
    const BYVAL_1: [AdtParamUse; 1] = [AdtParamUse::ByValue];

    struct ImplTestFacts {
        phantom: ItemKey,
        idx: ItemKey,
        nonnull: ItemKey,
        vec: ItemKey,
        option: ItemKey,
        md: ItemKey,
        outer: ItemKey,
    }
    impl AnalysisFacts for ImplTestFacts {
        fn phantom_data(&self) -> Option<ItemKey> { Some(self.phantom) }
        fn non_null(&self) -> Option<ItemKey> { Some(self.nonnull) }
        fn manually_drop(&self) -> Option<ItemKey> { Some(self.md) }
        fn adt_summary(&self, adt: ItemKey) -> Option<(&[AdtParamUse], bool)> {
            if adt == self.idx {
                Some((&UNUSED_1, false))
            } else if adt == self.nonnull {
                Some((&OPAQUE_1, false))
            } else if adt == self.vec {
                Some((&OPAQUE_1, true))
            } else if adt == self.option || adt == self.md {
                Some((&BYVAL_1, false))
            } else if adt == self.outer {
                Some((&UNUSED_1, false))
            } else {
                None
            }
        }
        fn adt_field_is_primitive(&self, adt: ItemKey, field_name: &str) -> bool {
            (adt == self.idx && field_name == "0") || (adt == self.vec && field_name == "len")
        }
    }

    fn impl_test_sig<'a>(
        types: PTys<'a>,
        parent_count: u32,
        own_count: u32,
        self_param: bool,
        inputs: &'a [PTy],
        output: PTy,
    ) -> blaze_typeck::FnSig<'a> {
        blaze_typeck::FnSig {
            types,
            parent_count,
            own_count,
            declared_count: own_count,
            self_param,
            inputs,
            output,
            header: blaze_typeck::FnPtrHeader::RUST,
            c_variadic: false,
            legacy_const_generics: &[],
            using_params: &[],
            explicit_empty_using: false,
            return_region: None,
            return_regions: &[],
            param_regions: &[],
            param_views: &[],
        }
    }

    #[test]
    fn impl_parent_param_witness_free_canon_and_soundness_controls() {
        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        // Synthetic ADT keys for Idx<Tag>, NonNull<T>, Vec<T>, Option<T>, ManuallyDrop<T>, Outer<T>.
        let phantom_k = ItemKey(0xFACE_0100);
        let idx_k = ItemKey(0xFACE_0101);
        let nonnull_k = ItemKey(0xFACE_0102);
        let vec_k = ItemKey(0xFACE_0103);
        let option_k = ItemKey(0xFACE_0104);
        let md_k = ItemKey(0xFACE_0105);
        let outer_sneaky_k = ItemKey(0xFACE_0106);

        let mut t = PortableTys::new_in(alloc);
        let p0 = t.intern(PNode::Param(0)).unwrap();
        let u32_ty = t.intern(PNode::Uint(UintTy::U32)).unwrap();
        let usize_ty = t.intern(PNode::Uint(UintTy::Usize)).unwrap();
        let bool_ty = t.intern(PNode::Bool).unwrap();
        let unit = t.intern(PNode::Tuple(List::EMPTY)).unwrap();
        let ptr_const_p0 = t.intern(PNode::Ptr(Mutbl::Not, p0)).unwrap();
        let ptr_mut_p0 = t.intern(PNode::Ptr(Mutbl::Mut, p0)).unwrap();
        let slice_p0 = t.intern(PNode::Slice(p0)).unwrap();
        let ref_slice_p0 = t.intern(PNode::Ref(Mutbl::Not, slice_p0)).unwrap();
        let p0_list = t.intern_list(&[p0]).unwrap();
        let idx_p0 = t.intern(PNode::Adt(idx_k, p0_list)).unwrap();
        let ref_idx_p0 = t.intern(PNode::Ref(Mutbl::Not, idx_p0)).unwrap();
        let nonnull_p0 = t.intern(PNode::Adt(nonnull_k, p0_list)).unwrap();
        let vec_p0 = t.intern(PNode::Adt(vec_k, p0_list)).unwrap();
        let ref_vec_p0 = t.intern(PNode::Ref(Mutbl::Not, vec_p0)).unwrap();
        let option_p0 = t.intern(PNode::Adt(option_k, p0_list)).unwrap();
        let ref_option_p0 = t.intern(PNode::Ref(Mutbl::Not, option_p0)).unwrap();
        let md_p0 = t.intern(PNode::Adt(md_k, p0_list)).unwrap();
        let outer_p0 = t.intern(PNode::Adt(outer_sneaky_k, p0_list)).unwrap();
        let ref_outer_p0 = t.intern(PNode::Ref(Mutbl::Not, outer_p0)).unwrap();
        let t_view = t.view();

        let facts = ImplTestFacts {
            phantom: phantom_k,
            idx: idx_k,
            nonnull: nonnull_k,
            vec: vec_k,
            option: option_k,
            md: md_k,
            outer: outer_sneaky_k,
        };

        let mk_impl_sig = |inputs: &'static [PTy], output: PTy| blaze_typeck::FnSig {
            types: t_view,
            parent_count: 1,
            own_count: 0,
            declared_count: 0,
            self_param: true,
            inputs,
            output,
            header: blaze_typeck::FnPtrHeader::RUST,
            c_variadic: false,
            legacy_const_generics: &[],
            using_params: &[],
            explicit_empty_using: false,
            return_region: None,
            return_regions: &[],
            param_regions: &[],
            param_views: &[],
        };
        let _ = mk_impl_sig;

        // Ground types for canonical symbol equality checks.
        let mut g = PortableTys::new_in(alloc);
        let g_u8 = g.intern(PNode::Uint(UintTy::U8)).unwrap();
        let g_i8 = g.intern(PNode::Int(IntTy::I8)).unwrap();
        let g_u32 = g.intern(PNode::Uint(UintTy::U32)).unwrap();
        let g_i32 = g.intern(PNode::Int(IntTy::I32)).unwrap();
        let g_u64 = g.intern(PNode::Uint(UintTy::U64)).unwrap();
        let g_bool = g.intern(PNode::Bool).unwrap();
        let g_ptr_u8 = g.intern(PNode::Ptr(Mutbl::Not, g_u8)).unwrap();
        let g_ptr_u64 = g.intern(PNode::Ptr(Mutbl::Not, g_u64)).unwrap();
        let g_ref_u8 = g.intern(PNode::Ref(Mutbl::Not, g_u8)).unwrap();
        let g_ref_u64 = g.intern(PNode::Ref(Mutbl::Not, g_u64)).unwrap();
        let g_drop_a = g.intern(PNode::Adt(ItemKey(0xDD01), List::EMPTY)).unwrap();
        let g_drop_b = g.intern(PNode::Adt(ItemKey(0xDD02), List::EMPTY)).unwrap();

        // Helper: canonicalize a batch of concrete instantiations and count unique symbols + hits.
        let measure_sharing = |fn_key: ItemKey, usage: &[ParamUse], args_batch: &[ArgInfo], g: &mut PortableTys<'_>| -> (usize, usize) {
            let mut seen = Covariant::new(CapVec::new(), alloc);
            let mut canonical_hits = 0usize;
            for &arg in args_batch {
                let ci = canonicalize_instance_key(fn_key, usage, &[arg], g, alloc, alloc).unwrap();
                if seen.contains(&ci.symbol) {
                    canonical_hits += 1;
                } else {
                    with alloc = alloc { seen.push(ci.symbol) }
                }
            }
            (seen.len(), canonical_hits)
        };

        // 1. `impl<Tag> Idx<Tag>` (`Unused`): `raw(self)`, `from_raw(u32)`, `is_zero(&self)`.
        let in_idx = [idx_p0];
        let s_idx_raw = impl_test_sig(t_view, 1, 0, true, &in_idx, u32_ty);
        let WitnessFreePlan::Usage { usage: u_idx, adt_deps: deps_idx, can_canon: c_idx, .. } =
            analyze_witness_free_plan(
                &s_idx_raw,
                blaze_build::Abi::Rust,
                true,
                "pub const fn raw(self) -> u32 { self.0 }",
                Some("impl<Tag> Idx<Tag>"),
                &facts,
                alloc,
                alloc,
            )
            .unwrap()
        else {
            panic!("Idx::raw must yield Usage");
        };
        assert!(c_idx && u_idx[0].level() == CanonLevel::Unused);
        assert!(deps_idx.contains(&idx_k), "Idx::raw must record Idx in adt_deps");
        let (uniq_idx, hits_idx) = measure_sharing(
            ItemKey(0xB001),
            u_idx.as_slice(),
            &[
                ArgInfo::sized(g_u8, LayoutShape::plain(1, 1, AbiClass::Int8Zext), false),
                ArgInfo::sized(g_drop_a, LayoutShape::INT64, true),
                ArgInfo::sized(g_drop_b, LayoutShape::INT64, true),
            ],
            &mut g,
        );
        assert_eq!(uniq_idx, 1, "Idx<Tag>::raw must collapse all tags to 1 canonical symbol");
        assert_eq!(hits_idx, 2, "Idx<Tag>::raw must achieve canonical_hits == 2");

        let in_u32 = [u32_ty];
        let s_idx_from = impl_test_sig(t_view, 1, 0, false, &in_u32, idx_p0);
        let WitnessFreePlan::Usage { usage: u_from, can_canon: c_from, .. } = analyze_witness_free_plan(
            &s_idx_from,
            blaze_build::Abi::Rust,
            true,
            "pub const fn from_raw(n: u32) -> Self { Self(n, PhantomData) }",
            Some("impl<Tag> Idx<Tag>"),
            &facts,
            alloc,
            alloc,
        )
        .unwrap()
        else {
            panic!("Idx::from_raw must yield Usage");
        };
        assert!(c_from && u_from[0].level() == CanonLevel::Unused);

        let in_ref_idx = [ref_idx_p0];
        let s_idx_zero = impl_test_sig(t_view, 1, 0, true, &in_ref_idx, bool_ty);
        let WitnessFreePlan::Usage { usage: u_zero, can_canon: c_zero, .. } = analyze_witness_free_plan(
            &s_idx_zero,
            blaze_build::Abi::Rust,
            true,
            "pub const fn is_zero(&self) -> bool { self.0 == 0 }",
            Some("impl<Tag> Idx<Tag>"),
            &facts,
            alloc,
            alloc,
        )
        .unwrap()
        else {
            panic!("Idx::is_zero must yield Usage");
        };
        assert!(c_zero && u_zero[0].level() == CanonLevel::Unused);

        // 2. `impl<T> NonNull<T>::as_ptr` & `impl<T> Vec<T>::{len, as_ptr}` (`OpaquePtr`).
        let in_nn = [nonnull_p0];
        let s_nn = impl_test_sig(t_view, 1, 0, true, &in_nn, ptr_mut_p0);
        let WitnessFreePlan::Usage { usage: u_nn, can_canon: c_nn, .. } = analyze_witness_free_plan(
            &s_nn,
            blaze_build::Abi::Rust,
            true,
            "pub const fn as_ptr(self) -> *mut T { unsafe { mem::transmute::<Self, *mut T>(self) } }",
            Some("impl<T: ?Sized> NonNull<T>"),
            &facts,
            alloc,
            alloc,
        )
        .unwrap()
        else {
            panic!("NonNull::as_ptr must yield Usage");
        };
        assert!(c_nn && u_nn[0].level() == CanonLevel::OpaquePtr);
        let (uniq_nn, hits_nn) = measure_sharing(
            ItemKey(0xB002),
            u_nn.as_slice(),
            &[
                ArgInfo::sized(g_u8, LayoutShape::plain(1, 1, AbiClass::Int8Zext), false),
                ArgInfo::sized(g_u64, LayoutShape::INT64, false),
                ArgInfo::sized(g_drop_a, LayoutShape::INT64, true),
            ],
            &mut g,
        );
        assert_eq!(uniq_nn, 1, "NonNull<T>::as_ptr must collapse all thin T to 1 symbol");
        assert_eq!(hits_nn, 2);

        let in_ref_vec = [ref_vec_p0];
        let s_vec_len = impl_test_sig(t_view, 1, 0, true, &in_ref_vec, usize_ty);
        let WitnessFreePlan::Usage { usage: u_vlen, can_canon: c_vlen, .. } = analyze_witness_free_plan(
            &s_vec_len,
            blaze_build::Abi::Rust,
            true,
            "pub const fn len(&self) -> usize { self.len }",
            Some("impl<T> Vec<T>"),
            &facts,
            alloc,
            alloc,
        )
        .unwrap()
        else {
            panic!("Vec::len must yield Usage");
        };
        assert!(c_vlen && u_vlen[0].level() == CanonLevel::OpaquePtr);
        let (uniq_vlen, hits_vlen) = measure_sharing(
            ItemKey(0xB003),
            u_vlen.as_slice(),
            &[
                ArgInfo::sized(g_u8, LayoutShape::plain(1, 1, AbiClass::Int8Zext), false),
                ArgInfo::sized(g_u64, LayoutShape::INT64, false),
                ArgInfo::sized(g_drop_a, LayoutShape::INT64, true),
            ],
            &mut g,
        );
        assert_eq!(uniq_vlen, 1, "Vec<T>::len must collapse all thin T (even Drop) to 1 symbol");
        assert_eq!(hits_vlen, 2);

        let s_vec_ptr = impl_test_sig(t_view, 1, 0, true, &in_ref_vec, ptr_const_p0);
        let WitnessFreePlan::Usage { usage: u_vptr, can_canon: c_vptr, .. } = analyze_witness_free_plan(
            &s_vec_ptr,
            blaze_build::Abi::Rust,
            true,
            "pub const fn as_ptr(&self) -> *const T { self.ptr }",
            Some("impl<T> Vec<T>"),
            &facts,
            alloc,
            alloc,
        )
        .unwrap()
        else {
            panic!("Vec::as_ptr must yield Usage");
        };
        assert!(c_vptr && u_vptr[0].level() == CanonLevel::OpaquePtr);

        // `impl<T> [T]`: `len` / `as_ptr` -> `SliceThinElem` (`&[()]` rep, zero false NOALIAS|READONLY).
        let in_slice = [ref_slice_p0];
        let s_slice_len = impl_test_sig(t_view, 1, 0, true, &in_slice, usize_ty);
        let plan_sl_len = analyze_witness_free_plan(
            &s_slice_len,
            blaze_build::Abi::Rust,
            true,
            "pub const fn len(&self) -> usize { ptr::metadata(self) }",
            Some("impl<T> [T]"),
            &facts,
            alloc,
            alloc,
        )
        .unwrap();
        assert!(plan_sl_len == WitnessFreePlan::SliceThinElem);
        let s_slice_ptr = impl_test_sig(t_view, 1, 0, true, &in_slice, ptr_const_p0);
        let plan_sl_ptr = analyze_witness_free_plan(
            &s_slice_ptr,
            blaze_build::Abi::Rust,
            true,
            "pub const fn as_ptr(&self) -> *const T { self as *const [T] as *const T }",
            Some("impl<T> [T]"),
            &facts,
            alloc,
            alloc,
        )
        .unwrap();
        assert!(plan_sl_ptr == WitnessFreePlan::SliceThinElem);

        // 3. `impl<T> Option<T>::is_some` & `impl<T> ManuallyDrop<T>::{new, into_inner}` (`LayoutOnly`).
        let in_ref_opt = [ref_option_p0];
        let s_opt_some = impl_test_sig(t_view, 1, 0, true, &in_ref_opt, bool_ty);
        for body_src in [
            "pub const fn is_some(&self) -> bool { matches!(*self, Some(_)) }",
            "pub const fn is_some(&self) -> bool { match self { Some(_) => true, None => false } }",
        ] {
            let WitnessFreePlan::Usage { usage: u_opt, can_canon: c_opt, .. } = analyze_witness_free_plan(
                &s_opt_some,
                blaze_build::Abi::Rust,
                true,
                body_src,
                Some("impl<T> Option<T>"),
                &facts,
                alloc,
                alloc,
            )
            .unwrap()
            else {
                panic!("Option::is_some must yield Usage: {body_src}");
            };
            assert!(c_opt && u_opt[0].level() == CanonLevel::LayoutOnly);
            // Same-shape `*const u8` vs `*const u64` -> 1 symbol!
            let (uniq_ptr, hits_ptr) = measure_sharing(
                ItemKey(0xB004),
                u_opt.as_slice(),
                &[
                    ArgInfo::sized(g_ptr_u8, LayoutShape::PTR64, false),
                    ArgInfo::sized(g_ptr_u64, LayoutShape::PTR64, false),
                ],
                &mut g,
            );
            assert_eq!(uniq_ptr, 1, "Option<*const u8> vs Option<*const u64> must share 1 symbol");
            assert_eq!(hits_ptr, 1);

            // Same-shape `u32` vs `i32` (`AbiClass::Int32`) -> 1 symbol!
            let (uniq_i32, hits_i32) = measure_sharing(
                ItemKey(0xB005),
                u_opt.as_slice(),
                &[
                    ArgInfo::sized(g_u32, LayoutShape::plain(4, 4, AbiClass::Int32), false),
                    ArgInfo::sized(g_i32, LayoutShape::plain(4, 4, AbiClass::Int32), false),
                ],
                &mut g,
            );
            assert_eq!(uniq_i32, 1, "Option<u32> vs Option<i32> must share 1 symbol");
            assert_eq!(hits_i32, 1);

            // Soundness negative: mismatched `Sext` vs `Zext` (`i8` vs `u8`) MUST stay distinct!
            let (uniq_sign, _) = measure_sharing(
                ItemKey(0xB006),
                u_opt.as_slice(),
                &[
                    ArgInfo::sized(g_u8, LayoutShape::plain(1, 1, AbiClass::Int8Zext), false),
                    ArgInfo::sized(g_i8, LayoutShape::plain(1, 1, AbiClass::Int8Sext), false),
                ],
                &mut g,
            );
            assert_eq!(uniq_sign, 2, "Option<u8> (Zext) vs Option<i8> (Sext) MUST stay distinct");

            // Soundness negative: mismatched `NicheShape` (`&u8` NON_NULL_PTR vs `*const u8` None,
            // and `bool` BOOL vs `u8` None) MUST stay distinct!
            let (uniq_niche_ptr, _) = measure_sharing(
                ItemKey(0xB007),
                u_opt.as_slice(),
                &[
                    ArgInfo::sized(g_ref_u8, LayoutShape::NON_NULL_PTR, false),
                    ArgInfo::sized(g_ptr_u8, LayoutShape::PTR64, false),
                ],
                &mut g,
            );
            assert_eq!(uniq_niche_ptr, 2, "Option<&u8> (NON_NULL niche) vs Option<*const u8> (no niche) MUST stay distinct");
            let (uniq_niche_bool, _) = measure_sharing(
                ItemKey(0xB008),
                u_opt.as_slice(),
                &[
                    ArgInfo::sized(g_bool, LayoutShape::with_niche(1, 1, AbiClass::Int8Zext, NicheShape::BOOL), false),
                    ArgInfo::sized(g_u8, LayoutShape::plain(1, 1, AbiClass::Int8Zext), false),
                ],
                &mut g,
            );
            assert_eq!(uniq_niche_bool, 2, "Option<bool> (BOOL niche) vs Option<u8> (no niche) MUST stay distinct");

            // Soundness negative: `Ptr64` vs `Int64` (`*const u8` vs `u64`) MUST stay distinct!
            let (uniq_ptr_int, _) = measure_sharing(
                ItemKey(0xB009),
                u_opt.as_slice(),
                &[
                    ArgInfo::sized(g_ptr_u8, LayoutShape::PTR64, false),
                    ArgInfo::sized(g_u64, LayoutShape::INT64, false),
                ],
                &mut g,
            );
            assert_eq!(uniq_ptr_int, 2, "Option<*const u8> (Ptr64) vs Option<u64> (Int64) MUST stay distinct");

            // Soundness negative: `needs_drop == true` MUST stay Concrete (2 distinct symbols)!
            let (uniq_drop, _) = measure_sharing(
                ItemKey(0xB00A),
                u_opt.as_slice(),
                &[
                    ArgInfo::sized(g_drop_a, LayoutShape::INT64, true),
                    ArgInfo::sized(g_drop_b, LayoutShape::INT64, true),
                ],
                &mut g,
            );
            assert_eq!(uniq_drop, 2, "needs_drop types MUST stay distinct under LayoutOnly");

            // Positive control: `&u8` vs `&u64` share `NON_NULL_PTR` niche -> 1 symbol!
            let (uniq_refs, hits_refs) = measure_sharing(
                ItemKey(0xB00B),
                u_opt.as_slice(),
                &[
                    ArgInfo::sized(g_ref_u8, LayoutShape::NON_NULL_PTR, false),
                    ArgInfo::sized(g_ref_u64, LayoutShape::NON_NULL_PTR, false),
                ],
                &mut g,
            );
            assert_eq!(uniq_refs, 1, "Option<&u8> vs Option<&u64> must share 1 symbol");
            assert_eq!(hits_refs, 1);
        }

        // `ManuallyDrop<T>::new` & `ManuallyDrop<T>::into_inner` -> `LayoutOnly`!
        let in_p0 = [p0];
        let s_md_new = impl_test_sig(t_view, 1, 0, false, &in_p0, md_p0);
        let WitnessFreePlan::Usage { usage: u_md_new, can_canon: c_md_new, .. } = analyze_witness_free_plan(
            &s_md_new,
            blaze_build::Abi::Rust,
            true,
            "pub const fn new(value: T) -> ManuallyDrop<T> { ManuallyDrop { value } }",
            Some("impl<T> ManuallyDrop<T>"),
            &facts,
            alloc,
            alloc,
        )
        .unwrap()
        else {
            panic!("ManuallyDrop::new must yield Usage");
        };
        assert!(c_md_new && u_md_new[0].level() == CanonLevel::LayoutOnly);
        let (uniq_md, hits_md) = measure_sharing(
            ItemKey(0xB00C),
            u_md_new.as_slice(),
            &[
                ArgInfo::sized(g_u32, LayoutShape::plain(4, 4, AbiClass::Int32), false),
                ArgInfo::sized(g_i32, LayoutShape::plain(4, 4, AbiClass::Int32), false),
            ],
            &mut g,
        );
        assert_eq!(uniq_md, 1);
        assert_eq!(hits_md, 1);

        let in_md = [md_p0];
        let s_md_into = impl_test_sig(t_view, 1, 0, false, &in_md, p0);
        let WitnessFreePlan::Usage { usage: u_md_into, can_canon: c_md_into, .. } = analyze_witness_free_plan(
            &s_md_into,
            blaze_build::Abi::Rust,
            true,
            "pub const fn into_inner(slot: ManuallyDrop<T>) -> T { slot.value }",
            Some("impl<T> ManuallyDrop<T>"),
            &facts,
            alloc,
            alloc,
        )
        .unwrap()
        else {
            panic!("ManuallyDrop::into_inner must yield Usage");
        };
        assert!(c_md_into && u_md_into[0].level() == CanonLevel::LayoutOnly);

        // 4. Soundness Negative Controls: MUST stay Concrete (`can_canon == false`, `unique_symbols == 2`)!
        // (a) `impl<T>` with `TypeId::of::<T>()` reflection:
        let s_impl_tid = impl_test_sig(t_view, 1, 0, true, &in_ref_vec, usize_ty);
        let WitnessFreePlan::Usage { usage: u_tid, can_canon: c_tid, .. } = analyze_witness_free_plan(
            &s_impl_tid,
            blaze_build::Abi::Rust,
            true,
            "pub fn tid(&self) -> usize { core::any::TypeId::of::<T>() as usize }",
            Some("impl<T> Vec<T>"),
            &facts,
            alloc,
            alloc,
        )
        .unwrap()
        else {
            panic!("impl TypeId must yield Usage");
        };
        assert!(!c_tid && u_tid[0].level() == CanonLevel::Concrete);
        let (uniq_tid, _) = measure_sharing(
            ItemKey(0xB010),
            u_tid.as_slice(),
            &[
                ArgInfo::sized(g_u32, LayoutShape::plain(4, 4, AbiClass::Int32), false),
                ArgInfo::sized(g_i32, LayoutShape::plain(4, 4, AbiClass::Int32), false),
            ],
            &mut g,
        );
        assert_eq!(uniq_tid, 2, "impl<T> with TypeId::of::<T>() MUST stay Concrete");

        // (b) `impl<T: MyTrait>` with trait method call on `T`:
        let WitnessFreePlan::Usage { usage: u_trait, can_canon: c_trait, .. } = analyze_witness_free_plan(
            &s_opt_some,
            blaze_build::Abi::Rust,
            true,
            "pub fn check(&self) -> bool { match self { Some(x) => x.is_valid(), None => false } }",
            Some("impl<T: MyTrait> Option<T>"),
            &facts,
            alloc,
            alloc,
        )
        .unwrap()
        else {
            panic!("impl trait bound must yield Usage");
        };
        assert!(!c_trait && u_trait[0].level() == CanonLevel::Concrete);
        let (uniq_trait, _) = measure_sharing(
            ItemKey(0xB011),
            u_trait.as_slice(),
            &[
                ArgInfo::sized(g_u32, LayoutShape::plain(4, 4, AbiClass::Int32), false),
                ArgInfo::sized(g_i32, LayoutShape::plain(4, 4, AbiClass::Int32), false),
            ],
            &mut g,
        );
        assert_eq!(uniq_trait, 2, "impl<T: MyTrait> trait method MUST stay Concrete");

        // (c) By-value `Vec<T>` (`has_drop_impl == true`) MUST stay Concrete (custom Drop::drop):
        let in_vec_val = [vec_p0];
        let s_vec_consume = impl_test_sig(t_view, 1, 0, true, &in_vec_val, usize_ty);
        let WitnessFreePlan::Usage { usage: u_vdrop, can_canon: c_vdrop, .. } = analyze_witness_free_plan(
            &s_vec_consume,
            blaze_build::Abi::Rust,
            true,
            "pub fn consume(self) -> usize { self.len }",
            Some("impl<T> Vec<T>"),
            &facts,
            alloc,
            alloc,
        )
        .unwrap()
        else {
            panic!("by-value Vec must yield Usage");
        };
        assert!(!c_vdrop && u_vdrop[0].level() == CanonLevel::Concrete, "by-value Drop ADT must stay Concrete");

        // (d) Non-primitive field comparison (`Outer<T>(Sneaky<T>)` with `self.0 == 0`):
        let in_outer = [ref_outer_p0];
        let s_outer = impl_test_sig(t_view, 1, 0, true, &in_outer, bool_ty);
        let WitnessFreePlan::Usage { can_canon: c_outer, .. } = analyze_witness_free_plan(
            &s_outer,
            blaze_build::Abi::Rust,
            true,
            "pub fn check(&self) -> bool { self.0 == 0 }",
            Some("impl<T> Outer<T>"),
            &facts,
            alloc,
            alloc,
        )
        .unwrap()
        else {
            panic!("Sneaky field cmp must yield Usage");
        };
        assert!(!c_outer, "non-primitive field `== 0` (potential PartialEq<u32> on T) MUST stay Concrete");

        // (e) `impl<T> Option<T>` drop-by-value with `needs_drop`:
        let in_opt_val = [option_p0];
        let s_opt_drop = impl_test_sig(t_view, 1, 0, true, &in_opt_val, unit);
        let WitnessFreePlan::Usage { usage: u_odrop, .. } = analyze_witness_free_plan(
            &s_opt_drop,
            blaze_build::Abi::Rust,
            true,
            "pub fn discard(self) { let _ = self; }",
            Some("impl<T> Option<T>"),
            &facts,
            alloc,
            alloc,
        )
        .unwrap()
        else {
            panic!("Option::discard must yield Usage");
        };
        assert!(u_odrop[0].contains(ParamUse::DROP_GLUE), "by-value Option<T> must set DROP_GLUE");
        let (uniq_odrop, _) = measure_sharing(
            ItemKey(0xB012),
            u_odrop.as_slice(),
            &[
                ArgInfo::sized(g_drop_a, LayoutShape::INT64, true),
                ArgInfo::sized(g_drop_b, LayoutShape::INT64, true),
            ],
            &mut g,
        );
        assert_eq!(uniq_odrop, 2, "Option<DropA>::discard vs Option<DropB>::discard MUST stay distinct");

        // (f) Multi-hop field projection (`&self.lock.data`, e.g. `ReentrantLockGuard<'_, T>::deref`)
        // on an `OpaquePtr` wrapper MUST stay Concrete (auto-deref through `&Inner<T>` computes
        // `Inner<T>`'s field offset and fails with `Refusal::NoSize` under `OpaqueThin`):
        let s_multi_hop = impl_test_sig(t_view, 1, 0, true, &in_ref_vec, ptr_const_p0);
        let WitnessFreePlan::Usage { usage: u_mhop, can_canon: c_mhop, .. } = analyze_witness_free_plan(
            &s_multi_hop,
            blaze_build::Abi::Rust,
            true,
            "fn deref(&self) -> &T { &self.lock.data }",
            Some("impl<T: ?Sized> ReentrantLockGuard<'_, T>"),
            &facts,
            alloc,
            alloc,
        )
        .unwrap()
        else {
            panic!("multi-hop field projection must yield Usage");
        };
        assert!(
            !c_mhop && u_mhop[0].level() == CanonLevel::Concrete,
            "multi-hop `&self.lock.data` MUST stay Concrete (never OpaqueThin)"
        );
    }

    /// Regression for `<impl<T: ?Sized> Deref for ReentrantLockGuard<'_, T>>::deref`:
    /// `ReentrantLockGuard<'a, T>` holds `lock: &'a ReentrantLock<T>` where `ReentrantLock<T>`
    /// embeds `data: T` by value. `analyze_adt_graph` MUST classify `ReentrantLockGuard`'s `T`
    /// as `AdtParamUse::ByValue` (never `OpaquePtr`), and `deref(&self) -> &T { &self.lock.data }`
    /// MUST stay `CanonLevel::LayoutOnly` (never `OpaquePtr` -> `PNode::Foreign`, which crashes
    /// `blaze-build` with `an extern type held by value: it has no size` and ignores
    /// `align_of::<T>()` in `offset_of!(ReentrantLock<T>, data)`).
    #[test]
    fn reentrant_lock_guard_deref_stays_layout_only_never_opaque_ptr() {
        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        assert_eq!(
            combine_adt_ctx(WalkCtx::BehindThinPtr, AdtParamUse::ByValue),
            WalkCtx::ByValue,
            "ByValue ADT behind a thin pointer must stay WalkCtx::ByValue",
        );

        let lock_k = ItemKey(0xDEAD_1001);
        let guard_k = ItemKey(0xDEAD_1002);

        let mut tys = PortableTys::new_in(alloc);
        let t0 = tys.intern(PNode::Param(0)).unwrap();
        let u64_ty = tys.intern(PNode::Uint(UintTy::U64)).unwrap();
        let t0_list = tys.intern_list(&[t0]).unwrap();
        let lock_t = tys.intern(PNode::Adt(lock_k, t0_list)).unwrap();
        let ref_lock_t = tys.intern(PNode::Ref(Mutbl::Not, lock_t)).unwrap();
        let guard_t = tys.intern(PNode::Adt(guard_k, t0_list)).unwrap();
        let ref_guard_t = tys.intern(PNode::Ref(Mutbl::Not, guard_t)).unwrap();
        let ref_t0 = tys.intern(PNode::Ref(Mutbl::Not, t0)).unwrap();

        let view = tys.view();
        let defs = [
            AdtDefInput { key: lock_k, param_count: 1, field_tys: &[u64_ty, t0], has_drop_impl: false, tys: view },
            AdtDefInput { key: guard_k, param_count: 1, field_tys: &[ref_lock_t], has_drop_impl: true, tys: view },
        ];
        let summary = analyze_adt_graph(&defs, &NoFacts, alloc).unwrap();
        assert_eq!(summary.get(lock_k), Some((&[AdtParamUse::ByValue][..], false)));
        assert_eq!(
            summary.get(guard_k),
            Some((&[AdtParamUse::ByValue][..], true)),
            "ReentrantLockGuard<'_, T> holding &ReentrantLock<T> MUST be AdtParamUse::ByValue, never OpaquePtr",
        );

        struct GuardFacts<'a> {
            summary: &'a AdtGraphSummary<'a>,
        }
        impl AnalysisFacts for GuardFacts<'_> {
            fn adt_summary(&self, adt: ItemKey) -> Option<(&[AdtParamUse], bool)> {
                self.summary.get(adt)
            }
        }
        let facts = GuardFacts { summary: &summary };
        let inputs = [ref_guard_t];
        let sig = blaze_typeck::FnSig {
            types: view,
            parent_count: 1,
            own_count: 0,
            declared_count: 0,
            self_param: true,
            inputs: &inputs,
            output: ref_t0,
            header: blaze_typeck::FnPtrHeader::RUST,
            c_variadic: false,
            legacy_const_generics: &[],
            using_params: &[],
            explicit_empty_using: false,
            return_region: None,
            return_regions: &[],
            param_regions: &[],
            param_views: &[],
        };
        let WitnessFreePlan::Usage { usage, .. } = analyze_witness_free_plan(
            &sig,
            blaze_build::Abi::Rust,
            true,
            "fn deref(&self) -> &T { &self.lock.data }",
            Some("impl<T: ?Sized> Deref for ReentrantLockGuard<'_, T>"),
            &facts,
            alloc,
            alloc,
        )
        .unwrap()
        else {
            panic!("ReentrantLockGuard::deref must yield Usage");
        };
        assert_eq!(
            usage[0].level(),
            CanonLevel::LayoutOnly,
            "ReentrantLockGuard::deref MUST be LayoutOnly (sized proxy preserving align_of::<T>()), NEVER OpaquePtr (PNode::Foreign)",
        );
    }
}
