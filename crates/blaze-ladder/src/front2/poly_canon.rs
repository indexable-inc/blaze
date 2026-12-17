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
//! 2. **Per-function body usage analysis ([`analyze_checked_body`])**:
//!    Walks checked expressions and types before AIR lowering substitutes an instance's
//!    arguments. It records [`ParamUse`] bits and generic call and drop edges.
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
//!   **and** the concrete argument is sized, needs no observed drop glue, and carries a pure Rust ABI
//!   [`LayoutShape`] capturing `(size, align, abi_class, niche, uninhabited)`.
//!   - `f64` (`Float64`) never collapses with `u64` (`Int64`).
//!   - `i8` (`Int8Sext`) never collapses with `u8` (`Int8Zext`).
//!   - Non-transparent `struct S(u64)` (`Indirect`) never collapses with `u64` (`Int64`).
//!   - `Option<&Foo>` (`niche: NonNull`) never collapses with `Option<u64>` (`niche: None`).
//!   - `Option<bool>` (`0..=1`) never collapses with `Option<NonZero<u8>>` (`1..=255`).
//!   - Observed drop glue for `T: Drop` (`needs_drop == true`) keeps the argument concrete.
//! - [`CanonLevel::Concrete`] -> [`CanonTy::Concrete`]`(arg.ty)`: default whenever uncertain.

use blaze_own::blaze_int::idx as u32_idx;
use core::fmt;

use blaze_build::abi::Pass;
use blaze_build::intrinsics::Which;
use blaze_build::layout::{Layout, Niche, Tail};
use blaze_code::record::Symbol;
use blaze_ids::{ContentId, Hasher};
use blaze_lir::Ty as LirTy;
use blaze_lir::func::Ext;
use blaze_own::cap::Vec as CapVec;
use blaze_own::planted::{NoPlant, Planted, Plants};
use blaze_own::Alloc;
use blaze_build::synthetic_item::OPAQUE_THIN_FOREIGN_KEY;
use blaze_typeck::{Abi, FloatTy, IntTy, ItemKey, List, Mutbl, PNode, PTy, PTys, PortableTys, UintTy};
use parser::{Edition, LexedStr, SyntaxKind};

use crate::guarded::Covariant;
use crate::symbols::{NAME_MOST_BYTES, NAME_MOST_NODES};

/// BLAKE3 domain for canonicalized function instance symbols (distinct from `symbols::FN_DOMAIN`
/// so canonical symbols never collide with uncanonicalized symbols; Rule 21).
const CANON_FN_DOMAIN: &str = "blaze-ladder poly-canon fn instance symbol 1";

const POLY_SHAPE_DOMAIN: &str = "blaze-ladder poly-shape key 1";

/// BLAKE3 domain for Phase 2 reference/Box witness-table generic body symbols (strictly distinct
/// from both `symbols::FN_DOMAIN` and `CANON_FN_DOMAIN` so witness-erased keys NEVER collide with
/// monomorphic or witness-free canonicalized symbols; Rule 21).
pub const WITNESS_FN_DOMAIN: &str = "blaze-ladder poly-witness fn instance symbol 1";

/// Maximum distinct type nodes visited in one iterative type walk (Rule 18).
pub const MAX_TYPE_WALK_NODES: usize = 1 << 16;

/// Maximum fixed-point iterations for call-graph or ADT-graph propagation (Rule 18).
pub const MAX_FIXED_POINT_ITERS: u32 = 1024;

/// Maximum generic parameters analyzed on a single item (Rule 18).
pub const MAX_GENERIC_PARAMS: u32 = 4096;

/// Typed errors from polymorphization analysis, propagation, or canonical encoding (Rule 3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PolyError {
    /// A type handle is outside its table.
    Ty(PTy),
    /// A type list is outside its table.
    TyList(List),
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
    /// Fixed-point propagation did not converge within [`MAX_FIXED_POINT_ITERS`].
    IterationCap { cap: u32 },
    /// Canonical forest encoding exceeded [`NAME_MOST_NODES`] or [`NAME_MOST_BYTES`].
    ForestTooLarge { nodes: u32, bytes: usize },
    /// The ground [`PortableTys`] table was full when interning a canonical representative.
    TableFull,
}

impl fmt::Display for PolyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            PolyError::Ty(ty) => write!(f, "poly_canon: malformed type handle {ty:?}"),
            PolyError::TyList(list) => write!(f, "poly_canon: malformed type list {list:?}"),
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
            PolyError::IterationCap { cap } => write!(f, "poly_canon: fixed-point propagation exceeded {cap} iterations"),
            PolyError::ForestTooLarge { nodes, bytes } => {
                write!(f, "poly_canon: canonical instance forest reached {nodes} nodes and {bytes} bytes, past cap")
            }
            PolyError::TableFull => write!(f, "poly_canon: ground PortableTys table is full"),
        }
    }
}

impl std::error::Error for PolyError {}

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
    /// or reflection. Canonicalizes sized types without observed drop glue to [`CanonTy::Layout`].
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
    const fn wire_byte(self) -> u8 {
        match self {
            Self::Zst => 0,
            Self::Int8Zext => 1,
            Self::Int8Sext => 2,
            Self::Int16Zext => 3,
            Self::Int16Sext => 4,
            Self::Int32 => 5,
            Self::Int64 => 6,
            Self::Int128 => 7,
            Self::Float16 => 8,
            Self::Float32 => 9,
            Self::Float64 => 10,
            Self::Float128 => 11,
            Self::WideSlice => 12,
            Self::WideDyn => 13,
            Self::Indirect => 14,
            Self::Ptr64 => 15,
        }
    }

    /// Maps a Rust-ABI [`Pass`] from `blaze_build::layout::Layout::rust_pass` to its
    /// canonical [`AbiClass`]. Returns `None` for non-Rust C-ABI passes or unsupported vector
    /// registers (conservatively keeping such types concrete).
    pub const fn from_pass(pass: Pass) -> Option<AbiClass> {
        match pass {
            Pass::Ignore => Some(AbiClass::Zst),
            Pass::Scalar { ty, ext, agg: _ } => {
                use blaze_lir::Scalar;
                // Only exact CPU scalars qualify. A vector or address-space pointer can
                // have the same element as a scalar with a different register ABI.
                let elem = ty.elem();
                if ty.0 != LirTy::scalar(elem).0 {
                    return None;
                }
                match elem {
                    Scalar::I8 => Some(match ext {
                        Ext::Sext => AbiClass::Int8Sext,
                        Ext::Zext | Ext::None => AbiClass::Int8Zext,
                    }),
                    Scalar::I16 => Some(match ext {
                        Ext::Sext => AbiClass::Int16Sext,
                        Ext::Zext | Ext::None => AbiClass::Int16Zext,
                    }),
                    Scalar::I32 => Some(AbiClass::Int32),
                    Scalar::I64 => Some(AbiClass::Int64),
                    Scalar::Ptr => Some(AbiClass::Ptr64),
                    Scalar::I128 => Some(AbiClass::Int128),
                    Scalar::F16 => Some(AbiClass::Float16),
                    Scalar::F32 => Some(AbiClass::Float32),
                    Scalar::F64 => Some(AbiClass::Float64),
                    Scalar::F128 => Some(AbiClass::Float128),
                    Scalar::None | Scalar::I1 | Scalar::Tex2d | Scalar::Sampler | Scalar::Tlas => None,
                }
            }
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
            // Prim::Int stores a u8 width. All other primitives are at most 16 bytes.
            scalar_bytes: blaze_own::blaze_int::Cast::<u64, u8>::truncate(n.scalar.prim.size()),
            valid_start: n.scalar.valid.start,
            valid_end: n.scalar.valid.end,
        }
    }

    /// Standard non-null 8-byte pointer niche (`offset = 0`, `1..=u64::MAX`), shared by `&T`,
    /// `&mut T`, `NonNull<T>`, `Box<T>`, `fn()`, and `NonZero<u64>` / `NonZero<usize>`.
    pub const NON_NULL_PTR: NicheShape =
        NicheShape { offset: 0, scalar_bytes: 8, valid_start: 1, valid_end: blaze_own::blaze_int::Cast::<u64, u128>::widen(u64::MAX) };

    /// Standard `bool` niche (`offset = 0`, `0..=1`, `None` encoded as `2`).
    pub const BOOL: NicheShape = NicheShape { offset: 0, scalar_bytes: 1, valid_start: 0, valid_end: 1 };

    /// Standard `char` niche (`offset = 0`, `0..=0x10FFFF`).
    pub const CHAR: NicheShape = NicheShape { offset: 0, scalar_bytes: 4, valid_start: 0, valid_end: 0x10_FFFF };
}

/// Complete, deterministic layout + ABI fingerprint of a sized ground type.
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

    /// Whether the shape has the thin-pointer ABI class.
    pub const fn is_thin_pointer(self) -> bool {
        matches!(self.abi, AbiClass::Ptr64)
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
        let thin_pointee = layout.tail == Tail::Sized || matches!(ground.node(ty), Ok(PNode::Foreign(_)));
        let shape = LayoutShape::from_layout(layout, ground);
        let lir_ptr_scalar = matches!(shape, Some(s) if s.is_thin_pointer());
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
        let lir_ptr_scalar = shape.is_thin_pointer()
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
            CanonTy::Unused => Self::sized(placeholder_ty, LayoutShape::UNIT, false),
            CanonTy::OpaqueThin => Self::foreign(placeholder_ty),
            CanonTy::Layout(shape) => Self::sized(placeholder_ty, shape, false),
            // A concrete argument must stay concrete under the same usage.
            CanonTy::Concrete(ty) => Self::unsized_ty(ty, true),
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
    /// Generic parameter was `LAYOUT_ONLY`, concrete argument is sized, has no observed drop
    /// glue, and has pure Rust ABI [`LayoutShape`].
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
/// - `LayoutOnly` -> `CanonTy::Layout(shape)` iff this is a type with a known layout and
///   `!(u.contains(DROP_GLUE) && arg.needs_drop)`, else `CanonTy::Concrete(arg.ty)`.
/// - `Concrete` -> always `CanonTy::Concrete(arg.ty)`.
pub fn canonicalize_args<'a>(
    usage: &[ParamUse],
    args: &[ArgInfo],
    alloc: Alloc<'a>,
) -> Result<CanonicalArgs<'a>, PolyError> {
    map_canonical_args(usage, args, alloc, |u, arg| canonical_arg(u, arg, NoPlant))
}

fn canonical_arg(u: ParamUse, arg: ArgInfo, plant: impl Planted<PolyGuardPlant>) -> CanonTy {
    match u.level() {
        CanonLevel::Unused => CanonTy::Unused,
        CanonLevel::OpaquePtr | CanonLevel::WitnessRef | CanonLevel::WitnessByVal => {
            if arg.kind == ParamKind::Type && arg.thin_pointee {
                CanonTy::OpaqueThin
            } else {
                CanonTy::Concrete(arg.ty)
            }
        }
        CanonLevel::LayoutOnly => {
            let drop_blocks = u.contains(ParamUse::DROP_GLUE) && arg.needs_drop
                && !plant.has(PolyGuardPlant::IgnoreDropGlue);
            if arg.kind == ParamKind::Type && !drop_blocks {
                arg.layout.map_or(CanonTy::Concrete(arg.ty), CanonTy::Layout)
            } else {
                CanonTy::Concrete(arg.ty)
            }
        }
        CanonLevel::Concrete => CanonTy::Concrete(arg.ty),
    }
}

fn map_canonical_args<'a, T: Copy>(
    usage: &[ParamUse],
    args: &[T],
    alloc: Alloc<'a>,
    map: impl Fn(ParamUse, T) -> CanonTy,
) -> Result<CanonicalArgs<'a>, PolyError> {
    check_arg_count(usage, args.len())?;
    with alloc = alloc {
        let mut out = Covariant::new(CapVec::with_capacity(args.len()), alloc);
        let mut canonicalized_count = 0;
        for (&u, &arg) in usage.iter().zip(args) {
            let ct = map(u, arg);
            canonicalized_count += usize::from(ct.is_canonicalized());
            out.push(ct);
        }
        Ok(CanonicalArgs { args: out, canonicalized_count })
    }
}

fn check_arg_count(usage: &[ParamUse], got: usize) -> Result<(), PolyError> {
    if usage.len() != got {
        return Err(PolyError::ArgCountMismatch { expected: usage.len(), got });
    }
    Ok(())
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
    map_canonical_args(usage, canon, alloc, |u, ct| match u.level() {
        CanonLevel::Unused => CanonTy::Unused,
        CanonLevel::OpaquePtr | CanonLevel::WitnessRef | CanonLevel::WitnessByVal => {
            if ct.is_canonicalized() { CanonTy::OpaqueThin } else { ct }
        }
        CanonLevel::LayoutOnly => {
            if ct == CanonTy::Unused { CanonTy::Layout(LayoutShape::UNIT) } else { ct }
        }
        CanonLevel::Concrete => ct,
    })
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
        match (self, other) {
            (Self::Concrete, _) | (_, Self::Concrete) => Self::Concrete,
            (Self::ByValue, _) | (_, Self::ByValue) => Self::ByValue,
            (Self::OpaquePtr, _) | (_, Self::OpaquePtr) => Self::OpaquePtr,
            (Self::Unused, Self::Unused) => Self::Unused,
        }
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
    /// True only when resolution proves this expression calls its canonical standard
    /// library item, including any nested calls or macro arguments. Even `core::mem`
    /// can be shadowed. Without resolution defer to the checked walk with ItemKeys.
    fn verified_std_call(&self, _expression: &[(&str, SyntaxKind)]) -> bool {
        false
    }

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

    /// Returns `(param_layout_uses, may_have_drop)` for ADT `adt`, if known.
    ///
    /// Returning `None` is always sound: unknown ADTs are conservatively treated as
    /// `AdtParamUse::Concrete` with `may_have_drop = true`.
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
    /// Looks up `(param_uses, may_have_drop)` for `adt` in `O(log N)`.
    pub fn get(&self, adt: ItemKey) -> Option<(&[AdtParamUse], bool)> {
        AdtGraphView { keys: self.keys.as_slice(), uses: self.uses.as_slice() }.get(adt)
    }
}

/// Analyzes one ADT's field types to determine its [`AdtParamUse`] per generic parameter, using
/// `facts` for nested ADTs.
pub fn analyze_adt_fields<'a>(
    input: AdtDefInput<'_>,
    facts: &dyn AnalysisFacts,
    alloc: Alloc<'a>,
) -> Result<Covariant<'a, CapVec<AdtParamUse>>, PolyError> {
    if input.param_count > MAX_GENERIC_PARAMS {
        return Err(PolyError::TooManyParams { count: input.param_count });
    }
    let mut out = Covariant::new(with alloc = alloc { CapVec::with_capacity(u32_idx(input.param_count)) }, alloc);
    with alloc = alloc { out.resize(u32_idx(input.param_count), AdtParamUse::Unused) }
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
        let mut has_drop = false;
        for &field_ty in input.field_tys {
            let target = UsageTarget::Fields { out: &mut out, graph: None, has_drop: &mut has_drop };
            walk_usage(field_ty, WalkCtx::ByValue, input.tys, facts, target, &mut stack)?;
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
        let mut total_params: u32 = 0;
        for a in adts {
            if a.param_count > MAX_GENERIC_PARAMS {
                return Err(PolyError::TooManyParams { count: a.param_count });
            }
            total_params = total_params.checked_add(a.param_count).ok_or(PolyError::TableFull)?;
        }
        let total_params = u32_idx(total_params);
        let mut uses = Covariant::new(
            CapVec::try_with_capacity(total_params).map_err(|_| PolyError::TableFull)?,
            alloc,
        );
        uses.resize(total_params, AdtParamUse::Unused);

        // Build deterministic index sorted by ItemKey so lookups are O(log N) and order-independent.
        let mut sorted_order = Covariant::new(CapVec::with_capacity(adts.len()), alloc);
        for a in adts {
            sorted_order.push((a.key, a));
        }
        sorted_order.sort_unstable_by_key(|row| row.0);

        let mut offset: u32 = 0;
        for &(key, a) in sorted_order.iter() {
            keys.push((key, offset, a.param_count, a.has_drop_impl));
            if external_facts.non_null() == Some(key) && a.param_count > 0 {
                *uses.get_mut(u32_idx(offset)).ok_or(PolyError::TableFull)? = AdtParamUse::OpaquePtr;
            }
            offset += a.param_count;
        }

        let mut stack = Covariant::new(CapVec::new(), alloc);
        let mut scratch_out = Covariant::new(CapVec::new(), alloc);

        for _iter in 0..MAX_FIXED_POINT_ITERS {
            let mut changed = false;
            for (pos, &(key, a)) in sorted_order.iter().enumerate() {
                if external_facts.phantom_data() == Some(key) || external_facts.non_null() == Some(key) {
                    continue;
                }
                let (_, start, len, mut has_drop) = *keys.as_slice().get(pos).ok_or(PolyError::TableFull)?;
                let start = u32_idx(start);
                let len = u32_idx(len);
                scratch_out.clear();
                scratch_out.extend_from_slice(uses.as_slice().get(start..start + len).ok_or(PolyError::TableFull)?);
                let graph_lookup = AdtGraphView { keys: keys.as_slice(), uses: uses.as_slice() };
                for &field_ty in a.field_tys {
                    let target = UsageTarget::Fields {
                        out: &mut scratch_out, graph: Some(&graph_lookup), has_drop: &mut has_drop,
                    };
                    walk_usage(field_ty, WalkCtx::ByValue, a.tys, external_facts, target, &mut stack)?;
                }
                let row = keys.get_mut(pos).ok_or(PolyError::TableFull)?;
                if has_drop && !row.3 {
                    row.3 = true;
                    changed = true;
                }
                let slots = uses.as_mut_slice().get_mut(start..start + len).ok_or(PolyError::TableFull)?;
                for (slot, &next) in slots.iter_mut().zip(scratch_out.iter()) {
                    if slot.join_assign(next) {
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

impl<'a> AdtGraphView<'a> {
    fn get(&self, adt: ItemKey) -> Option<(&'a [AdtParamUse], bool)> {
        let idx = self.keys.binary_search_by_key(&adt, |row| row.0).ok()?;
        let (_, start, len, has_drop) = *self.keys.get(idx)?;
        Some((self.uses.get(u32_idx(start)..u32_idx(start.checked_add(len)?))?, has_drop))
    }
}

// A field walk accumulates drop facts. A layout-only call argument must instead
// keep the parameters of any dropping ADT concrete. Checked bodies walk drop
// separately, and only the body's type table can contribute direct call edges.
enum UsageTarget<'s, 'a> {
    Fields {
        out: &'s mut [AdtParamUse],
        graph: Option<&'s AdtGraphView<'s>>,
        has_drop: &'s mut bool,
    },
    Params {
        out: &'s mut [ParamUse],
        layout: ParamUse,
        concrete: ParamUse,
        source: UsageSource<'s, 'a>,
    },
}

enum UsageSource<'s, 'a> {
    Argument,
    Signature,
    Body(&'s mut Covariant<'a, CapVec<CallEdge>>),
}

fn field_pointer_ctx(node: PNode) -> WalkCtx {
    // Composite pointees embed T by value. Making T an unsized Foreign would
    // invalidate &[T], &[T; N] and &(u32, T), even without a dereference.
    if matches!(node, PNode::Param(_) | PNode::Adt(..)) {
        WalkCtx::BehindThinPtr
    } else {
        WalkCtx::ByValue
    }
}

fn walk_usage(
    root: PTy,
    root_ctx: WalkCtx,
    tys: PTys<'_>,
    facts: &dyn AnalysisFacts,
    mut target: UsageTarget<'_, '_>,
    stack: &mut CapVec<(PTy, WalkCtx, bool)>,
) -> Result<(), PolyError> using alloc: Alloc<'_> {
    let fields = matches!(target, UsageTarget::Fields { .. });
    let argument = matches!(target, UsageTarget::Params { source: UsageSource::Argument, .. });
    let checked = !fields && !argument;
    stack.clear();
    stack.push((root, root_ctx, !checked && root_ctx == WalkCtx::ByValue));
    let mut visited: usize = 0;
    while let Some((ty, ctx, check_drop)) = stack.pop() {
        visited += 1;
        if visited > MAX_TYPE_WALK_NODES {
            return Err(PolyError::TypeWalkCap { cap: MAX_TYPE_WALK_NODES });
        }
        let node = tys.node(ty).map_err(|_| PolyError::Ty(ty))?;
        match node {
            PNode::Bool
            | PNode::Char
            | PNode::Int(_)
            | PNode::Uint(_)
            | PNode::Float(_)
            | PNode::Str
            | PNode::Never
            | PNode::Foreign(_) => {}
            PNode::Param(index) | PNode::ConstParam(index) => {
                let constant = matches!(node, PNode::ConstParam(_));
                match &mut target {
                    UsageTarget::Fields { out, .. } => {
                        let Some(slot) = out.get_mut(u32_idx(index)) else {
                            let param_count = u32::try_from(out.len()).map_err(|_| PolyError::TableFull)?;
                            return Err(PolyError::ParamOutOfRange { index, param_count });
                        };
                        if !constant || ctx != WalkCtx::Phantom {
                            slot.join_assign(if constant { AdtParamUse::Concrete } else { ctx.to_adt_use() });
                        }
                    }
                    UsageTarget::Params { out, layout, concrete, .. } => {
                        if constant && ctx == WalkCtx::Phantom {
                            continue;
                        }
                        let Some(slot) = out.get_mut(u32_idx(index)) else {
                            let param_count = u32::try_from(out.len()).map_err(|_| PolyError::TableFull)?;
                            return Err(PolyError::ParamOutOfRange { index, param_count });
                        };
                        *slot |= if constant { ParamUse::CONST_PARAM } else { ctx.to_param_use(*layout, *concrete) };
                    }
                }
            }
            PNode::Ref(_, inner) | PNode::OutRef(inner) | PNode::Ptr(_, inner) => {
                let inner_node = tys.node(inner).map_err(|_| PolyError::Ty(inner))?;
                let next_ctx = match ctx {
                    WalkCtx::Phantom => WalkCtx::Phantom,
                    WalkCtx::Concrete => WalkCtx::Concrete,
                    WalkCtx::BehindThinPtr | WalkCtx::ByValue if fields => field_pointer_ctx(inner_node),
                    WalkCtx::BehindThinPtr | WalkCtx::ByValue => WalkCtx::BehindThinPtr,
                };
                if let PNode::Slice(elem) = inner_node {
                    stack.push((elem, next_ctx, false));
                } else {
                    stack.push((inner, next_ctx, false));
                }
            }
            PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) => {
                let items = tys.list(l).map_err(|_| PolyError::TyList(l))?;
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
                let items = tys.list(ranges).map_err(|_| PolyError::TyList(ranges))?;
                for &r in items {
                    stack.push((r, WalkCtx::Concrete, false));
                }
            }
            PNode::ConstValue { ty: cty, .. } => {
                let c_ctx = if ctx == WalkCtx::Phantom { WalkCtx::Phantom } else { WalkCtx::Concrete };
                stack.push((cty, c_ctx, false));
            }
            PNode::FnPtr(l, header) => {
                let items = tys.list(l).map_err(|_| PolyError::TyList(l))?;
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
                let args = tys.list(l).map_err(|_| PolyError::TyList(l))?;
                let uniform = if ctx == WalkCtx::Phantom || (!fields && ctx == WalkCtx::Concrete) {
                    ctx
                } else if facts.phantom_data() == Some(k) {
                    WalkCtx::Phantom
                } else if fields && facts.manually_drop() == Some(k) {
                    ctx
                } else if facts.non_null() == Some(k) {
                    if fields {
                        for &arg in args {
                            let node = tys.node(arg).map_err(|_| PolyError::Ty(arg))?;
                            stack.push((arg, field_pointer_ctx(node), false));
                        }
                        continue;
                    }
                    WalkCtx::BehindThinPtr
                } else if argument && facts.manually_drop() == Some(k) {
                    ctx
                } else {
                    let summary = match &target {
                        UsageTarget::Fields { graph: Some(g), .. } => g.get(k).or_else(|| facts.adt_summary(k)),
                        UsageTarget::Fields { graph: None, .. } | UsageTarget::Params { .. } => facts.adt_summary(k),
                    };
                    if let Some((uses, dropping)) = summary {
                        if uses.len() == args.len()
                            && !(argument && check_drop && dropping)
                        {
                            if check_drop && dropping {
                                if let UsageTarget::Fields { has_drop, .. } = &mut target {
                                    **has_drop = true;
                                }
                            }
                            for (&arg, &pu) in args.iter().zip(uses.iter()) {
                                let child_drop = check_drop && (pu == AdtParamUse::ByValue
                                    || (fields && pu == AdtParamUse::Concrete));
                                stack.push((arg, combine_adt_ctx(ctx, pu), child_drop));
                            }
                            continue;
                        }
                    }
                    if let UsageTarget::Fields { has_drop, .. } = &mut target {
                        **has_drop |= check_drop;
                    }
                    WalkCtx::Concrete
                };
                for &arg in args {
                    stack.push((arg, uniform, false));
                }
            }
            PNode::FnDef(k, l) => {
                let items = tys.list(l).map_err(|_| PolyError::TyList(l))?;
                let child_ctx = if !checked {
                    WalkCtx::Concrete
                } else if matches!(ctx, WalkCtx::Phantom | WalkCtx::Concrete) {
                    ctx
                } else if let Some(which) = facts.intrinsic_which(k) {
                    match IntrinsicClass::of(which) {
                        IntrinsicClass::NoTypeDependence => WalkCtx::Phantom,
                        IntrinsicClass::OpaquePtr => WalkCtx::BehindThinPtr,
                        IntrinsicClass::LayoutOnly => WalkCtx::ByValue,
                        IntrinsicClass::Reflection | IntrinsicClass::ValueOp | IntrinsicClass::UnsizedMeta => WalkCtx::Concrete,
                    }
                } else {
                    if !facts.is_trait_method(k) && !items.is_empty() {
                        if let UsageTarget::Params { source: UsageSource::Body(edges), .. } = &mut target {
                            append_edge(edges, k, l, false);
                            continue;
                        }
                    }
                    WalkCtx::Concrete
                };
                for &child in items {
                    stack.push((child, child_ctx, false));
                }
            }
            PNode::Alias { args: l, .. }
            | PNode::Opaque(_, l)
            | PNode::Closure { args: l, .. }
            | PNode::Coroutine { args: l, .. }
            | PNode::Dynamic(l)
            | PNode::ExTrait(_, l) => {
                // These types can hide their drop glue behind normalization or captures.
                if let UsageTarget::Fields { has_drop, .. } = &mut target {
                    **has_drop |= check_drop && !matches!(node, PNode::ExTrait(..));
                }
                let items = tys.list(l).map_err(|_| PolyError::TyList(l))?;
                for &child in items {
                    stack.push((child, WalkCtx::Concrete, false));
                }
            }
            PNode::ExProj { args, term, .. } => {
                let items = tys.list(args).map_err(|_| PolyError::TyList(args))?;
                for &child in items {
                    stack.push((child, WalkCtx::Concrete, false));
                }
                stack.push((term, WalkCtx::Concrete, false));
            }
            PNode::Future(_, a, b) => {
                if let UsageTarget::Fields { has_drop, .. } = &mut target {
                    **has_drop |= check_drop;
                }
                stack.push((a, WalkCtx::Concrete, false));
                stack.push((b, WalkCtx::Concrete, false));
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
            | Which::BlazeFnCodeHash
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
// Function parameter usage and call graph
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
    pub local_use: Covariant<'a, CapVec<ParamUse>>,
    /// Direct function-item calls, reified fn items, and custom `Drop` impl calls.
    pub call_edges: Covariant<'a, CapVec<CallEdge>>,
    /// Flat arena of callee generic argument [`PTy`]s (indexed by [`CallEdge::args_start`] and
    /// [`CallEdge::args_len`]).
    pub edge_args: Covariant<'a, CapVec<PTy>>,
}

impl<'a> FnAnalysis<'a> {
    /// Generic arguments passed on `edge`, empty for an invalid range.
    #[inline]
    pub fn edge_arg_slice(&self, edge: &CallEdge) -> &[PTy] {
        let start = u32_idx(edge.args_start);
        let end = start.saturating_add(u32_idx(edge.args_len));
        self.edge_args.as_slice().get(start..end).unwrap_or_default()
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
    /// Final [`ParamUse`] slice for function `fn_idx` (same index as the input analyses).
    /// Returns an empty slice for an unknown function index.
    #[inline]
    pub fn get_index(&self, fn_idx: usize) -> &[ParamUse] {
        self.by_order.as_slice().get(fn_idx).and_then(|&(start, len)| {
            self.usage.as_slice().get(u32_idx(start)..u32_idx(start.checked_add(len)?))
        }).unwrap_or_default()
    }

    /// Final [`ParamUse`] slice for function `item` in `O(log N)`.
    #[inline]
    pub fn get(&self, item: ItemKey) -> Option<&[ParamUse]> {
        let pos = self.index.binary_search_by_key(&item, |row| row.0).ok()?;
        let (_, start, len) = *self.index.as_slice().get(pos)?;
        self.usage.as_slice().get(u32_idx(start)..u32_idx(start.checked_add(len)?))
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
    let mut total_params: u32 = 0;
    for a in analyses {
        let len = u32::try_from(a.local_use.len()).map_err(|_| PolyError::TableFull)?;
        total_params = total_params.checked_add(len).ok_or(PolyError::TableFull)?;
    }
    with alloc = alloc {
        let mut usage = Covariant::new(
            CapVec::try_with_capacity(u32_idx(total_params)).map_err(|_| PolyError::TableFull)?,
            alloc,
        );
        let mut by_order = Covariant::new(CapVec::with_capacity(analyses.len()), alloc);
        let mut index = Covariant::new(CapVec::with_capacity(analyses.len()), alloc);

        for a in analyses {
            let start = u32::try_from(usage.len()).map_err(|_| PolyError::TableFull)?;
            let len = u32::try_from(a.local_use.len()).map_err(|_| PolyError::TableFull)?;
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
                let (c_start, c_len) = *by_order.as_slice().get(caller_idx).ok_or(PolyError::TableFull)?;
                let c_start = u32_idx(c_start);
                let c_len = u32_idx(c_len);
                next_caller.clear();
                next_caller.extend_from_slice(usage.as_slice().get(c_start..c_start + c_len).ok_or(PolyError::TableFull)?);
                let caller_tys = tys_of(caller_idx);

                for edge in caller.call_edges.iter() {
                    let edge_args = caller.edge_arg_slice(edge);
                    if edge_args.len() != u32_idx(edge.args_len) {
                        return Err(PolyError::ArgCountMismatch { expected: u32_idx(edge.args_len), got: edge_args.len() });
                    }
                    let callee_slice = index
                        .binary_search_by_key(&edge.callee, |row| row.0)
                        .ok()
                        .and_then(|pos| {
                            let (_, s, l) = *index.as_slice().get(pos)?;
                            usage.as_slice().get(u32_idx(s)..u32_idx(s.checked_add(l)?))
                        });

                    // Missing and arity-mismatched callees both force every argument concrete.
                    let known = callee_slice.filter(|uses| uses.len() == edge_args.len());
                    for (i, &arg) in edge_args.iter().enumerate() {
                        let flags = known.and_then(|uses| uses.get(i)).copied().unwrap_or(ParamUse::UNANALYZED_CALLEE);
                        let unknown = ParamUse::UNANALYZED_CALLEE;
                        let (ctx, layout, concrete) = match flags.level() {
                            CanonLevel::Unused => continue,
                            CanonLevel::OpaquePtr => (WalkCtx::BehindThinPtr, ParamUse::OPAQUE_PTR, unknown),
                            CanonLevel::LayoutOnly => {
                                let bits = ParamUse::from_bits(flags.bits() & ParamUse::LAYOUT_MASK.bits());
                                (WalkCtx::ByValue, if bits.is_empty() { ParamUse::BY_VALUE } else { bits }, unknown)
                            }
                            CanonLevel::WitnessRef | CanonLevel::WitnessByVal | CanonLevel::Concrete => {
                                let bits = ParamUse::from_bits(flags.bits() & ParamUse::CONCRETE_MASK.bits());
                                (WalkCtx::Concrete, ParamUse::BY_VALUE, if bits.is_empty() { unknown } else { bits })
                            }
                        };
                        let target = UsageTarget::Params {
                            out: &mut next_caller, layout, concrete, source: UsageSource::Argument,
                        };
                        walk_usage(arg, ctx, caller_tys, facts, target, &mut stack)?;
                    }
                }

                let slots = usage.as_mut_slice().get_mut(c_start..c_start + c_len).ok_or(PolyError::TableFull)?;
                for (slot, &next) in slots.iter_mut().zip(next_caller.iter()) {
                    if slot.join_assign(next) {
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


// ---------------------------------------------------------------------------
// Deterministic Canonical Encoding, Symbol Derivation & Ground Representatives
// ---------------------------------------------------------------------------

/// Appends the canonical, machine-independent, table-index-independent byte representation of
/// `(item, canon)` to `out` (Rule 21, Rule 25).
///
/// Any [`CanonTy::Concrete`]`(pty)` arguments are encoded in a single shared post-order forest
/// over `ground` (matching `symbols.rs` form 2: linear in distinct type nodes, zero dependence on
/// `PTy(u32)` table indices).
/// `WriteBuffer` grows `out` with its own allocator. Only the forest traversal uses `scratch`.
pub fn encode_canonical_instance(
    item: ItemKey,
    canon: &[CanonTy],
    ground: PTys<'_>,
    scratch: Alloc<'_>,
    out: &mut Covariant<'_, CapVec<u8>>,
) -> Result<(), PolyError> {
    with alloc = scratch {
        encode_canonical_instance_in(item, canon, ground, out)
    }
}

fn encode_canonical_instance_in(
    item: ItemKey,
    canon: &[CanonTy],
    ground: PTys<'_>,
    out: &mut Covariant<'_, CapVec<u8>>,
) -> Result<(), PolyError> using alloc: Alloc<'_> {
    use blaze_format::WriteBuffer;
    out.extend_from_slice(&item.0.to_le_bytes());
    encode_canonical_args_in(canon, ground, out)
}

fn encode_canonical_args_in(
    canon: &[CanonTy],
    ground: PTys<'_>,
    out: &mut Covariant<'_, CapVec<u8>>,
) -> Result<(), PolyError> using alloc: Alloc<'_> {
    use blaze_format::WriteBuffer;
    let count = u32::try_from(canon.len()).map_err(|_| PolyError::TableFull)?;
    out.extend_from_slice(&count.to_le_bytes());

    // Collect concrete PTys in argument order to share one forest across all concrete args.
    let mut concrete_tys = Covariant::new(CapVec::<PTy>::new(), alloc);
    for &ct in canon {
        match ct {
            CanonTy::Unused => out.extend_from_slice(&[0]),
            CanonTy::OpaqueThin => out.extend_from_slice(&[1]),
            CanonTy::Layout(shape) => {
                out.extend_from_slice(&[2]);
                out.extend_from_slice(&shape.size.to_le_bytes());
                out.extend_from_slice(&shape.align.to_le_bytes());
                out.extend_from_slice(&[shape.abi.wire_byte()]);
                out.extend_from_slice(&[u8::from(shape.uninhabited)]);
                match shape.niche {
                    None => out.extend_from_slice(&[0]),
                    Some(n) => {
                        out.extend_from_slice(&[1]);
                        out.extend_from_slice(&n.offset.to_le_bytes());
                        out.extend_from_slice(&[n.scalar_bytes]);
                        out.extend_from_slice(&n.valid_start.to_le_bytes());
                        out.extend_from_slice(&n.valid_end.to_le_bytes());
                    }
                }
            }
            CanonTy::Concrete(pty) => {
                out.extend_from_slice(&[3]);
                let idx = u32::try_from(concrete_tys.len()).map_err(|_| PolyError::TableFull)?;
                out.extend_from_slice(&idx.to_le_bytes());
                concrete_tys.push(pty);
            }
        }
    }

    if !concrete_tys.is_empty() {
        encode_ground_forest(concrete_tys.as_slice(), ground, out)?;
    }
    Ok(())
}

/// Item-independent identity of canonical arguments. Concrete arguments use their full
/// structural forest, never their local `PTy` indices; layouts include ABI and every niche bit.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct PolyShapeKey(pub ContentId);

impl PolyShapeKey {
    pub fn from_canon(canon: &[CanonTy], ground: PTys<'_>, scratch: Alloc<'_>) -> Result<Self, PolyError> {
        with alloc = scratch {
            let mut bytes = Covariant::new(CapVec::new(), alloc);
            encode_canonical_args_in(canon, ground, &mut bytes)?;
            Ok(Self::from_encoded_args(bytes.as_slice()))
        }
    }

    fn from_encoded_args(bytes: &[u8]) -> Self {
        Self(ContentId::of(POLY_SHAPE_DOMAIN, bytes))
    }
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
        encode_canonical_instance_in(item, canon, ground, &mut bytes)?;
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
            encode_ground_forest(arg_slice, ground, &mut bytes)?;
        }
        h.update(&blaze_own::Int::widen_to::<u64>(bytes.len()).to_le_bytes()).update(bytes.as_slice());
        let count = u32::try_from(bounds.len()).map_err(|_| PolyError::TableFull)?;
        h.update(&count.to_le_bytes());
        for b in bounds {
            h.update(&b.param_index.to_le_bytes());
            h.update(&b.principal.0.to_le_bytes());
            let b_args = ground
                .list(b.args)
                .map_err(|_| PolyError::NotGround { what: "witness bound args past ground table" })?;
            bytes.clear();
            if !b_args.is_empty() {
                encode_ground_forest(b_args, ground, &mut bytes)?;
            }
            h.update(&blaze_own::Int::widen_to::<u64>(bytes.len()).to_le_bytes()).update(bytes.as_slice());
        }
        Ok(Symbol(h.finish().0))
    }
}

/// Computes a deterministic [`ContentId`] digest of a function's [`ParamUse`] summary.
pub fn usage_digest(item: ItemKey, usage: &[ParamUse]) -> ContentId {
    let mut h = Hasher::new("blaze-ladder poly-canon param-use 1");
    h.update(&item.0.to_le_bytes());
    // Preserve existing digests for representable counts, including u32::MAX.
    match u32::try_from(usage.len()) {
        Ok(count) => h.update(&count.to_le_bytes()),
        Err(_) => h.update(&blaze_own::Int::widen_to::<u64>(usage.len()).to_le_bytes()),
    };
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
///   - wide slice pointers -> `*const [u8]` (no niche) or `&[()]` (non-null niche)
///   - plain `Indirect` byte-bags with align in `{1, 2, 4, 8, 16}` -> `[u8/u16/u32/u64/u128; N]`
///   - exotic shapes (align > 16, interior niches at offset > 0, `WideDyn`) -> `Ok(None)`
/// - `Concrete(ty)` -> `Ok(Some(ty))`
pub fn canonical_representative_pty(
    ct: CanonTy,
    ground: &mut PortableTys<'_>,
) -> Result<Option<PTy>, PolyError> {
    let full = |_| PolyError::TableFull;
    let unit = PNode::Tuple(List::EMPTY);
    let node = match ct {
        CanonTy::Concrete(ty) => return Ok(Some(ty)),
        CanonTy::Unused => unit,
        CanonTy::OpaqueThin => PNode::Foreign(OPAQUE_THIN_FOREIGN_KEY),
        CanonTy::Layout(shape) if shape == LayoutShape::NEVER => PNode::Never,
        CanonTy::Layout(shape) if shape.uninhabited => return Ok(None),
        CanonTy::Layout(shape) => match (shape.abi, shape.size, shape.align, shape.niche) {
            (AbiClass::Zst, 0, 1, None) => unit,
            (AbiClass::Int8Zext, 1, 1, None) => PNode::Uint(UintTy::U8),
            (AbiClass::Int8Zext, 1, 1, Some(n)) if n == NicheShape::BOOL => PNode::Bool,
            (AbiClass::Int8Sext, 1, 1, None) => PNode::Int(IntTy::I8),
            (AbiClass::Int16Zext, 2, 2, None) => PNode::Uint(UintTy::U16),
            (AbiClass::Int16Sext, 2, 2, None) => PNode::Int(IntTy::I16),
            (AbiClass::Int32, 4, 4, None) => PNode::Uint(UintTy::U32),
            (AbiClass::Int32, 4, 4, Some(n)) if n == NicheShape::CHAR => PNode::Char,
            (AbiClass::Int64, 8, 8, None) => PNode::Uint(UintTy::U64),
            (AbiClass::Int128, 16, 16, None) => PNode::Uint(UintTy::U128),
            (AbiClass::Float16, 2, 2, None) => PNode::Float(FloatTy::F16),
            (AbiClass::Float32, 4, 4, None) => PNode::Float(FloatTy::F32),
            (AbiClass::Float64, 8, 8, None) => PNode::Float(FloatTy::F64),
            (AbiClass::Float128, 16, 16, None) => PNode::Float(FloatTy::F128),
            (AbiClass::Ptr64, 8, 8, None) => PNode::Ptr(Mutbl::Not, ground.intern(unit).map_err(full)?),
            (AbiClass::Ptr64, 8, 8, Some(n)) if n == NicheShape::NON_NULL_PTR => {
                PNode::Ref(Mutbl::Not, ground.intern(unit).map_err(full)?)
            }
            (AbiClass::WideSlice, 16, 8, None) => {
                let byte = ground.intern(PNode::Uint(UintTy::U8)).map_err(full)?;
                PNode::Ptr(Mutbl::Not, ground.intern(PNode::Slice(byte)).map_err(full)?)
            }
            (AbiClass::WideSlice, 16, 8, Some(n)) if n == NicheShape::NON_NULL_PTR => {
                // &[()] emits only NONNULL, avoiding NOALIAS | READONLY for &mut [T] or &[UnsafeCell<T>].
                let elem = ground.intern(unit).map_err(full)?;
                PNode::Ref(Mutbl::Not, ground.intern(PNode::Slice(elem)).map_err(full)?)
            }
            (AbiClass::Indirect, size, align, None) => {
                let width = match align {
                    1 => UintTy::U8,
                    2 => UintTy::U16,
                    4 => UintTy::U32,
                    8 => UintTy::U64,
                    16 => UintTy::U128,
                    _ => return Ok(None),
                };
                if size % align != 0 {
                    return Ok(None);
                }
                let elem = ground.intern(PNode::Uint(width)).map_err(full)?;
                let usize_ty = ground.intern(PNode::Uint(UintTy::Usize)).map_err(full)?;
                let count = ground.intern(PNode::ConstValue { ty: usize_ty, bits: u128::from(size / align) }).map_err(full)?;
                PNode::Array(elem, count)
            }
            (AbiClass::Zst | AbiClass::Int8Zext | AbiClass::Int8Sext | AbiClass::Int16Zext
            | AbiClass::Int16Sext | AbiClass::Int32 | AbiClass::Int64 | AbiClass::Int128
            | AbiClass::Float16 | AbiClass::Float32 | AbiClass::Float64 | AbiClass::Float128
            | AbiClass::Ptr64 | AbiClass::WideSlice | AbiClass::WideDyn | AbiClass::Indirect, ..) => return Ok(None),
        },
    };
    ground.intern(node).map(Some).map_err(full)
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
) -> Result<Option<(Covariant<'a, CapVec<CanonTy>>, List)>, PolyError> {
    check_arg_count(usage, args.len())?;
    // Skip both buffers if no type argument can change.
    if !usage.iter().zip(args).any(|(&u, &arg)| {
        arg.kind == ParamKind::Type && canonical_arg(u, arg, NoPlant).is_canonicalized()
    }) {
        return Ok(None);
    }
    let instance = ground_args(usage, args, ground, scratch, alloc, NoPlant)?;
    if !instance.rep_changed {
        return Ok(None);
    }
    let rep_list = ground.intern_list(instance.reps.as_slice()).map_err(|_| PolyError::TableFull)?;
    Ok(Some((instance.canon, rep_list)))
}

/// Ground the arguments in one pass. Only the symbol path needs an interned
/// list when the concrete arguments already equal their representatives.
struct GroundArgs<'a, 's> {
    canon: Covariant<'a, CapVec<CanonTy>>,
    reps: Covariant<'s, CapVec<PTy>>,
    is_canonicalized: bool,
    lir_signature_invariant: bool,
    rep_changed: bool,
}

fn ground_args<'a, 's>(
    usage: &[ParamUse],
    args: &[ArgInfo],
    ground: &mut PortableTys<'_>,
    scratch: Alloc<'s>,
    alloc: Alloc<'a>,
    plant: impl Planted<PolyGuardPlant>,
) -> Result<GroundArgs<'a, 's>, PolyError> {
    check_arg_count(usage, args.len())?;
    let mut canon = Covariant::new(with alloc = alloc { CapVec::with_capacity(args.len()) }, alloc);
    with alloc = scratch {
        let mut reps = Covariant::new(CapVec::with_capacity(args.len()), scratch);
        let mut is_canonicalized = false;
        let mut lir_signature_invariant = true;
        let mut rep_changed = false;
        for (&u, &orig) in usage.iter().zip(args) {
            let (u, orig) = planted_arg(u, orig, plant);
            // A const value must never be replaced with a type, even for Unused.
            let mut ct = match orig.kind {
                ParamKind::Const => CanonTy::Concrete(orig.ty),
                ParamKind::Type => canonical_arg(u, orig, plant),
            };
            let rep = match canonical_representative_pty(ct, ground)? {
                Some(rep) => rep,
                None => {
                    // An exotic layout without a built-in representative stays concrete.
                    ct = CanonTy::Concrete(orig.ty);
                    orig.ty
                }
            };
            if let CanonTy::Layout(shape) = ct {
                lir_signature_invariant &= !matches!(
                    (shape.abi, orig.lir_ptr_scalar),
                    (AbiClass::Int64, true) | (AbiClass::Ptr64, false)
                );
            }
            is_canonicalized |= ct.is_canonicalized();
            rep_changed |= rep != orig.ty;
            reps.push(rep);
            with alloc = canon.get().1 { canon.push(ct) }
        }
        Ok(GroundArgs { canon, reps, is_canonicalized, lir_signature_invariant, rep_changed })
    }
}

/// Complete canonical layout-erased identity for one generic instantiation `(item, args)`
/// produced by [`canonicalize_instance_key`].
#[derive(Debug)]
pub struct CanonicalInstance<'a> {
    /// Effective canonical arguments (exotic unrepresentable layouts and const params stay `Concrete`).
    pub canon: Covariant<'a, CapVec<CanonTy>>,
    /// Deterministic layout-erased canonical [`Symbol`] used as the sharing cache key (Rules 21, 25).
    pub symbol: Symbol,
    /// Item-independent canonical argument identity, including retained concrete arguments.
    pub shape_key: PolyShapeKey,
    /// Ground representative argument list in `ground` (equals the original list if unchanged).
    pub rep_list: List,
    /// `true` iff at least one parameter collapsed to `Unused`, `OpaqueThin`, or `Layout`.
    pub is_canonicalized: bool,
    /// `true` iff every canonicalized parameter preserves exact LIR `Ty` signatures between the
    /// concrete instantiation and its canonical representative (no `LirTy::PTR` <-> `LirTy::I64`
    /// mismatch for AOT/LTO inlining and verification).
    ///
    /// Always `true` for `Unused` and `OpaqueThin`. For integer and pointer layouts,
    /// the original LIR pointer flag must agree with the representative's ABI class.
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
    canonicalize_instance_key_planted(item, usage, args, ground, scratch, alloc, NoPlant)
}

fn canonicalize_instance_key_planted<'a>(
    item: ItemKey,
    usage: &[ParamUse],
    args: &[ArgInfo],
    ground: &mut PortableTys<'_>,
    scratch: Alloc<'_>,
    alloc: Alloc<'a>,
    plant: impl Planted<PolyGuardPlant>,
) -> Result<CanonicalInstance<'a>, PolyError> {
    let GroundArgs { canon: out_canon, reps, is_canonicalized, lir_signature_invariant, rep_changed } =
        ground_args(usage, args, ground, scratch, alloc, plant)?;
    let rep_list = ground.intern_list(reps.as_slice()).map_err(|_| PolyError::TableFull)?;
    let (symbol, shape_key) = with alloc = scratch {
        // Encode the structural forest once for both identities. Only the symbol includes
        // the item prefix; the shape key is shared across items in its own hash domain.
        let mut bytes = Covariant::new(CapVec::new(), alloc);
        encode_canonical_instance_in(item, out_canon.as_slice(), ground.view(), &mut bytes)?;
        let symbol = canonical_symbol_of_bytes(bytes.as_slice());
        let args_at = item.0.to_le_bytes().len();
        let args = bytes.as_slice().get(args_at..).ok_or(PolyError::NotGround {
            what: "canonical instance shorter than its item prefix",
        })?;
        let shape_key = PolyShapeKey::from_encoded_args(args);
        (symbol, shape_key)
    };
    Ok(CanonicalInstance {
        canon: out_canon,
        symbol,
        shape_key,
        rep_list,
        is_canonicalized,
        lir_signature_invariant,
        rep_changed,
    })
}

/// Optimization policy for shape sharing, separate from the backend's tier vocabulary.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum OptTier {
    Cold = 0,
    Baseline = 1,
    Hot = 2,
}

impl OptTier {
    pub(crate) const fn wire_byte(self) -> u8 {
        match self {
            Self::Cold => 0,
            Self::Baseline => 1,
            Self::Hot => 2,
        }
    }

    pub const fn allows_layout_dedup(self) -> bool {
        matches!(self, Self::Cold | Self::Baseline)
    }

    /// Profile-hot code retains concrete specialization.
    pub const fn for_build(tier: blaze_tier::TierName, pgo_hot: bool) -> Self {
        if pgo_hot {
            Self::Hot
        } else if matches!(tier, blaze_tier::TierName::Optimizer) {
            Self::Cold
        } else {
            Self::Baseline
        }
    }
}

/// Why an instance must retain its concrete identity in the witness-free sharing path.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PolyOptOutReason {
    NominalIdentity,
    DistinctDropGlue,
    MonomorphicTraitDispatch,
    AbiOrLayoutIncompatible,
    ValueOrCalleeOpaque,
    HotPgoSpecialization,
    NotGenericOrUnchanged,
}

/// A checked sharing decision. Callers must consume the decision before choosing a code key.
#[must_use]
#[derive(Debug)]
pub enum PolyDedupDecision<'a> {
    Deduplicate {
        item: ItemKey,
        shape_key: PolyShapeKey,
        opt_tier: OptTier,
        canonical: CanonicalInstance<'a>,
    },
    OptOut { reason: PolyOptOutReason },
}

/// Safeguards removed by the causal controls; shipped calls use [`NoPlant`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub enum PolyGuardPlant {
    #[default]
    None,
    IgnoreNominalIdentity,
    IgnoreDropGlue,
    IgnoreTraitDispatch,
    IgnoreAbiAndNiche,
}

impl Plants for PolyGuardPlant {}

// Apply the simulation controls at each read, keeping the production arguments
// borrowed and avoiding a second pair of vectors in the controls.
#[inline]
fn planted_arg(mut u: ParamUse, mut arg: ArgInfo, plant: impl Planted<PolyGuardPlant>) -> (ParamUse, ArgInfo) {
    if plant.has(PolyGuardPlant::IgnoreNominalIdentity) {
        u = ParamUse::from_bits(u.bits() & !ParamUse::REFLECTION.bits());
    }
    if plant.has(PolyGuardPlant::IgnoreTraitDispatch) {
        u = ParamUse::from_bits(u.bits() & !(ParamUse::TRAIT_DISPATCH | ParamUse::WITNESS_REF).bits());
    }
    if plant.has(PolyGuardPlant::IgnoreAbiAndNiche) {
        u = ParamUse::from_bits(u.bits() & !(ParamUse::NON_RUST_ABI | ParamUse::UNSIZED_META).bits());
        if matches!(u.level(), CanonLevel::LayoutOnly | CanonLevel::OpaquePtr) {
            arg.thin_pointee = true;
            if u.is_layout_only() {
                arg.layout = Some(LayoutShape::INT64);
                arg.lir_ptr_scalar = false;
            }
        }
    }
    (u, arg)
}

/// Evaluate witness-free sharing with one explicit allocator for the decision's lifetime.
pub fn evaluate_poly_dedup<'a>(
    item: ItemKey,
    args: &[ArgInfo],
    usage: &[ParamUse],
    ground: &mut PortableTys<'_>,
    scratch: Alloc<'a>,
    opt_tier: OptTier,
) -> Result<PolyDedupDecision<'a>, PolyError> {
    evaluate_poly_dedup_planted(item, args, usage, ground, scratch, opt_tier, NoPlant)
}

/// The same production decision seam with a typed plant supplied by deterministic simulation.
pub fn evaluate_poly_dedup_planted<'a>(
    item: ItemKey,
    args: &[ArgInfo],
    usage: &[ParamUse],
    ground: &mut PortableTys<'_>,
    scratch: Alloc<'a>,
    opt_tier: OptTier,
    plant: impl Planted<PolyGuardPlant>,
) -> Result<PolyDedupDecision<'a>, PolyError> {
    check_arg_count(usage, args.len())?;
    let opt_out = |reason| Ok(PolyDedupDecision::OptOut { reason });
    if !opt_tier.allows_layout_dedup() {
        return opt_out(PolyOptOutReason::HotPgoSpecialization);
    }

    for (&u, &arg) in usage.iter().zip(args) {
        let (u, arg) = planted_arg(u, arg, plant);
        if u.contains(ParamUse::REFLECTION) {
            return opt_out(PolyOptOutReason::NominalIdentity);
        }
        if u.contains(ParamUse::DROP_GLUE) && arg.needs_drop && !plant.has(PolyGuardPlant::IgnoreDropGlue) {
            return opt_out(PolyOptOutReason::DistinctDropGlue);
        }
        if u.intersects(ParamUse::TRAIT_DISPATCH | ParamUse::WITNESS_REF) {
            return opt_out(PolyOptOutReason::MonomorphicTraitDispatch);
        }
        if u.intersects(ParamUse::NON_RUST_ABI | ParamUse::UNSIZED_META) {
            return opt_out(PolyOptOutReason::AbiOrLayoutIncompatible);
        }
        let opaque_ops = ParamUse::VALUE_OP | ParamUse::CONST_PARAM | ParamUse::UNANALYZED_CALLEE;
        let known_bits = (ParamUse::PHANTOM | ParamUse::OPAQUE_PTR | ParamUse::LAYOUT_MASK
            | ParamUse::CONCRETE_MASK | ParamUse::WITNESS_REF | ParamUse::COMPOUND_EMBED).bits();
        if u.intersects(opaque_ops) || u.bits() & !known_bits != 0 {
            return opt_out(PolyOptOutReason::ValueOrCalleeOpaque);
        }
        if arg.kind == ParamKind::Type && matches!(u.level(), CanonLevel::LayoutOnly | CanonLevel::OpaquePtr) {
            if !arg.thin_pointee {
                return opt_out(PolyOptOutReason::AbiOrLayoutIncompatible);
            }
            if u.is_layout_only() && arg.layout.is_none() {
                return opt_out(PolyOptOutReason::AbiOrLayoutIncompatible);
            }
        }
    }

    let canonical = canonicalize_instance_key_planted(
        item, usage, args, ground, scratch, scratch, plant,
    )?;
    if !canonical.lir_signature_invariant {
        return opt_out(PolyOptOutReason::AbiOrLayoutIncompatible);
    }
    // A type with a known layout but no exact representative cannot be silently
    // erased, even when another parameter of this instance could share.
    for ((&ct, &u), &arg) in canonical.canon.iter().zip(usage).zip(args) {
        if let CanonTy::Concrete(_) = ct {
            let (_, arg) = planted_arg(u, arg, plant);
            if arg.kind == ParamKind::Type && arg.layout.is_some() {
                return opt_out(PolyOptOutReason::AbiOrLayoutIncompatible);
            }
        }
    }
    if !canonical.is_canonicalized {
        return opt_out(PolyOptOutReason::NotGenericOrUnchanged);
    }
    Ok(PolyDedupDecision::Deduplicate { item, shape_key: canonical.shape_key, opt_tier, canonical })
}

// Invalidate callers canonicalized by the old spelling-only intrinsic recognizer.
const POLY_TEXT_DOMAIN: &str = "blaze-ladder poly-canon body text sig 7";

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
    verification: Option<parser::VerificationEnabled>,
    scratch: Alloc<'_>,
) -> Result<ContentId, PolyError> {
    let mut h = Hasher::new(POLY_TEXT_DOMAIN);
    h.update(&[super::consts::verification_byte(verification)]);
    h.update(&[abi.to_byte()]);
    h.update(&sig.parent_count.to_le_bytes());
    h.update(&sig.own_count.to_le_bytes());
    h.update(&sig.declared_count.to_le_bytes());
    h.update(&[crate::front2::head_record::fn_mode_byte(sig.fn_mode), u8::from(sig.self_param), sig.header.bits(), u8::from(sig.c_variadic)]);
    let count = u32::try_from(sig.legacy_const_generics.len()).map_err(|_| PolyError::TableFull)?;
    h.update(&count.to_le_bytes());
    for &pos in sig.legacy_const_generics {
        h.update(&pos.to_le_bytes());
    }
    // Digest signature input & output types structurally (table-index-independent, Rule 25).
    with alloc = scratch {
        let mut sig_bytes = Covariant::new(CapVec::new(), alloc);
        encode_sig_types_structural(sig.inputs, sig.output, sig.types, &mut sig_bytes)?;
        h.part(sig_bytes.as_slice());
    }

    h.update(&[u8::from(impl_header.is_some())]);
    if let Some(header) = impl_header {
        hash_tokens(&mut h, header);
    }
    hash_tokens(&mut h, text);
    Ok(h.finish())
}

fn hash_tokens(h: &mut Hasher, text: &str) {
    let lexed = LexedStr::new(Edition::Edition2024, text);
    let mut tokens: u64 = 0;
    for i in 0..lexed.len() {
        if !lexed.kind(i).is_trivia() {
            h.part(lexed.text(i).as_bytes());
            tokens += 1;
        }
    }
    h.update(&tokens.to_le_bytes());
}

/// Maximum non-trivia tokens scanned by [`analyze_witness_free_text`] (Rule 18).
pub const MAX_WITNESS_FREE_TOKENS: usize = 4_096;

#[derive(Clone, Copy, PartialEq, Eq)]
enum SigInputKind {
    Other,
    ThinPtr { param: usize, is_raw: bool },
    Phantom { param: usize },
}

type WitnessTokens<'t> = &'t [(&'t str, SyntaxKind)];

#[derive(Clone, Copy)]
struct WitnessSyntax<'t> {
    toks: WitnessTokens<'t>,
    own_params: &'t [OwnGenericParam<'t>],
    gen_span: Option<(usize, usize)>,
    // A rejected tail still permits the text-only analysis to report concrete inline bounds.
    tail: Option<WitnessTail<'t>>,
}

#[derive(Clone, Copy)]
struct WitnessTail<'t> {
    param_pats: &'t [WitnessParamPat<'t>],
    header_after_params: WitnessTokens<'t>,
    body: WitnessTokens<'t>,
}

enum WitnessSource<'t> {
    Text(&'t str),
    Parsed(WitnessSyntax<'t>),
}

fn witness_tokens<'t>(
    lexed: &'t LexedStr<'_>,
    toks: &mut CapVec<(&'t str, SyntaxKind)>,
    impl_header: bool,
) -> Option<usize> using alloc: Alloc<'_> {
    for i in 0..lexed.len() {
        let kind = lexed.kind(i);
        if !kind.is_trivia() {
            let text = lexed.text(i);
            if toks.len() >= MAX_WITNESS_FREE_TOKENS || (impl_header && text == "{") {
                return None;
            }
            toks.push((text, kind));
        }
    }
    let mut pos = 0;
    while matches!(toks.as_slice().get(pos..), Some([("#", _), ("[", _), ..])) {
        pos = skip_balanced_delim(toks.as_slice(), pos + 1, "[", "]")? + 1;
    }
    Some(pos)
}

fn witness_syntax<'s, 't>(
    lexed: &'t LexedStr<'_>,
    input_count: usize,
    tokens: &'s mut CapVec<(&'t str, SyntaxKind)>,
    params: &'s mut CapVec<OwnGenericParam<'t>>,
    patterns: &'s mut CapVec<WitnessParamPat<'t>>,
) -> Option<WitnessSyntax<'s>> using alloc: Alloc<'_> {
    let mut pos = witness_tokens(lexed, tokens, false)?;
    let toks = tokens.as_slice();
    if toks.len() < 4 || toks.last()?.0 != "}" {
        return None;
    }
    loop {
        match toks.get(pos)?.0 {
            "fn" => break,
            "pub" => {
                pos += 1;
                if toks.get(pos)?.0 == "(" {
                    pos = skip_balanced_delim(toks, pos, "(", ")")? + 1;
                }
            }
            "default" | "const" | "unsafe" => pos += 1,
            "extern" => {
                pos += 1;
                if toks.get(pos)?.1 == SyntaxKind::STRING {
                    pos += 1;
                }
            }
            _ => return None,
        }
    }
    if toks.get(pos + 1)?.1 != SyntaxKind::IDENT {
        return None;
    }
    pos += 2;
    let mut gen_span = None;
    if toks.get(pos)?.0 == "<" {
        let end = parse_own_generic_names(toks, pos, params)?;
        gen_span = Some((pos, end));
        pos = end + 1;
    }
    let tail = witness_tail(toks, pos, input_count, patterns);
    Some(WitnessSyntax { toks, own_params: params.as_slice(), gen_span, tail })
}

fn witness_tail<'s, 't>(
    toks: &'s [(&'t str, SyntaxKind)],
    pos: usize,
    input_count: usize,
    patterns: &'s mut CapVec<WitnessParamPat<'t>>,
) -> Option<WitnessTail<'s>> using alloc: Alloc<'_> {
    if toks.get(pos)?.0 != "(" {
        return None;
    }
    let params_end = skip_balanced_delim(toks, pos, "(", ")")?;
    if !extract_param_patterns(toks.get(pos + 1..params_end)?, patterns) || patterns.len() != input_count {
        return None;
    }
    let body_end = toks.len() - 1;
    let body_start = find_matching_open_brace(toks, body_end)?;
    let header_after_params = toks.get(params_end + 1..body_start)?;
    if header_after_params.iter().any(|(t, _)| *t == "{") {
        return None;
    }
    let body = toks.get(body_start + 1..body_end)?;
    Some(WitnessTail { param_pats: patterns.as_slice(), header_after_params, body })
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
) -> Result<Covariant<'a, CapVec<ParamUse>>, PolyError> {
    witness_text_usage(sig, abi, is_impl_method, WitnessSource::Text(text), phantom_data, scratch, alloc)
}

fn witness_text_usage<'a>(
    sig: &blaze_typeck::FnSig<'_>,
    abi: blaze_build::Abi,
    is_impl_method: bool,
    source: WitnessSource<'_>,
    phantom_data: Option<ItemKey>,
    scratch: Alloc<'_>,
    alloc: Alloc<'a>,
) -> Result<Covariant<'a, CapVec<ParamUse>>, PolyError> {
    let param_count_u32 = sig.parent_count.saturating_add(sig.own_count);
    if param_count_u32 == 0 {
        return Ok(Covariant::new(CapVec::new(), alloc));
    }
    if param_count_u32 > MAX_GENERIC_PARAMS {
        return Err(PolyError::TooManyParams { count: param_count_u32 });
    }
    let param_count = u32_idx(param_count_u32);
    let parent_count = u32_idx(sig.parent_count);
    let own_count = u32_idx(sig.own_count);

    let mut usage = Covariant::new(with alloc = alloc { CapVec::with_capacity(param_count) }, alloc);
    let fill_concrete = |u: &mut Covariant<'a, CapVec<ParamUse>>, flag: ParamUse| {
        u.clear();
        with alloc = alloc { u.resize(param_count, flag) }
    };

    if abi != blaze_build::Abi::Rust || sig.c_variadic || !sig.legacy_const_generics.is_empty() {
        fill_concrete(&mut usage, ParamUse::NON_RUST_ABI);
        return Ok(usage);
    }
    if matches!(source, WitnessSource::Text("")) || own_count == 0 {
        fill_concrete(&mut usage, ParamUse::UNANALYZED_CALLEE);
        return Ok(usage);
    }

    for i in 0..param_count {
        // Parent generic parameter names live on the enclosing `impl<...>` header, not in the
        // method's `item_text`, so keep parent params conservatively concrete.
        let init = if i < parent_count { ParamUse::UNANALYZED_CALLEE } else { ParamUse::NONE };
        with alloc = alloc { usage.push(init) }
    }

    // 1. Walk resolved `FnSig` inputs and output strictly without reading any worker-loaded ADTs.
    let mut walk = WitnessWalk::new(None, phantom_data, scratch, alloc);
    let input_capacity = sig.inputs.len().min(MAX_WITNESS_FREE_TOKENS);
    let mut input_kinds = Covariant::new(with alloc = scratch { CapVec::with_capacity(input_capacity) }, scratch);
    for &in_ty in sig.inputs {
        let node = sig.types.node(in_ty).map_err(|_| PolyError::Ty(in_ty))?;
        let kind = if let Some((param, is_raw)) = thin_param(sig.types, node, param_count)? {
            SigInputKind::ThinPtr { param, is_raw }
        } else {
            let mut input_kind = SigInputKind::Other;
            if let PNode::Adt(k, l) = node {
                if phantom_data == Some(k) {
                    let args = sig.types.list(l).map_err(|_| PolyError::TyList(l))?;
                    if let &[ty] = args {
                        if let PNode::Param(p) = sig.types.node(ty).map_err(|_| PolyError::Ty(ty))? {
                            if u32_idx(p) < param_count {
                                input_kind = SigInputKind::Phantom { param: u32_idx(p) };
                            }
                        }
                    }
                }
            }
            input_kind
        };
        with alloc = scratch {
            input_kinds.push(kind);
            walk.visit(in_ty, sig.types, true, &mut usage)?;
        }
    }
    let output = sig.types.node(sig.output).map_err(|_| PolyError::Ty(sig.output))?;
    let output_thin_ptr = thin_param(sig.types, output, param_count)?;
    // Walk `sig.output` with `allow_phantom = false`: returning `PhantomData<T>` can unify a
    // callee's generic type parameter with `T` via return-type inference without naming `T`.
    with alloc = scratch { walk.visit(sig.output, sig.types, false, &mut usage) }?;

    if !usage.iter().skip(parent_count).any(|u| u.level() != CanonLevel::Concrete) {
        return Ok(usage);
    }

    // Reuse the planner's parse, or parse only when the standalone signature walk needs it.
    let lexed;
    let mut tokens = Covariant::new(CapVec::new(), scratch);
    let mut params = Covariant::new(CapVec::new(), scratch);
    let mut patterns = Covariant::new(CapVec::new(), scratch);
    let WitnessSyntax { toks, own_params, gen_span, tail } = match source {
        WitnessSource::Parsed(parsed) => parsed,
        WitnessSource::Text(text) => {
            lexed = LexedStr::new(Edition::Edition2024, text);
            let Some(parsed) = (with alloc = scratch {
                witness_syntax(&lexed, sig.inputs.len(), &mut tokens, &mut params, &mut patterns)
            }) else {
                fill_concrete(&mut usage, ParamUse::UNANALYZED_CALLEE);
                return Ok(usage);
            };
            parsed
        }
    };
    if own_params.len() != own_count {
        fill_concrete(&mut usage, ParamUse::UNANALYZED_CALLEE);
        return Ok(usage);
    }
    for (slot, param) in usage.iter_mut().skip(parent_count).zip(own_params) {
        if param.name.is_none() {
            *slot |= ParamUse::CONST_PARAM;
        } else if !trivial_generic(param, gen_span, toks, None, None) {
            *slot |= ParamUse::TRAIT_DISPATCH;
        }
    }
    if !usage.iter().skip(parent_count).any(|u| u.level() != CanonLevel::Concrete) {
        return Ok(usage);
    }

    let Some(WitnessTail { param_pats, header_after_params, body }) = tail else {
        fill_concrete(&mut usage, ParamUse::UNANALYZED_CALLEE);
        return Ok(usage);
    };
    for (&in_kind, &pat) in input_kinds.iter().zip(param_pats) {
        if matches!(pat, WitnessParamPat::Complex) {
            match in_kind {
                SigInputKind::ThinPtr { param, .. } | SigInputKind::Phantom { param } => {
                    let slot = usage.get_mut(param).ok_or(PolyError::TableFull)?;
                    *slot |= ParamUse::UNANALYZED_CALLEE;
                }
                SigInputKind::Other => {}
            }
        }
    }

    // Any own type param mentioned in the `where` clause may participate in trait bounds,
    // associated-type projections, or coercion/drop obligations (`I: IntoIterator<Item = P>`,
    // `F: FnOnce() -> C`, `U: Into<T>`, `T: Drop`), so keep it Concrete.
    if let Some(where_toks) = witness_where(header_after_params) {
        for (slot, param) in usage.iter_mut().skip(parent_count).zip(own_params) {
            let Some(t_name) = param.name else {
                continue;
            };
            if !where_clause_trivial_for_param(where_toks, t_name) {
                *slot |= ParamUse::TRAIT_DISPATCH;
            }
        }
        if !usage.iter().skip(parent_count).any(|u| u.level() != CanonLevel::Concrete) {
            return Ok(usage);
        }
    }

    if !witness_body_allowed(body, is_impl_method) {
        fill_concrete(&mut usage, ParamUse::UNANALYZED_CALLEE);
        return Ok(usage);
    }

    // 5a. First pass: verify every type parameter identifier `T_name` in `body` (before checking
    // value-param cast chains so a disqualified `U` is already `Concrete`).
    for ((p, slot), param) in usage.iter_mut().enumerate().skip(parent_count).zip(own_params) {
        let level = slot.level();
        if level == CanonLevel::Concrete {
            continue;
        }
        let Some(t_name) = param.name else {
            *slot |= ParamUse::CONST_PARAM;
            continue;
        };
        // Reject if any value parameter shadows `t_name`.
        if param_pats.iter().any(|pat| matches!(pat, WitnessParamPat::Ident(n) if *n == t_name)) {
            *slot |= ParamUse::UNANALYZED_CALLEE;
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
            if !is_param_cast(body, j) {
                ok = false;
                break;
            }
            let next_tok = body.get(j + 1).map(|(t, _)| *t);
            let valid_after = match next_tok {
                Some("as") => true,
                None => output_thin_ptr == Some((p, true)),
                Some(";") => {
                    (body.first().map(|(t, _)| *t) == Some("return")
                        && j + 2 == body.len()
                        && output_thin_ptr == Some((p, true)))
                        || is_let_discard_prefix(body, j)
                }
                Some(_) => false,
            };
            if !valid_after {
                ok = false;
                break;
            }
        }
        if !ok {
            *slot |= ParamUse::UNANALYZED_CALLEE;
        }
    }

    // 5b. Second pass: verify every value parameter bound to each remaining candidate `p`.
    for p in parent_count..param_count {
        let level = usage.as_slice().get(p).ok_or(PolyError::TableFull)?.level();
        if level == CanonLevel::Concrete {
            continue;
        }
        let mut ok = true;
        for (&in_kind, &pat) in input_kinds.iter().zip(param_pats) {
            let (bound_p, is_phantom, is_raw) = match in_kind {
                SigInputKind::ThinPtr { param, is_raw } => (param, false, is_raw),
                SigInputKind::Phantom { param } => (param, true, false),
                SigInputKind::Other => continue,
            };
            if bound_p != p {
                continue;
            }
            let pname = match pat {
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
                let prev = idx.checked_sub(1).and_then(|i| body.get(i)).map(|t| t.0);
                if prev == Some(".")
                    || (prev == Some(":") && idx.checked_sub(2).and_then(|i| body.get(i)).map(|t| t.0) == Some(":"))
                {
                    continue;
                }
                if matches!(
                    prev,
                    Some("*" | "&" | "mut" | "ref" | "!" | "-" | "let" | "const" | "static" | "fn" | "as")
                ) {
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
                    own_params,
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
        if !ok {
            if let Some(slot) = usage.get_mut(p) {
                *slot |= ParamUse::UNANALYZED_CALLEE;
            }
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
        usage: Covariant<'a, CapVec<ParamUse>>,
        /// Generic ADT `ItemKey`s whose `AdtParamUse` informed `usage` (so callers log
        /// `ReadKind::Adt` on canonical rewrite; Rule 21).
        adt_deps: Covariant<'a, CapVec<ItemKey>>,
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
                WitnessFreePlan::Usage {
                    usage: Covariant::new(with alloc = alloc { CapVec::from_slice(usage.as_slice()) }, alloc),
                    adt_deps: Covariant::new(with alloc = alloc { CapVec::from_slice(adt_deps.as_slice()) }, alloc),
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
            usage: Covariant::new(CapVec::new(), alloc),
            adt_deps: Covariant::new(CapVec::new(), alloc),
            can_canon: false,
            shared_witness_eligible: true,
        });
    }
    if param_count_u32 > MAX_GENERIC_PARAMS {
        return Err(PolyError::TooManyParams { count: param_count_u32 });
    }
    let param_count = u32_idx(param_count_u32);
    let parent_count = u32_idx(sig.parent_count);
    let own_count = u32_idx(sig.own_count);

    let concrete_plan = |flag: ParamUse| -> WitnessFreePlan<'a> {
        let mut u = Covariant::new(with alloc = alloc { CapVec::with_capacity(param_count) }, alloc);
        with alloc = alloc { u.resize(param_count, flag) }
        WitnessFreePlan::Usage {
            usage: u,
            adt_deps: Covariant::new(CapVec::new(), alloc),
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

    let lexed = LexedStr::new(Edition::Edition2024, text);
    let mut tokens = Covariant::new(CapVec::new(), scratch);
    let mut params = Covariant::new(with alloc = scratch { CapVec::with_capacity(own_count) }, scratch);
    let input_capacity = sig.inputs.len().min(MAX_WITNESS_FREE_TOKENS);
    let mut patterns = Covariant::new(with alloc = scratch { CapVec::with_capacity(input_capacity) }, scratch);
    let Some(syntax) = (with alloc = scratch {
        witness_syntax(&lexed, sig.inputs.len(), &mut tokens, &mut params, &mut patterns)
    }) else {
        return Ok(concrete_plan(ParamUse::UNANALYZED_CALLEE));
    };
    let WitnessSyntax { toks, own_params, gen_span, tail } = syntax;
    let Some(WitnessTail { param_pats, header_after_params, body }) = tail else {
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
        facts,
        sig,
        is_impl_method,
        parent_params.as_slice(),
        impl_gen_span,
        impl_toks.as_slice(),
        impl_where_toks,
        own_params,
        gen_span,
        toks,
        param_pats,
        header_after_params,
        body,
        alloc,
    )? {
        return Ok(special);
    }

    // 4. Existing free-fn `Unused` / `OpaquePtr` analysis (preserves fast path for `parent_count == 0`).
    let phantom_data = facts.phantom_data();
    if parent_count == 0 {
        let usage = witness_text_usage(sig, abi, is_impl_method, WitnessSource::Parsed(syntax), phantom_data, scratch, alloc)?;
        let has_wf_canon = usage.iter().any(|u| matches!(u.level(), CanonLevel::Unused | CanonLevel::OpaquePtr));
        if has_wf_canon {
            return Ok(WitnessFreePlan::Usage {
                usage,
                adt_deps: Covariant::new(CapVec::new(), alloc),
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
        own_params,
        gen_span,
        toks,
        param_pats,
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
            own_params,
            gen_span,
            toks,
            param_pats,
            header_after_params,
            body,
            scratch,
            alloc,
        )? {
            let can_canon = layout_usage.iter().any(|u| u.level() != CanonLevel::Concrete);
            return Ok(WitnessFreePlan::Usage {
                usage: layout_usage,
                adt_deps: Covariant::new(CapVec::new(), alloc),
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
        {
            if let Some(inner) = body.get(2..body.len() - 1) {
                body = inner;
                continue;
            }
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
    if matches!(toks, [(":", _), (":", _), ..]) {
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
fn match_verified_std_call<'t>(
    facts: &dyn AnalysisFacts,
    toks: &'t [(&'t str, parser::SyntaxKind)],
) -> Option<(&'t str, &'t [(&'t str, parser::SyntaxKind)])> {
    if toks.len() < 3 || toks.last().map(|(t, _)| *t) != Some(")") {
        return None;
    }
    let open = toks.iter().position(|(t, _)| *t == "(")?;
    if skip_balanced_delim(toks, open, "(", ")") != Some(toks.len() - 1) {
        return None;
    }
    if !facts.verified_std_call(toks) {
        return None;
    }
    let ident = path_last_ident(toks.get(..open)?)?;
    Some((ident, toks.get(open + 1..toks.len() - 1)?))
}

/// Strips a leading `#[cfg(...)]? ub_checks::assert_unsafe_precondition!(...);` statement (if
/// present), verifying that the precondition block mentions no reflection/type-identity tokens.
fn strip_leading_ub_precondition<'t>(
    facts: &dyn AnalysisFacts,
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
        Some(_) | None => return None,
    };
    let close = skip_balanced_delim(toks, open, open_ch, close_ch)?;
    if !facts.verified_std_call(toks.get(..=close)?) {
        return None;
    }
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

fn is_param_cast(tokens: WitnessTokens<'_>, j: usize) -> bool {
    matches!(tokens.get(..j), Some([.., ("as", _), ("*", _), ("const" | "mut", _)]))
        && !matches!(tokens.get(j + 1).map(|(t, _)| *t), Some(":" | "<"))
}

fn tokens_are(tokens: WitnessTokens<'_>, expected: &[&str]) -> bool {
    tokens.len() == expected.len() && tokens.iter().zip(expected.iter()).all(|((t, _), word)| t == word)
}

fn witness_where<'t>(header: WitnessTokens<'t>) -> Option<WitnessTokens<'t>> {
    let pos = header.iter().position(|(t, _)| *t == "where")?;
    header.get(pos + 1..)
}

// Only the ADT-aware pass can recognize a whitelisted macro. It also excludes reflection.
fn witness_body_macros(body: WitnessTokens<'_>, reject_self: bool, reject_reflection: bool) -> Option<bool> {
    let mut has_macro = false;
    for (idx, &(t, _)) in body.iter().enumerate() {
        if matches!(t,
            "asm" | "global_asm" | "inline" | "dyn" | "impl" | "trait" | "struct" | "enum" | "union"
            | "fn" | "type" | "static" | "mod" | "use" | "macro_rules" | "async" | "await" | "do"
            | "defer" | "yield" | "offset_of" | "format_args" | "move" | "|"
        ) || (reject_self && t == "Self")
            || (reject_reflection && matches!(t, "TypeId" | "type_id" | "type_name" | "type_name_of_val" | "variant_count"))
            || (t == "const" && body.get(idx + 1).is_some_and(|(n, _)| *n == "{"))
        {
            return None;
        }
        if t == "!" && body.get(idx + 1).is_some_and(|(n, _)| matches!(*n, "(" | "[" | "{")) {
            has_macro = true;
        }
    }
    Some(has_macro)
}

fn witness_body_allowed(body: WitnessTokens<'_>, is_impl_method: bool) -> bool {
    witness_body_macros(body, is_impl_method, false) == Some(false)
}

fn trivial_generic(
    param: &OwnGenericParam<'_>,
    gen_span: Option<(usize, usize)>,
    toks: WitnessTokens<'_>,
    impl_where: Option<WitnessTokens<'_>>,
    fn_where: Option<WitnessTokens<'_>>,
) -> bool {
    let Some(name) = param.name else { return false };
    if let Some((start, end)) = gen_span {
        let Some(suffix) = toks.get(param.decl_idx + 1..param.suffix_end) else { return false };
        if !is_trivial_inline_bounds(suffix)
            || (start + 1..end).any(|i| i != param.decl_idx && toks.get(i).is_some_and(|(t, _)| *t == name))
        {
            return false;
        }
    }
    !impl_where.is_some_and(|wt| !where_clause_trivial_for_param(wt, name))
        && !fn_where.is_some_and(|wt| !where_clause_trivial_for_param(wt, name))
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
            Some(_) | None => {}
        }
        i += 1;
    }
    true
}

#[expect(clippy::too_many_arguments, reason = "pure structural recognizer taking parsed header/body token slices")]
fn match_special_witness_free_plan<'a>(
    facts: &dyn AnalysisFacts,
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
    let parent_count = u32_idx(sig.parent_count);
    let own_count = u32_idx(sig.own_count);
    let param_count = parent_count + own_count;
    let tys = sig.types;
    let inner = strip_unsafe_and_semi(body);
    let match_simple_call = |tokens| match_verified_std_call(facts, tokens);

    let mk_usage = |flags: &[ParamUse], shared_ok: bool| -> WitnessFreePlan<'a> {
        let u = Covariant::new(with alloc = alloc { CapVec::from_slice(flags) }, alloc);
        let can_canon = u.iter().any(|p| p.level() != CanonLevel::Concrete);
        WitnessFreePlan::Usage {
            usage: u,
            adt_deps: Covariant::new(CapVec::new(), alloc),
            can_canon,
            shared_witness_eligible: shared_ok,
        }
    };

    let fn_where = witness_where(header_after_params);
    let trivial_parent = parent_params.len() == 1
        && parent_params.first().is_some_and(|p| trivial_generic(p, impl_gen_span, impl_toks, impl_where_toks, fn_where));
    let trivial_own = own_params.len() == 1
        && own_params.first().is_some_and(|p| trivial_generic(p, gen_span, toks, None, fn_where));

    // Case 0: `impl<T> *const/*mut T` trivial identity casts (`{ self as _ }`, `{ self as usize }`).
    if is_impl_method
        && parent_count == 1
        && own_count <= 1
        && sig.inputs.len() == 1
        && sig.inputs.first().is_some_and(|&ty| is_ptr_to_param(tys, ty, 0))
    {
        if parent_params.is_empty() || trivial_parent {
            let is_cast_out = (own_count == 0 && is_ptr_to_param(tys, sig.output, 0))
                || (own_count == 1
                    && trivial_own
                    && is_ptr_to_param(tys, sig.output, 1));
            if is_cast_out
                && tokens_are(inner, &["self", "as", "_"])
            {
                if param_count == 1 {
                    return Ok(Some(mk_usage(&[ParamUse::OPAQUE_PTR], true)));
                } else {
                    return Ok(Some(mk_usage(&[ParamUse::OPAQUE_PTR, ParamUse::OPAQUE_PTR], true)));
                }
            }
            if own_count == 0
                && is_usize_pty(tys, sig.output)
                && tokens_are(inner, &["self", "as", "usize"])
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
        && trivial_parent
        && sig.inputs.len() == 1
        && sig.inputs.first().is_some_and(|&ty| is_ref_to_slice_param(tys, ty, 0))
    {
        if let Some(t_name) = parent_params.first().and_then(|p| p.name) {
            // `pub const fn len(&self) -> usize { ptr::metadata(self) }`
            if is_usize_pty(tys, sig.output) {
                if let Some(("metadata", args)) = match_simple_call(inner) {
                    if tokens_are(args, &["self"]) {
                        return Ok(Some(WitnessFreePlan::SliceThinElem));
                    }
                }
            }
            // `pub const fn is_empty(&self) -> bool { self.len() == 0 }` (`==` lexes as `=` `=`).
            if matches!(tys.node(sig.output), Ok(PNode::Bool))
                && tokens_are(inner, &["self", ".", "len", "(", ")", "=", "=", "0"])
            {
                return Ok(Some(WitnessFreePlan::SliceThinElem));
            }
            // `pub const fn as_ptr(&self) -> *const T { self as *const [T] as *const T }` (and `_mut`)
            if is_ptr_to_param(tys, sig.output, 0) && is_slice_self_as_ptr(inner, t_name) {
                return Ok(Some(WitnessFreePlan::SliceThinElem));
            }
        }
    }

    if is_impl_method || parent_count != 0 {
        return Ok(None);
    }

    // Case 1: `core::ptr::drop_in_place<T: PointeeSized>(to_drop: *mut T) { unsafe { drop_glue(&mut *to_drop) } }`.
    if own_count == 1
        && sig.inputs.len() == 1
        && sig.inputs.first().is_some_and(|&ty| is_ptr_to_param(tys, ty, 0))
        && is_unit_pty(tys, sig.output)
    {
        if let Some(&WitnessParamPat::Ident(p0)) = param_pats.first() {
            if let Some(("drop_glue", args)) = match_simple_call(inner) {
                if tokens_are(args, &["&", "mut", "*", p0]) {
                    return Ok(Some(WitnessFreePlan::DropInPlaceWrapper));
                }
            }
        }
    }

    // Case 2: `core::ptr::metadata<T: PointeeSized>(ptr: *const T) -> <T as Pointee>::Metadata { ptr_metadata(ptr) }`.
    if own_count == 1
        && sig.inputs.len() == 1
        && sig.inputs.first().is_some_and(|&ty| is_ptr_to_param(tys, ty, 0))
        && matches!(tys.node(sig.output), Ok(PNode::Alias { .. }))
    {
        if let Some(&WitnessParamPat::Ident(p0)) = param_pats.first() {
            if let Some(("ptr_metadata", args)) = match_simple_call(inner) {
                if tokens_are(args, &[p0]) {
                    return Ok(Some(WitnessFreePlan::PtrMetadata));
                }
            }
        }
    }

    // Case 3: `core::ptr::from_raw_parts(_mut)<T: PointeeSized>(data: *const impl Thin, meta: <T as Pointee>::Metadata) -> *const/*mut T`.
    if (own_count == 1 || own_count == 2)
        && sig.inputs.len() == 2
        && sig.inputs.get(1).is_some_and(|&ty| matches!(tys.node(ty), Ok(PNode::Alias { .. })))
        && is_ptr_to_param(tys, sig.output, 0)
    {
        if let &[WitnessParamPat::Ident(p0), WitnessParamPat::Ident(p1), ..] = param_pats {
            if let Some(("aggregate_raw_ptr", args)) = match_simple_call(inner) {
                if tokens_are(args, &[p0, ",", p1]) {
                    let u_param = if own_count == 2 && sig.inputs.first().is_some_and(|&ty| is_ptr_to_param(tys, ty, 1)) {
                        Some(1)
                    } else if own_count == 1 && sig.inputs.first().is_some_and(|&ty| matches!(tys.node(ty), Ok(PNode::Ptr(_, inner_ty)) if is_unit_pty(tys, inner_ty))) {
                        None
                    } else {
                        return Ok(None);
                    };
                    return Ok(Some(WitnessFreePlan::PtrFromRawParts { t_param: 0, u_param }));
                }
            }
        }
    }

    // Case 4: `core::ptr::slice_from_raw_parts(_mut)<T>(data: *const/*mut T, len: usize) -> *const/*mut [T]`.
    if own_count == 1
        && trivial_own
        && sig.inputs.len() == 2
        && sig.inputs.first().is_some_and(|&ty| is_ptr_to_param(tys, ty, 0))
        && sig.inputs.get(1).is_some_and(|&ty| is_usize_pty(tys, ty))
        && is_ptr_to_slice_param(tys, sig.output, 0)
    {
        if let &[WitnessParamPat::Ident(p0), WitnessParamPat::Ident(p1), ..] = param_pats {
            if let Some((callee_tok, args)) = match_simple_call(inner) {
                if super::witness_spellings::classify_witness_callee(callee_tok)
                        == Some(super::witness_spellings::WitnessCalleeSpelling::FromRawParts)
                    && tokens_are(args, &[p0, ",", p1])
                {
                    return Ok(Some(WitnessFreePlan::PtrSliceFromRawParts));
                }
            }
        }
    }

    // Case 5: `core::slice::from_raw_parts(_mut)<'a, T>(data: *const/*mut T, len: usize) -> &'a (mut) [T]`.
    if own_count == 1
        && trivial_own
        && sig.inputs.len() == 2
        && sig.inputs.first().is_some_and(|&ty| is_ptr_to_param(tys, ty, 0))
        && sig.inputs.get(1).is_some_and(|&ty| is_usize_pty(tys, ty))
        && is_ref_to_slice_param(tys, sig.output, 0)
    {
        if let &[WitnessParamPat::Ident(p0), WitnessParamPat::Ident(p1), ..] = param_pats {
            let tail = strip_leading_ub_precondition(facts, inner).unwrap_or(inner);
            let deref_call = if let [("&", _), ("*", _), rest @ ..] = tail {
                Some((false, rest))
            } else if let [("&", _), ("mut", _), ("*", _), rest @ ..] = tail {
                Some((true, rest))
            } else {
                None
            };
            if let Some((is_mut, call_toks)) = deref_call {
                if let Some((callee_tok, args)) = match_simple_call(call_toks) {
                    if matches!(
                            (is_mut, super::witness_spellings::classify_witness_callee(callee_tok)),
                            (false, Some(super::witness_spellings::WitnessCalleeSpelling::SliceFromRawParts))
                                | (true, Some(super::witness_spellings::WitnessCalleeSpelling::SliceFromRawPartsMut))
                        )
                        && tokens_are(args, &[p0, ",", p1])
                    {
                        return Ok(Some(WitnessFreePlan::SliceFromRawParts));
                    }
                }
            }
        }
    }

    // Case 6: `core::ptr::null(_mut)` / `without_provenance(_mut)` / `with_exposed_provenance(_mut)` -> `OpaquePtr`.
    if own_count == 1
        && trivial_own
        && is_ptr_to_param(tys, sig.output, 0)
    {
        // `pub const fn null<T: PointeeSized + Thin>() -> *const T { from_raw_parts(without_provenance::<()>(0), ()) }`
        if sig.inputs.is_empty() {
            if let Some((callee_tok, args)) = match_simple_call(inner) {
                if super::witness_spellings::classify_witness_callee(callee_tok)
                        == Some(super::witness_spellings::WitnessCalleeSpelling::FromRawParts)
                    && args.len() >= 5
                    && !args.iter().any(|(t, _)| Some(*t) == own_params.first().and_then(|p| p.name))
                {
                    return Ok(Some(mk_usage(&[ParamUse::OPAQUE_PTR], true)));
                }
            }
        }
        // `without_provenance(_mut)<T>(addr: usize) -> *const/*mut T { unsafe { mem::transmute(addr) } }`
        if sig.inputs.len() == 1
            && sig.inputs.first().is_some_and(|&ty| is_usize_pty(tys, ty))
        {
            if let Some(&WitnessParamPat::Ident(p0)) = param_pats.first() {
                if let Some(("transmute", args)) = match_simple_call(inner) {
                    if tokens_are(args, &[p0]) {
                        return Ok(Some(mk_usage(&[ParamUse::OPAQUE_PTR], true)));
                    }
                }
                // `with_exposed_provenance(_mut)<T>(addr: usize) -> *const/*mut T { addr as *const T }`
                if let Some(t_name) = own_params.first().and_then(|p| p.name) {
                    if matches!(inner, [(addr, _), ("as", _), ("*", _), ("const" | "mut", _), (ty, _)]
                        if *addr == p0 && *ty == t_name)
                    {
                        return Ok(Some(mk_usage(&[ParamUse::OPAQUE_PTR], true)));
                    }
                }
            }
        }
    }

    // Case 7: `core::mem::drop<T>(_x: T) where T: [const] Destruct {}` (empty body!).
    if own_count == 1
        && own_params.len() == 1
        && sig.inputs.len() == 1
        && sig.inputs.first().is_some_and(|&ty| is_param_pty(tys, ty, 0))
        && is_unit_pty(tys, sig.output)
        && inner.is_empty()
    {
        return Ok(Some(mk_usage(&[ParamUse::BY_VALUE | ParamUse::DROP_GLUE], false)));
    }

    // Case 8: `core::mem::forget<T>(t: T) { let _ = ManuallyDrop::new(t); }`.
    if own_count == 1
        && trivial_own
        && sig.inputs.len() == 1
        && sig.inputs.first().is_some_and(|&ty| is_param_pty(tys, ty, 0))
        && is_unit_pty(tys, sig.output)
    {
        if let Some(&WitnessParamPat::Ident(p0)) = param_pats.first() {
            if tokens_are(inner, &["let", "_", "=", "ManuallyDrop", ":", ":", "new", "(", p0, ")"])
                && inner.get(3..).is_some_and(|call| facts.verified_std_call(call))
            {
                return Ok(Some(mk_usage(&[ParamUse::BY_VALUE | ParamUse::DROP_GLUE], false)));
            }
        }
    }

    // Case 9: `core::mem::size_of<T>() -> usize`, `align_of<T>() -> usize`, `needs_drop<T: ?Sized>() -> bool`.
    if own_count == 1 && trivial_own && sig.inputs.is_empty() {
        let Some(t_name) = own_params.first().and_then(|p| p.name) else { return Ok(None) };
        if is_usize_pty(tys, sig.output) {
            // Unresolved associated constants such as SizedTypeProperties::SIZE cannot prove layout use.
            if is_zero_arg_intrinsic_of_param(facts, inner, &["size_of", "align_of"], t_name) {
                return Ok(Some(mk_usage(&[ParamUse::SIZE_ALIGN], false)));
            }
        }
        if matches!(tys.node(sig.output), Ok(PNode::Bool)) {
            let nd_body = if let [("const", _), ("{", _), block @ .., ("}", _)] = inner {
                if skip_balanced_delim(inner, 1, "{", "}") != Some(inner.len() - 1) {
                    return Ok(None);
                }
                block
            } else {
                inner
            };
            if is_zero_arg_intrinsic_of_param(facts, nd_body, &["needs_drop"], t_name) {
                return Ok(Some(mk_usage(&[ParamUse::DROP_GLUE], false)));
            }
        }
    }

    // Case 10: `core::mem::swap<T>(x: &mut T, y: &mut T)` (`typed_swap_nonoverlapping`).
    if own_count == 1
        && trivial_own
        && sig.inputs.len() == 2
        && sig.inputs.first().is_some_and(|&ty| is_mut_ref_to_param(tys, ty, 0))
        && sig.inputs.get(1).is_some_and(|&ty| is_mut_ref_to_param(tys, ty, 0))
        && is_unit_pty(tys, sig.output)
    {
        if let &[WitnessParamPat::Ident(p0), WitnessParamPat::Ident(p1), ..] = param_pats {
            if let Some(("typed_swap_nonoverlapping", args)) = match_simple_call(inner) {
                if tokens_are(args, &[p0, ",", p1]) {
                    return Ok(Some(mk_usage(&[ParamUse::BY_VALUE | ParamUse::SIZE_ALIGN | ParamUse::DROP_GLUE], false)));
                }
            }
        }
    }

    // Case 11: `core::mem::replace<T>(dest: &mut T, src: T) -> T` (`read_via_copy` + `write_via_move`).
    if own_count == 1
        && trivial_own
        && sig.inputs.len() == 2
        && sig.inputs.first().is_some_and(|&ty| is_mut_ref_to_param(tys, ty, 0))
        && sig.inputs.get(1).is_some_and(|&ty| is_param_pty(tys, ty, 0))
        && is_param_pty(tys, sig.output, 0)
    {
        if let &[WitnessParamPat::Ident(dest), WitnessParamPat::Ident(src), ..] = param_pats {
            if let [("let", _), (binding, _), ("=", _), ..] = inner {
                if inner.len() < 10 { return Ok(None); }
                let matches_replace = || {
                    let mut stmts = inner.splitn(3, |(t, _)| *t == ";");
                    let Some(("read_via_copy", r_args)) = match_simple_call(stmts.next()?.get(3..)?) else { return None };
                    let Some(("write_via_move", w_args)) = match_simple_call(stmts.next()?) else { return None };
                    let &[(tail_ident, _)] = stmts.next()? else { return None };
                    Some(tokens_are(r_args, &[dest]) && tokens_are(w_args, &[dest, ",", src]) && tail_ident == *binding)
                };
                if matches_replace() == Some(true) {
                    return Ok(Some(mk_usage(&[ParamUse::BY_VALUE | ParamUse::SIZE_ALIGN | ParamUse::DROP_GLUE], false)));
                }
            }
        }
    }

    // Case 12: `core::ptr::read<T>(src: *const T) -> T`, `write<T>(dst: *mut T, src: T)`,
    //          `copy_nonoverlapping<T>`, `copy<T>`, `write_bytes<T>`.
    if own_count == 1
        && trivial_own
    {
        let tail = strip_leading_ub_precondition(facts, inner).unwrap_or(inner);
        let tail = strip_unsafe_and_semi(tail);
        if sig.inputs.len() == 1
            && sig.inputs.first().is_some_and(|&ty| is_ptr_to_param(tys, ty, 0))
            && is_param_pty(tys, sig.output, 0)
        {
            if let Some(&WitnessParamPat::Ident(p0)) = param_pats.first() {
                if let Some(("read_via_copy", args)) = match_simple_call(tail) {
                    if tokens_are(args, &[p0]) {
                        return Ok(Some(mk_usage(&[ParamUse::BY_VALUE | ParamUse::SIZE_ALIGN | ParamUse::DROP_GLUE], false)));
                    }
                }
            }
        }
        if sig.inputs.len() == 2
            && sig.inputs.first().is_some_and(|&ty| is_ptr_to_param(tys, ty, 0))
            && sig.inputs.get(1).is_some_and(|&ty| is_param_pty(tys, ty, 0))
            && is_unit_pty(tys, sig.output)
        {
            if let &[WitnessParamPat::Ident(p0), WitnessParamPat::Ident(p1), ..] = param_pats {
                if let Some(("write_via_move", args)) = match_simple_call(tail) {
                    if tokens_are(args, &[p0, ",", p1]) {
                        return Ok(Some(mk_usage(&[ParamUse::BY_VALUE | ParamUse::SIZE_ALIGN | ParamUse::DROP_GLUE], false)));
                    }
                }
            }
        }
        if sig.inputs.len() == 3
            && sig.inputs.first().is_some_and(|&ty| is_ptr_to_param(tys, ty, 0))
            && sig.inputs.get(2).is_some_and(|&ty| is_usize_pty(tys, ty))
            && is_unit_pty(tys, sig.output)
        {
            if let &[WitnessParamPat::Ident(p0), WitnessParamPat::Ident(p1), WitnessParamPat::Ident(p2), ..] = param_pats
            {
                if let Some((callee_tok, args)) = match_simple_call(tail) {
                    if ((super::witness_spellings::classify_witness_callee(callee_tok)
                            == Some(super::witness_spellings::WitnessCalleeSpelling::CopyPtr)
                            && sig.inputs.get(1).is_some_and(|&ty| is_ptr_to_param(tys, ty, 0)))
                            || (super::witness_spellings::classify_witness_callee(callee_tok)
                                == Some(super::witness_spellings::WitnessCalleeSpelling::WriteBytes)
                                && sig.inputs.get(1).is_some_and(|&ty| matches!(tys.node(ty), Ok(PNode::Uint(UintTy::U8))))))
                        && tokens_are(args, &[p0, ",", p1, ",", p2])
                    {
                        return Ok(Some(mk_usage(&[ParamUse::SIZE_ALIGN | ParamUse::DROP_GLUE], false)));
                    }
                }
            }
        }
    }

    Ok(None)
}

/// Checks if `toks` is `<path>::<name>::<<t_name>>()` for one of `allowed_names`.
fn is_zero_arg_intrinsic_of_param(
    facts: &dyn AnalysisFacts,
    toks: &[(&str, parser::SyntaxKind)],
    allowed_names: &[&str],
    t_name: &str,
) -> bool {
    let [prefix @ .., (t0, _), (t1, _), (t2, _), (t3, _), (t4, _), (t5, _), (t6, _)] = toks else {
        return false;
    };
    if *t0 != ":" || *t1 != ":" || *t2 != "<" || *t3 != t_name || *t4 != ">" || *t5 != "(" || *t6 != ")" {
        return false;
    }
    let Some(ident) = path_last_ident(prefix) else {
        return false;
    };
    let path = if let [(":", _), (":", _), rest @ ..] = prefix { rest } else { prefix };
    allowed_names.contains(&ident)
        && (tokens_are(path, &["core", ":", ":", "mem", ":", ":", ident])
            || tokens_are(path, &["core", ":", ":", "intrinsics", ":", ":", ident])
            || tokens_are(path, &["std", ":", ":", "mem", ":", ":", ident]))
        && facts.verified_std_call(toks)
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
) -> Result<Option<Covariant<'a, CapVec<ParamUse>>>, PolyError> {
    let parent_count = u32_idx(sig.parent_count);
    let own_count = u32_idx(sig.own_count);
    let param_count = parent_count + own_count;

    if !witness_body_allowed(body, is_impl_method) {
        return Ok(None);
    }

    let mut usage = Covariant::new(with alloc = alloc { CapVec::with_capacity(param_count.min(4096)) }, alloc);
    for i in 0..param_count {
        with alloc = alloc { usage.push(if i < parent_count { ParamUse::UNANALYZED_CALLEE } else { ParamUse::NONE }) }
    }

    // Index each spelling once, keeping the first matching input for tuple checks.
    // The full body matters for shadowing, but only its stripped tokens are value uses.
    let inner = strip_unsafe_and_semi(body);
    let mut names = Covariant::new(blaze_hash::cap::Map::new(), scratch);
    let mut next_use = Covariant::new(CapVec::new(), scratch);
    with alloc = scratch {
        for (i, &pat) in param_pats.iter().enumerate() {
            if let WitnessParamPat::Ident(name) = pat {
                names.entry(name).or_insert(LayoutName { input: Some(i), first_use: None });
            }
        }
        for &(token, _) in body {
            names.entry(token).or_insert(LayoutName { input: None, first_use: None });
        }
        next_use.resize(inner.len(), None);
        for (idx, (link, &(token, _))) in next_use.iter_mut().zip(inner.iter()).enumerate().rev() {
            if let Some(entry) = names.get_mut(&token) {
                *link = entry.first_use.replace(idx);
            }
        }
    }
    let names = &names.get().0;
    let where_toks = witness_where(header_after_params);
    for (slot, param) in usage.iter_mut().skip(parent_count).zip(own_params.iter()) {
        let Some(name) = param.name else {
            *slot |= ParamUse::CONST_PARAM;
            continue;
        };
        if !trivial_generic(param, gen_span, toks, None, where_toks) {
            *slot |= ParamUse::TRAIT_DISPATCH;
        } else if names.contains_key(&name) {
            *slot |= ParamUse::UNANALYZED_CALLEE;
        }
    }

    // Walk signature inputs and output to see how each own param appears (direct `Param(p)`,
    // `*const/*mut Param(p)`, or tuple of direct `Param(p)`s). Any other appearance stays Concrete.
    let tys = sig.types;
    let mut input_param = Covariant::new(with alloc = scratch { CapVec::with_capacity(sig.inputs.len().min(4096)) }, scratch);
    let mut mark_layout = |ty: PTy, node: PNode, allow_ptr: bool| -> Result<Option<(usize, bool)>, PolyError> {
        let raw = allow_ptr && matches!(node, PNode::Ptr(..));
        let target = if let (true, PNode::Ptr(_, inner)) = (allow_ptr, node) {
            tys.node(inner).map_err(|_| PolyError::Ty(inner))?
        } else {
            node
        };
        if let PNode::Param(p) = target {
            let pi = u32_idx(p);
            if pi >= parent_count {
                if let Some(slot) = usage.get_mut(pi) {
                    *slot |= ParamUse::BY_VALUE | ParamUse::DROP_GLUE;
                    return Ok(Some((pi, raw)));
                }
            }
        }
        mark_all_params_in_ty(ty, tys, ParamUse::UNANALYZED_CALLEE, &mut usage, scratch)?;
        Ok(None)
    };
    for &ty in sig.inputs {
        let kind = mark_layout(ty, tys.node(ty).map_err(|_| PolyError::Ty(ty))?, true)?;
        with alloc = scratch { input_param.push(kind) }
    }
    let output = tys.node(sig.output).map_err(|_| PolyError::Ty(sig.output))?;
    if let PNode::Tuple(l) = output {
        for &ty in tys.list(l).map_err(|_| PolyError::TyList(l))? {
            let _ = mark_layout(ty, tys.node(ty).map_err(|_| PolyError::Ty(ty))?, false)?;
        }
    } else {
        let _ = mark_layout(sig.output, output, false)?;
    }

    let tuple_return = is_direct_tuple_return(inner, names, sig);
    // Inputs already identify their owning generic. Visit only that input's occurrences.
    for (k, &ip) in input_param.iter().enumerate() {
        let Some((p, is_raw_ptr)) = ip else { continue };
        let Some(slot) = usage.get_mut(p) else { return Ok(None) };
        if slot.level() != CanonLevel::LayoutOnly {
            continue;
        }
        let pname = match param_pats.get(k).copied() {
            Some(WitnessParamPat::Wildcard) => continue,
            Some(WitnessParamPat::Ident(n)) => n,
            Some(WitnessParamPat::Complex) | None => {
                *slot |= ParamUse::UNANALYZED_CALLEE;
                continue;
            }
        };
        let Ok(p_u32) = u32::try_from(p) else { continue };
        let mut ok = true;
        let mut saw_any = false;
        let mut at = names.get(&pname).and_then(|entry| entry.first_use);
        while let Some(idx) = at {
            let Some(&next) = next_use.as_slice().get(idx) else { return Ok(None) };
            at = next;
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
                if tuple_return && idx > 0 && idx + 1 < inner.len() {
                    continue;
                }
                // Direct raw-pointer store `{ unsafe { *dst = src; } }` (2 params: `*mut T`, `T` -> `()`).
                if sig.inputs.len() == 2
                    && k == 1
                    && is_unit_pty(tys, sig.output)
                    && sig.inputs.first().is_some_and(|&ty| is_ptr_to_param(tys, ty, p_u32))
                {
                    if let Some(&WitnessParamPat::Ident(dst_name)) = param_pats.first() {
                        if tokens_are(inner, &["*", dst_name, "=", pname]) {
                            continue;
                        }
                    }
                }
            } else {
                // Direct raw-pointer load `{ unsafe { *p } }` (1 param: `*const/*mut T` -> `T`).
                if sig.inputs.len() == 1
                    && k == 0
                    && is_param_pty(tys, sig.output, p_u32)
                    && tokens_are(inner, &["*", pname])
                {
                    continue;
                }
                // Direct raw-pointer store `{ unsafe { *dst = src; } }`.
                if sig.inputs.len() == 2
                    && k == 0
                    && is_unit_pty(tys, sig.output)
                    && sig.inputs.get(1).is_some_and(|&ty| is_param_pty(tys, ty, p_u32))
                {
                    if let Some(&WitnessParamPat::Ident(src_name)) = param_pats.get(1) {
                        if tokens_are(inner, &["*", pname, "=", src_name]) {
                            continue;
                        }
                    }
                }
            }
            ok = false;
            break;
        }
        if !ok || (!saw_any && is_raw_ptr) {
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
    let mut pos = witness_tokens(lexed, impl_toks, true)?;
    let slice = impl_toks.as_slice();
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
            ">" if paren == 0 && bracket == 0 && !matches!(i.checked_sub(1).and_then(|j| slice.get(j)), Some(("-" | "=", _))) => {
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

/// Matches `self as *(const|mut) ([T] | _) as *(const|mut) (T | _)` for `[T]::as_ptr(_mut)`.
fn is_slice_self_as_ptr(inner: &[(&str, parser::SyntaxKind)], t_name: &str) -> bool {
    let [("self", _), ("as", _), ("*", _), ("const" | "mut", _), slice @ ..,
        ("as", _), ("*", _), ("const" | "mut", _), (elem, _)] = inner else {
        return false;
    };
    (*elem == t_name || *elem == "_")
        && (tokens_are(slice, &["_"])
            || tokens_are(slice, &["[", t_name, "]"])
            || tokens_are(slice, &["[", "_", "]"]))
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
) -> Result<Option<(Covariant<'a, CapVec<ParamUse>>, Covariant<'a, CapVec<ItemKey>>)>, PolyError> {
    let parent_count = u32_idx(sig.parent_count);
    let own_count = u32_idx(sig.own_count);
    let param_count = parent_count + own_count;
    if param_count == 0 {
        return Ok(None);
    }

    let inner = strip_unsafe_and_semi(body);

    let Some(has_macro) = witness_body_macros(body, false, true) else {
        return Ok(None);
    };

    // 2. Collect generic parameter names `0..param_count` and validate header bounds.
    let fn_where = witness_where(header_after_params);
    let mut usage = Covariant::new(with alloc = alloc { CapVec::with_capacity(param_count.min(4096)) }, alloc);
    let mut param_names = Covariant::new(with alloc = scratch { CapVec::with_capacity(param_count.min(4096)) }, scratch);
    let mut by_name = Covariant::new(blaze_hash::cap::Map::new(), scratch);
    for p in 0..param_count {
        let (param, span, toks, impl_where) = if p < parent_count {
            (parent_params.get(p), impl_gen_span, impl_toks, impl_where_toks)
        } else {
            (own_params.get(p - parent_count), gen_span, fn_toks, None)
        };
        with alloc = scratch { param_names.push(param.and_then(|param| param.name)) }
        let Some(param) = param else {
            with alloc = alloc { usage.push(ParamUse::UNANALYZED_CALLEE) }
            continue;
        };
        let Some(name) = param.name else {
            with alloc = alloc { usage.push(ParamUse::CONST_PARAM) }
            continue;
        };
        let mut flag = if !trivial_generic(param, span, toks, impl_where, fn_where) {
            ParamUse::TRAIT_DISPATCH
        } else if find_param_index(name, param_pats).is_some() {
            ParamUse::UNANALYZED_CALLEE
        } else {
            ParamUse::NONE
        };
        // Each duplicate marks both itself and the preceding occurrence.
        if let Some(prev) = (with alloc = scratch { by_name.insert(name, p) }) {
            let Some(slot) = usage.get_mut(prev) else { return Ok(None) };
            *slot |= ParamUse::UNANALYZED_CALLEE;
            flag |= ParamUse::UNANALYZED_CALLEE;
        }
        with alloc = alloc { usage.push(flag) }
    }

    // 3. ADT-aware signature walk over `sig.inputs` (`check_drop = true`) and `sig.output` (`false`).
    let mut walk = WitnessWalk::new(Some(facts), None, scratch, alloc);
    let mut input_adts = Covariant::new(with alloc = scratch { CapVec::with_capacity(sig.inputs.len().min(4096)) }, scratch);
    for (k, &in_ty) in sig.inputs.iter().enumerate() {
        let node = sig.types.node(in_ty).map_err(|_| PolyError::Ty(in_ty))?;
        let (target, mutable) = if let PNode::Ref(mutbl, inner) = node {
            (sig.types.node(inner).map_err(|_| PolyError::Ty(inner))?, mutbl == Mutbl::Mut)
        } else {
            (node, false)
        };
        let adt_info = if let PNode::Adt(key, _) = target {
            Some((key, mutable, facts.adt_summary(key).map_or(true, |(_, d)| d)))
        } else {
            None
        };
        with alloc = scratch { input_adts.push(adt_info) }
        if matches!(param_pats.get(k), Some(WitnessParamPat::Complex)) {
            mark_all_params_in_ty(in_ty, sig.types, ParamUse::UNANALYZED_CALLEE, &mut usage, scratch)?;
        } else {
            with alloc = scratch { walk.visit(in_ty, sig.types, true, &mut usage) }?;
        }
    }
    with alloc = scratch { walk.visit(sig.output, sig.types, false, &mut usage) }?;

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
    } else if let Some(p_idx) = match_vec_len_assume_body(facts, inner, param_pats, param_names.as_slice(), sig) {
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

    if let BodyFormMatch::VecLenAssume { param_idx } = form {
        if let Some(slot) = usage.get_mut(param_idx) {
            *slot |= ParamUse::SIZE_ALIGN;
        }
    }

    // Duplicate names and unnamed parameters are already concrete. Look up each token once.
    for (j, &(tok, _)) in inner.iter().enumerate() {
        let Some(&p) = by_name.get().0.get(&tok) else { continue };
        let Some(slot) = usage.get_mut(p) else { return Ok(None) };
        let level = slot.level();
        if level == CanonLevel::Concrete {
            continue;
        }
        let ok = match form {
            BodyFormMatch::TransmutePtr(tp) if tp == p => {
                matches!(inner.get(..j), Some([.., ("*", _), ("mut" | "const", _)]))
                    && inner.get(j + 1).map(|(t, _)| *t) == Some(">")
            }
            BodyFormMatch::VecLenAssume { param_idx } if param_idx == p => {
                inner.get(j + 1..j + 4).is_some_and(|suffix| tokens_are(suffix, &[":", ":", "MAX_SLICE_LEN"]))
            }
            BodyFormMatch::Standard | BodyFormMatch::TransmutePtr(_) | BodyFormMatch::VecLenAssume { .. } => {
                level == CanonLevel::OpaquePtr && is_param_cast(inner, j)
            }
        };
        if !ok {
            *slot |= ParamUse::UNANALYZED_CALLEE;
        }
    }

    if usage.iter().any(|u| u.level() != CanonLevel::Concrete) {
        Ok(Some((usage, walk.adt_deps)))
    } else {
        Ok(None)
    }
}

fn thin_param(tys: PTys<'_>, node: PNode, count: usize) -> Result<Option<(usize, bool)>, PolyError> {
    if let PNode::Ref(_, inner) | PNode::Ptr(_, inner) = node {
        if let PNode::Param(p) = tys.node(inner).map_err(|_| PolyError::Ty(inner))? {
            let index = u32_idx(p);
            if index < count {
                return Ok(Some((index, matches!(node, PNode::Ptr(..)))));
            }
        }
    }
    Ok(None)
}

/// Reuse one work stack across a signature. Without facts only direct pointer and input
/// PhantomData parameters qualify. With facts, an ADT behind a reference can still observe
/// its layout (for example the discriminant of Option<T>), even when no drop runs.
struct WitnessWalk<'f, 's, 'a> {
    facts: Option<&'f dyn AnalysisFacts>,
    phantom_data: Option<ItemKey>,
    stack: Covariant<'s, CapVec<(PTy, WalkCtx, bool)>>,
    seen: Covariant<'s, blaze_hash::cap::Set<u128>>,
    adt_deps: Covariant<'a, CapVec<ItemKey>>,
}

impl<'f, 's, 'a> WitnessWalk<'f, 's, 'a> {
    fn new(facts: Option<&'f dyn AnalysisFacts>, phantom_data: Option<ItemKey>, scratch: Alloc<'s>, alloc: Alloc<'a>) -> Self {
        Self {
            facts,
            phantom_data,
            stack: Covariant::new(CapVec::new(), scratch),
            seen: Covariant::new(blaze_hash::cap::Set::new(), scratch),
            adt_deps: Covariant::new(CapVec::new(), alloc),
        }
    }

    fn visit(&mut self, root: PTy, tys: PTys<'_>, input: bool, usage: &mut [ParamUse]) -> Result<(), PolyError> using alloc: Alloc<'_> {
        let stack = &mut self.stack;
        let strict = self.facts.is_none();
        stack.push((root, WalkCtx::ByValue, input));
        let mut visited = 0usize;
        let param_count_u32 = blaze_own::blaze_int::Int::saturate::<u32>(usage.len());

        while let Some((ty, ctx, check_drop)) = stack.pop() {
            visited += 1;
            if visited > MAX_TYPE_WALK_NODES {
                return Err(PolyError::TypeWalkCap { cap: MAX_TYPE_WALK_NODES });
            }
            let node = tys.node(ty).map_err(|_| PolyError::Ty(ty))?;
            let opaque = if ctx == WalkCtx::Phantom { WalkCtx::Phantom } else { WalkCtx::Concrete };
            let embedded = if strict { opaque } else { ctx };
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
                PNode::Param(i) | PNode::ConstParam(i) => {
                    let Some(slot) = usage.get_mut(u32_idx(i)) else {
                        return Err(PolyError::ParamOutOfRange { index: i, param_count: param_count_u32 });
                    };
                    let layout = if strict {
                        ParamUse::UNANALYZED_CALLEE
                    } else if check_drop {
                        ParamUse::BY_VALUE | ParamUse::SIZE_ALIGN | ParamUse::DROP_GLUE
                    } else {
                        ParamUse::BY_VALUE | ParamUse::SIZE_ALIGN
                    };
                    *slot |= if matches!(node, PNode::ConstParam(_)) {
                        ParamUse::CONST_PARAM
                    } else {
                        ctx.to_param_use(layout, ParamUse::UNANALYZED_CALLEE)
                    };
                }
                PNode::Ref(_, inner) | PNode::OutRef(inner) | PNode::Ptr(_, inner) => {
                    let next = if matches!(ctx, WalkCtx::Phantom | WalkCtx::Concrete) {
                        ctx
                    } else if strict {
                        // Defer a bad child to its own visit, after charging the walk budget.
                        if ctx == WalkCtx::ByValue && matches!(tys.node(inner), Ok(PNode::Param(_))) {
                            WalkCtx::BehindThinPtr
                        } else {
                            WalkCtx::Concrete
                        }
                    } else {
                        witness_pointee(tys, inner)?
                    };
                    stack.push((inner, next, false));
                }
                PNode::Adt(k, l) => {
                    let args = tys.list(l).map_err(|_| PolyError::TyList(l))?;
                    if args.is_empty() {
                        continue;
                    }
                    let next = if let Some(facts) = self.facts {
                        if matches!(ctx, WalkCtx::Phantom | WalkCtx::Concrete) {
                            ctx
                        } else if facts.phantom_data() == Some(k) {
                            WalkCtx::Phantom
                        } else if facts.non_null() == Some(k) {
                            for &arg in args {
                                stack.push((arg, witness_pointee(tys, arg)?, false));
                            }
                            continue;
                        } else if facts.manually_drop() == Some(k) {
                            WalkCtx::ByValue
                        } else if let Some((uses, has_drop)) = facts.adt_summary(k) {
                            if self.seen.insert(k.0) {
                                with alloc = self.adt_deps.get().1 { self.adt_deps.push(k) }
                            }
                            if !(check_drop && has_drop) && uses.len() == args.len() {
                                for (&arg, &pu) in args.iter().zip(uses.iter()) {
                                    stack.push((arg, combine_adt_ctx(ctx, pu), check_drop && pu == AdtParamUse::ByValue));
                                }
                                continue;
                            }
                            WalkCtx::Concrete
                        } else {
                            WalkCtx::Concrete
                        }
                    } else if input && ctx == WalkCtx::ByValue && self.phantom_data == Some(k)
                        && matches!(args, &[arg] if matches!(tys.node(arg), Ok(PNode::Param(_))))
                    {
                        WalkCtx::Phantom
                    } else {
                        WalkCtx::Concrete
                    };
                    for &arg in args {
                        stack.push((arg, next, false));
                    }
                }
                PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) | PNode::FnPtr(l, _) | PNode::FnDef(_, l)
                | PNode::Alias { args: l, .. } | PNode::Opaque(_, l) | PNode::Dynamic(l)
                | PNode::ExTrait(_, l) | PNode::Closure { args: l, .. } | PNode::Coroutine { args: l, .. } => {
                    let (next, drop) = if matches!(node, PNode::Tuple(_) | PNode::Record(..)) {
                        (embedded, check_drop)
                    } else if matches!(node, PNode::Union(_)) {
                        (embedded, false)
                    } else if strict && matches!(node, PNode::FnPtr(..) | PNode::FnDef(..)) {
                        (opaque, false)
                    } else {
                        (WalkCtx::Concrete, false)
                    };
                    for &child in tys.list(l).map_err(|_| PolyError::TyList(l))? {
                        stack.push((child, next, drop));
                    }
                }
                PNode::Array(elem, len) => {
                    stack.push((elem, embedded, check_drop));
                    stack.push((len, opaque, false));
                }
                PNode::Slice(elem) | PNode::ConstValue { ty: elem, .. } => stack.push((elem, opaque, false)),
                PNode::Pat(base, ranges) => {
                    stack.push((base, embedded, check_drop));
                    let next = if strict { opaque } else { WalkCtx::Concrete };
                    for &r in tys.list(ranges).map_err(|_| PolyError::TyList(ranges))? {
                        stack.push((r, next, false));
                    }
                }
                PNode::ExProj { args, term, .. } => {
                    let items = tys.list(args).map_err(|_| PolyError::TyList(args))?;
                    for &child in items {
                        stack.push((child, WalkCtx::Concrete, false));
                    }
                    stack.push((term, WalkCtx::Concrete, false));
                }
                PNode::Future(_, a, b) => {
                    stack.push((a, WalkCtx::Concrete, false));
                    stack.push((b, WalkCtx::Concrete, false));
                }
            }
        }
        Ok(())
    }
}

fn witness_pointee(tys: PTys<'_>, ty: PTy) -> Result<WalkCtx, PolyError> {
    let node = tys.node(ty).map_err(|_| PolyError::Ty(ty))?;
    Ok(if matches!(node, PNode::Param(_)) {
        WalkCtx::BehindThinPtr
    } else if matches!(node, PNode::Slice(_)) {
        WalkCtx::Concrete
    } else {
        WalkCtx::ByValue
    })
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
            } else if inner.get(pos).is_some_and(|&(ty_tok, _)| {
                ty_tok == "_"
                    || matches!(ty_tok, "u8" | "u16" | "u32" | "u64" | "usize" | "i8" | "i16" | "i32" | "i64" | "isize")
                    || param_names.iter().any(|pn| *pn == Some(ty_tok))
            }) {
                pos += 1;
            } else {
                return false;
            }
        } else if inner.get(pos).is_some_and(|&(ty_tok, _)| {
            matches!(ty_tok, "_" | "usize" | "isize" | "u8" | "u16" | "u32" | "u64" | "i8" | "i16" | "i32" | "i64")
        }) {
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
    let p_idx = u32_idx(out_p);
    let t_name = (*param_names.get(p_idx)?)?;
    // Input must be an `OpaquePtr` ADT (like `NonNull<T>`).
    let PNode::Adt(adt_k, args_l) = sig.types.node(*sig.inputs.first()?).ok()? else {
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
    let &WitnessParamPat::Ident(p0) = param_pats.first()? else {
        return None;
    };
    // Check trailing `(p0)`.
    let [callee @ .., ("(", _), (arg, _), (")", _)] = inner else {
        return None;
    };
    if *arg != p0 || !facts.verified_std_call(inner) {
        return None;
    }
    // Either `<path>::transmute` or `<path>::transmute::<Self, *(mut|const) T>`.
    if let Some(turbo) = callee.iter().position(|(t, _)| *t == "<") {
        let [path @ .., (":", _), (":", _)] = callee.get(..turbo)? else {
            return None;
        };
        if path_last_ident(path) != Some("transmute") {
            return None;
        }
        let [("<", _), ("Self", _), (",", _), ("*", _), ("mut" | "const", _), (ty, _), (">", _)] = callee.get(turbo..)? else {
            return None;
        };
        (*ty == t_name).then_some(p_idx)
    } else if path_last_ident(callee) == Some("transmute") {
        Some(p_idx)
    } else {
        None
    }
}

/// Matches `alloc::vec::Vec::len`:
/// `let <id> = self.<field>; unsafe { <path>::assume(<id> <= <T>::MAX_SLICE_LEN) }; <id>`.
fn match_vec_len_assume_body(
    facts: &dyn AnalysisFacts,
    inner: &[(&str, parser::SyntaxKind)],
    param_pats: &[WitnessParamPat<'_>],
    param_names: &[Option<&str>],
    sig: &blaze_typeck::FnSig<'_>,
) -> Option<usize> {
    if sig.inputs.len() != 1 || !is_usize_pty(sig.types, sig.output) {
        return None;
    }
    let &WitnessParamPat::Ident(p0) = param_pats.first()? else {
        return None;
    };
    // `let id = p0 . field ;`
    let [("let", _), (var_id, parser::SyntaxKind::IDENT), ("=", _), (base, _), (".", _), field,
        (";", _), mid @ .., (tail, _)] = inner else {
        return None;
    };
    if inner.len() < 12 || *base != p0 || !is_field_step(*field) || tail != var_id {
        return None;
    }
    // Middle statement: `unsafe { <path>::assume(var_id <= T::MAX_SLICE_LEN) } ;`
    let mid = strip_unsafe_and_semi(mid);
    let ("assume", args) = match_verified_std_call(facts, mid)? else {
        return None;
    };
    let [(id, _), ("<", _), ("=", _), (t_tok, _), (":", _), (":", _), ("MAX_SLICE_LEN", _)] = args else {
        return None;
    };
    if id != var_id {
        return None;
    }
    param_names.iter().position(|pn| *pn == Some(*t_tok))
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
        Some(_) | None => return false,
    };
    let Some(open_idx) = inner.iter().position(|(t, _)| *t == open_ch) else {
        return false;
    };
    if open_idx == 0 || skip_balanced_delim(inner, open_idx, open_ch, close_ch) != Some(inner.len() - 1) {
        return false;
    }
    // Constructor head must be `Self` or a plain path (no turbofish).
    let Some(head) = inner.get(..open_idx) else { return false };
    let head_ok = tokens_are(head, &["Self"])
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
        if let &[(name, kind)] = expr {
            if find_param_index(name, param_pats).is_some()
                || kind == parser::SyntaxKind::INT_NUMBER
                || matches!(name, "true" | "false")
            {
                return true;
            }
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
        matches!(expr, [(p, _), ("as", _), ("*", _), ("const" | "mut", _), (ty, _)]
            if find_param_index(p, param_pats).is_some()
                && (*ty == "_" || param_names.iter().any(|pn| *pn == Some(*ty))))
    };

    // Split top-level comma-separated items inside `(...)` or `{...}`.
    for item in body_inside.split(|(t, _)| *t == ",").filter(|item| !item.is_empty()) {
        if open_ch == "{" {
            // Shorthand `field` (must be param ident) or `field: expr`.
            if let [(field, _)] = item {
                if find_param_index(field, param_pats).is_none() {
                    return false;
                }
            } else if let [(_, parser::SyntaxKind::IDENT), (":", _), expr @ ..] = item {
                if expr.is_empty() || !is_ctor_atom(expr) {
                    return false;
                }
            } else {
                return false;
            }
        } else if !is_ctor_atom(item) {
            return false;
        }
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
    let [("matches", _), ("!", _), ("(", _), args @ .., (")", _)] = slice else {
        return false;
    };
    if slice.len() < 6 || skip_balanced_delim(slice, 2, "(", ")") != Some(slice.len() - 1) {
        return false;
    }
    let mut parts = args.splitn(2, |(t, _)| *t == ",");
    let (Some(scrut), Some(pat)) = (parts.next(), parts.next()) else {
        return false;
    };
    let ([(p, _)] | [("*", _), (p, _)]) = scrut else {
        return false;
    };
    if find_param_index(p, param_pats).is_none() {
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
    if tokens_are(pat, &["_"]) {
        return true;
    }
    // Split optional payload `(...)` or `{ .. }` from variant path.
    let (head, payload) = if let Some(open) = pat.iter().position(|(t, _)| matches!(*t, "(" | "{")) {
        let Some(&(delim, _)) = pat.get(open) else { return false };
        let close_ch = if delim == "(" { ")" } else { "}" };
        if skip_balanced_delim(pat, open, delim, close_ch) != Some(pat.len() - 1) {
            return false;
        }
        let Some(head) = pat.get(..open) else { return false };
        let Some(inside) = pat.get(open + 1..pat.len() - 1) else { return false };
        (head, Some((delim, inside)))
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
        return tokens_are(inside, &[".", "."]);
    }
    for elem in inside.split(|(t, _)| *t == ",") {
        if matches!(elem, [] | [("_", _)] | [(".", _), (".", _)]) {
            continue;
        }
        let ([(id, parser::SyntaxKind::IDENT)]
            | [("ref", _), (id, parser::SyntaxKind::IDENT)]
            | [("ref", _), ("mut", _), (id, parser::SyntaxKind::IDENT)]) = elem else {
            return false;
        };
        let Some(slot) = bound.get_mut(*bound_len) else { return false };
        *slot = *id;
        *bound_len += 1;
    }
    true
}

/// Matches pure structural enum `match`: `match [*] <param> { <arm>, ... }`.
fn is_pure_enum_match_expr(
    inner: &[(&str, parser::SyntaxKind)],
    param_pats: &[WitnessParamPat<'_>],
) -> bool {
    if inner.len() < 6 || inner.first().map(|t| t.0) != Some("match") || inner.last().map(|(t, _)| *t) != Some("}") {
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
        while let Some(&(token, _)) = arms_toks.get(k) {
            match token {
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
        let Some(pat) = arms_toks.get(pos..arrow_idx) else { return false };
        let mut bound: [&str; 4] = [""; 4];
        let mut bound_len = 0usize;
        if !parse_simple_enum_pat(pat, &mut bound, &mut bound_len) {
            return false;
        }
        // Find end of arm RHS (top-level `,` or end of `arms_toks`).
        let rhs_start = arrow_idx + 2;
        let mut rhs_end = rhs_start;
        depth = 0;
        while let Some(&(token, _)) = arms_toks.get(rhs_end) {
            match token {
                "(" | "{" | "[" => depth += 1,
                ")" | "}" | "]" => depth = depth.saturating_sub(1),
                "," if depth == 0 => break,
                _ => {}
            }
            rhs_end += 1;
        }
        let Some(rhs) = arms_toks.get(rhs_start..rhs_end) else { return false };
        let Some(bindings) = bound.get(..bound_len) else { return false };
        if !is_pure_match_arm_rhs(rhs, bindings, param_pats) {
            return false;
        }
        arm_count += 1;
        pos = if arms_toks.get(rhs_end).is_some_and(|t| t.0 == ",") {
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
    if let &[(t, kind)] = rhs {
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
    if let Some(open) = rhs.iter().position(|(t, _)| *t == "(") {
        if open > 0
            && skip_balanced_delim(rhs, open, "(", ")") == Some(rhs.len() - 1)
            && rhs.get(..open).and_then(path_last_ident).is_some_and(|id| id.as_bytes().first().is_some_and(u8::is_ascii_uppercase))
        {
            if let Some([(arg_tok, _)]) = rhs.get(open + 1..rhs.len() - 1) {
                if is_val_ident(arg_tok) {
                    return true;
                }
            }
        }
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
        || !inner.get(2).copied().is_some_and(|field| is_field_step(field) && facts.adt_field_is_primitive(adt_k, field.0))
    {
        return false;
    }
    // Single-char ops `<`, `>` (len 5) or two-char ops `==`, `!=`, `<=`, `>=` (len 6).
    let op_and_lit = match inner.get(3..) {
        Some([("<" | ">", _), (_, parser::SyntaxKind::INT_NUMBER)]) => true,
        Some([("=" | "!" | "<" | ">", _), ("=", _), (_, parser::SyntaxKind::INT_NUMBER)]) => true,
        Some(_) | None => false,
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
    let [(dst, _), (".", _), field, ("=", _), (val, _)] = inner else {
        return None;
    };
    if !is_unit_pty(sig.types, sig.output) || !is_field_step(*field) {
        return None;
    }
    let dst_k = find_param_index(dst, param_pats)?;
    let (_, is_mut_ref, has_drop) = input_adts.get(dst_k).copied().flatten()?;
    if !is_mut_ref || has_drop {
        return None;
    }
    find_param_index(val, param_pats)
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
    if let [("let", _), ("_", _), ("=", _), (p, _)] = inner {
        return find_param_index(p, param_pats).is_some() && is_unit_pty(sig.types, sig.output);
    }
    // `<param>` or `return <param>`
    if let [(p, _)] | [("return", _), (p, _)] = inner {
        if let Some(k) = find_param_index(p, param_pats) {
            return sig.inputs.get(k) == Some(&sig.output);
        }
    }
    // `*<param>` (e.g. `fn get_copy(&self) -> Self { *self }`)
    if let [("*", _), (p, _)] = inner {
        if let Some(k) = find_param_index(p, param_pats) {
            if let Some(&in_ty) = sig.inputs.get(k) {
                if matches!(sig.types.node(in_ty), Ok(PNode::Ref(_, target) | PNode::Ptr(_, target)) if target == sig.output) {
                    return true;
                }
            }
        }
    }
    false
}

struct LayoutName {
    input: Option<usize>,
    first_use: Option<usize>,
}

fn is_direct_tuple_return(
    inner: &[(&str, parser::SyntaxKind)],
    names: &blaze_hash::cap::Map<&str, LayoutName>,
    sig: &blaze_typeck::FnSig<'_>,
) -> bool {
    let Ok(PNode::Tuple(out_list)) = sig.types.node(sig.output) else {
        return false;
    };
    let Ok(out_elems) = sig.types.list(out_list) else {
        return false;
    };
    if out_elems.is_empty() || inner.len() < 3 || inner.first().map(|(t, _)| *t) != Some("(") || inner.last().map(|(t, _)| *t) != Some(")") {
        return false;
    }
    let Some(inside) = inner.get(1..inner.len() - 1) else {
        return false;
    };
    // Every element of `(a, b, ...)` must be a plain input parameter ident matching `out_elems[pos]`.
    let mut pos = 0usize;
    let mut elem_i = 0usize;
    while let Some(&(ident, _)) = inside.get(pos) {
        let Some(&out_ty) = out_elems.get(elem_i) else {
            return false;
        };
        let Some(p_idx) = names.get(&ident).and_then(|entry| entry.input) else {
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

use super::heads::ExtendScratch as TypeChildren;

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
            let node = tys.node(ty).map_err(|_| PolyError::Ty(ty))?;
            if let PNode::Param(i) | PNode::ConstParam(i) = node {
                let Some(slot) = usage.get_mut(u32_idx(i)) else {
                    return Err(PolyError::ParamOutOfRange { index: i, param_count: param_count_u32 });
                };
                *slot |= if matches!(node, PNode::ConstParam(_)) { ParamUse::CONST_PARAM } else { flag };
            } else {
                children.clear();
                tys.children_of(node, &mut TypeChildren(&mut children, alloc)).map_err(|_| PolyError::Ty(ty))?;
                stack.extend_from_iter(children.iter().copied());
            }
        }
        Ok(())
    }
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
    for (i, &(tok, _)) in toks.get(..=close_idx)?.iter().enumerate().rev() {
        match tok {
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
    if suffix.first().map(|t| t.0) != Some(":") {
        return false;
    }
    let mut i = 1usize;
    let mut saw_bound = false;
    while i < suffix.len() {
        if saw_bound {
            if suffix.get(i).map(|t| t.0) != Some("+") {
                return false;
            }
            i += 1;
            if i == suffix.len() {
                return true;
            }
        }
        let Some(&(tok, kind)) = suffix.get(i) else { return false };
        if kind == SyntaxKind::LIFETIME_IDENT {
            i += 1;
            saw_bound = true;
        } else if tok == "?" && suffix.get(i + 1).map(|(t, _)| *t) == Some("Sized") {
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
    while let Some(&(t, kind)) = toks.get(i) {
        let follows_operator = matches!(toks.get(i - 1)?.0, "-" | "=");
        if angle_depth == 1 && paren_depth == 0 && bracket_depth == 0 && brace_depth == 0 {
            if t == ">" && !follows_operator {
                if let Some(idx) = open_last_param.take() {
                    out.get_mut(idx)?.suffix_end = i;
                }
                return Some(i);
            }
            if t == "," {
                if let Some(idx) = open_last_param.take() {
                    out.get_mut(idx)?.suffix_end = i;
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
                && !follows_operator =>
            {
                angle_depth = angle_depth.checked_sub(1)?;
                if angle_depth == 0 {
                    if let Some(idx) = open_last_param.take() {
                        out.get_mut(idx)?.suffix_end = i;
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
            && params.get(i).map(|t| t.0) == Some(",");
        if at_end || is_comma {
            let Some(slice) = params.get(start..i) else { return false };
            if !slice.is_empty() {
                out.push(classify_param_slice(slice));
            }
            start = i + 1;
            i += 1;
            continue;
        }
        let Some(&(t, _)) = params.get(i) else { return false };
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
            ">" if paren == 0 && bracket == 0 && brace == 0 && (i == 0 || !matches!(params.get(i - 1).map(|t| t.0), Some("-" | "="))) => {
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
    while matches!(slice.get(k..), Some([("#", _), ("[", _), ..])) {
        let Some(end) = skip_balanced_delim(slice, k + 1, "[", "]") else {
            return WitnessParamPat::Complex;
        };
        k = end + 1;
    }
    // Recognize shorthand `self` receivers: `self`, `mut self`, `&self`, `&mut self`, `&'a self`, `&'a mut self`.
    if let Some(rest) = slice.get(k..) {
        if matches!(rest,
            [("self", _)]
            | [("mut", _), ("self", _)]
            | [("&", _), ("self", _)]
            | [("&", _), ("mut", _), ("self", _)]
            | [("&", _), (_, parser::SyntaxKind::LIFETIME_IDENT), ("self", _)]
            | [("&", _), (_, parser::SyntaxKind::LIFETIME_IDENT), ("mut", _), ("self", _)]
        ) {
            return WitnessParamPat::Ident("self");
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
    matches!(body.get(..=idx), Some([.., ("let", _), ("_", _), ("=", _), _]))
        && matches!(body.get(idx + 1).map(|(t, _)| *t), None | Some(";"))
}

fn is_let_discard_prefix(body: &[(&str, parser::SyntaxKind)], end_idx: usize) -> bool {
    use parser::SyntaxKind;

    // Walk backwards over a strict cast chain `<path> (as (* (const | mut))? <path>)*`
    // and require it to begin immediately after a statement-leading `let _ =`.
    let Some(mut prefix) = body.get(..=end_idx) else { return false };
    loop {
        let [path_prefix @ .., (_, SyntaxKind::IDENT)] = prefix else { return false };
        let mut rest = path_prefix;
        while let [path @ .., (_, SyntaxKind::IDENT), (":", _), (":", _)] = rest {
            rest = path;
        }
        if let [path @ .., (":", _), (":", _)] = rest {
            rest = path;
        }
        if let [before @ .., ("let", _), ("_", _), ("=", _)] = rest {
            return matches!(before.last().map(|t| t.0), None | Some(";" | "{" | "}"));
        }
        if let [before @ .., ("as", _), ("*", _), ("const" | "mut", _)] = rest {
            prefix = before;
        } else if let [before @ .., ("as", _)] = rest {
            prefix = before;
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
        && matches!(body, [("return", _), _] | [("return", _), _, (";", _)])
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
        if let Some(to) = then_open {
            if matches!(body.get(to..), Some([("{", _), _, ("}", _), ("else", _), ("{", _), _, ("}", _)]))
                && (idx == to + 1 || idx == to + 5)
            {
                return true;
            }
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
        let Some(param_use) = usage.get(qp) else { return false };
        if param_use.level() == CanonLevel::Concrete {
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
        Some(_) => false,
    }
}

/// Appends a deterministic, table-index-independent structural pre-order encoding of `roots` in
/// `tys` (including generic `Param`/`ConstParam`/`Alias`/`Opaque` nodes) to `out`. A walk past
/// [`MAX_TYPE_WALK_NODES`] or a node or list the table does not hold is an error: never a
/// truncated or sentinel encoding, which would give two signatures one digest (rule 21).
fn encode_sig_types_structural(
    inputs: &[PTy],
    output: PTy,
    tys: PTys<'_>,
    out: &mut CapVec<u8>,
) -> Result<(), PolyError> using alloc: Alloc<'_> {
    if inputs.len() >= MAX_TYPE_WALK_NODES {
        return Err(PolyError::TypeWalkCap { cap: MAX_TYPE_WALK_NODES });
    }
    let roots_len = u32::try_from(inputs.len() + 1).map_err(|_| PolyError::TypeWalkCap { cap: MAX_TYPE_WALK_NODES })?;
    out.extend_from_slice(&roots_len.to_le_bytes());
    let mut stack = Covariant::new(CapVec::with_capacity(inputs.len() + 1), alloc);
    stack.push(output);
    for &r in inputs.iter().rev() {
        stack.push(r);
    }
    let mut visited: usize = 0;
    while let Some(ty) = stack.pop() {
        visited += 1;
        if visited > MAX_TYPE_WALK_NODES {
            return Err(PolyError::TypeWalkCap { cap: MAX_TYPE_WALK_NODES });
        }
        let node = tys.node(ty).map_err(|_| PolyError::Ty(ty))?;
        encode_pnode_head(node, out, false)?;
        // Preorder: reverse child order on the stack and prefix each variable list with its length.
        match node {
            PNode::Tuple(l) | PNode::Dynamic(l) | PNode::Union(l) | PNode::Record(_, l)
            | PNode::Adt(_, l) | PNode::FnDef(_, l) | PNode::FnPtr(l, _) | PNode::ExTrait(_, l)
            | PNode::Opaque(_, l) | PNode::Alias { args: l, .. } | PNode::Closure { args: l, .. }
            | PNode::Coroutine { args: l, .. } => push_sig_list(l, tys, &mut stack, out)?,
            PNode::Ref(_, t) | PNode::OutRef(t) | PNode::Ptr(_, t) | PNode::Slice(t)
            | PNode::ConstValue { ty: t, .. } => stack.push(t),
            PNode::Array(a, b) | PNode::Future(_, a, b) => {
                stack.push(b);
                stack.push(a);
            }
            PNode::Pat(base, l) => {
                push_sig_list(l, tys, &mut stack, out)?;
                stack.push(base);
            }
            PNode::ExProj { args, term, .. } => {
                stack.push(term);
                push_sig_list(args, tys, &mut stack, out)?;
            }
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str
            | PNode::Never | PNode::ExAuto(_) | PNode::Foreign(_) | PNode::Param(_) | PNode::ConstParam(_)
            | PNode::Infer | PNode::Error => {}
        }
    }
    Ok(())
}

/// A list unread is an error, never a sentinel length in the key (rule 21: a sentinel made two
/// different signatures one digest).
fn push_sig_list(l: List, tys: PTys<'_>, stack: &mut CapVec<PTy>, out: &mut CapVec<u8>) -> Result<(), PolyError> using alloc: Alloc<'_> {
    let items = tys.list(l).map_err(|_| PolyError::TyList(l))?;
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
/// Conservative rules for keeping parameters concrete:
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
    let mut local_use = Covariant::new(with alloc = alloc { CapVec::with_capacity(u32_idx(param_count)) }, alloc);
    with alloc = alloc { local_use.resize(u32_idx(param_count), ParamUse::NONE) }
    let mut call_edges = Covariant::new(CapVec::new(), alloc);
    let mut edge_args = Covariant::new(CapVec::new(), alloc);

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
                sig_cx.walk_value(inp)?;
            }
            sig_cx.walk_value(sig.output)?;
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

        cx.walk_body(view, checked, None)?;

        // 7. Walk resolved callees (`checked.callees`): classify intrinsics, flag trait methods,
        //    record direct generic calls for interprocedural propagation.
        {
            let items = checked.callees.column::<1>();
            let arg_lists = checked.callees.column::<2>();
            for (&item, &args) in items.iter().zip(arg_lists.iter()) {
                cx.visit_callee_item(item, args)?;
            }
        }
        cx.pack_edges()?;
    }

    Ok(FnAnalysis { item, param_count, local_use, call_edges, edge_args })
}

// Edges initially point into checked.types. Only pack the arguments of distinct
// edges into the returned analysis, after both FnDef and checked.callees walks.
fn append_edge(edges: &mut Covariant<'_, CapVec<CallEdge>>, callee: ItemKey, list: List, is_drop_edge: bool) using alloc: Alloc<'_> {
    edges.push(CallEdge { callee, args_start: list.start, args_len: list.len, is_drop_edge });
}

struct CheckedWalkCx<'r, 'f, 's, 'e> {
    tys: PTys<'r>,
    facts: &'f dyn AnalysisFacts,
    local_use: &'s mut [ParamUse],
    call_edges: &'s mut Covariant<'e, CapVec<CallEdge>>,
    edge_args: &'s mut Covariant<'e, CapVec<PTy>>,
    stack: &'s mut CapVec<(PTy, WalkCtx, bool)>,
    record_edges: bool,
}

impl<'e> CheckedWalkCx<'_, '_, '_, 'e> {
    fn pack_edges(&mut self) -> Result<(), PolyError> using alloc: Alloc<'_> {
        let mut seen = Covariant::new(blaze_hash::cap::Set::new(), alloc);
        let mut unique = 0;
        for i in 0..self.call_edges.len() {
            let mut edge = *self.call_edges.as_slice().get(i).ok_or(PolyError::TableFull)?;
            let list = List { start: edge.args_start, len: edge.args_len };
            let args = self.tys.list(list).map_err(|_| PolyError::TyList(list))?;
            if self.call_edges.len() == 1 || seen.insert((edge.callee, edge.is_drop_edge, args)) {
                edge.args_start = u32::try_from(self.edge_args.len()).map_err(|_| PolyError::TableFull)?;
                edge.args_start.checked_add(edge.args_len).ok_or(PolyError::TableFull)?;
                self.edge_args.extend_from_slice(args);
                *self.call_edges.get_mut(unique).ok_or(PolyError::TableFull)? = edge;
                unique += 1;
            }
        }
        self.call_edges.truncate(unique);
        Ok(())
    }

    // Witness analysis handles direct callees separately and checks indirect calls across
    // their whole ABI boundary. Ordinary analysis records their edges in the type walk.
    fn walk_body(
        &mut self,
        view: &blaze_typeck::BodyView<'_>,
        checked: &blaze_typeck::Checked<'_>,
        witness_callees: Option<&[bool]>,
    ) -> Result<(), PolyError> using alloc: Alloc<'_> {
        let checked_tys = self.tys;
        for &ty in checked.local_ty.iter().chain(checked.pat_ty.iter()) {
            self.walk_value(ty)?;
        }
        for (idx, &ty) in checked.expr_ty.iter().enumerate() {
            if witness_callees.and_then(|callees| callees.get(idx)) == Some(&true)
                && matches!(checked_tys.node(ty), Ok(PNode::FnDef(..)))
            {
                continue;
            }
            self.walk_value(ty)?;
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
                    self.mark_all_params(ParamUse::UNANALYZED_CALLEE);
                }
                blaze_typeck::Expr::FormatArgs { .. } => {
                    self.mark_all_params(ParamUse::TRAIT_DISPATCH);
                }
                blaze_typeck::Expr::Binary { op, lhs, .. } | blaze_typeck::Expr::AssignOp { op, lhs, .. } => {
                    if let Some(&lhs_ty) = checked.expr_ty.get(lhs.ix()) {
                        let comparison = matches!(
                            op,
                            blaze_typeck::BinOp::Eq
                                | blaze_typeck::BinOp::Ne
                                | blaze_typeck::BinOp::Lt
                                | blaze_typeck::BinOp::Le
                                | blaze_typeck::BinOp::Gt
                                | blaze_typeck::BinOp::Ge
                        );
                        let lhs_node = comparison.then(|| checked_tys.node(lhs_ty));
                        if let Some(Ok(PNode::Ptr(_, pointee) | PNode::Ref(_, pointee))) = lhs_node {
                            self.walk_ty(pointee, WalkCtx::BehindThinPtr, ParamUse::OPAQUE_PTR, ParamUse::VALUE_OP)?;
                        } else {
                            self.walk_ty(lhs_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::VALUE_OP)?;
                        }
                    }
                }
                blaze_typeck::Expr::Unary { op, operand } => {
                    if let Some(&op_ty) = checked.expr_ty.get(operand.ix()) {
                        match op {
                            blaze_typeck::UnOp::Neg | blaze_typeck::UnOp::Not => {
                                self.walk_ty(op_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::VALUE_OP)?;
                            }
                            blaze_typeck::UnOp::Deref => {
                                if !matches!(checked_tys.node(op_ty), Ok(PNode::Ptr(..) | PNode::Ref(..))) {
                                    self.walk_ty(op_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::TRAIT_DISPATCH)?;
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
                            self.walk_ty(src, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                            self.walk_ty(dst, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                        } else {
                            self.walk_ty(src, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::VALUE_OP)?;
                            self.walk_ty(dst, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::VALUE_OP)?;
                        }
                    }
                }
                blaze_typeck::Expr::Index { base, .. } => {
                    if let Some(&base_ty) = checked.expr_ty.get(base.ix()) {
                        if let Ok(PNode::Slice(elem) | PNode::Array(elem, _)) = checked_tys.node(base_ty) {
                            self.walk_ty(elem, WalkCtx::ByValue, ParamUse::SIZE_ALIGN, ParamUse::UNANALYZED_CALLEE)?;
                        } else {
                            self.walk_ty(base_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::TRAIT_DISPATCH)?;
                        }
                    }
                }
                blaze_typeck::Expr::OffsetOf { .. } => {
                    self.mark_all_params(ParamUse::UNANALYZED_CALLEE);
                }
                blaze_typeck::Expr::Repeat { len, .. } => {
                    if let Ok(PNode::ConstParam(p)) = view.types.node(len) {
                        self.mark_param(p, ParamUse::CONST_PARAM)?;
                    } else if !matches!(view.types.node(len), Ok(PNode::ConstValue { .. })) {
                        self.mark_all_params(ParamUse::CONST_PARAM);
                    }
                }
                blaze_typeck::Expr::Call { callee, args } => {
                    if let Some(&callee_ty) = checked.expr_ty.get(callee.ix()) {
                        if !matches!(checked_tys.node(callee_ty), Ok(PNode::FnDef(..))) {
                            self.walk_ty(callee_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                            if witness_callees.is_none() {
                                continue;
                            }
                            if let Some(ret_ty) = expr_ty {
                                self.walk_ty(ret_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                            }
                            if let Some(arg_exprs) = view.expr_lists.get(args.range()) {
                                for &arg in arg_exprs {
                                    if let Some(&arg_ty) = checked.expr_ty.get(arg.ix()) {
                                        self.walk_ty(arg_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                                    }
                                }
                            }
                        }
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

        // Consume each built-in deref run once. A following borrow means the chain
        // only reborrows a pointer, without observing the pointee by value.
        use blaze_typeck::AdjustKind;
        let exprs = checked.adjusts.column::<0>();
        let kinds = checked.adjusts.column::<1>();
        let tys = checked.adjusts.column::<2>();
        let mut row = 0;
        while row < checked.adjusts.len() {
            let &e = exprs.get(row).ok_or(PolyError::TableFull)?;
            let &dst_ty = tys.get(row).ok_or(PolyError::TableFull)?;
            let flag = match kinds.get(row).ok_or(PolyError::TableFull)? {
                AdjustKind::Unsize => ParamUse::UNSIZED_META,
                AdjustKind::Deref { overloaded: Some(_) } => ParamUse::TRAIT_DISPATCH,
                AdjustKind::ReifyFnPointer | AdjustKind::ClosureFnPointer => ParamUse::UNANALYZED_CALLEE,
                AdjustKind::Deref { overloaded: None } => {
                    let start = row;
                    row += 1;
                    while row < checked.adjusts.len() && exprs.get(row) == Some(&e)
                        && matches!(kinds.get(row), Some(AdjustKind::Deref { overloaded: None }))
                    {
                        row += 1;
                    }
                    let borrowed = row < checked.adjusts.len() && exprs.get(row) == Some(&e)
                        && matches!(kinds.get(row), Some(AdjustKind::Borrow { .. }));
                    for &dst in tys.get(start..row).ok_or(PolyError::TableFull)? {
                        if borrowed {
                            self.walk_ty(dst, WalkCtx::BehindThinPtr, ParamUse::OPAQUE_PTR, ParamUse::UNANALYZED_CALLEE)?;
                        } else {
                            self.walk_ty(dst, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                        }
                    }
                    continue;
                }
                AdjustKind::NeverToAny
                | AdjustKind::Borrow { .. }
                | AdjustKind::UnsafeFnPointer
                | AdjustKind::MutToConstPointer
                | AdjustKind::UnionInject { .. }
                | AdjustKind::UnionWiden
                | AdjustKind::RecordProject
                | AdjustKind::UniformityWiden => {
                    self.walk_ty(dst_ty, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                    row += 1;
                    continue;
                }
            };
            if let Some(&src) = checked.expr_ty.get(e.ix()) {
                self.walk_ty(src, WalkCtx::Concrete, ParamUse::BY_VALUE, flag)?;
            }
            self.walk_ty(dst_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, flag)?;
            row += 1;
        }

        // Witness analysis validates plain trait bounds during its callee walk.
        for proj in checked.selected.iter() {
            if proj.name.is_some() || (witness_callees.is_none() && !proj.global_env) {
                self.walk_list(proj.args, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::TRAIT_DISPATCH)?;
            }
        }
        for &list in checked.const_args.column::<1>() {
            self.walk_list(list, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::TRAIT_DISPATCH)?;
        }
        for &list in checked.pat_const_args.column::<1>() {
            self.walk_list(list, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::TRAIT_DISPATCH)?;
        }
        Ok(())
    }

    fn walk_value(&mut self, ty: PTy) -> Result<(), PolyError> using alloc: Alloc<'_> {
        self.walk_ty(ty, WalkCtx::ByValue, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
        self.walk_drop_ty(ty)
    }

    fn mark_param(&mut self, index: u32, flag: ParamUse) -> Result<(), PolyError> {
        let Some(slot) = self.local_use.get_mut(u32_idx(index)) else {
            return Err(PolyError::ParamOutOfRange { index, param_count: u32::try_from(self.local_use.len()).map_err(|_| PolyError::TableFull)? });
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
        let list = self.tys.list(args).map_err(|_| PolyError::TyList(args))?;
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
        append_edge(self.call_edges, callee, args, is_drop_edge);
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
                    let layout_flag = if matches!(which, Which::NeedsDrop) {
                        ParamUse::DROP_GLUE | ParamUse::SIZE_ALIGN
                    } else if matches!(which, Which::SizeOf | Which::AlignOf | Which::SizeOfVal | Which::AlignOfVal) {
                        ParamUse::SIZE_ALIGN
                    } else {
                        ParamUse::SIZE_ALIGN | ParamUse::BY_VALUE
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
        let items = self.tys.list(list).map_err(|_| PolyError::TyList(list))?;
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
        let source = if self.record_edges {
            UsageSource::Body(&mut *self.call_edges)
        } else {
            UsageSource::Signature
        };
        let target = UsageTarget::Params {
            out: &mut *self.local_use, layout: layout_flag, concrete: concrete_flag, source,
        };
        walk_usage(root, root_ctx, self.tys, self.facts, target, self.stack)
    }

    fn walk_drop_ty(&mut self, root: PTy) -> Result<(), PolyError> using alloc: Alloc<'_> {
        self.stack.clear();
        self.stack.push((root, WalkCtx::ByValue, false));
        let mut visited: usize = 0;
        while let Some((ty, ctx, _)) = self.stack.pop() {
            visited += 1;
            if visited > MAX_TYPE_WALK_NODES {
                return Err(PolyError::TypeWalkCap { cap: MAX_TYPE_WALK_NODES });
            }
            let node = self.tys.node(ty).map_err(|_| PolyError::Ty(ty))?;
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
                        self.stack.push((inner, WalkCtx::Concrete, false));
                    }
                }
                PNode::FnDef(_, l) | PNode::FnPtr(l, _) | PNode::Union(l) => {
                    if ctx == WalkCtx::Concrete {
                        let items = self.tys.list(l).map_err(|_| PolyError::TyList(l))?;
                        for &child in items {
                            self.stack.push((child, WalkCtx::Concrete, false));
                        }
                    }
                }
                PNode::ConstValue { ty: cty, .. } => {
                    if ctx == WalkCtx::Concrete {
                        self.stack.push((cty, WalkCtx::Concrete, false));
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
                    let items = self.tys.list(l).map_err(|_| PolyError::TyList(l))?;
                    for &child in items {
                        self.stack.push((child, ctx, false));
                    }
                }
                PNode::Array(elem, len) => {
                    if ctx == WalkCtx::Concrete {
                        self.stack.push((elem, WalkCtx::Concrete, false));
                        self.stack.push((len, WalkCtx::Concrete, false));
                    } else {
                        let length = self.tys.node(len).map_err(|_| PolyError::Ty(len))?;
                        if let PNode::ConstParam(n) = length {
                            self.mark_param(n, ParamUse::CONST_PARAM)?;
                        }
                        if !matches!(length, PNode::ConstValue { bits: 0, .. }) {
                            self.stack.push((elem, ctx, false));
                        }
                    }
                }
                PNode::Slice(elem) => self.stack.push((elem, ctx, false)),
                PNode::Pat(elem, ranges) => {
                    self.stack.push((elem, ctx, false));
                    if ctx == WalkCtx::Concrete {
                        let items = self.tys.list(ranges).map_err(|_| PolyError::TyList(ranges))?;
                        for &r in items {
                            self.stack.push((r, WalkCtx::Concrete, false));
                        }
                    }
                }
                PNode::Adt(k, l) => {
                    let args = self.tys.list(l).map_err(|_| PolyError::TyList(l))?;
                    if ctx == WalkCtx::Concrete {
                        for &arg in args {
                            self.stack.push((arg, WalkCtx::Concrete, false));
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
                            if let Some(drop_fn) = self.record_edges.then(|| self.facts.adt_drop_fn(k)).flatten() {
                                self.record_edge(drop_fn, l, true)?;
                            } else {
                                for &arg in args {
                                    self.stack.push((arg, WalkCtx::Concrete, false));
                                }
                            }
                        }
                        if param_uses.len() == args.len() {
                            for (&arg, &pu) in args.iter().zip(param_uses.iter()) {
                                match pu {
                                    AdtParamUse::Unused | AdtParamUse::OpaquePtr => {}
                                    AdtParamUse::ByValue => self.stack.push((arg, ctx, false)),
                                    AdtParamUse::Concrete => self.stack.push((arg, WalkCtx::Concrete, false)),
                                }
                            }
                        } else {
                            for &arg in args {
                                self.stack.push((arg, WalkCtx::Concrete, false));
                            }
                        }
                    } else {
                        for &arg in args {
                            self.stack.push((arg, WalkCtx::Concrete, false));
                        }
                    }
                }
                PNode::Dynamic(l)
                | PNode::ExTrait(_, l)
                | PNode::Alias { args: l, .. }
                | PNode::Opaque(_, l)
                | PNode::Closure { args: l, .. }
                | PNode::Coroutine { args: l, .. } => {
                    let items = self.tys.list(l).map_err(|_| PolyError::TyList(l))?;
                    for &child in items {
                        self.stack.push((child, WalkCtx::Concrete, false));
                    }
                }
                PNode::ExProj { args, term, .. } => {
                    let items = self.tys.list(args).map_err(|_| PolyError::TyList(args))?;
                    for &child in items {
                        self.stack.push((child, WalkCtx::Concrete, false));
                    }
                    self.stack.push((term, WalkCtx::Concrete, false));
                }
                PNode::Future(_, a, b) => {
                    self.stack.push((a, WalkCtx::Concrete, false));
                    self.stack.push((b, WalkCtx::Concrete, false));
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
    pub levels: Covariant<'a, CapVec<CanonLevel>>,
    /// Deduplicated witness bounds in deterministic encounter order (`1..=MAX_WITNESS_BOUNDS`).
    pub bounds: Covariant<'a, CapVec<WitnessBoundSpec>>,
    /// Flat backing storage for trait arguments after `Self` (types of `checked.types`, strictly ground).
    pub bound_arg_tys: Covariant<'a, CapVec<PTy>>,
    /// All traits whose `ObjectTrait` shapes were consulted (for Rule 21 read logging).
    pub traits: Covariant<'a, CapVec<ItemKey>>,
}

impl WitnessPlan<'_> {
    /// Returns the ground trait arguments after `Self` (in `checked.types`) for `bound`.
    /// A spec outside this plan's argument storage yields an empty slice.
    #[inline]
    pub fn bound_args(&self, bound: WitnessBoundSpec) -> &[PTy] {
        let start = u32_idx(bound.args_start);
        self.bound_arg_tys.as_slice().get(start..)
            .and_then(|args| args.get(..u32_idx(bound.args_len)))
            .unwrap_or_default()
    }
}

/// Returns `true` iff `root` in `tys` is strictly ground (contains no `Param`, `ConstParam`,
/// `Alias`, `Opaque`, `Infer`, `Error`, `Future`, or `Closure`).
fn is_strictly_ground_ty(tys: PTys<'_>, root: PTy, stack: &mut CapVec<PTy>) -> Result<bool, PolyError> using alloc: Alloc<'_> {
    stack.clear();
    stack.push(root);
    let mut visited: usize = 0;
    while let Some(ty) = stack.pop() {
        visited += 1;
        if visited > MAX_TYPE_WALK_NODES {
            return Err(PolyError::TypeWalkCap { cap: MAX_TYPE_WALK_NODES });
        }
        let node = tys.node(ty).map_err(|_| PolyError::Ty(ty))?;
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
                let items = tys.list(ranges).map_err(|_| PolyError::TyList(ranges))?;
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
                let items = tys.list(l).map_err(|_| PolyError::TyList(l))?;
                stack.extend_from_slice(items);
            }
            PNode::ExProj { args, term, .. } => {
                let items = tys.list(args).map_err(|_| PolyError::TyList(args))?;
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
        WitnessEnumPayload::Parameter(i) => args.get(u32_idx(i)).is_some_and(|&arg| {
            let node = tys.node(arg);
            matches!(node, Ok(PNode::Tuple(List::EMPTY)))
                || matches!(node, Ok(PNode::Adt(k, List::EMPTY)) if facts.witness_trivial_zst(k))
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
    for &arg in cx.tys.list(args).map_err(|_| PolyError::TyList(args))? {
        let mut target = arg;
        let mut node = cx.tys.node(arg).map_err(|_| PolyError::Ty(arg))?;
        if strip_ptr {
            if let PNode::Ptr(_, p) | PNode::Ref(_, p) = node {
                target = p;
                node = cx.tys.node(p).map_err(|_| PolyError::Ty(p))?;
            }
        }
        let supported = if let PNode::Adt(k, l) = node {
            let inner = cx.tys.list(l).map_err(|_| PolyError::TyList(l))?;
            cx.facts.witness_enum(k).is_some_and(|payloads| {
                allow_multi || witness_enum_is_single_payload(cx.tys, inner, payloads, cx.facts)
            })
        } else {
            matches!(node, PNode::Param(_))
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
    stack: &mut CapVec<(PTy, bool, bool)>,
    external: bool,
) -> Result<(), PolyError> using alloc: Alloc<'_> {
    stack.clear();
    stack.push((root, false, true));
    let mut visited: usize = 0;
    while let Some((ty, embedded, allow_multi)) = stack.pop() {
        visited += 1;
        if visited > MAX_TYPE_WALK_NODES {
            return Err(PolyError::TypeWalkCap { cap: MAX_TYPE_WALK_NODES });
        }
        let node = tys.node(ty).map_err(|_| PolyError::Ty(ty))?;
        match node {
            PNode::Param(p) => {
                if embedded {
                    if let Some(slot) = local_use.get_mut(u32_idx(p)) {
                        slot.join_assign(ParamUse::COMPOUND_EMBED);
                    }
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
                let args = tys.list(l).map_err(|_| PolyError::TyList(l))?;
                let pointer_wrapper = facts.non_null() == Some(k)
                    || facts.adt_summary(k).is_some_and(|(pu, _)| {
                        pu.len() == args.len()
                            && pu.iter().all(|&u| matches!(u, AdtParamUse::Unused | AdtParamUse::OpaquePtr))
                    });
                if !embedded {
                    if let Some(payloads) = facts.witness_enum(k) {
                        if allow_multi || witness_enum_is_single_payload(tys, args, payloads, facts) {
                            let mut payloads_ok = true;
                            for &payload in payloads.iter() {
                                if let WitnessEnumPayload::Parameter(idx) = payload {
                                    let Some(&arg) = args.get(u32_idx(idx)) else {
                                        payloads_ok = false;
                                        break;
                                    };
                                    let ty = tys.node(arg).map_err(|_| PolyError::Ty(arg))?;
                                    if matches!(ty, PNode::Never | PNode::Str | PNode::Slice(..) | PNode::Dynamic(..) | PNode::Foreign(..))
                                        || matches!(ty, PNode::Adt(ak, _) if facts.witness_uninhabited_adt(ak))
                                    {
                                        payloads_ok = false;
                                        break;
                                    }
                                }
                            }
                            if payloads_ok {
                                for (i, &arg) in args.iter().enumerate() {
                                    let index = u32::try_from(i).map_err(|_| PolyError::TyList(l))?;
                                    if payloads.contains(&WitnessEnumPayload::Parameter(index)) {
                                        let param = if let Ok(PNode::Param(p)) = tys.node(arg) { local_use.get_mut(u32_idx(p)) } else { None };
                                        if let Some(slot) = param {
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
                let items = tys.list(l).map_err(|_| PolyError::TyList(l))?;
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
                let items = tys.list(ranges).map_err(|_| PolyError::TyList(ranges))?;
                for &r in items {
                    stack.push((r, true, false));
                }
            }
            PNode::ExProj { args, term, .. } => {
                let items = tys.list(args).map_err(|_| PolyError::TyList(args))?;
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
/// Keeps a parameter concrete when the body observes nominal identity or forwards it through an
/// unsupported call boundary. A candidate has at least one reference- or value-witness parameter
/// and `1..=MAX_WITNESS_BOUNDS` witness tables. The maker checks the erased target against AIR's
/// witness ABI before publishing a trampoline.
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

    let mut local_use = Covariant::new(with alloc = alloc { CapVec::with_capacity(u32_idx(param_count)) }, alloc);
    with alloc = alloc { local_use.resize(u32_idx(param_count), ParamUse::NONE) }
    let mut call_edges = Covariant::new(CapVec::new(), alloc);
    let mut edge_args = Covariant::new(CapVec::new(), alloc);
    let mut embed_stack = Covariant::new(CapVec::new(), alloc);
    let mut ground_stack = Covariant::new(CapVec::new(), alloc);
    let mut raw_bounds: Covariant<'a, CapVec<WitnessBoundSpec>> = Covariant::new(CapVec::new(), alloc);
    let mut bound_arg_tys = Covariant::new(CapVec::new(), alloc);
    let mut consulted_traits = Covariant::new(CapVec::new(), alloc);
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
                sig_cx.walk_value(inp)?;
            }
            sig_cx.walk_value(sig.output)?;
        }

        // Collect direct `Expr::Call { callee, .. }` `(call_expr, callee_expr)` pairs so `FnDef`
        // types of directly called methods/builtins/ctors are validated by the witness callee pass
        // rather than treated as escaped fn-item values, while keeping each call's own `ExprId`
        // so its argument and return types are also checked for witness ABI crossings.
        let mut direct_calls = Covariant::new(CapVec::new(), alloc);
        let mut direct_call_callees = Covariant::new(CapVec::new(), alloc);
        direct_call_callees.resize(checked.expr_ty.len(), false);
        for (idx, &expr) in view.exprs.iter().enumerate() {
            if let blaze_typeck::Expr::Call { callee, .. } = expr {
                let idx_u32 = u32::try_from(idx).map_err(|_| PolyError::TypeWalkCap { cap: MAX_TYPE_WALK_NODES })?;
                direct_calls.push((blaze_typeck::ExprId(idx_u32), callee));
                if let Some(slot) = direct_call_callees.get_mut(callee.ix()) {
                    *slot = true;
                }
            }
        }

        // 2. Walk locals, patterns, and non-callee expression types.
        for &ty in checked.local_ty.iter().chain(checked.pat_ty.iter()) {
            mark_compound_embedded_params(checked_tys, ty, facts, local_use.as_mut_slice(), &mut embed_stack, false)?;
        }
        for (idx, &ty) in checked.expr_ty.iter().enumerate() {
            if direct_call_callees.as_slice().get(idx) == Some(&true) && matches!(checked_tys.node(ty), Ok(PNode::FnDef(..))) {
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

        cx.walk_body(view, checked, Some(direct_call_callees.as_slice()))?;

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
                let mark_expr_concrete = |cx: &mut CheckedWalkCx<'_, '_, '_, '_>, e: blaze_typeck::ExprId| -> Result<(), PolyError> {
                    if let Some(&ty) = checked.expr_ty.get(e.ix()) {
                        cx.walk_ty(ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
                    }
                    // Typeck writeback sorts adjustments by expression.
                    let first = adj_exprs.partition_point(|id| *id < e);
                    let end = adj_exprs.partition_point(|id| *id <= e);
                    for &adj_ty in adj_tys.get(first..end).ok_or(PolyError::TableFull)? {
                        cx.walk_ty(adj_ty, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::UNANALYZED_CALLEE)?;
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
                use blaze_typeck::Expr;
                if let Expr::Call { callee, args } | Expr::MethodCall { receiver: callee, args, .. } = expr {
                    let separate_receiver = overloaded_call || matches!(expr, Expr::MethodCall { .. });
                    if separate_receiver && !skip_receiver {
                        mark_expr_concrete(cx, callee)?;
                    }
                    if let Some(arg_exprs) = view.expr_lists.get(args.range()) {
                        let start = usize::from(!separate_receiver && skip_receiver);
                        for &arg in arg_exprs.iter().skip(start) {
                            mark_expr_concrete(cx, arg)?;
                        }
                    }
                } else if let Expr::Binary { lhs, rhs, .. } | Expr::AssignOp { lhs, rhs, .. }
                    | Expr::Index { base: lhs, index: rhs } = expr
                {
                    if !skip_receiver {
                        mark_expr_concrete(cx, lhs)?;
                    }
                    mark_expr_concrete(cx, rhs)?;
                } else if !skip_receiver {
                    if let Expr::Unary { operand, .. } = expr {
                        mark_expr_concrete(cx, operand)?;
                    }
                }
                Ok(())
            }
        };

        // Index by the checked table's immutable argument slices. Keep output
        // rows in encounter order, including traits consulted for discarded bounds.
        let mut seen_traits = Covariant::new(blaze_hash::cap::Set::new(), alloc);
        let mut bound_index = Covariant::new(blaze_hash::cap::Map::<(u32, ItemKey, &[PTy]), usize>::new(), alloc);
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
                    if matches!(which, Which::Offset | Which::ArithOffset) {
                        return witness_layout_arguments(cx, arg_list, false, true);
                    }
                    if matches!(which,
                        Which::SizeOf | Which::AlignOf | Which::SizeOfVal | Which::AlignOfVal
                        | Which::Copy | Which::CopyNonoverlapping | Which::WriteBytes
                        | Which::ReadViaCopy | Which::WriteViaMove
                        | Which::PtrOffsetFrom | Which::PtrOffsetFromUnsigned
                        | Which::VolatileCopyMemory | Which::VolatileCopyNonoverlappingMemory
                        | Which::VolatileSetMemory | Which::Forget
                    ) {
                        return witness_layout_arguments(cx, arg_list, matches!(which, Which::Forget), false);
                    }
                    if IntrinsicClass::of(which) == IntrinsicClass::LayoutOnly {
                        return cx.walk_list(arg_list, WalkCtx::Concrete, ParamUse::BY_VALUE, ParamUse::VALUE_OP);
                    }
                    return cx.visit_callee_item(callee_item, arg_list);
                }
                if facts.witness_constructor(callee_item) {
                    return Ok(());
                }
                let items = checked_tys
                    .list(arg_list)
                    .map_err(|_| PolyError::TyList(arg_list))?;
                let Some((&receiver, tail)) = items.split_first() else {
                    walk_call_boundary(cx, call_expr, overloaded_call, false)?;
                    return Ok(());
                };
                if let Some(trait_key) = facts.trait_of_method(callee_item) {
                    let mut witness_ok = false;
                    if facts.trait_method_direct_witness_ok(callee_item) {
                        if let Ok(PNode::Param(p)) = checked_tys.node(receiver) {
                            if p < param_count {
                                let mut tail_ground = true;
                                for &tail_ty in tail {
                                    if !is_strictly_ground_ty(checked_tys, tail_ty, &mut ground_stack)? {
                                        tail_ground = false;
                                        break;
                                    }
                                }
                                if tail_ground {
                                    if let Ok(shape) = blaze_build::vtable::Shape::of(trait_key, |t| facts.object_trait(t), alloc) {
                                        if let Some((slot, false)) = shape.slot_info(callee_item) {
                                            if slot < 64 {
                                                let slot_bit = 1u64 << slot;
                                                if seen_traits.insert(trait_key) {
                                                    consulted_traits.push(trait_key);
                                                }
                                                let key = (p, trait_key, tail);
                                                if let Some(&index) = bound_index.get().0.get(&key) {
                                                    raw_bounds.get_mut(index).ok_or(PolyError::TyList(arg_list))?.slot_mask |= slot_bit;
                                                } else {
                                                    let _ = bound_index.insert(key, raw_bounds.len());
                                                    let start = u32::try_from(bound_arg_tys.len()).map_err(|_| PolyError::TableFull)?;
                                                    let args_len = u32::try_from(tail.len()).map_err(|_| PolyError::TyList(arg_list))?;
                                                    start.checked_add(args_len).ok_or(PolyError::TableFull)?;
                                                    bound_arg_tys.extend_from_slice(tail);
                                                    raw_bounds.push(WitnessBoundSpec {
                                                        param_index: p,
                                                        trait_: trait_key,
                                                        args_start: start,
                                                        args_len,
                                                        slot_mask: slot_bit,
                                                    });
                                                }
                                                cx.mark_param(p, ParamUse::WITNESS_REF)?;
                                                witness_ok = true;
                                            }
                                        }
                                    }
                                }
                            }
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
                if let Some(&ty) = checked.expr_ty.get(callee_expr.ix()) {
                    if let Ok(PNode::FnDef(k, l)) = checked_tys.node(ty) {
                        visit_witness_callee(&mut cx, call_expr, false, k, l)?;
                    }
                }
            }
        }
    }

    // 8. Finalize per-parameter levels and retain witness bounds for `WitnessRef` and `WitnessByVal`.
    let mut levels = Covariant::new(with alloc = alloc { CapVec::with_capacity(u32_idx(param_count)) }, alloc);
    let mut has_witness_param = false;
    for &u in local_use.iter() {
        let lvl = u.level();
        if matches!(lvl, CanonLevel::WitnessRef | CanonLevel::WitnessByVal) {
            has_witness_param = true;
            with alloc = alloc { levels.push(lvl) }
        } else {
            with alloc = alloc { levels.push(CanonLevel::Concrete) }
        }
    }
    if !has_witness_param {
        return Ok(None);
    }

    let mut bounds = raw_bounds;
    let mut has_bound = Covariant::new(CapVec::new(), alloc);
    with alloc = alloc { has_bound.resize(levels.len(), false) }
    let mut kept = 0;
    for read in 0..bounds.len() {
        let bound = *bounds.as_slice().get(read).ok_or(PolyError::TableFull)?;
        let p = u32_idx(bound.param_index);
        let invalid = PolyError::ParamOutOfRange { index: bound.param_index, param_count };
        if matches!(levels.as_slice().get(p).ok_or(invalid)?, CanonLevel::WitnessRef | CanonLevel::WitnessByVal) {
            *has_bound.get_mut(p).ok_or(invalid)? = true;
            if kept != read {
                *bounds.get_mut(kept).ok_or(PolyError::TableFull)? = bound;
            }
            kept += 1;
        }
    }
    bounds.truncate(kept);
    for (param_index, (&level, &bound)) in levels.iter().zip(has_bound.iter()).enumerate() {
        if level == CanonLevel::WitnessByVal && !bound {
            with alloc = alloc {
                bounds.push(WitnessBoundSpec {
                    param_index: u32::try_from(param_index).map_err(|_| PolyError::TableFull)?,
                    trait_: blaze_build::vtable::WITNESS_LAYOUT_PRINCIPAL,
                    args_start: 0,
                    args_len: 0,
                    slot_mask: 0,
                });
            }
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
            let total = blaze_own::blaze_int::Cast::<usize, u128>::widen(self.total_instances);
            let unique = blaze_own::blaze_int::Cast::<usize, u128>::widen(self.unique_canonical);
            blaze_own::blaze_int::Cast::<u128, usize>::saturate(total * 100 / unique)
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
        let is_new = with alloc = self.alloc { self.insert_symbol(sym)? };
        self.stats.total_instances = self.stats.total_instances.saturating_add(1);
        self.stats.collapsed_params = self.stats.collapsed_params.saturating_add(canon.canonicalized_count());
        if is_new {
            self.stats.unique_canonical += 1;
        } else {
            self.stats.deduplicated_instances = self.stats.deduplicated_instances.saturating_add(1);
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

    fn insert_symbol(&mut self, sym: Symbol) -> Result<bool, PolyError> using alloc: Alloc<'_> {
        if self.symbols.len() >= self.slots.len() / 2 {
            let new_len = self.slots.len().checked_mul(2).ok_or(PolyError::TableFull)?.max(16);
            self.slots.clear();
            self.slots.resize(new_len, 0);
            let mask = new_len - 1;
            for (row, s) in self.symbols.iter().enumerate() {
                let mut at = sym_slot(*s, mask);
                loop {
                    let slot = self.slots.get_mut(at).ok_or(PolyError::TableFull)?;
                    if *slot == 0 {
                        *slot = u32::try_from(row + 1).map_err(|_| PolyError::TableFull)?;
                        break;
                    }
                    at = (at + 1) & mask;
                }
            }
        }
        let mask = self.slots.len() - 1;
        let mut at = sym_slot(sym, mask);
        loop {
            let slot = self.slots.get_mut(at).ok_or(PolyError::TableFull)?;
            if *slot == 0 {
                let link = u32::try_from(self.symbols.len() + 1).map_err(|_| PolyError::TableFull)?;
                self.symbols.push(sym);
                *slot = link;
                return Ok(true);
            }
            if self.symbols.as_slice().get(u32_idx(*slot) - 1).ok_or(PolyError::TableFull)? == &sym {
                return Ok(false);
            }
            at = (at + 1) & mask;
        }
    }
}

#[inline]
fn sym_slot(s: Symbol, mask: usize) -> usize {
    let [a, b, c, d, e, f, g, h, ..] = s.0;
    // Only the low bits selected by the table mask are part of the slot.
    blaze_own::Int::truncate_to::<usize>(u64::from_le_bytes([a, b, c, d, e, f, g, h])) & mask
}

// ---------------------------------------------------------------------------
// Internal Shared-Forest Encoder for Concrete PTy Arguments (Rule 25)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct ForestFrame {
    ty: PTy,
    head_at: usize,
    kids_at: u32,
    kids_len: u32,
    done_at: u32,
}

fn encode_ground_forest(
    top: &[PTy],
    ground: PTys<'_>,
    out: &mut Covariant<'_, CapVec<u8>>,
) -> Result<(), PolyError> using alloc: Alloc<'_> {
    use blaze_format::WriteBuffer;
    let top_len = u32::try_from(top.len()).map_err(|_| PolyError::ForestTooLarge {
        nodes: 0, bytes: top.len().saturating_mul(4),
    })?;
    out.extend_from_slice(&top_len.to_le_bytes());
    let count_at = out.len();
    out.extend_from_slice(&0u32.to_le_bytes());
    let base = out.len();

    let mut spans = Covariant::new(CapVec::new(), alloc);
    let mut by_bytes = Covariant::new(blaze_hash::cap::Map::new(), alloc);
    let mut memo = Covariant::new(blaze_hash::cap::Map::<PTy, u32>::new(), alloc);
    // Pending heads stack in the same buffer. Closing a child restores its parent's bytes.
    let mut node_buf = Covariant::new(CapVec::new(), alloc);
    let mut frames = Covariant::new(CapVec::new(), alloc);
    let mut kids = Covariant::new(CapVec::new(), alloc);
    // Each completed subtree leaves one ID. Completed roots stay below the active frames.
    let mut done = Covariant::new(CapVec::<u32>::with_capacity(top.len().min(u32_idx(MAX_GENERIC_PARAMS))), alloc);

    for &root in top {
        if let Some(&existing) = memo.get().0.get(&root) {
            done.push(existing);
            continue;
        }
        open_forest_node(root, ground, &mut node_buf, &mut frames, &mut kids, &done)?;
        while let Some(&f) = frames.last() {
            let have = done.len().checked_sub(u32_idx(f.done_at)).ok_or(PolyError::Ty(f.ty))?;
            if have < u32_idx(f.kids_len) {
                let at = u32_idx(f.kids_at).checked_add(have).ok_or(PolyError::Ty(f.ty))?;
                let child = *kids.as_slice().get(at).ok_or(PolyError::Ty(f.ty))?;
                match memo.get().0.get(&child) {
                    Some(&id) => done.push(id),
                    None => open_forest_node(child, ground, &mut node_buf, &mut frames, &mut kids, &done)?,
                }
                continue;
            }
            node_buf.extend_from_slice(&f.kids_len.to_le_bytes());
            for id in done.as_slice().get(u32_idx(f.done_at)..).ok_or(PolyError::Ty(f.ty))? {
                node_buf.extend_from_slice(&id.to_le_bytes());
            }
            let bytes = node_buf.as_slice().get(f.head_at..).ok_or(PolyError::Ty(f.ty))?;
            let id = write_forest_node(&mut spans, &mut by_bytes, bytes, out, base)?;
            memo.insert(f.ty, id);
            node_buf.truncate(f.head_at);
            kids.truncate(u32_idx(f.kids_at));
            done.truncate(u32_idx(f.done_at));
            done.push(id);
            frames.pop();
        }
    }

    let count = u32::try_from(spans.len()).map_err(|_| PolyError::TableFull)?;
    out.as_mut_slice().get_mut(count_at..base).ok_or(PolyError::TableFull)?.copy_from_slice(&count.to_le_bytes());
    for &r in done.iter() {
        out.extend_from_slice(&r.to_le_bytes());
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
    let head_at = node_buf.len();
    encode_pnode_head(node, node_buf, true)?;
    let kids_at = kids.len();
    ground.children_of(node, &mut TypeChildren(kids, alloc)).map_err(|_| PolyError::NotGround { what: "a type's list past the ground table" })?;
    let kids_len = kids.len() - kids_at;
    frames.push(ForestFrame {
        ty,
        head_at,
        kids_at: u32::try_from(kids_at).map_err(|_| PolyError::TableFull)?,
        kids_len: u32::try_from(kids_len).map_err(|_| PolyError::TableFull)?,
        done_at: u32::try_from(done.len()).map_err(|_| PolyError::TableFull)?,
    });
    Ok(())
}

/// Signatures and concrete forests share scalar tag bytes. Only signatures admit unresolved nodes.
fn encode_pnode_head(node: PNode, out: &mut CapVec<u8>, ground: bool) -> Result<(), PolyError> using alloc: Alloc<'_> {
    match node {
        PNode::Bool => out.push(0),
        PNode::Char => out.push(1),
        PNode::Int(i) => out.extend_from_slice(&[2, i.code_u8()]),
        PNode::Uint(u) => out.extend_from_slice(&[3, u.code_u8()]),
        PNode::Float(x) => out.extend_from_slice(&[4, crate::front2::head_record::float_tag(x)]),
        PNode::Str => out.push(5),
        PNode::Never => out.push(6),
        PNode::Tuple(_) => out.push(7),
        PNode::Ref(m, _) => out.extend_from_slice(&[8, crate::front2::head_record::mutbl_tag(m)]),
        // Ground forests reserve 27 for OutRef. Signature streams use 27 for Param.
        PNode::OutRef(_) => out.push(if ground { 27 } else { 33 }),
        PNode::Ptr(m, _) => out.extend_from_slice(&[9, crate::front2::head_record::mutbl_tag(m)]),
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
        PNode::Future(..) if ground => return Err(PolyError::NotGround { what: "async block future" }),
        PNode::Param(_) if ground => return Err(PolyError::NotGround { what: "generic type parameter" }),
        PNode::ConstParam(_) if ground => return Err(PolyError::NotGround { what: "const generic parameter" }),
        PNode::Alias { .. } if ground => return Err(PolyError::NotGround { what: "unnormalized projection" }),
        PNode::Opaque(..) if ground => return Err(PolyError::NotGround { what: "opaque type" }),
        PNode::Infer if ground => return Err(PolyError::NotGround { what: "inference hole" }),
        PNode::Error if ground => return Err(PolyError::NotGround { what: "error type" }),
        PNode::Future(expr, ..) => {
            out.push(22);
            out.extend_from_slice(&expr.0.to_le_bytes());
        }
        PNode::Param(i) => {
            out.push(27);
            out.extend_from_slice(&i.to_le_bytes());
        }
        PNode::ConstParam(i) => {
            out.push(28);
            out.extend_from_slice(&i.to_le_bytes());
        }
        PNode::Alias { trait_, name, .. } => {
            out.push(29);
            out.extend_from_slice(&trait_.0.to_le_bytes());
            out.extend_from_slice(&name.0.to_le_bytes());
        }
        PNode::Opaque(k, _) => {
            out.push(30);
            out.extend_from_slice(&k.0.to_le_bytes());
        }
        PNode::Infer => out.push(31),
        PNode::Error => out.push(32),
    }
    Ok(())
}

fn write_forest_node(
    spans: &mut CapVec<(u32, u32, u32)>,
    by_bytes: &mut blaze_hash::cap::Map<u64, u32>,
    node_bytes: &[u8],
    out: &mut Covariant<'_, CapVec<u8>>,
    base: usize,
) -> Result<u32, PolyError> using alloc: Alloc<'_> {
    use blaze_format::WriteBuffer;
    // Hashes only index collision chains. Compare the complete encoded bytes for identity.
    // Links are one-based so zero terminates a chain, while IDs on the wire start at zero.
    let head = by_bytes.entry(blaze_hash::fnv1a_64(node_bytes)).or_insert(0);
    let mut link = *head;
    while link != 0 {
        let &(start, len, next) = spans.as_slice().get(u32_idx(link) - 1).ok_or(PolyError::TableFull)?;
        let at = base.checked_add(u32_idx(start)).ok_or(PolyError::TableFull)?;
        let end = at.checked_add(u32_idx(len)).ok_or(PolyError::TableFull)?;
        if out.as_slice().get(at..end).ok_or(PolyError::TableFull)? == node_bytes {
            return Ok(link - 1);
        }
        link = next;
    }
    let row = u32::try_from(spans.len()).map_err(|_| PolyError::TableFull)?;
    let start = out.len().checked_sub(base).ok_or(PolyError::TableFull)?;
    let bytes = start.saturating_add(node_bytes.len());
    if row >= NAME_MOST_NODES || bytes > NAME_MOST_BYTES {
        return Err(PolyError::ForestTooLarge { nodes: row.saturating_add(1), bytes });
    }
    let start = u32::try_from(start).map_err(|_| PolyError::TableFull)?;
    let len = u32::try_from(node_bytes.len()).map_err(|_| PolyError::TableFull)?;
    out.extend_from_slice(node_bytes);
    spans.push((start, len, *head));
    *head = row + 1;
    Ok(row)
}

// ---------------------------------------------------------------------------
// Thorough Unit Tests & Soundness Controls (Rule 23)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::{
        AbiClass, AdtDefInput, AdtGraphSummary, AdtParamUse, Alloc, AnalysisFacts, ArgInfo, CallEdge,
        CanonLevel, CanonTable, CanonTy, CapVec, CheckedWalkCx, Covariant, FloatTy, FnAnalysis, IntTy, ItemKey,
        LayoutShape, List, Mutbl, NicheShape, NoFacts, OPAQUE_THIN_FOREIGN_KEY, PNode, PTy, PTys, ParamUse,
        PolyError, PortableTys, SyntaxKind, UintTy, WalkCtx, Which, WitnessFreePlan, analyze_adt_graph,
        analyze_witness_free_plan, analyze_witness_free_text, canonical_fn_symbol, canonical_representative_pty,
        canonical_symbol_of_bytes, canonicalize_args, canonicalize_canon, canonicalize_instance_key,
        canonicalize_instance_to_ground, combine_adt_ctx, encode_canonical_instance,
        encode_canonical_instance_in, poly_body_text_digest, propagate_call_graph, tokens_are,
    };

    use blaze_build::layout::{LayoutCx, LayoutFacts, Layouts, Missing, ReprAttrs, ValidRange};
    use blaze_typeck::{Adt, Name};

    const PHANTOM_DATA: ItemKey = ItemKey(0xA001);
    const NON_NULL: ItemKey = ItemKey(0xA002);
    const UNIQUE: ItemKey = ItemKey(0xA003);
    const RAW_VEC: ItemKey = ItemKey(0xA004);
    const VEC: ItemKey = ItemKey(0xA005);
    const OPTION: ItemKey = ItemKey(0xA006);
    const WITH_ASSOC: ItemKey = ItemKey(0xA008);
    const FOO: ItemKey = ItemKey(0xB001);
    const STRING_ADT: ItemKey = ItemKey(0xB004);

    const TRAIT_ITERATOR: ItemKey = ItemKey(0xC002);

    const FN_LOG_DROP: ItemKey = ItemKey(0xE001);

    struct TestFacts;

    impl AnalysisFacts for TestFacts {
        fn phantom_data(&self) -> Option<ItemKey> {
            Some(PHANTOM_DATA)
        }

        fn non_null(&self) -> Option<ItemKey> {
            Some(NON_NULL)
        }

        fn adt_summary(&self, adt: ItemKey) -> Option<(&[AdtParamUse], bool)> {
            if adt == VEC {
                Some((&[AdtParamUse::OpaquePtr], true))
            } else {
                None
            }
        }
    }

    fn test_frame() -> blaze_mem::Frame {
        crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "test frame")
    }

    mod poly_dedup_tests {
        use super::test_frame;
        use super::super::{
            AbiClass, Alloc, ArgInfo, CanonTable, CanonTy, ContentId, ItemKey, LayoutShape, List, Mutbl,
            NicheShape, OptTier, PNode, ParamUse, PolyDedupDecision, PolyError, PolyGuardPlant,
            PolyOptOutReason, PolyShapeKey, PortableTys, Symbol, UintTy, canonical_fn_symbol,
            canonical_representative_pty, evaluate_poly_dedup, evaluate_poly_dedup_planted, fmt,
        };
        use blaze_sim::{Broken, Config, Point, Tape};

        blaze_sim::points! {
            enum PolyPoint {
                LayoutShared,
                OpaqueShared,
                UnusedDropShared,
                UnobservedDropShared,
                ReflectionGuard,
                DropGuard,
                TraitGuard,
                HotGuard,
                AbiGuard,
                NicheGuard,
                UnsizedGuard,
                SignatureGuard,
                OpaqueOperationGuard,
                UnchangedGuard,
                LayoutIdentity,
                ForestIdentity,
            }
        }

        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        enum PolyBroken {
            Decision,
            Sharing,
            ReflectionShared,
            DropShared,
            TraitShared,
            AbiShared,
            ShapeIdentity,
        }

        impl fmt::Display for PolyBroken {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str(match self {
                    Self::Decision => "sharing decision differs from the semantic oracle",
                    Self::Sharing => "equivalent arguments did not share the canonical identity",
                    Self::ReflectionShared => "reflection-sensitive code shared a shape",
                    Self::DropShared => "observed type-specific drop glue shared a shape",
                    Self::TraitShared => "trait dispatch shared without a witness",
                    Self::AbiShared => "ABI-incompatible code shared a shape",
                    Self::ShapeIdentity => "shape key omitted a layout or structural input",
                })
            }
        }

        blaze_sim::plants! {
            impl PolyGuardPlant breaks PolyBroken {
                None,
                IgnoreNominalIdentity => PolyBroken::ReflectionShared,
                IgnoreDropGlue => PolyBroken::DropShared,
                IgnoreTraitDispatch => PolyBroken::TraitShared,
                IgnoreAbiAndNiche => PolyBroken::AbiShared,
            }
        }

        fn decide<'a>(
            item: ItemKey,
            args: &[ArgInfo],
            usage: &[ParamUse],
            ground: &mut PortableTys<'_>,
            alloc: Alloc<'a>,
            tier: OptTier,
            plant: PolyGuardPlant,
        ) -> PolyDedupDecision<'a> {
            let decision = if plant == PolyGuardPlant::None {
                crate::must_ok(evaluate_poly_dedup(item, args, usage, ground, alloc, tier), "evaluate poly dedup")
            } else {
                crate::must_ok(evaluate_poly_dedup_planted(item, args, usage, ground, alloc, tier, plant), "evaluate poly dedup planted")
            };
            if let PolyDedupDecision::Deduplicate { shape_key, canonical, .. } = &decision {
                assert_eq!(*shape_key, crate::must_ok(PolyShapeKey::from_canon(canonical.canon.as_slice(), ground.view(), alloc), "canonical shape key"));
                assert_eq!(canonical.symbol, crate::must_ok(canonical_fn_symbol(item, canonical.canon.as_slice(), ground.view(), alloc), "canonical fn symbol"));
            }
            decision
        }

        fn sharing_key(decision: PolyDedupDecision<'_>, item: ItemKey, tier: OptTier) -> Result<(PolyShapeKey, Symbol), Broken<PolyBroken>> {
            match decision {
                PolyDedupDecision::Deduplicate { item: got_item, shape_key, opt_tier, canonical }
                    if got_item == item && opt_tier == tier && canonical.shape_key == shape_key
                        && canonical.is_canonicalized && canonical.lir_signature_invariant =>
                {
                    Ok((shape_key, canonical.symbol))
                }
                PolyDedupDecision::Deduplicate { .. } | PolyDedupDecision::OptOut { .. } => {
                    Err(Broken::Oracle(PolyBroken::Decision))
                }
            }
        }

        /// The invariant: observed nominal, drop, dispatch and ABI facts force concrete code.
        /// Equivalent eligible layouts share, including across independent type tables.
        fn run_poly(tape: &Tape, plant: PolyGuardPlant) -> Result<(), Broken<PolyBroken>> {
            let frame = test_frame();
            let erased = blaze_own::Erased::new(&frame);
            let alloc = erased.handle();
            let mut ground = PortableTys::new_in(alloc);
            let padding = tape.int_in(0..=8u32, "unrelated interned types");
            for i in 0..padding {
                crate::must_ok(ground.intern(PNode::Foreign(ItemKey(0x9000 + u128::from(i)))), "intern type");
            }
            let a = crate::must_ok(ground.intern(PNode::Adt(ItemKey(0xD001), List::EMPTY)), "intern type");
            let b = crate::must_ok(ground.intern(PNode::Adt(ItemKey(0xD002), List::EMPTY)), "intern type");
            let item = ItemKey(tape.int_in(0xF001..=0xF010u128, "generic item"));
            let tier = if tape.coin("cold body") { OptTier::Cold } else { OptTier::Baseline };
            let shape = match tape.below(11, "layout class") {
                0 => LayoutShape::INT64,
                1 => LayoutShape::NON_NULL_PTR,
                2 => LayoutShape::FLOAT64,
                3 => LayoutShape::plain(16, 8, AbiClass::Indirect),
                4 => LayoutShape::plain(1, 1, AbiClass::Int8Sext),
                5 => LayoutShape::plain(1, 1, AbiClass::Int8Zext),
                6 => LayoutShape::with_niche(1, 1, AbiClass::Int8Zext, NicheShape::BOOL),
                7 => LayoutShape::with_niche(4, 4, AbiClass::Int32, NicheShape::CHAR),
                8 => LayoutShape::plain(4, 4, AbiClass::Float32),
                9 => LayoutShape::plain(16, 8, AbiClass::WideSlice),
                _ => LayoutShape::PTR64,
            };
            let args = [ArgInfo::sized(a, shape, false), ArgInfo::sized(b, shape, false)];

            // Rotate the semantic cases: every passing run must actually exercise every guard,
            // while table padding, item, tier and shape are tape-controlled and shrinkable.
            let start = tape.below(16, "first semantic case");
            for step in 0..16 {
                let scenario = (start + step) % 16;
                if scenario <= 3 {
                    let (u, point, mut left, mut right) = match scenario {
                        0 => (ParamUse::BY_VALUE, PolyPoint::LayoutShared, args[0], args[1]),
                        1 => (ParamUse::OPAQUE_PTR, PolyPoint::OpaqueShared, args[0], args[1]),
                        2 => (ParamUse::PHANTOM, PolyPoint::UnusedDropShared,
                            ArgInfo::unsized_ty(a, true), ArgInfo::unsized_ty(b, true)),
                        _ => (ParamUse::SIZE_ALIGN, PolyPoint::UnobservedDropShared, args[0], args[1]),
                    };
                    if scenario == 1 || scenario == 3 {
                        left.needs_drop = true;
                        right.needs_drop = true;
                    }
                    let k1 = sharing_key(decide(item, &[left], &[u], &mut ground, alloc, tier, plant), item, tier)?;
                    let k2 = sharing_key(decide(item, &[right], &[u], &mut ground, alloc, tier, plant), item, tier)?;
                    if k1 != k2 {
                        return Err(Broken::Oracle(PolyBroken::Sharing));
                    }
                    if scenario == 0 {
                        let rep = crate::must_some(crate::must_ok(canonical_representative_pty(CanonTy::Layout(shape), &mut ground), "canonical representative pty"), "canonical layout representative");
                        let decision = decide(item, &[ArgInfo::sized(rep, shape, false)], &[u], &mut ground, alloc, tier, plant);
                        if let PolyDedupDecision::Deduplicate { canonical, .. } = &decision {
                            assert!(!canonical.rep_changed, "an already canonical representative must still share");
                        }
                        if sharing_key(decision, item, tier)? != k1 {
                            return Err(Broken::Oracle(PolyBroken::Sharing));
                        }
                    }
                    tape.reach(point);
                    continue;
                }
                if scenario == 14 {
                    for field in 0..9 {
                        let changed = match field {
                            0 => LayoutShape { size: shape.size + 1, ..shape },
                            1 => LayoutShape { align: shape.align * 2, ..shape },
                            2 => LayoutShape { abi: if shape.abi == AbiClass::Float64 { AbiClass::Int64 } else { AbiClass::Float64 }, ..shape },
                            3 => LayoutShape { uninhabited: true, ..shape },
                            _ => {
                                let mut niche = NicheShape::NON_NULL_PTR;
                                match field {
                                    4 => niche.offset = 1,
                                    5 => niche.scalar_bytes = 4,
                                    6 => niche.valid_start = 2,
                                    7 => niche.valid_end -= 1,
                                    _ => niche.valid_end = (1u128 << 100) + 1,
                                }
                                LayoutShape { niche: Some(niche), ..shape }
                            }
                        };
                        let k1 = crate::must_ok(PolyShapeKey::from_canon(&[CanonTy::Layout(shape)], ground.view(), alloc), "canonical shape key");
                        let k2 = crate::must_ok(PolyShapeKey::from_canon(&[CanonTy::Layout(changed)], ground.view(), alloc), "canonical shape key");
                        if k1 == k2 {
                            return Err(Broken::Oracle(PolyBroken::ShapeIdentity));
                        }
                    }
                    let k1 = sharing_key(decide(item, &args[..1], &[ParamUse::BY_VALUE], &mut ground, alloc, tier, plant), item, tier)?;
                    let other = ItemKey(item.0 + 1);
                    let k2 = sharing_key(decide(other, &args[..1], &[ParamUse::BY_VALUE], &mut ground, alloc, tier, plant), other, tier)?;
                    if k1.0 != k2.0 || k1.1 == k2.1 {
                        return Err(Broken::Oracle(PolyBroken::ShapeIdentity));
                    }
                    tape.reach(PolyPoint::LayoutIdentity);
                    continue;
                }
                if scenario == 15 {
                    let mut other = PortableTys::new_in(alloc);
                    let other_b = crate::must_ok(other.intern(PNode::Adt(ItemKey(0xD002), List::EMPTY)), "intern type");
                    let other_a = crate::must_ok(other.intern(PNode::Adt(ItemKey(0xD001), List::EMPTY)), "intern type");
                    let roots = crate::must_ok(ground.intern_list(&[a, b, a]), "intern type list");
                    let other_roots = crate::must_ok(other.intern_list(&[other_a, other_b, other_a]), "intern type list");
                    let tuple = crate::must_ok(ground.intern(PNode::Tuple(roots)), "intern type");
                    let other_tuple = crate::must_ok(other.intern(PNode::Tuple(other_roots)), "intern type");
                    let canon = [CanonTy::Concrete(tuple), CanonTy::Concrete(a), CanonTy::Layout(shape)];
                    let other_canon = [CanonTy::Concrete(other_tuple), CanonTy::Concrete(other_a), CanonTy::Layout(shape)];
                    let k1 = crate::must_ok(PolyShapeKey::from_canon(&canon, ground.view(), alloc), "canonical shape key");
                    let k2 = crate::must_ok(PolyShapeKey::from_canon(&other_canon, other.view(), alloc), "canonical shape key");
                    let reordered = [CanonTy::Concrete(a), CanonTy::Concrete(tuple), CanonTy::Layout(shape)];
                    let different = [CanonTy::Concrete(tuple), CanonTy::Concrete(b), CanonTy::Layout(shape)];
                    if k1 != k2
                        || k1 == crate::must_ok(PolyShapeKey::from_canon(&reordered, ground.view(), alloc), "canonical shape key")
                        || k1 == crate::must_ok(PolyShapeKey::from_canon(&different, ground.view(), alloc), "canonical shape key")
                    {
                        return Err(Broken::Oracle(PolyBroken::ShapeIdentity));
                    }
                    tape.reach(PolyPoint::ForestIdentity);
                    continue;
                }

                let mut arg = args[0];
                let mut use_ = ParamUse::BY_VALUE;
                let mut decision_tier = tier;
                let (reason, point, broken) = match scenario {
                    4 => {
                        use_ |= ParamUse::REFLECTION;
                        (PolyOptOutReason::NominalIdentity, PolyPoint::ReflectionGuard, PolyBroken::ReflectionShared)
                    }
                    5 => {
                        arg.needs_drop = true;
                        use_ |= ParamUse::DROP_GLUE;
                        (PolyOptOutReason::DistinctDropGlue, PolyPoint::DropGuard, PolyBroken::DropShared)
                    }
                    6 => {
                        use_ |= if tape.coin("witness dispatch") { ParamUse::WITNESS_REF } else { ParamUse::TRAIT_DISPATCH };
                        (PolyOptOutReason::MonomorphicTraitDispatch, PolyPoint::TraitGuard, PolyBroken::TraitShared)
                    }
                    7 => {
                        decision_tier = OptTier::Hot;
                        (PolyOptOutReason::HotPgoSpecialization, PolyPoint::HotGuard, PolyBroken::Decision)
                    }
                    8 => {
                        if tape.coin("unsupported layout ABI") {
                            arg.layout = None;
                        } else {
                            use_ |= ParamUse::NON_RUST_ABI;
                        }
                        (PolyOptOutReason::AbiOrLayoutIncompatible, PolyPoint::AbiGuard, PolyBroken::AbiShared)
                    }
                    9 => {
                        arg.layout = Some(LayoutShape::with_niche(8, 8, AbiClass::Indirect,
                            NicheShape { offset: 4, ..NicheShape::NON_NULL_PTR }));
                        (PolyOptOutReason::AbiOrLayoutIncompatible, PolyPoint::NicheGuard, PolyBroken::AbiShared)
                    }
                    10 => {
                        if tape.coin("unsized metadata operation") {
                            use_ |= ParamUse::UNSIZED_META;
                        } else {
                            use_ = ParamUse::OPAQUE_PTR;
                            arg = ArgInfo::unsized_ty(a, false);
                        }
                        (PolyOptOutReason::AbiOrLayoutIncompatible, PolyPoint::UnsizedGuard, PolyBroken::AbiShared)
                    }
                    11 => {
                        arg = if tape.coin("integer passed as pointer") {
                            ArgInfo::sized(a, LayoutShape::INT64, false).with_lir_ptr_scalar(true)
                        } else {
                            ArgInfo::sized(a, LayoutShape::NON_NULL_PTR, false).with_lir_ptr_scalar(false)
                        };
                        (PolyOptOutReason::AbiOrLayoutIncompatible, PolyPoint::SignatureGuard, PolyBroken::AbiShared)
                    }
                    12 => {
                        use_ |= match tape.below(4, "opaque operation kind") {
                            0 => ParamUse::VALUE_OP,
                            1 => ParamUse::UNANALYZED_CALLEE,
                            2 => ParamUse::CONST_PARAM,
                            _ => ParamUse::from_bits(1 << 15),
                        };
                        (PolyOptOutReason::ValueOrCalleeOpaque, PolyPoint::OpaqueOperationGuard, PolyBroken::Decision)
                    }
                    _ => {
                        let int = crate::must_ok(ground.intern(PNode::Uint(UintTy::Usize)), "intern type");
                        let value = crate::must_ok(ground.intern(PNode::ConstValue { ty: int, bits: 3 }), "intern type");
                        arg = ArgInfo::const_arg(value);
                        use_ = ParamUse::NONE;
                        (PolyOptOutReason::NotGenericOrUnchanged, PolyPoint::UnchangedGuard, PolyBroken::Decision)
                    }
                };
                match decide(item, &[arg], &[use_], &mut ground, alloc, decision_tier, plant) {
                    PolyDedupDecision::OptOut { reason: got } if got == reason => tape.reach(point),
                    PolyDedupDecision::Deduplicate { .. } => return Err(Broken::Oracle(broken)),
                    PolyDedupDecision::OptOut { .. } => return Err(Broken::Oracle(PolyBroken::Decision)),
                }
            }
            Ok(())
        }

        const POLY_CONFIG: Config = Config::cases(200).must_reach_points(<PolyPoint as Point>::IDS);

        #[test]
        fn non_dropping_vec_and_option_methods_share_ref_and_box_keys() {
            use crate::code_records::{Builder, PolyKeyParts, Settings, TierName, poly_code_key};

            let frame = test_frame();
            let erased = blaze_own::Erased::new(&frame);
            let alloc = erased.handle();
            let mut ground = PortableTys::new_in(alloc);
            let a = crate::must_ok(ground.intern(PNode::Adt(ItemKey(1), List::EMPTY)), "intern type");
            let b = crate::must_ok(ground.intern(PNode::Adt(ItemKey(2), List::EMPTY)), "intern type");
            let ref_a = crate::must_ok(ground.intern(PNode::Ref(Mutbl::Not, a)), "intern type");
            let ref_b = crate::must_ok(ground.intern(PNode::Ref(Mutbl::Not, b)), "intern type");
            let a_args = crate::must_ok(ground.intern_list(&[a]), "intern type list");
            let b_args = crate::must_ok(ground.intern_list(&[b]), "intern type list");
            let box_c = crate::must_ok(ground.intern(PNode::Adt(ItemKey(3), a_args)), "intern type");
            let box_d = crate::must_ok(ground.intern(PNode::Adt(ItemKey(3), b_args)), "intern type");
            let args = [
                ArgInfo::sized(ref_a, LayoutShape::NON_NULL_PTR, false),
                ArgInfo::sized(ref_b, LayoutShape::NON_NULL_PTR, false),
                ArgInfo::sized(box_c, LayoutShape::NON_NULL_PTR, true),
            ];
            let builder = Builder {
                isa: blaze_emit::Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs },
                tier: TierName::Fast,
                settings: Settings::baseline(blaze_build::OverflowChecks::Off, blaze_build::Panic::Unwind),
                toolchain: blaze_toolchain::ToolchainId([7; 32]),
                producer: blaze_ids::producer::Producers::for_tests(b"poly layouts")
                    .get::<blaze_ids::producer::CodeBuilder>(),
                edition: crate::must_ok(edition::PackageEdition::of_manifest("2024"), "test edition"),
            };
            for item in [ItemKey(10), ItemKey(11)] { // Vec::get and Option::is_some
                let usage = [ParamUse::BY_VALUE | ParamUse::SIZE_ALIGN];
                let mut table = CanonTable::new_in(alloc);
                for tier in [OptTier::Cold, OptTier::Baseline] {
                    let mut first = None;
                    for arg in args {
                        let decision = crate::must_ok(evaluate_poly_dedup(item, &[arg], &usage, &mut ground, alloc, tier), "evaluate poly dedup");
                        let (shape_key, _) = crate::must_ok(sharing_key(decision, item, tier), "sharing key");
                        let key = poly_code_key(&PolyKeyParts {
                            item, shape_key, opt_tier: tier, body: ContentId([5; 32]), sink_variant: 0,
                        }, &builder);
                        assert_eq!(*first.get_or_insert((shape_key, key)), (shape_key, key));
                        crate::must_ok(table.intern(item, &usage, &[arg], ground.view(), alloc), "intern canonical instance");
                        assert!(matches!(
                            crate::must_ok(evaluate_poly_dedup(item, &[arg], &usage, &mut ground, alloc, OptTier::Hot), "evaluate poly dedup"),
                            PolyDedupDecision::OptOut { reason: PolyOptOutReason::HotPgoSpecialization },
                        ));
                    }
                }
                assert!(table.stats().deduplicated_instances > 0);
            }
            for item in [ItemKey(12), ItemKey(13)] { // Vec::clear and drop_val
                let usage = [ParamUse::BY_VALUE | ParamUse::DROP_GLUE];
                let drop_args = [args[2], ArgInfo::sized(box_d, LayoutShape::NON_NULL_PTR, true)];
                let mut table = CanonTable::new_in(alloc);
                let (ref_key, _) = crate::must_ok(table.intern(item, &usage, &args[..1], ground.view(), alloc), "intern canonical instance");
                let mut last = ref_key;
                for arg in drop_args {
                    assert!(matches!(
                        crate::must_ok(evaluate_poly_dedup(item, &[arg], &usage, &mut ground, alloc, OptTier::Cold), "evaluate poly dedup"),
                        PolyDedupDecision::OptOut { reason: PolyOptOutReason::DistinctDropGlue },
                    ));
                    let (key, is_new) = crate::must_ok(table.intern(item, &usage, &[arg], ground.view(), alloc), "intern canonical instance");
                    assert!(is_new);
                    assert_ne!(key, ref_key);
                    assert_ne!(key, last);
                    last = key;
                }
            }
        }

        #[test]
        fn poly_dedup_typed_points_dst() {
            blaze_sim::check(POLY_CONFIG, |tape| run_poly(tape, PolyGuardPlant::None));
        }

        #[test]
        fn poly_dedup_dst_catches_all_four_plants() {
            blaze_sim::controls(POLY_CONFIG, run_poly);
        }

        fn causal_guard(plant: PolyGuardPlant, usage: ParamUse, needs_drop: bool, tier: OptTier, reason: PolyOptOutReason) {
            let frame = test_frame();
            let erased = blaze_own::Erased::new(&frame);
            let alloc = erased.handle();
            let mut ground = PortableTys::new_in(alloc);
            let a = crate::must_ok(ground.intern(PNode::Adt(ItemKey(0xD001), List::EMPTY)), "intern type");
            let b = crate::must_ok(ground.intern(PNode::Adt(ItemKey(0xD002), List::EMPTY)), "intern type");
            let item = ItemKey(0xF001);
            let mut keys = [None, None];
            for (slot, ty) in keys.iter_mut().zip([a, b]) {
                let arg = ArgInfo::sized(ty, LayoutShape::INT64, needs_drop);
                assert!(matches!(
                    crate::must_ok(evaluate_poly_dedup(item, &[arg], &[usage], &mut ground, alloc, tier), "evaluate poly dedup"),
                    PolyDedupDecision::OptOut { reason: got } if got == reason
                ));
                let planted = crate::must_ok(evaluate_poly_dedup_planted(item, &[arg], &[usage], &mut ground, alloc, tier, plant), "evaluate poly dedup planted");
                *slot = Some(crate::must_ok(sharing_key(planted, item, tier), "sharing key"));
            }
            assert_eq!(keys[0], keys[1], "removing the guard must cause unsafe sharing");
        }

        #[test]
        fn the_oracle_catches_ignored_nominal_identity() {
            causal_guard(PolyGuardPlant::IgnoreNominalIdentity, ParamUse::BY_VALUE | ParamUse::REFLECTION,
                false, OptTier::Baseline, PolyOptOutReason::NominalIdentity);
        }

        #[test]
        fn the_oracle_catches_ignored_drop_glue() {
            causal_guard(PolyGuardPlant::IgnoreDropGlue, ParamUse::BY_VALUE | ParamUse::DROP_GLUE,
                true, OptTier::Baseline, PolyOptOutReason::DistinctDropGlue);
        }

        #[test]
        fn the_oracle_catches_ignored_trait_dispatch() {
            causal_guard(PolyGuardPlant::IgnoreTraitDispatch, ParamUse::BY_VALUE | ParamUse::TRAIT_DISPATCH,
                false, OptTier::Baseline, PolyOptOutReason::MonomorphicTraitDispatch);
        }

        #[test]
        fn the_oracle_catches_ignored_abi_and_niche() {
            causal_guard(PolyGuardPlant::IgnoreAbiAndNiche, ParamUse::BY_VALUE | ParamUse::NON_RUST_ABI,
                false, OptTier::Baseline, PolyOptOutReason::AbiOrLayoutIncompatible);
        }

        #[test]
        fn build_tier_and_thin_pointer_classification() {
            use blaze_tier::TierName;
            assert_eq!(OptTier::for_build(TierName::Reference, false), OptTier::Baseline);
            assert_eq!(OptTier::for_build(TierName::Fast, false), OptTier::Baseline);
            assert_eq!(OptTier::for_build(TierName::Optimizer, false), OptTier::Cold);
            for tier in [TierName::Reference, TierName::Fast, TierName::Optimizer] {
                assert_eq!(OptTier::for_build(tier, true), OptTier::Hot);
            }
            assert!(LayoutShape::PTR64.is_thin_pointer());
            assert!(LayoutShape::NON_NULL_PTR.is_thin_pointer());
            assert!(!LayoutShape::INT64.is_thin_pointer());
            assert!(!LayoutShape::plain(16, 8, AbiClass::WideSlice).is_thin_pointer());
        }

        #[test]
        fn decision_validates_arity_and_retains_const_identity() {
            let frame = test_frame();
            let erased = blaze_own::Erased::new(&frame);
            let alloc = erased.handle();
            let mut ground = PortableTys::new_in(alloc);
            let ty = crate::must_ok(ground.intern(PNode::Uint(UintTy::U64)), "intern type");
            let arg = ArgInfo::sized(ty, LayoutShape::INT64, false);
            let item = ItemKey(0xF001);
            assert!(matches!(
                evaluate_poly_dedup(item, &[arg], &[], &mut ground, alloc, OptTier::Hot),
                Err(PolyError::ArgCountMismatch { expected: 0, got: 1 })
            ));
            assert!(matches!(
                crate::must_ok(evaluate_poly_dedup(item, &[], &[], &mut ground, alloc, OptTier::Cold), "evaluate poly dedup"),
                PolyDedupDecision::OptOut { reason: PolyOptOutReason::NotGenericOrUnchanged }
            ));
            let mut keys = [None, None];
            for (slot, bits) in keys.iter_mut().zip([3, 4]) {
                let value = crate::must_ok(ground.intern(PNode::ConstValue { ty, bits }), "intern type");
                let decision = decide(item, &[arg, ArgInfo::const_arg(value)], &[ParamUse::BY_VALUE, ParamUse::NONE],
                    &mut ground, alloc, OptTier::Baseline, PolyGuardPlant::None);
                *slot = Some(crate::must_ok(sharing_key(decision, item, OptTier::Baseline), "sharing key"));
            }
            assert_ne!(keys[0], keys[1], "retained const values must participate in both identities");
        }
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
        let t0 = crate::must_ok(tys.intern(PNode::Param(0)), "intern type");
        let usize_ty = crate::must_ok(tys.intern(PNode::Uint(UintTy::Usize)), "intern type");
        let t0_list = crate::must_ok(tys.intern_list(&[t0]), "intern type list");
        let phantom_t = crate::must_ok(tys.intern(PNode::Adt(PHANTOM_DATA, t0_list)), "intern type");
        let non_null_t = crate::must_ok(tys.intern(PNode::Adt(NON_NULL, t0_list)), "intern type");
        let unique_t = crate::must_ok(tys.intern(PNode::Adt(UNIQUE, t0_list)), "intern type");
        let raw_vec_t = crate::must_ok(tys.intern(PNode::Adt(RAW_VEC, t0_list)), "intern type");
        let assoc_t = crate::must_ok(tys.intern(PNode::Alias { trait_: TRAIT_ITERATOR, name: Name(1), args: t0_list }), "intern type");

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

        let facts = TestFacts;
        let summary = crate::must_ok(analyze_adt_graph(&defs, &facts, alloc), "analyze adt graph");

        assert_eq!(summary.get(PHANTOM_DATA), Some((&[AdtParamUse::Unused][..], false)));
        assert_eq!(summary.get(NON_NULL), Some((&[AdtParamUse::OpaquePtr][..], false)));
        assert_eq!(summary.get(UNIQUE), Some((&[AdtParamUse::OpaquePtr][..], false)));
        assert_eq!(summary.get(RAW_VEC), Some((&[AdtParamUse::OpaquePtr][..], true)));
        assert_eq!(summary.get(VEC), Some((&[AdtParamUse::OpaquePtr][..], true)));
        assert_eq!(summary.get(OPTION), Some((&[AdtParamUse::ByValue][..], false)));
        assert_eq!(summary.get(WITH_ASSOC), Some((&[AdtParamUse::Concrete][..], false)));
    }

    #[test]
    fn phantom_parameter_erases_sized_unsized_and_droppable_arguments() {
        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let fn_key = ItemKey(0x1001);
        let usage = [ParamUse::PHANTOM];
        // Ground instantiations: u64, String (Drop!), str (unsized!) ALL collapse to ONE symbol!
        let mut ground = PortableTys::new_in(alloc);
        let g_u64 = crate::must_ok(ground.intern(PNode::Uint(UintTy::U64)), "intern type");
        let g_string = crate::must_ok(ground.intern(PNode::Adt(STRING_ADT, List::EMPTY)), "intern type");
        let g_str = crate::must_ok(ground.intern(PNode::Str), "intern type");

        let c_u64 = crate::must_ok(canonicalize_args(&usage, &[ArgInfo::sized(g_u64, LayoutShape::INT64, false)], alloc), "canonicalize args");
        let c_string = crate::must_ok(canonicalize_args(&usage, &[ArgInfo::sized(g_string, LayoutShape::plain(24, 8, AbiClass::Indirect), true)], alloc), "canonicalize args");
        let c_str = crate::must_ok(canonicalize_args(&usage, &[ArgInfo::unsized_ty(g_str, false)], alloc), "canonicalize args");

        assert_eq!(c_u64.as_slice(), &[CanonTy::Unused]);
        assert_eq!(c_string.as_slice(), &[CanonTy::Unused]);
        assert_eq!(c_str.as_slice(), &[CanonTy::Unused]);

        let s_u64 = crate::must_ok(canonical_fn_symbol(fn_key, c_u64.as_slice(), ground.view(), alloc), "canonical fn symbol");
        let s_string = crate::must_ok(canonical_fn_symbol(fn_key, c_string.as_slice(), ground.view(), alloc), "canonical fn symbol");
        let s_str = crate::must_ok(canonical_fn_symbol(fn_key, c_str.as_slice(), ground.view(), alloc), "canonical fn symbol");
        assert_eq!(s_u64, s_string);
        assert_eq!(s_u64, s_str);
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
        let t0 = crate::must_ok(tys.intern(PNode::Param(0)), "intern type");

        let fn_rec_a = ItemKey(0x3001);
        let fn_rec_b = ItemKey(0x3002);
        let fn_caller_id = ItemKey(0x3003);
        let fn_callee_id = ItemKey(0x3004);
        let fn_drop_caller = ItemKey(0x3005);
        let fn_ext_caller = ItemKey(0x3006);
        let fn_ext_unknown = ItemKey(0x3099);

        let analyses = [
            usage_analysis(fn_rec_a, ParamUse::OPAQUE_PTR, Some((fn_rec_b, t0, false)), alloc),
            usage_analysis(fn_rec_b, ParamUse::OPAQUE_PTR, Some((fn_rec_a, t0, false)), alloc),
            usage_analysis(fn_caller_id, ParamUse::OPAQUE_PTR, Some((fn_callee_id, t0, false)), alloc),
            usage_analysis(fn_callee_id, ParamUse::REFLECTION, None, alloc),
            usage_analysis(fn_drop_caller, ParamUse::DROP_GLUE, Some((FN_LOG_DROP, t0, true)), alloc),
            usage_analysis(FN_LOG_DROP, ParamUse::TRAIT_DISPATCH, None, alloc),
            usage_analysis(fn_ext_caller, ParamUse::OPAQUE_PTR, Some((fn_ext_unknown, t0, false)), alloc),
        ];
        let prop = crate::must_ok(propagate_call_graph(&analyses, &|_| tys.view(), &NoFacts, alloc), "propagate call graph");

        // 1. Mutually recursive OpaquePtr stays OpaquePtr!
        assert_eq!(crate::must_some(prop.get(fn_rec_a), "propagated parameter uses")[0].level(), CanonLevel::OpaquePtr);
        assert_eq!(crate::must_some(prop.get(fn_rec_b), "propagated parameter uses")[0].level(), CanonLevel::OpaquePtr);
        // 2. Transitive TypeId taints caller to Concrete!
        assert_eq!(crate::must_some(prop.get(fn_caller_id), "propagated parameter uses")[0].level(), CanonLevel::Concrete);
        assert!(crate::must_some(prop.get(fn_caller_id), "propagated parameter uses")[0].contains(ParamUse::REFLECTION));
        // 3. Dropping LogOnDrop<T> follows Drop::drop edge and taints caller to Concrete!
        assert_eq!(crate::must_some(prop.get(fn_drop_caller), "propagated parameter uses")[0].level(), CanonLevel::Concrete);
        assert!(crate::must_some(prop.get(fn_drop_caller), "propagated parameter uses")[0].contains(ParamUse::TRAIT_DISPATCH));
        // 4. Unanalyzed external callee taints caller to Concrete!
        assert_eq!(crate::must_some(prop.get(fn_ext_caller), "propagated parameter uses")[0].level(), CanonLevel::Concrete);
        assert!(crate::must_some(prop.get(fn_ext_caller), "propagated parameter uses")[0].contains(ParamUse::UNANALYZED_CALLEE));
    }

    fn usage_analysis<'a>(
        item: ItemKey,
        usage: ParamUse,
        edge: Option<(ItemKey, PTy, bool)>,
        alloc: Alloc<'a>,
    ) -> FnAnalysis<'a> {
        let mut local_use = Covariant::new(CapVec::new(), alloc);
        with alloc = alloc { local_use.push(usage) }
        let mut call_edges = Covariant::new(CapVec::new(), alloc);
        let mut edge_args = Covariant::new(CapVec::new(), alloc);
        if let Some((callee, ty, is_drop_edge)) = edge {
            with alloc = alloc { call_edges.push(CallEdge { callee, args_start: 0, args_len: 1, is_drop_edge }) }
            with alloc = alloc { edge_args.push(ty) }
        }
        FnAnalysis { item, param_count: 1, local_use, call_edges, edge_args }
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
        let u64_1 = crate::must_ok(g1.intern(PNode::Uint(UintTy::U64)), "intern type");
        let foo_1 = crate::must_ok(g1.intern(PNode::Adt(FOO, List::EMPTY)), "intern type");
        let pair_1_list = crate::must_ok(g1.intern_list(&[foo_1, u64_1]), "intern type list");
        let pair_1 = crate::must_ok(g1.intern(PNode::Tuple(pair_1_list)), "intern type");

        let mut g2 = PortableTys::new_in(alloc);
        // Insert unrelated noise types first so every PTy index differs!
        let _ = crate::must_ok(g2.intern(PNode::Bool), "intern type");
        let _ = crate::must_ok(g2.intern(PNode::Char), "intern type");
        let _ = crate::must_ok(g2.intern(PNode::Float(FloatTy::F32)), "intern type");
        let _ = crate::must_ok(g2.intern(PNode::Str), "intern type");
        let foo_2 = crate::must_ok(g2.intern(PNode::Adt(FOO, List::EMPTY)), "intern type");
        let u64_2 = crate::must_ok(g2.intern(PNode::Uint(UintTy::U64)), "intern type");
        let pair_2_list = crate::must_ok(g2.intern_list(&[foo_2, u64_2]), "intern type list");
        let pair_2 = crate::must_ok(g2.intern(PNode::Tuple(pair_2_list)), "intern type");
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
        let c1 = crate::must_ok(canonicalize_args(&usage, &args_1, alloc), "canonicalize args");
        let c2 = crate::must_ok(canonicalize_args(&usage, &args_2, alloc), "canonicalize args");

        // 1. Determinism across distinct PortableTys tables (Rule 25).
        let mut bytes1 = Covariant::new(CapVec::new(), alloc);
        let mut bytes2 = Covariant::new(CapVec::new(), alloc);
        // The public encoder's output must survive the end of its scratch frame.
        {
            let scratch = test_frame();
            let scratch_alloc = blaze_own::Erased::new(&scratch);
            crate::must_ok(encode_canonical_instance(fn_key, c1.as_slice(), g1.view(), scratch_alloc.handle(), &mut bytes1), "encode canonical instance");
        }
        with alloc = alloc {
            crate::must_ok(encode_canonical_instance_in(fn_key, c2.as_slice(), g2.view(), &mut bytes2), "encode canonical instance in");
        }
        assert_eq!(bytes1.as_slice(), bytes2.as_slice());
        assert_eq!(canonical_symbol_of_bytes(&bytes1), canonical_symbol_of_bytes(&bytes2));

        // 2. Idempotency: canonicalize_canon(u, canonicalize_args(u, args)) == canonicalize_args(u, args)
        let c1_again = crate::must_ok(canonicalize_canon(&usage, c1.as_slice(), alloc), "canonicalize canon");
        assert_eq!(c1.as_slice(), c1_again.as_slice());

        // AND idempotency via ArgInfo::from_canon round-trip!
        let lifted: [ArgInfo; 4] = core::array::from_fn(|i| ArgInfo::from_canon(c1.as_slice()[i], u64_1));
        let c1_lifted = crate::must_ok(canonicalize_args(&usage, &lifted, alloc), "canonicalize args");
        assert_eq!(c1.as_slice(), c1_lifted.as_slice());

        // 3. Native integration with `blaze_build::layout::Layouts::of` + `canonical_representative_pty`!
        let target = blaze_build::layout::TargetLayout::new(blaze_build::layout::PtrBytes::B8);
        let mut layouts = Layouts::with_target_layout_in(target, alloc);
        let mut g3 = PortableTys::new_in(alloc);
        let l_u64 = crate::must_ok(g3.intern(PNode::Uint(UintTy::U64)), "intern type");
        let l_f64 = crate::must_ok(g3.intern(PNode::Float(FloatTy::F64)), "intern type");
        let l_ptr = crate::must_ok(g3.intern(PNode::Ptr(Mutbl::Not, l_u64)), "intern type");
        let l_ref = crate::must_ok(g3.intern(PNode::Ref(Mutbl::Not, l_u64)), "intern type");
        let l_str = crate::must_ok(g3.intern(PNode::Str), "intern type");
        let l_ref_str = crate::must_ok(g3.intern(PNode::Ref(Mutbl::Not, l_str)), "intern type");

        let lf = MiniLayoutFacts;
        let shape_of = |g: &mut PortableTys<'_>, ls: &mut Layouts<Alloc<'_>>, ty: PTy| {
            let mut cx = LayoutCx { ground: g, facts: &lf, scratch: alloc };
            let id = crate::must_ok(ls.of(ty, &mut cx), "compute type layout");
            LayoutShape::from_layout(ls.get(id), cx.ground.view())
        };

        let sh_u64 = crate::must_some(shape_of(&mut g3, &mut layouts, l_u64), "sized layout");
        let sh_ptr = crate::must_some(shape_of(&mut g3, &mut layouts, l_ptr), "sized layout");
        let sh_f64 = crate::must_some(shape_of(&mut g3, &mut layouts, l_f64), "sized layout");
        let sh_ref = crate::must_some(shape_of(&mut g3, &mut layouts, l_ref), "sized layout");
        let sh_ref_str = crate::must_some(shape_of(&mut g3, &mut layouts, l_ref_str), "sized layout");

        bstd::test::assert_eq!(sh_u64, LayoutShape::INT64);
        bstd::test::assert_eq!(sh_ptr, LayoutShape::PTR64);
        bstd::test::assert_eq!(sh_f64, LayoutShape::FLOAT64);
        bstd::test::assert_eq!(sh_ref, LayoutShape::NON_NULL_PTR);
        bstd::test::assert_eq!(sh_ref_str.abi, AbiClass::WideSlice);
        bstd::test::assert_eq!(sh_ref_str.niche, Some(NicheShape::NON_NULL_PTR));

        // Representative PTy round-trips back to the exact same LayoutShape!
        for sh in [sh_u64, sh_ptr, sh_f64, sh_ref, sh_ref_str, LayoutShape::plain(24, 8, AbiClass::Indirect)] {
            let rep = crate::must_some(crate::must_ok(canonical_representative_pty(CanonTy::Layout(sh), &mut g3), "canonical representative pty"), "canonical layout representative");
            let rep_sh = crate::must_some(shape_of(&mut g3, &mut layouts, rep), "sized layout");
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
            let adt = crate::must_ok(ground.intern(PNode::Adt(ItemKey(0x9000 + i), List::EMPTY)), "intern type");
            let ptr = crate::must_ok(ground.intern(PNode::Ptr(Mutbl::Not, adt)), "intern type");
            let rf = crate::must_ok(ground.intern(PNode::Ref(Mutbl::Not, adt)), "intern type");
            let info_ptr = ArgInfo::sized(ptr, LayoutShape::INT64, false);
            let info_ref = ArgInfo::sized(rf, LayoutShape::NON_NULL_PTR, false);
            let info_val = ArgInfo::sized(adt, LayoutShape::plain(24, 8, AbiClass::Indirect), false);

            // 50 instantiations each of 6 polymorphizable functions + 1 concrete trait-dispatched fn:
            crate::must_ok(table.intern(fn_vec_len, &[ParamUse::OPAQUE_PTR], &[info_val], ground.view(), alloc), "intern canonical instance");
            crate::must_ok(table.intern(fn_vec_as_ptr, &[ParamUse::OPAQUE_PTR], &[info_ptr], ground.view(), alloc), "intern canonical instance");
            crate::must_ok(table.intern(fn_opt_is_some, &[ParamUse::BY_VALUE], &[info_ref], ground.view(), alloc), "intern canonical instance");
            crate::must_ok(table.intern(fn_swap, &[ParamUse::BY_VALUE], &[info_ptr], ground.view(), alloc), "intern canonical instance");
            crate::must_ok(table.intern(fn_slice_len, &[ParamUse::OPAQUE_PTR], &[info_val], ground.view(), alloc), "intern canonical instance");
            crate::must_ok(table.intern(fn_marker, &[ParamUse::PHANTOM], &[info_val], ground.view(), alloc), "intern canonical instance");
            crate::must_ok(table.intern(fn_display, &[ParamUse::TRAIT_DISPATCH], &[info_val], ground.view(), alloc), "intern canonical instance");
        }

        let st = table.stats();
        assert_eq!(st.total_instances, 350);
        // 6 canonicalized functions collapse to 1 each (6 total) + 50 concrete Display::fmt = 56!
        assert_eq!(st.unique_canonical, 56);
        assert_eq!(st.deduplicated_instances, 294);
        assert!(st.dedup_ratio_x100() >= 600, "expected >= 6.0x dedup ratio, got {}", st.dedup_ratio_x100());
    }

    #[test]
    fn slice_length_erases_element_type_but_stride_preserves_layout() {
        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let len_usage = [ParamUse::OPAQUE_PTR];
        let index_usage = [ParamUse::SIZE_ALIGN];
        let mut ground = PortableTys::new_in(alloc);
        let g_u8 = crate::must_ok(ground.intern(PNode::Uint(UintTy::U8)), "intern type");
        let g_u64 = crate::must_ok(ground.intern(PNode::Uint(UintTy::U64)), "intern type");
        let info_u8 = ArgInfo::sized(g_u8, LayoutShape::plain(1, 1, AbiClass::Int8Zext), false);
        let info_u64 = ArgInfo::sized(g_u64, LayoutShape::INT64, false);

        // slice_len::<u8> == slice_len::<u64>!
        let c_len_u8 = crate::must_ok(canonicalize_args(&len_usage, &[info_u8], alloc), "canonicalize args");
        let c_len_u64 = crate::must_ok(canonicalize_args(&len_usage, &[info_u64], alloc), "canonicalize args");
        assert_eq!(c_len_u8.as_slice(), c_len_u64.as_slice());

        // slice_index::<u8> != slice_index::<u64> (different stride: 1 vs 8)!
        let c_idx_u8 = crate::must_ok(canonicalize_args(&index_usage, &[info_u8], alloc), "canonicalize args");
        let c_idx_u64 = crate::must_ok(canonicalize_args(&index_usage, &[info_u64], alloc), "canonicalize args");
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
        let t0 = crate::must_ok(tys.intern(PNode::Param(0)), "intern type");
        let t0_list = crate::must_ok(tys.intern_list(&[t0]), "intern type list");
        let vec_t = crate::must_ok(tys.intern(PNode::Adt(VEC, t0_list)), "intern type");

        let fn_caller = ItemKey(0x7001);
        let fn_drop_u = ItemKey(0x7002);

        let facts = TestFacts;
        let analyses = [
            usage_analysis(fn_caller, ParamUse::OPAQUE_PTR, Some((fn_drop_u, vec_t, false)), alloc),
            usage_analysis(fn_drop_u, ParamUse::DROP_GLUE, None, alloc),
        ];

        // After propagation: `fn_drop_u` is `LayoutOnly`, and `Vec<T>` has `has_drop_impl = true`,
        // so `fn_caller`'s `T` MUST be promoted to `Concrete`!
        let prop = crate::must_ok(propagate_call_graph(&analyses, &|_| tys.view(), &facts, alloc), "propagate call graph");
        assert_eq!(crate::must_some(prop.get(fn_caller), "propagated parameter uses")[0].level(), CanonLevel::Concrete);
    }

    #[test]
    fn checked_callee_intrinsics_preserve_their_generic_requirements() {
        struct IntrinsicFacts(Which);
        impl AnalysisFacts for IntrinsicFacts {
            fn intrinsic_which(&self, _: ItemKey) -> Option<Which> {
                Some(self.0)
            }
        }

        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let mut tys = PortableTys::new_in(alloc);
        let param = crate::must_ok(tys.intern(PNode::Param(0)), "intern type");
        let args = crate::must_ok(tys.intern_list(&[param]), "intern type list");
        let cases = [
            (Which::PtrMask, ParamUse::OPAQUE_PTR),
            (Which::SizeOf, ParamUse::SIZE_ALIGN),
            (Which::AlignOf, ParamUse::SIZE_ALIGN),
            (Which::SizeOfVal, ParamUse::SIZE_ALIGN),
            (Which::AlignOfVal, ParamUse::SIZE_ALIGN),
            (Which::NeedsDrop, ParamUse::DROP_GLUE | ParamUse::SIZE_ALIGN),
            (Which::TypeId, ParamUse::REFLECTION),
            (Which::TypeName, ParamUse::REFLECTION),
            (Which::ReadViaCopy, ParamUse::SIZE_ALIGN | ParamUse::BY_VALUE),
            (Which::WrappingAdd, ParamUse::VALUE_OP),
        ];
        let mut call_edges = Covariant::new(CapVec::new(), alloc);
        let mut edge_args = Covariant::new(CapVec::new(), alloc);
        let mut stack = Covariant::new(CapVec::new(), alloc);
        for (which, usage) in cases {
            let mut local_use = [ParamUse::NONE];
            let facts = IntrinsicFacts(which);
            let mut cx = CheckedWalkCx {
                tys: tys.view(),
                facts: &facts,
                local_use: &mut local_use,
                call_edges: &mut call_edges,
                edge_args: &mut edge_args,
                stack: &mut stack,
                record_edges: true,
            };
            with alloc = alloc {
                crate::must_ok(cx.visit_callee_item(ItemKey(1), args), "visit callee item");
            }
            assert_eq!(local_use, [usage], "{which:?}");
        }
        assert!(call_edges.is_empty());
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
                let _ = crate::must_ok(g.intern(PNode::Bool), "intern type");
                let _ = crate::must_ok(g.intern(PNode::Char), "intern type");
                let _ = crate::must_ok(g.intern(PNode::Str), "intern type");
            }
            let mut t = crate::must_ok(g.intern(PNode::Uint(UintTy::U8)), "intern type");
            for _ in 0..depth {
                let pair = crate::must_ok(g.intern_list(&[t, t]), "intern type list");
                t = crate::must_ok(g.intern(PNode::Tuple(pair)), "intern type");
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
            crate::must_ok(encode_canonical_instance_in(fn_key, &[CanonTy::Concrete(d40_a)], g1.view(), &mut out_a), "encode canonical instance in");
            crate::must_ok(encode_canonical_instance_in(fn_key, &[CanonTy::Concrete(d40_b)], g2.view(), &mut out_b), "encode canonical instance in");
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
        let t_u8 = crate::must_ok(g.intern(PNode::Uint(UintTy::U8)), "intern type");
        let t_u32 = crate::must_ok(g.intern(PNode::Uint(UintTy::U32)), "intern type");
        let t_u64 = crate::must_ok(g.intern(PNode::Uint(UintTy::U64)), "intern type");
        let t_usize = crate::must_ok(g.intern(PNode::Uint(UintTy::Usize)), "intern type");
        let ref_u32 = crate::must_ok(g.intern(PNode::Ref(Mutbl::Not, t_u32)), "intern type");
        let ref_u64 = crate::must_ok(g.intern(PNode::Ref(Mutbl::Not, t_u64)), "intern type");
        let const_7 = crate::must_ok(g.intern(PNode::ConstValue { ty: t_usize, bits: 7 }), "intern type");

        let layout_use = [ParamUse::BY_VALUE];
        let opaque_use = [ParamUse::OPAQUE_PTR];
        let unused_use = [ParamUse::NONE];

        // `&u32` and `&u64` share identical canonical ground representative `&()`.
        let (c1, l1) = crate::must_some(crate::must_ok(canonicalize_instance_to_ground(
            &layout_use,
            &[ArgInfo::sized(ref_u32, LayoutShape::NON_NULL_PTR, false)],
            &mut g,
            alloc,
            alloc,
        ), "canonicalize instance to ground"), "&u32 should canonicalize to &()");
        let (c2, l2) = crate::must_some(crate::must_ok(canonicalize_instance_to_ground(
            &layout_use,
            &[ArgInfo::sized(ref_u64, LayoutShape::NON_NULL_PTR, false)],
            &mut g,
            alloc,
            alloc,
        ), "canonicalize instance to ground"), "&u64 should canonicalize to &()");
        assert_eq!(c1.as_slice(), c2.as_slice());
        assert_eq!(l1, l2);

        // `u32` and `u64` are already canonical representatives (no change, distinct).
        assert!(
            crate::must_ok(canonicalize_instance_to_ground(
                &layout_use,
                &[ArgInfo::sized(t_u32, LayoutShape::plain(4, 4, AbiClass::Int32), false)],
                &mut g,
                alloc,
                alloc,
            ), "canonicalize instance to ground")
            .is_none()
        );
        assert!(
            crate::must_ok(canonicalize_instance_to_ground(
                &layout_use,
                &[ArgInfo::sized(t_u64, LayoutShape::INT64, false)],
                &mut g,
                alloc,
                alloc,
            ), "canonicalize instance to ground")
            .is_none()
        );

        // An observed drop of a `Drop` type stays concrete.
        assert!(
            crate::must_ok(canonicalize_instance_to_ground(
                &[ParamUse::BY_VALUE | ParamUse::DROP_GLUE],
                &[ArgInfo::sized(ref_u32, LayoutShape::NON_NULL_PTR, true)],
                &mut g,
                alloc,
                alloc,
            ), "canonicalize instance to ground")
            .is_none()
        );

        // Exotic alignment (`align = 32`) stays concrete.
        assert!(
            crate::must_ok(canonicalize_instance_to_ground(
                &layout_use,
                &[ArgInfo::sized(t_u64, LayoutShape::plain(32, 32, AbiClass::Indirect), false)],
                &mut g,
                alloc,
                alloc,
            ), "canonicalize instance to ground")
            .is_none()
        );

        // Const generic arg is never replaced with a type node even when `Unused`.
        assert!(
            crate::must_ok(canonicalize_instance_to_ground(&unused_use, &[ArgInfo::const_arg(const_7)], &mut g, alloc, alloc), "canonicalize instance to ground")
                .is_none()
        );

        // `OpaquePtr` maps both `u8` and `u64` to the single `OpaqueThin` foreign marker.
        let (_, op1) = crate::must_some(crate::must_ok(canonicalize_instance_to_ground(
            &opaque_use,
            &[ArgInfo::sized(t_u8, LayoutShape::plain(1, 1, AbiClass::Int8Zext), false)],
            &mut g,
            alloc,
            alloc,
        ), "canonicalize instance to ground"), "u8 behind thin ptr canonicalizes to OpaqueThin");
        let (_, op2) = crate::must_some(crate::must_ok(canonicalize_instance_to_ground(
            &opaque_use,
            &[ArgInfo::sized(t_u64, LayoutShape::INT64, false)],
            &mut g,
            alloc,
            alloc,
        ), "canonicalize instance to ground"), "u64 behind thin ptr canonicalizes to OpaqueThin");
        assert_eq!(op1, op2);
        let &[rep_ty] = crate::must_ok(g.view().list(op1), "read ground type") else { panic!("single arg") };
        assert_eq!(crate::must_ok(g.view().node(rep_ty), "read ground type"), PNode::Foreign(OPAQUE_THIN_FOREIGN_KEY));
    }

    #[test]
    fn poly_body_text_digest_trivia_free_and_table_independent() {
        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let mut t1 = PortableTys::new_in(alloc);
        let p0_a = crate::must_ok(t1.intern(PNode::Param(0)), "intern type");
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
            fn_mode: blaze_typeck::FnMode::Exec,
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
        let b = crate::must_ok(t2.intern(PNode::Bool), "intern type");
        let _ = crate::must_ok(t2.intern(PNode::Char), "intern type");
        let p0_b = crate::must_ok(t2.intern(PNode::Param(0)), "intern type");
        let u64_b = crate::must_ok(t2.intern(PNode::Uint(UintTy::U64)), "intern type");
        let out = crate::must_ok(t2.intern(PNode::OutRef(b)), "intern type");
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
            fn_mode: blaze_typeck::FnMode::Exec,
            legacy_const_generics: &[],
            using_params: &[],
            explicit_empty_using: false,
            return_region: None,
            return_regions: &[],
            param_regions: &[],
            param_views: &[],
        };
        let sig_diff = blaze_typeck::FnSig { output: u64_b, ..sig_b };

        let gate = Some(parser::VerificationEnabled::Disabled);
        let d1 = crate::must_ok(poly_body_text_digest("fn id<T>(x: T) -> T { x }", None, &sig_a, blaze_build::Abi::Rust, gate, alloc), "a signature the table holds");
        let d2 = crate::must_ok(poly_body_text_digest("fn id<T>(x: T) -> T {\n    // comment!\n    x\n}", None, &sig_b, blaze_build::Abi::Rust, gate, alloc), "a signature the table holds");
        let d_body_edit = crate::must_ok(poly_body_text_digest("fn id<T>(x: T) -> T { let _ = type_name::<T>(); x }", None, &sig_a, blaze_build::Abi::Rust, gate, alloc), "a signature the table holds");
        let d_sig_edit = crate::must_ok(poly_body_text_digest("fn id<T>(x: T) -> T { x }", None, &sig_diff, blaze_build::Abi::Rust, gate, alloc), "a signature the table holds");
        let d_abi_edit = crate::must_ok(poly_body_text_digest("fn id<T>(x: T) -> T { x }", None, &sig_a, blaze_build::Abi::C, gate, alloc), "a signature the table holds");
        let d_impl_hdr = crate::must_ok(poly_body_text_digest("fn id<T>(x: T) -> T { x }", Some("impl<T> Wrap<T>"), &sig_a, blaze_build::Abi::Rust, gate, alloc), "a signature the table holds");
        let d_impl_hdr_bound = crate::must_ok(poly_body_text_digest("fn id<T>(x: T) -> T { x }", Some("impl<T: Debug> Wrap<T>"), &sig_a, blaze_build::Abi::Rust, gate, alloc), "a signature the table holds");

        let enabled = crate::must_ok(poly_body_text_digest(
            "fn id<T>(x: T) -> T { x }", None, &sig_a, blaze_build::Abi::Rust,
            Some(parser::VerificationEnabled::Enabled), alloc,
        ), "the same signature with verification enabled");
        assert_ne!(d1, enabled);
        assert_eq!(d1, d2, "trivia & PTy table order must not change digest");
        assert_ne!(d1, d_body_edit, "body token edit must change digest");
        assert_ne!(d1, d_sig_edit, "signature type edit must change digest");
        assert_ne!(d1, d_abi_edit, "ABI edit must change digest");
        assert_ne!(d1, d_impl_hdr, "enclosing impl header must change digest");
        assert_ne!(d_impl_hdr, d_impl_hdr_bound, "impl header bound edit must invalidate digest (Rule 21)");

        // Under domain 4, both Param(0) and the sequence (&out bool, bool, bool, bool)
        // emitted [27, 0, 0, 0, 0]. Swapping them preserved the root count and all bytes.
        let left = blaze_typeck::FnSig { inputs: &[out, b, b, b, p0_b], ..sig_b };
        let right = blaze_typeck::FnSig { inputs: &[p0_b, out, b, b, b], ..sig_b };
        assert_ne!(
            crate::must_ok(poly_body_text_digest("f", None, &left, blaze_build::Abi::Rust, gate, alloc), "poly body text digest"),
            crate::must_ok(poly_body_text_digest("f", None, &right, blaze_build::Abi::Rust, gate, alloc), "poly body text digest"),
        );

        // A signature type its table does not hold is refused, never digested with a sentinel
        // (the cause: remove the unheld handle and the digest comes back, as `d1` above).
        let sig_unheld = blaze_typeck::FnSig { inputs: &[p0_b], output: p0_b, ..sig_a };
        let unheld = poly_body_text_digest("fn id<T>(x: T) -> T { x }", None, &sig_unheld, blaze_build::Abi::Rust, gate, alloc);
        assert_eq!(unheld, Err(PolyError::Ty(p0_b)), "an unheld signature type must be an error");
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
        let t0 = crate::must_ok(tys.intern(PNode::Param(0)), "intern type");
        let a1 = crate::must_ok(tys.intern(PNode::Param(1)), "intern type");
        let ref_a1 = crate::must_ok(tys.intern(PNode::Ref(Mutbl::Not, a1)), "intern type");
        let weak_k = ItemKey(0xCAFE_1001);
        let weak_args = crate::must_ok(tys.intern_list(&[t0, ref_a1]), "intern type list");
        let weak_ty = crate::must_ok(tys.intern(PNode::Adt(weak_k, weak_args)), "intern type");
        let ref_t0 = crate::must_ok(tys.intern(PNode::Ref(Mutbl::Not, t0)), "intern type");

        let adts = [AdtDefInput {
            key: weak_k,
            param_count: 2,
            field_tys: &[ref_t0, a1],
            has_drop_impl: true,
            tys: tys.view(),
        }];
        let adt_graph = crate::must_ok(analyze_adt_graph(&adts, &NoFacts, alloc), "analyze adt graph");
        struct WeakFacts<'a> {
            graph: &'a AdtGraphSummary<'a>,
        }
        impl AnalysisFacts for WeakFacts<'_> {
            fn adt_summary(&self, adt: ItemKey) -> Option<(&[AdtParamUse], bool)> {
                self.graph.get(adt)
            }
        }
        let facts = WeakFacts { graph: &adt_graph };

        let mut local_use = [ParamUse::NONE; 2];
        let mut call_edges = Covariant::new(CapVec::new(), alloc);
        let mut edge_args = Covariant::new(CapVec::new(), alloc);
        let mut stack = Covariant::new(CapVec::new(), alloc);
        let mut cx = CheckedWalkCx {
            tys: tys.view(),
            facts: &facts,
            local_use: &mut local_use,
            call_edges: &mut call_edges,
            edge_args: &mut edge_args,
            stack: &mut stack,
            record_edges: false,
        };
        with alloc = alloc {
            crate::must_ok(cx.walk_drop_ty(weak_ty), "walk drop ty");
        }
        assert_eq!(local_use[0].level(), CanonLevel::Concrete, "T in Weak<T, &A> must stay Concrete");
        assert_eq!(
            local_use[1].level(),
            CanonLevel::Concrete,
            "A behind &A in custom-Drop Weak<T, &A> must stay Concrete (never canonicalized to ())"
        );
    }

    #[test]
    fn canonicalize_instance_key_shares_layout_identical_ptrs_and_guards_soundness() {
        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let fn_ptr_addr = ItemKey(0xF00D_0001);
        let ptr_usage = [ParamUse::OPAQUE_PTR];

        // Ground types: u8, u64, struct A, struct B, Option<&A>, Option<&B>, NonNull<A>, NonNull<B>,
        // HasDropA, HasDropB, Box<A>, Box<B>.
        let mut g = PortableTys::new_in(alloc);
        let g_u8 = crate::must_ok(g.intern(PNode::Uint(UintTy::U8)), "u8");
        let g_u64 = crate::must_ok(g.intern(PNode::Uint(UintTy::U64)), "u64");
        let g_f64 = crate::must_ok(g.intern(PNode::Float(FloatTy::F64)), "f64");
        let g_adt_a = crate::must_ok(g.intern(PNode::Adt(ItemKey(0xAA01), List::EMPTY)), "A");
        let g_adt_b = crate::must_ok(g.intern(PNode::Adt(ItemKey(0xAA02), List::EMPTY)), "B");
        let g_ref_a = crate::must_ok(g.intern(PNode::Ref(Mutbl::Not, g_adt_a)), "&A");
        let g_ref_b = crate::must_ok(g.intern(PNode::Ref(Mutbl::Not, g_adt_b)), "&B");
        let g_mut_a = crate::must_ok(g.intern(PNode::Ref(Mutbl::Mut, g_adt_a)), "&mut A");
        let g_ptr_a = crate::must_ok(g.intern(PNode::Ptr(Mutbl::Not, g_adt_a)), "*const A");
        let g_ptr_b = crate::must_ok(g.intern(PNode::Ptr(Mutbl::Mut, g_adt_b)), "*mut B");
        let g_opt_k = ItemKey(0xBB01);
        let g_opt_ref_a_args = crate::must_ok(g.intern_list(&[g_ref_a]), "list &A");
        let g_opt_ref_b_args = crate::must_ok(g.intern_list(&[g_ref_b]), "list &B");
        let g_opt_ref_a = crate::must_ok(g.intern(PNode::Adt(g_opt_k, g_opt_ref_a_args)), "Option<&A>");
        let g_opt_ref_b = crate::must_ok(g.intern(PNode::Adt(g_opt_k, g_opt_ref_b_args)), "Option<&B>");
        let g_nn_k = ItemKey(0xBB02);
        let g_a_list = crate::must_ok(g.intern_list(&[g_adt_a]), "list A");
        let g_b_list = crate::must_ok(g.intern_list(&[g_adt_b]), "list B");
        let g_nn_a = crate::must_ok(g.intern(PNode::Adt(g_nn_k, g_a_list)), "NonNull<A>");
        let g_nn_b = crate::must_ok(g.intern(PNode::Adt(g_nn_k, g_b_list)), "NonNull<B>");
        let g_box_k = ItemKey(0xBB03);
        let g_box_a = crate::must_ok(g.intern(PNode::Adt(g_box_k, g_a_list)), "Box<A>");
        let g_box_b = crate::must_ok(g.intern(PNode::Adt(g_box_k, g_b_list)), "Box<B>");
        let g_drop_a = crate::must_ok(g.intern(PNode::Adt(ItemKey(0xDD01), List::EMPTY)), "HasDropA");
        let g_drop_b = crate::must_ok(g.intern(PNode::Adt(ItemKey(0xDD02), List::EMPTY)), "HasDropB");

        // 2. `fn ptr_addr<T>(p: *const T) -> usize` for `T = u8` vs `T = u64` vs `T = Box<A>` -> SAME canonical key!
        let k_ptr_u8 = crate::must_ok(canonicalize_instance_key(
            fn_ptr_addr,
            &ptr_usage,
            &[ArgInfo::sized(g_u8, LayoutShape::plain(1, 1, AbiClass::Int8Zext), false)],
            &mut g,
            alloc,
            alloc,
        ), "canon ptr u8");
        let k_ptr_u64 = crate::must_ok(canonicalize_instance_key(
            fn_ptr_addr,
            &ptr_usage,
            &[ArgInfo::sized(g_u64, LayoutShape::INT64, false)],
            &mut g,
            alloc,
            alloc,
        ), "canon ptr u64");
        let k_ptr_box_a = crate::must_ok(canonicalize_instance_key(
            fn_ptr_addr,
            &ptr_usage,
            &[ArgInfo::sized(g_box_a, LayoutShape::NON_NULL_PTR, true)],
            &mut g,
            alloc,
            alloc,
        ), "canon ptr Box<A>");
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

        let k_ref_a = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_ref_a, LayoutShape::NON_NULL_PTR, false)],
            &mut g,
            alloc,
            alloc,
        ), "canon &A");
        let k_ref_b = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_ref_b, LayoutShape::NON_NULL_PTR, false)],
            &mut g,
            alloc,
            alloc,
        ), "canon &B");
        let k_mut_a = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_mut_a, LayoutShape::NON_NULL_PTR, false)],
            &mut g,
            alloc,
            alloc,
        ), "canon &mut A");
        let k_nn_a = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_nn_a, LayoutShape::NON_NULL_PTR, false)],
            &mut g,
            alloc,
            alloc,
        ), "canon NonNull<A>");
        let k_nn_b = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_nn_b, LayoutShape::NON_NULL_PTR, false)],
            &mut g,
            alloc,
            alloc,
        ), "canon NonNull<B>");
        assert_eq!(k_ref_a.symbol, k_ref_b.symbol, "&A and &B MUST share canonical symbol");
        assert_eq!(k_ref_a.symbol, k_mut_a.symbol, "&A and &mut A MUST share canonical symbol");
        assert_eq!(k_ref_a.symbol, k_nn_a.symbol, "&A and NonNull<A> MUST share canonical symbol");
        assert_eq!(k_nn_a.symbol, k_nn_b.symbol, "NonNull<A> and NonNull<B> MUST share canonical symbol");

        let k_opt_a = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_opt_ref_a, LayoutShape::INT64, false)],
            &mut g,
            alloc,
            alloc,
        ), "canon Option<&A>");
        let k_opt_b = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_opt_ref_b, LayoutShape::INT64, false)],
            &mut g,
            alloc,
            alloc,
        ), "canon Option<&B>");
        let k_raw_a = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_ptr_a, LayoutShape::INT64, false)],
            &mut g,
            alloc,
            alloc,
        ), "canon *const A");
        let k_raw_b = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_ptr_b, LayoutShape::INT64, false)],
            &mut g,
            alloc,
            alloc,
        ), "canon *mut B");
        let k_u64 = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_u64, LayoutShape::INT64, false)],
            &mut g,
            alloc,
            alloc,
        ), "canon u64");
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
        let k_box_a_val = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_box_a, LayoutShape::NON_NULL_PTR, true)],
            &mut g,
            alloc,
            alloc,
        ), "canon Box<A> by value");
        let k_box_b_val = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_box_b, LayoutShape::NON_NULL_PTR, true)],
            &mut g,
            alloc,
            alloc,
        ), "canon Box<B> by value");
        assert!(!k_box_a_val.is_canonicalized);
        assert_ne!(k_box_a_val.symbol, k_box_b_val.symbol, "Box<A> and Box<B> (needs_drop) MUST stay distinct");
        assert_ne!(k_box_a_val.symbol, k_ref_a.symbol, "Box<A> (needs_drop) MUST NOT alias &A");

        let k_drop_a = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_drop_a, LayoutShape::INT64, true)],
            &mut g,
            alloc,
            alloc,
        ), "canon HasDropA");
        let k_drop_b = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_drop_b, LayoutShape::INT64, true)],
            &mut g,
            alloc,
            alloc,
        ), "canon HasDropB");
        assert_ne!(k_drop_a.symbol, k_drop_b.symbol, "HasDropA and HasDropB MUST stay distinct");

        let k_u8_val = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_u8, LayoutShape::plain(1, 1, AbiClass::Int8Zext), false)],
            &mut g,
            alloc,
            alloc,
        ), "canon u8");
        let k_f64_val = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_f64, LayoutShape::FLOAT64, false)],
            &mut g,
            alloc,
            alloc,
        ), "canon f64");
        assert_ne!(k_u8_val.symbol, k_u64.symbol, "differing sizes u8 vs u64 MUST stay distinct");
        assert_ne!(k_f64_val.symbol, k_u64.symbol, "differing ABI classes f64 vs u64 MUST stay distinct");

        let fn_type_id = ItemKey(0xF00D_0003);
        let refl_usage = [ParamUse::OPAQUE_PTR | ParamUse::REFLECTION];
        let k_tid_u8 = crate::must_ok(canonicalize_instance_key(
            fn_type_id,
            &refl_usage,
            &[ArgInfo::sized(g_u8, LayoutShape::plain(1, 1, AbiClass::Int8Zext), false)],
            &mut g,
            alloc,
            alloc,
        ), "canon type_id u8");
        let k_tid_u64 = crate::must_ok(canonicalize_instance_key(
            fn_type_id,
            &refl_usage,
            &[ArgInfo::sized(g_u64, LayoutShape::INT64, false)],
            &mut g,
            alloc,
            alloc,
        ), "canon type_id u64");
        assert!(!k_tid_u8.is_canonicalized);
        assert_ne!(k_tid_u8.symbol, k_tid_u64.symbol, "TypeId/type_name reflection MUST stay strictly distinct");

        // 5. Planted-bug controls (Rule 23): prove removing any guard produces unsound aliasing
        //    that our assertions immediately catch!
        //    (a) Dropping `needs_drop` guard unsafely aliases HasDropA == HasDropB:
        let planted_drop_a = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_drop_a, LayoutShape::INT64, false)],
            &mut g,
            alloc,
            alloc,
        ), "planted drop A");
        let planted_drop_b = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_drop_b, LayoutShape::INT64, false)],
            &mut g,
            alloc,
            alloc,
        ), "planted drop B");
        assert_eq!(
            planted_drop_a.symbol, planted_drop_b.symbol,
            "planted-bug control: clearing needs_drop WOULD alias HasDropA and HasDropB"
        );
        assert_ne!(
            k_drop_a.symbol, planted_drop_a.symbol,
            "real needs_drop guard MUST produce a strictly different key from the planted-bug key"
        );

        //    (b) Dropping `REFLECTION` bit unsafely aliases TypeId<u8> == TypeId<u64>:
        let planted_refl_u8 = crate::must_ok(canonicalize_instance_key(
            fn_type_id,
            &[ParamUse::OPAQUE_PTR],
            &[ArgInfo::sized(g_u8, LayoutShape::plain(1, 1, AbiClass::Int8Zext), false)],
            &mut g,
            alloc,
            alloc,
        ), "planted refl u8");
        let planted_refl_u64 = crate::must_ok(canonicalize_instance_key(
            fn_type_id,
            &[ParamUse::OPAQUE_PTR],
            &[ArgInfo::sized(g_u64, LayoutShape::INT64, false)],
            &mut g,
            alloc,
            alloc,
        ), "planted refl u64");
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
        let g_u64 = crate::must_ok(g.intern(PNode::Uint(UintTy::U64)), "intern type");
        let g_i64 = crate::must_ok(g.intern(PNode::Int(IntTy::I64)), "intern type");
        let g_adt_a = crate::must_ok(g.intern(PNode::Adt(ItemKey(0xAA11), List::EMPTY)), "intern type");
        let g_adt_b = crate::must_ok(g.intern(PNode::Adt(ItemKey(0xAA12), List::EMPTY)), "intern type");
        let g_ref_a = crate::must_ok(g.intern(PNode::Ref(Mutbl::Not, g_adt_a)), "intern type");
        let g_ref_b = crate::must_ok(g.intern(PNode::Ref(Mutbl::Not, g_adt_b)), "intern type");
        let g_ptr_a = crate::must_ok(g.intern(PNode::Ptr(Mutbl::Not, g_adt_a)), "intern type");
        let g_nz_u64 = crate::must_ok(g.intern(PNode::Adt(ItemKey(0xAA13), List::EMPTY)), "intern type");
        let g_zst_a = crate::must_ok(g.intern(PNode::Adt(ItemKey(0xAA14), List::EMPTY)), "intern type");
        let g_zst_b = crate::must_ok(g.intern(PNode::Adt(ItemKey(0xAA15), List::EMPTY)), "intern type");

        let fn_id = ItemKey(0xF00D_0100);
        let layout_usage = [ParamUse::BY_VALUE | ParamUse::DROP_GLUE];

        // 1. Plain 16B Indirect structs (`Pass::Ref` -> `[u64; 2]` `Pass::Ref`): LIR-invariant!
        let k_a = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_adt_a, LayoutShape::plain(16, 8, AbiClass::Indirect), false)],
            &mut g,
            alloc,
            alloc,
        ), "canonicalize instance key");
        let k_b = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_adt_b, LayoutShape::plain(16, 8, AbiClass::Indirect), false)],
            &mut g,
            alloc,
            alloc,
        ), "canonicalize instance key");
        assert!(k_a.is_canonicalized && k_a.lir_signature_invariant);
        assert_eq!(k_a.symbol, k_b.symbol);

        // 2. Non-null references (`LirTy::PTR` -> `&()` `LirTy::PTR`): LIR-invariant!
        let k_ref_a = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_ref_a, LayoutShape::NON_NULL_PTR, false).with_lir_ptr_scalar(true)],
            &mut g,
            alloc,
            alloc,
        ), "canonicalize instance key");
        let k_ref_b = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_ref_b, LayoutShape::NON_NULL_PTR, false).with_lir_ptr_scalar(true)],
            &mut g,
            alloc,
            alloc,
        ), "canonicalize instance key");
        assert!(k_ref_a.is_canonicalized && k_ref_a.lir_signature_invariant);
        assert_eq!(k_ref_a.symbol, k_ref_b.symbol);

        // 3. Plain 64-bit integer scalars (`u64` / `i64`, `LirTy::I64` -> `u64` `LirTy::I64`): LIR-invariant!
        let k_u64 = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_u64, LayoutShape::INT64, false).with_lir_ptr_scalar(false)],
            &mut g,
            alloc,
            alloc,
        ), "canonicalize instance key");
        let k_i64 = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_i64, LayoutShape::INT64, false).with_lir_ptr_scalar(false)],
            &mut g,
            alloc,
            alloc,
        ), "canonicalize instance key");
        assert!(k_u64.is_canonicalized && k_u64.lir_signature_invariant);
        assert!(k_i64.is_canonicalized && k_i64.lir_signature_invariant);
        assert_eq!(k_u64.symbol, k_i64.symbol);

        // 4. ZST structs (`Pass::Ignore` -> `()` `Pass::Ignore`): LIR-invariant!
        let k_zst_a = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_zst_a, LayoutShape::UNIT, false)],
            &mut g,
            alloc,
            alloc,
        ), "canonicalize instance key");
        let k_zst_b = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_zst_b, LayoutShape::UNIT, false)],
            &mut g,
            alloc,
            alloc,
        ), "canonicalize instance key");
        assert!(k_zst_a.is_canonicalized && k_zst_a.lir_signature_invariant);
        assert_eq!(k_zst_a.symbol, k_zst_b.symbol);

        // 5. Nullable raw pointer `*const A` (`LirTy::PTR` -> rep `u64` `LirTy::I64`):
        //    shares machine-code key in JIT, MUST flag `lir_signature_invariant == false` for AOT!
        let k_ptr_a = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_ptr_a, LayoutShape::INT64, false).with_lir_ptr_scalar(true)],
            &mut g,
            alloc,
            alloc,
        ), "canonicalize instance key");
        assert!(k_ptr_a.is_canonicalized);
        assert!(
            !k_ptr_a.lir_signature_invariant,
            "*const A (LirTy::PTR) -> u64 (LirTy::I64) MUST NOT claim lir_signature_invariant"
        );

        // 6. `NonZero<u64>` (`LirTy::I64` with NON_NULL_PTR niche -> rep `&()` `LirTy::PTR`):
        //    MUST flag `lir_signature_invariant == false` for AOT!
        let k_nz_u64 = crate::must_ok(canonicalize_instance_key(
            fn_id,
            &layout_usage,
            &[ArgInfo::sized(g_nz_u64, LayoutShape::NON_NULL_PTR, false).with_lir_ptr_scalar(false)],
            &mut g,
            alloc,
            alloc,
        ), "canonicalize instance key");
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
        let p0 = crate::must_ok(t.intern(PNode::Param(0)), "intern type");
        let p1 = crate::must_ok(t.intern(PNode::Param(1)), "intern type");
        let p3 = crate::must_ok(t.intern(PNode::Param(3)), "intern type");
        let ref_p0 = crate::must_ok(t.intern(PNode::Ref(Mutbl::Not, p0)), "intern type");
        let ref_p1 = crate::must_ok(t.intern(PNode::Ref(Mutbl::Not, p1)), "intern type");
        let ptr_p0 = crate::must_ok(t.intern(PNode::Ptr(Mutbl::Not, p0)), "intern type");
        let ptr_p1 = crate::must_ok(t.intern(PNode::Ptr(Mutbl::Not, p1)), "intern type");
        let u64_ty = crate::must_ok(t.intern(PNode::Uint(UintTy::U64)), "intern type");
        let usize_ty = crate::must_ok(t.intern(PNode::Uint(UintTy::Usize)), "intern type");
        let u8_ty = crate::must_ok(t.intern(PNode::Uint(UintTy::U8)), "intern type");
        let ref_u8 = crate::must_ok(t.intern(PNode::Ref(Mutbl::Not, u8_ty)), "intern type");
        let bool_ty = crate::must_ok(t.intern(PNode::Bool), "intern type");
        let p0_list = crate::must_ok(t.intern_list(&[p0]), "intern type list");
        let phantom_p0 = crate::must_ok(t.intern(PNode::Adt(phantom_k, p0_list)), "intern type");
        let ptr_p0_list = crate::must_ok(t.intern_list(&[ptr_p0]), "intern type list");
        let phantom_ptr_p0 = crate::must_ok(t.intern(PNode::Adt(phantom_k, ptr_p0_list)), "intern type");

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
                fn_mode: blaze_typeck::FnMode::Exec,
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
        let u_tag = crate::must_ok(analyze_witness_free_text(
            &s_tag,
            Abi::Rust,
            false,
            "fn tag<T>(x: u64) -> u64 { x + 1 }",
            Some(phantom_k),
            alloc,
            alloc,
        ), "analyze witness free text");
        assert_eq!(u_tag[0].level(), CanonLevel::Unused);

        let in_mark = [phantom_p0, u64_ty];
        let s_mark = mk_sig(t_view, 0, 1, &in_mark, u64_ty);
        let u_mark = crate::must_ok(analyze_witness_free_text(
            &s_mark,
            Abi::Rust,
            false,
            "fn mark<T>(_: PhantomData<T>, x: u64) -> u64 { x + 1 }",
            Some(phantom_k),
            alloc,
            alloc,
        ), "analyze witness free text");
        assert_eq!(u_mark[0].level(), CanonLevel::Unused);

        let in_ptr_addr = [ref_p0];
        let s_ptr_addr = mk_sig(t_view, 0, 1, &in_ptr_addr, usize_ty);
        let u_ptr_addr = crate::must_ok(analyze_witness_free_text(
            &s_ptr_addr,
            Abi::Rust,
            false,
            "#[inline(never)]\nfn ptr_addr<T>(p: &T) -> usize { p as *const T as usize }",
            Some(phantom_k),
            alloc,
            alloc,
        ), "analyze witness free text");
        assert_eq!(u_ptr_addr[0].level(), CanonLevel::OpaquePtr);

        let in_raw = [ptr_p0];
        let s_raw = mk_sig(t_view, 0, 1, &in_raw, usize_ty);
        let u_raw = crate::must_ok(analyze_witness_free_text(
            &s_raw,
            Abi::Rust,
            false,
            "fn raw_addr<T>(p: *const T) -> usize { p as usize }",
            Some(phantom_k),
            alloc,
            alloc,
        ), "analyze witness free text");
        assert_eq!(u_raw[0].level(), CanonLevel::OpaquePtr);

        let in_cast = [ptr_p0];
        let s_cast = mk_sig(t_view, 0, 2, &in_cast, ptr_p1);
        let u_cast = crate::must_ok(analyze_witness_free_text(
            &s_cast,
            Abi::Rust,
            false,
            "fn cast<T, U>(p: *const T) -> *const U { p as *const U }",
            Some(phantom_k),
            alloc,
            alloc,
        ), "analyze witness free text");
        assert_eq!(u_cast[0].level(), CanonLevel::OpaquePtr);
        assert_eq!(u_cast[1].level(), CanonLevel::OpaquePtr);

        let in_id_ref = [ref_p0];
        let s_id_ref = mk_sig(t_view, 0, 1, &in_id_ref, ref_p0);
        let u_id_ref = crate::must_ok(analyze_witness_free_text(
            &s_id_ref,
            Abi::Rust,
            false,
            "fn id_ref<T>(p: &T) -> &T { p }",
            Some(phantom_k),
            alloc,
            alloc,
        ), "analyze witness free text");
        assert_eq!(u_id_ref[0].level(), CanonLevel::OpaquePtr);

        let in_select = [bool_ty, ref_p0, ref_p0];
        let s_select = mk_sig(t_view, 0, 1, &in_select, ref_p0);
        let u_select = crate::must_ok(analyze_witness_free_text(
            &s_select,
            Abi::Rust,
            false,
            "fn select_ref<T>(c: bool, a: &T, b: &T) -> &T { if c { a } else { b } }",
            Some(phantom_k),
            alloc,
            alloc,
        ), "analyze witness free text");
        assert_eq!(u_select[0].level(), CanonLevel::OpaquePtr);

        let in_pair = [ref_p0, ref_p1];
        let s_pair = mk_sig(t_view, 0, 2, &in_pair, usize_ty);
        let u_pair = crate::must_ok(analyze_witness_free_text(
            &s_pair,
            Abi::Rust,
            false,
            "fn pair_first<T, U>(a: &T, _b: &U) -> usize { ptr_addr(a) }",
            Some(phantom_k),
            alloc,
            alloc,
        ), "analyze witness free text");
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
            let u = crate::must_ok(analyze_witness_free_text(&s_ptr_addr, Abi::Rust, false, src, Some(phantom_k), alloc, alloc), "analyze witness free text");
            assert_eq!(u[0].level(), CanonLevel::Concrete, "adversarial case MUST stay Concrete: {src}");
        }

        // Deref coercion `&T -> &u8` MUST stay Concrete!
        let in_deref = [ref_p0];
        let s_deref_coerce = mk_sig(t_view, 0, 1, &in_deref, ref_u8);
        let u_deref = crate::must_ok(analyze_witness_free_text(
            &s_deref_coerce,
            Abi::Rust,
            false,
            "fn deref_coerce<T: Deref<Target = u8>>(p: &T) -> &u8 { p }",
            Some(phantom_k),
            alloc,
            alloc,
        ), "analyze witness free text");
        assert_eq!(u_deref[0].level(), CanonLevel::Concrete, "auto-deref coercion must stay Concrete");

        // Sneaky PhantomData<T> passed to generic helper MUST stay Concrete!
        let u_sneaky_phantom = crate::must_ok(analyze_witness_free_text(
            &s_mark,
            Abi::Rust,
            false,
            "fn sneaky<T>(p: PhantomData<T>, x: u64) -> u64 { reflect(p); x }",
            Some(phantom_k),
            alloc,
            alloc,
        ), "analyze witness free text");
        assert_eq!(u_sneaky_phantom[0].level(), CanonLevel::Concrete, "PhantomData param passed to callee must stay Concrete");

        // Pointer arithmetic `p.add(1)` MUST stay Concrete!
        let u_ptr_add = crate::must_ok(analyze_witness_free_text(
            &s_raw,
            Abi::Rust,
            false,
            "fn add_one<T>(p: *const T) -> usize { unsafe { p.add(1) as usize } }",
            Some(phantom_k),
            alloc,
            alloc,
        ), "analyze witness free text");
        assert_eq!(u_ptr_add[0].level(), CanonLevel::Concrete, "pointer arithmetic must stay Concrete");

        // `T` used by value in signature MUST stay Concrete in witness-free mode (never LayoutOnly)!
        let in_byval = [p0];
        let s_byval = mk_sig(t_view, 0, 1, &in_byval, p0);
        let u_byval = crate::must_ok(analyze_witness_free_text(
            &s_byval,
            Abi::Rust,
            false,
            "fn id<T>(x: T) -> T { x }",
            Some(phantom_k),
            alloc,
            alloc,
        ), "analyze witness free text");
        assert_eq!(u_byval[0].level(), CanonLevel::Concrete, "by-value param is not witness-free");

        // Regression 1: Inline assoc-type bound (`B` bound inline & referenced in `I`'s bound).
        let in_exact = [p1];
        let s_exact = mk_sig(t_view, 0, 2, &in_exact, u64_ty);
        let u_exact = crate::must_ok(analyze_witness_free_text(
            &s_exact,
            Abi::Rust,
            false,
            "fn exact<B: AsRef<[u8]>, I: IntoIterator<Item = B>>(it: I) -> u64 { helper(it) }",
            Some(phantom_k),
            alloc,
            alloc,
        ), "analyze witness free text");
        assert_eq!(u_exact[0].level(), CanonLevel::Concrete, "inline-bounded B must stay Concrete");
        assert_eq!(u_exact[1].level(), CanonLevel::Concrete, "inline-bounded I must stay Concrete");

        // Regression 2: Unbounded `B` referenced in another param's inline bound (`Item = B`).
        let u_exact2 = crate::must_ok(analyze_witness_free_text(
            &s_exact,
            Abi::Rust,
            false,
            "fn exact2<B, I: IntoIterator<Item = B>>(it: I) -> u64 { helper(it) }",
            Some(phantom_k),
            alloc,
            alloc,
        ), "analyze witness free text");
        assert_eq!(u_exact2[0].level(), CanonLevel::Concrete, "B referenced in I's inline bound must stay Concrete");
        assert_eq!(u_exact2[1].level(), CanonLevel::Concrete, "I with inline bound must stay Concrete");

        // Regression 3: `where`-clause assoc-type bound (`I: IntoIterator<Item = P>, P: AsRef<[u8]>`).
        let in_compile = [p0];
        let s_compile = mk_sig(t_view, 0, 2, &in_compile, u64_ty);
        let u_compile = crate::must_ok(analyze_witness_free_text(
            &s_compile,
            Abi::Rust,
            false,
            "fn compile<I, P>(patterns: I) -> u64 where I: IntoIterator<Item = P>, P: AsRef<[u8]> { build_trie(patterns) }",
            Some(phantom_k),
            alloc,
            alloc,
        ), "analyze witness free text");
        assert_eq!(u_compile[0].level(), CanonLevel::Concrete, "where-bounded I must stay Concrete");
        assert_eq!(u_compile[1].level(), CanonLevel::Concrete, "where-bounded P must stay Concrete");

        // Regression 4: `where`-clause `FnOnce() -> C` on an impl method (`parent_count = 2`).
        let in_with_ctx = [p0, p3];
        let mut s_with_ctx = mk_sig(t_view, 2, 2, &in_with_ctx, u64_ty);
        s_with_ctx.self_param = true;
        let u_with_ctx = crate::must_ok(analyze_witness_free_text(
            &s_with_ctx,
            Abi::Rust,
            true,
            "fn with_context<C, F>(self, context: F) -> u64 where C: Display + Send + Sync + 'static, F: FnOnce() -> C { ext_context(context()) }",
            Some(phantom_k),
            alloc,
            alloc,
        ), "analyze witness free text");
        assert_eq!(u_with_ctx[2].level(), CanonLevel::Concrete, "where-bounded C in FnOnce() -> C must stay Concrete");
        assert_eq!(u_with_ctx[3].level(), CanonLevel::Concrete, "where-bounded F must stay Concrete");

        // Regression 5: `OpaquePtr` + inline `Deref<Target = T>` coercion and `where U: Into<T>, T: Drop`.
        let in_deref_sel = [bool_ty, ref_p0, ref_p1];
        let s_deref_sel = mk_sig(t_view, 0, 2, &in_deref_sel, ref_p0);
        let u_deref_sel = crate::must_ok(analyze_witness_free_text(
            &s_deref_sel,
            Abi::Rust,
            false,
            "fn f<T, U: Deref<Target = T>>(c: bool, p: &T, q: &U) -> &T { if c { p } else { q } }",
            Some(phantom_k),
            alloc,
            alloc,
        ), "analyze witness free text");
        assert_eq!(u_deref_sel[0].level(), CanonLevel::Concrete, "T referenced in U: Deref<Target = T> must stay Concrete");
        assert_eq!(u_deref_sel[1].level(), CanonLevel::Concrete, "U: Deref<Target = T> must stay Concrete");

        let in_where_drop = [ref_p0, p1];
        let s_where_drop = mk_sig(t_view, 0, 2, &in_where_drop, usize_ty);
        let u_where_drop = crate::must_ok(analyze_witness_free_text(
            &s_where_drop,
            Abi::Rust,
            false,
            "fn f<T, U>(p: &T, u: U) -> usize where U: Into<T>, T: Drop { let _ = u.into(); p as *const T as usize }",
            Some(phantom_k),
            alloc,
            alloc,
        ), "analyze witness free text");
        assert_eq!(u_where_drop[0].level(), CanonLevel::Concrete, "T in where U: Into<T>, T: Drop must stay Concrete");
        assert_eq!(u_where_drop[1].level(), CanonLevel::Concrete, "U in where U: Into<T> must stay Concrete");

        // Regression 6: Nested `PhantomData<*const T>` passed to callee must stay Concrete.
        let in_nested_phantom = [phantom_ptr_p0, u64_ty];
        let s_nested_phantom = mk_sig(t_view, 0, 1, &in_nested_phantom, u64_ty);
        let u_nested_phantom = crate::must_ok(analyze_witness_free_text(
            &s_nested_phantom,
            Abi::Rust,
            false,
            "fn sneaky_nested<T>(p: PhantomData<*const T>, x: u64) -> u64 { reflect(p); x }",
            Some(phantom_k),
            alloc,
            alloc,
        ), "analyze witness free text");
        assert_eq!(
            u_nested_phantom[0].level(),
            CanonLevel::Concrete,
            "nested PhantomData<*const T> must stay Concrete"
        );

        // Regression 7: `let _ = q == p as *const T;` must not be accepted as a discard cast chain.
        let u_let_eq = crate::must_ok(analyze_witness_free_text(
            &s_ptr_addr,
            Abi::Rust,
            false,
            "fn f<T>(p: &T) -> usize { let _ = q == p as *const T; 0 }",
            Some(phantom_k),
            alloc,
            alloc,
        ), "analyze witness free text");
        assert_eq!(u_let_eq[0].level(), CanonLevel::Concrete, "let _ = q == p as *const T must stay Concrete");

        // Regression 8 (positive control): trivial `?Sized` bound still canonicalizes to `OpaquePtr`.
        let u_unsized = crate::must_ok(analyze_witness_free_text(
            &s_ptr_addr,
            Abi::Rust,
            false,
            "fn ptr_addr_unsized<T: ?Sized>(p: &T) -> usize { p as *const T as usize }",
            Some(phantom_k),
            alloc,
            alloc,
        ), "analyze witness free text");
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
        let p0 = crate::must_ok(t.intern(PNode::Param(0)), "intern type");
        let p1 = crate::must_ok(t.intern(PNode::Param(1)), "intern type");
        let unit = crate::must_ok(t.intern(PNode::Tuple(List::EMPTY)), "intern type");
        let usize_ty = crate::must_ok(t.intern(PNode::Uint(UintTy::Usize)), "intern type");
        let bool_ty = crate::must_ok(t.intern(PNode::Bool), "intern type");
        let ptr_const_p0 = crate::must_ok(t.intern(PNode::Ptr(Mutbl::Not, p0)), "intern type");
        let ptr_mut_p0 = crate::must_ok(t.intern(PNode::Ptr(Mutbl::Mut, p0)), "intern type");
        let ptr_const_p1 = crate::must_ok(t.intern(PNode::Ptr(Mutbl::Not, p1)), "intern type");
        let ref_p0 = crate::must_ok(t.intern(PNode::Ref(Mutbl::Not, p0)), "intern type");
        let ref_mut_p0 = crate::must_ok(t.intern(PNode::Ref(Mutbl::Mut, p0)), "intern type");
        let slice_p0 = crate::must_ok(t.intern(PNode::Slice(p0)), "intern type");
        let ptr_slice_p0 = crate::must_ok(t.intern(PNode::Ptr(Mutbl::Not, slice_p0)), "intern type");
        let ref_slice_p0 = crate::must_ok(t.intern(PNode::Ref(Mutbl::Not, slice_p0)), "intern type");
        let p0_list = crate::must_ok(t.intern_list(&[p0]), "intern type list");
        let meta_alias = crate::must_ok(t
            .intern(PNode::Alias {
                trait_: ItemKey(0xDEAD_0001),
                name: blaze_typeck::Name(1),
                args: p0_list,
            }), "intern type");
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
                fn_mode: blaze_typeck::FnMode::Exec,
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
            fn verified_std_call(&self, expression: &[(&str, SyntaxKind)]) -> bool {
                matches!(expression.first().map(|t| t.0),
                    Some("drop_glue" | "ptr_metadata" | "aggregate_raw_ptr" | "from_raw_parts"
                        | "ub_checks" | "ptr" | "crate"))
            }
            fn phantom_data(&self) -> Option<ItemKey> {
                Some(self.0)
            }
        }
        let wf_facts = PhantomOnlyFacts(phantom_k);

        // 1. `core::ptr::drop_in_place` wrapper -> DropInPlaceWrapper
        let in_dip = [ptr_mut_p0];
        let s_dip = mk_sig(t_view, 0, 1, &in_dip, unit);
        let plan_dip = crate::must_ok(analyze_witness_free_plan(
            &s_dip,
            Abi::Rust,
            false,
            "pub const unsafe fn drop_in_place<T: PointeeSized>(to_drop: *mut T) where T: [const] Destruct { unsafe { drop_glue(&mut *to_drop) } }",
            None,
            &wf_facts,
            alloc,
            alloc,
        ), "analyze witness free plan");
        assert!(plan_dip == WitnessFreePlan::DropInPlaceWrapper);

        // 2. `core::ptr::metadata` -> PtrMetadata
        let in_meta = [ptr_const_p0];
        let s_meta = mk_sig(t_view, 0, 1, &in_meta, meta_alias);
        let plan_meta = crate::must_ok(analyze_witness_free_plan(
            &s_meta,
            Abi::Rust,
            false,
            "pub const fn metadata<T: PointeeSized>(ptr: *const T) -> <T as Pointee>::Metadata { ptr_metadata(ptr) }",
            None,
            &wf_facts,
            alloc,
            alloc,
        ), "analyze witness free plan");
        assert!(plan_meta == WitnessFreePlan::PtrMetadata);

        // 3. `core::ptr::from_raw_parts` -> PtrFromRawParts
        let in_frp = [ptr_const_p1, meta_alias];
        let s_frp = mk_sig(t_view, 0, 2, &in_frp, ptr_const_p0);
        let plan_frp = crate::must_ok(analyze_witness_free_plan(
            &s_frp,
            Abi::Rust,
            false,
            "pub const fn from_raw_parts<T: PointeeSized, U: Thin>(data_pointer: *const U, metadata: <T as Pointee>::Metadata) -> *const T { aggregate_raw_ptr(data_pointer, metadata) }",
            None,
            &wf_facts,
            alloc,
            alloc,
        ), "analyze witness free plan");
        assert!(plan_frp == WitnessFreePlan::PtrFromRawParts { t_param: 0, u_param: Some(1) });

        // 4. `core::ptr::slice_from_raw_parts` -> PtrSliceFromRawParts
        let in_sfrp = [ptr_const_p0, usize_ty];
        let s_sfrp = mk_sig(t_view, 0, 1, &in_sfrp, ptr_slice_p0);
        let plan_sfrp = crate::must_ok(analyze_witness_free_plan(
            &s_sfrp,
            Abi::Rust,
            false,
            "pub const fn slice_from_raw_parts<T>(data: *const T, len: usize) -> *const [T] { from_raw_parts(data, len) }",
            None,
            &wf_facts,
            alloc,
            alloc,
        ), "analyze witness free plan");
        assert!(plan_sfrp == WitnessFreePlan::PtrSliceFromRawParts);

        // 5. `core::slice::from_raw_parts` -> SliceFromRawParts
        let s_slice_raw = mk_sig(t_view, 0, 1, &in_sfrp, ref_slice_p0);
        let plan_slice_raw = crate::must_ok(analyze_witness_free_plan(
            &s_slice_raw,
            Abi::Rust,
            false,
            "pub const unsafe fn from_raw_parts<'a, T>(data: *const T, len: usize) -> &'a [T] { unsafe { ub_checks::assert_unsafe_precondition!(check_language_ub, \"msg\", (size: usize = size_of::<T>(), align: usize = align_of::<T>()) => true); &*ptr::slice_from_raw_parts(data, len) } }",
            None,
            &wf_facts,
            alloc,
            alloc,
        ), "analyze witness free plan");
        assert!(plan_slice_raw == WitnessFreePlan::SliceFromRawParts);

        // 6. `core::ptr::from_ref<T: PointeeSized>` & `(*const T)::cast_mut` -> OpaquePtr
        let in_from_ref = [ref_p0];
        let s_from_ref = mk_sig(t_view, 0, 1, &in_from_ref, ptr_const_p0);
        let WitnessFreePlan::Usage { usage: u_from_ref, can_canon: c_from_ref, .. } = crate::must_ok(analyze_witness_free_plan(
            &s_from_ref,
            Abi::Rust,
            false,
            "pub const fn from_ref<T: PointeeSized>(r: &T) -> *const T { r }",
            None,
            &wf_facts,
            alloc,
            alloc,
        ), "analyze witness free plan")
        else {
            panic!("from_ref must yield Usage");
        };
        assert!(c_from_ref && u_from_ref[0].level() == CanonLevel::OpaquePtr);

        let in_cast_mut = [ptr_const_p0];
        let s_cast_mut = mk_sig(t_view, 1, 0, &in_cast_mut, ptr_mut_p0);
        let WitnessFreePlan::Usage { usage: u_cm, can_canon: c_cm, .. } = crate::must_ok(analyze_witness_free_plan(
            &s_cast_mut,
            Abi::Rust,
            true,
            "pub const fn cast_mut(self) -> *mut T { self as _ }",
            Some("impl<T: ?Sized> *const T"),
            &wf_facts,
            alloc,
            alloc,
        ), "analyze witness free plan")
        else {
            panic!("cast_mut must yield Usage");
        };
        assert!(c_cm && u_cm[0].level() == CanonLevel::OpaquePtr);

        // 7. Pure-layout generic `fn id<T>(x: T) -> T { x }` & `mem::replace` & `ptr::read` -> LayoutOnly!
        let in_id = [p0];
        let s_id = mk_sig(t_view, 0, 1, &in_id, p0);
        let WitnessFreePlan::Usage { usage: u_id, can_canon: c_id, .. } = crate::must_ok(analyze_witness_free_plan(
            &s_id,
            Abi::Rust,
            false,
            "fn id<T>(x: T) -> T { x }",
            None,
            &wf_facts,
            alloc,
            alloc,
        ), "analyze witness free plan")
        else {
            panic!("id must yield Usage");
        };
        assert!(c_id && u_id[0].level() == CanonLevel::LayoutOnly);

        let in_repl = [ref_mut_p0, p0];
        let s_repl = mk_sig(t_view, 0, 1, &in_repl, p0);
        let WitnessFreePlan::Usage { usage: u_repl, can_canon: c_repl, .. } = crate::must_ok(analyze_witness_free_plan(
            &s_repl,
            Abi::Rust,
            false,
            "pub const fn replace<T>(dest: &mut T, src: T) -> T { unsafe { let result = crate::intrinsics::read_via_copy(dest); crate::intrinsics::write_via_move(dest, src); result } }",
            None,
            &wf_facts,
            alloc,
            alloc,
        ), "analyze witness free plan")
        else {
            panic!("replace must yield Usage");
        };
        assert!(c_repl && u_repl[0].level() == CanonLevel::LayoutOnly);

        let in_read = [ptr_const_p0];
        let s_read = mk_sig(t_view, 0, 1, &in_read, p0);
        let WitnessFreePlan::Usage { usage: u_read, can_canon: c_read, .. } = crate::must_ok(analyze_witness_free_plan(
            &s_read,
            Abi::Rust,
            false,
            "pub const unsafe fn read<T>(src: *const T) -> T { unsafe { crate::intrinsics::read_via_copy(src) } }",
            None,
            &wf_facts,
            alloc,
            alloc,
        ), "analyze witness free plan")
        else {
            panic!("read must yield Usage");
        };
        assert!(c_read && u_read[0].level() == CanonLevel::LayoutOnly);

        // 8. `AbiClass::Ptr64` makes `*const A` and `*const B` LIR-signature-invariant (`*const ()`)!
        let mut g = PortableTys::new_in(alloc);
        let a_ty = crate::must_ok(g.intern(PNode::Adt(ItemKey(0xAA01), List::EMPTY)), "intern type");
        let b_ty = crate::must_ok(g.intern(PNode::Adt(ItemKey(0xAA02), List::EMPTY)), "intern type");
        let pa = crate::must_ok(g.intern(PNode::Ptr(Mutbl::Not, a_ty)), "intern type");
        let pb = crate::must_ok(g.intern(PNode::Ptr(Mutbl::Not, b_ty)), "intern type");
        let k_pa = crate::must_ok(canonicalize_instance_key(
            ItemKey(0xCAFE_0001),
            u_id.as_slice(),
            &[ArgInfo::sized(pa, LayoutShape::PTR64, false)],
            &mut g,
            alloc,
            alloc,
        ), "canonicalize instance key");
        let k_pb = crate::must_ok(canonicalize_instance_key(
            ItemKey(0xCAFE_0001),
            u_id.as_slice(),
            &[ArgInfo::sized(pb, LayoutShape::PTR64, false)],
            &mut g,
            alloc,
            alloc,
        ), "canonicalize instance key");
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
                crate::must_ok(analyze_witness_free_plan(&s_tid, Abi::Rust, false, bad, None, &wf_facts, alloc, alloc), "analyze witness free plan")
            else {
                panic!("reflection fn must stay Concrete: {bad}");
            };
            assert!(!can_canon, "reflection fn MUST NOT canonicalize: {bad}");
        }
        let in_add = [p0, p0];
        let s_add = mk_sig(t_view, 0, 1, &in_add, p0);
        let WitnessFreePlan::Usage { can_canon: c_add, .. } = crate::must_ok(analyze_witness_free_plan(
            &s_add,
            Abi::Rust,
            false,
            "fn add<T: Add<Output = T>>(a: T, b: T) -> T { a + b }",
            None,
            &wf_facts,
            alloc,
            alloc,
        ), "analyze witness free plan")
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
        fn verified_std_call(&self, expression: &[(&str, SyntaxKind)]) -> bool {
            matches!(expression.first().map(|t| t.0), Some("mem" | "ptr"))
        }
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
            fn_mode: blaze_typeck::FnMode::Exec,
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
    fn layout_intrinsics_require_verified_origin() {
        struct RejectLookup;
        impl AnalysisFacts for RejectLookup {
            fn verified_std_call(&self, expression: &[(&str, SyntaxKind)]) -> bool {
                panic!("unexpected resolution request for noncanonical path {expression:?}");
            }
        }
        struct ResolvedSizeOf;
        impl AnalysisFacts for ResolvedSizeOf {
            fn verified_std_call(&self, expression: &[(&str, SyntaxKind)]) -> bool {
                tokens_are(expression, &["core", ":", ":", "mem", ":", ":", "size_of", ":", ":", "<", "T", ">", "(", ")"])
                    || tokens_are(expression, &["core", ":", ":", "intrinsics", ":", ":", "size_of", ":", ":", "<", "T", ">", "(", ")"])
            }
        }

        let frame = test_frame();
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let mut types = PortableTys::new_in(alloc);
        let usize_ty = crate::must_ok(types.intern(PNode::Uint(UintTy::Usize)), "intern type");
        let bool_ty = crate::must_ok(types.intern(PNode::Bool), "intern type");
        let unit = crate::must_ok(types.intern(PNode::Tuple(List::EMPTY)), "intern type");
        let param = crate::must_ok(types.intern(PNode::Param(0)), "intern type");
        let inputs = [param];
        let classify = |text: &str, inputs: &[PTy], output: PTy, facts: &dyn AnalysisFacts| {
            let sig = impl_test_sig(types.view(), 0, 1, false, inputs, output);
            let plan = crate::must_ok(analyze_witness_free_plan(
                &sig, blaze_build::Abi::Rust, false, text, None, facts, alloc, alloc,
            ), "analyze witness free plan");
            let WitnessFreePlan::Usage { usage, .. } = plan else {
                panic!("unexpected special plan for {text}");
            };
            usage[0]
        };
        for text in [
            "fn f<T>() -> usize { size_of::<T>() }",
            "fn f<T>() -> usize { other::size_of::<T>() }",
            "fn f<T>() -> usize { other::align_of::<T>() }",
            "fn f<T>() -> usize { other::core::mem::size_of::<T>() }",
            "fn f<T>() -> usize { <T as SizedTypeProperties>::SIZE }",
        ] {
            assert_eq!(classify(text, &[], usize_ty, &RejectLookup).level(), CanonLevel::Concrete, "{text}");
        }
        for text in [
            "fn f<T>() -> usize { core::mem::size_of::<T>() }",
            "fn f<T>() -> usize { core::intrinsics::size_of::<T>() }",
        ] {
            assert_eq!(classify(text, &[], usize_ty, &NoFacts).level(), CanonLevel::Concrete, "{text}");
            assert_eq!(classify(text, &[], usize_ty, &ResolvedSizeOf), ParamUse::SIZE_ALIGN, "{text}");
        }
        let fake_drop = "fn f<T>() -> bool { other::needs_drop::<T>() }";
        assert_eq!(classify(fake_drop, &[], bool_ty, &NoFacts).level(), CanonLevel::Concrete);
        let fake_forget = "fn f<T>(t: T) { let _ = ManuallyDrop::new(t); }";
        assert_eq!(classify(fake_forget, &inputs, unit, &NoFacts).level(), CanonLevel::Concrete);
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
        let p0 = crate::must_ok(t.intern(PNode::Param(0)), "intern type");
        let u32_ty = crate::must_ok(t.intern(PNode::Uint(UintTy::U32)), "intern type");
        let usize_ty = crate::must_ok(t.intern(PNode::Uint(UintTy::Usize)), "intern type");
        let bool_ty = crate::must_ok(t.intern(PNode::Bool), "intern type");
        let unit = crate::must_ok(t.intern(PNode::Tuple(List::EMPTY)), "intern type");
        let ptr_const_p0 = crate::must_ok(t.intern(PNode::Ptr(Mutbl::Not, p0)), "intern type");
        let ptr_mut_p0 = crate::must_ok(t.intern(PNode::Ptr(Mutbl::Mut, p0)), "intern type");
        let slice_p0 = crate::must_ok(t.intern(PNode::Slice(p0)), "intern type");
        let ref_slice_p0 = crate::must_ok(t.intern(PNode::Ref(Mutbl::Not, slice_p0)), "intern type");
        let p0_list = crate::must_ok(t.intern_list(&[p0]), "intern type list");
        let idx_p0 = crate::must_ok(t.intern(PNode::Adt(idx_k, p0_list)), "intern type");
        let ref_idx_p0 = crate::must_ok(t.intern(PNode::Ref(Mutbl::Not, idx_p0)), "intern type");
        let nonnull_p0 = crate::must_ok(t.intern(PNode::Adt(nonnull_k, p0_list)), "intern type");
        let vec_p0 = crate::must_ok(t.intern(PNode::Adt(vec_k, p0_list)), "intern type");
        let ref_vec_p0 = crate::must_ok(t.intern(PNode::Ref(Mutbl::Not, vec_p0)), "intern type");
        let option_p0 = crate::must_ok(t.intern(PNode::Adt(option_k, p0_list)), "intern type");
        let ref_option_p0 = crate::must_ok(t.intern(PNode::Ref(Mutbl::Not, option_p0)), "intern type");
        let md_p0 = crate::must_ok(t.intern(PNode::Adt(md_k, p0_list)), "intern type");
        let outer_p0 = crate::must_ok(t.intern(PNode::Adt(outer_sneaky_k, p0_list)), "intern type");
        let ref_outer_p0 = crate::must_ok(t.intern(PNode::Ref(Mutbl::Not, outer_p0)), "intern type");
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
            fn_mode: blaze_typeck::FnMode::Exec,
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
        let g_u8 = crate::must_ok(g.intern(PNode::Uint(UintTy::U8)), "intern type");
        let g_i8 = crate::must_ok(g.intern(PNode::Int(IntTy::I8)), "intern type");
        let g_u32 = crate::must_ok(g.intern(PNode::Uint(UintTy::U32)), "intern type");
        let g_i32 = crate::must_ok(g.intern(PNode::Int(IntTy::I32)), "intern type");
        let g_u64 = crate::must_ok(g.intern(PNode::Uint(UintTy::U64)), "intern type");
        let g_bool = crate::must_ok(g.intern(PNode::Bool), "intern type");
        let g_ptr_u8 = crate::must_ok(g.intern(PNode::Ptr(Mutbl::Not, g_u8)), "intern type");
        let g_ptr_u64 = crate::must_ok(g.intern(PNode::Ptr(Mutbl::Not, g_u64)), "intern type");
        let g_ref_u8 = crate::must_ok(g.intern(PNode::Ref(Mutbl::Not, g_u8)), "intern type");
        let g_ref_u64 = crate::must_ok(g.intern(PNode::Ref(Mutbl::Not, g_u64)), "intern type");
        let g_drop_a = crate::must_ok(g.intern(PNode::Adt(ItemKey(0xDD01), List::EMPTY)), "intern type");
        let g_drop_b = crate::must_ok(g.intern(PNode::Adt(ItemKey(0xDD02), List::EMPTY)), "intern type");

        // Helper: canonicalize a batch of concrete instantiations and count unique symbols + hits.
        let measure_sharing = |fn_key: ItemKey, usage: &[ParamUse], args_batch: &[ArgInfo], g: &mut PortableTys<'_>| -> (usize, usize) {
            let mut seen = Covariant::new(CapVec::new(), alloc);
            let mut canonical_hits = 0usize;
            for &arg in args_batch {
                let ci = crate::must_ok(canonicalize_instance_key(fn_key, usage, &[arg], g, alloc, alloc), "canonicalize instance key");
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
            crate::must_ok(analyze_witness_free_plan(
                &s_idx_raw,
                blaze_build::Abi::Rust,
                true,
                "pub const fn raw(self) -> u32 { self.0 }",
                Some("impl<Tag> Idx<Tag>"),
                &facts,
                alloc,
                alloc,
            ), "analyze witness free plan")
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
        let WitnessFreePlan::Usage { usage: u_from, can_canon: c_from, .. } = crate::must_ok(analyze_witness_free_plan(
            &s_idx_from,
            blaze_build::Abi::Rust,
            true,
            "pub const fn from_raw(n: u32) -> Self { Self(n, PhantomData) }",
            Some("impl<Tag> Idx<Tag>"),
            &facts,
            alloc,
            alloc,
        ), "analyze witness free plan")
        else {
            panic!("Idx::from_raw must yield Usage");
        };
        assert!(c_from && u_from[0].level() == CanonLevel::Unused);

        let in_ref_idx = [ref_idx_p0];
        let s_idx_zero = impl_test_sig(t_view, 1, 0, true, &in_ref_idx, bool_ty);
        let WitnessFreePlan::Usage { usage: u_zero, can_canon: c_zero, .. } = crate::must_ok(analyze_witness_free_plan(
            &s_idx_zero,
            blaze_build::Abi::Rust,
            true,
            "pub const fn is_zero(&self) -> bool { self.0 == 0 }",
            Some("impl<Tag> Idx<Tag>"),
            &facts,
            alloc,
            alloc,
        ), "analyze witness free plan")
        else {
            panic!("Idx::is_zero must yield Usage");
        };
        assert!(c_zero && u_zero[0].level() == CanonLevel::Unused);

        // 2. `impl<T> NonNull<T>::as_ptr` & `impl<T> Vec<T>::{len, as_ptr}` (`OpaquePtr`).
        let in_nn = [nonnull_p0];
        let s_nn = impl_test_sig(t_view, 1, 0, true, &in_nn, ptr_mut_p0);
        let WitnessFreePlan::Usage { usage: u_nn, can_canon: c_nn, .. } = crate::must_ok(analyze_witness_free_plan(
            &s_nn,
            blaze_build::Abi::Rust,
            true,
            "pub const fn as_ptr(self) -> *mut T { unsafe { mem::transmute::<Self, *mut T>(self) } }",
            Some("impl<T: ?Sized> NonNull<T>"),
            &facts,
            alloc,
            alloc,
        ), "analyze witness free plan")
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
        let WitnessFreePlan::Usage { usage: u_vlen, can_canon: c_vlen, .. } = crate::must_ok(analyze_witness_free_plan(
            &s_vec_len,
            blaze_build::Abi::Rust,
            true,
            "pub const fn len(&self) -> usize { self.len }",
            Some("impl<T> Vec<T>"),
            &facts,
            alloc,
            alloc,
        ), "analyze witness free plan")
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
        let WitnessFreePlan::Usage { usage: u_vptr, can_canon: c_vptr, .. } = crate::must_ok(analyze_witness_free_plan(
            &s_vec_ptr,
            blaze_build::Abi::Rust,
            true,
            "pub const fn as_ptr(&self) -> *const T { self.ptr }",
            Some("impl<T> Vec<T>"),
            &facts,
            alloc,
            alloc,
        ), "analyze witness free plan")
        else {
            panic!("Vec::as_ptr must yield Usage");
        };
        assert!(c_vptr && u_vptr[0].level() == CanonLevel::OpaquePtr);

        // `impl<T> [T]`: `len` / `as_ptr` -> `SliceThinElem` (`&[()]` rep, zero false NOALIAS|READONLY).
        let in_slice = [ref_slice_p0];
        let s_slice_len = impl_test_sig(t_view, 1, 0, true, &in_slice, usize_ty);
        let plan_sl_len = crate::must_ok(analyze_witness_free_plan(
            &s_slice_len,
            blaze_build::Abi::Rust,
            true,
            "pub const fn len(&self) -> usize { ptr::metadata(self) }",
            Some("impl<T> [T]"),
            &facts,
            alloc,
            alloc,
        ), "analyze witness free plan");
        assert!(plan_sl_len == WitnessFreePlan::SliceThinElem);
        let s_slice_ptr = impl_test_sig(t_view, 1, 0, true, &in_slice, ptr_const_p0);
        let plan_sl_ptr = crate::must_ok(analyze_witness_free_plan(
            &s_slice_ptr,
            blaze_build::Abi::Rust,
            true,
            "pub const fn as_ptr(&self) -> *const T { self as *const [T] as *const T }",
            Some("impl<T> [T]"),
            &facts,
            alloc,
            alloc,
        ), "analyze witness free plan");
        assert!(plan_sl_ptr == WitnessFreePlan::SliceThinElem);

        // 3. `impl<T> Option<T>::is_some` & `impl<T> ManuallyDrop<T>::{new, into_inner}` (`LayoutOnly`).
        let in_ref_opt = [ref_option_p0];
        let s_opt_some = impl_test_sig(t_view, 1, 0, true, &in_ref_opt, bool_ty);
        for body_src in [
            "pub const fn is_some(&self) -> bool { matches!(*self, Some(_)) }",
            "pub const fn is_some(&self) -> bool { match self { Some(_) => true, None => false } }",
        ] {
            let WitnessFreePlan::Usage { usage: u_opt, can_canon: c_opt, .. } = crate::must_ok(analyze_witness_free_plan(
                &s_opt_some,
                blaze_build::Abi::Rust,
                true,
                body_src,
                Some("impl<T> Option<T>"),
                &facts,
                alloc,
                alloc,
            ), "analyze witness free plan")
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

            // Borrowing Option<T> observes its layout but never invokes T's drop glue.
            assert!(!u_opt[0].contains(ParamUse::DROP_GLUE));
            let (uniq_drop, hits_drop) = measure_sharing(
                ItemKey(0xB00A),
                u_opt.as_slice(),
                &[
                    ArgInfo::sized(g_drop_a, LayoutShape::INT64, true),
                    ArgInfo::sized(g_drop_b, LayoutShape::INT64, true),
                ],
                &mut g,
            );
            assert_eq!(uniq_drop, 1, "same-layout Drop types may share when drop glue is unobserved");
            assert_eq!(hits_drop, 1, "the second unobserved-Drop layout must hit the shared identity");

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
        let WitnessFreePlan::Usage { usage: u_md_new, can_canon: c_md_new, .. } = crate::must_ok(analyze_witness_free_plan(
            &s_md_new,
            blaze_build::Abi::Rust,
            true,
            "pub const fn new(value: T) -> ManuallyDrop<T> { ManuallyDrop { value } }",
            Some("impl<T> ManuallyDrop<T>"),
            &facts,
            alloc,
            alloc,
        ), "analyze witness free plan")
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
        let WitnessFreePlan::Usage { usage: u_md_into, can_canon: c_md_into, .. } = crate::must_ok(analyze_witness_free_plan(
            &s_md_into,
            blaze_build::Abi::Rust,
            true,
            "pub const fn into_inner(slot: ManuallyDrop<T>) -> T { slot.value }",
            Some("impl<T> ManuallyDrop<T>"),
            &facts,
            alloc,
            alloc,
        ), "analyze witness free plan")
        else {
            panic!("ManuallyDrop::into_inner must yield Usage");
        };
        assert!(c_md_into && u_md_into[0].level() == CanonLevel::LayoutOnly);

        // 4. Soundness Negative Controls: MUST stay Concrete (`can_canon == false`, `unique_symbols == 2`)!
        // (a) `impl<T>` with `TypeId::of::<T>()` reflection:
        let s_impl_tid = impl_test_sig(t_view, 1, 0, true, &in_ref_vec, usize_ty);
        let WitnessFreePlan::Usage { usage: u_tid, can_canon: c_tid, .. } = crate::must_ok(analyze_witness_free_plan(
            &s_impl_tid,
            blaze_build::Abi::Rust,
            true,
            "pub fn tid(&self) -> usize { core::any::TypeId::of::<T>() as usize }",
            Some("impl<T> Vec<T>"),
            &facts,
            alloc,
            alloc,
        ), "analyze witness free plan")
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
        let WitnessFreePlan::Usage { usage: u_trait, can_canon: c_trait, .. } = crate::must_ok(analyze_witness_free_plan(
            &s_opt_some,
            blaze_build::Abi::Rust,
            true,
            "pub fn check(&self) -> bool { match self { Some(x) => x.is_valid(), None => false } }",
            Some("impl<T: MyTrait> Option<T>"),
            &facts,
            alloc,
            alloc,
        ), "analyze witness free plan")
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
        let WitnessFreePlan::Usage { usage: u_vdrop, can_canon: c_vdrop, .. } = crate::must_ok(analyze_witness_free_plan(
            &s_vec_consume,
            blaze_build::Abi::Rust,
            true,
            "pub fn consume(self) -> usize { self.len }",
            Some("impl<T> Vec<T>"),
            &facts,
            alloc,
            alloc,
        ), "analyze witness free plan")
        else {
            panic!("by-value Vec must yield Usage");
        };
        assert!(!c_vdrop && u_vdrop[0].level() == CanonLevel::Concrete, "by-value Drop ADT must stay Concrete");

        // (d) Non-primitive field comparison (`Outer<T>(Sneaky<T>)` with `self.0 == 0`):
        let in_outer = [ref_outer_p0];
        let s_outer = impl_test_sig(t_view, 1, 0, true, &in_outer, bool_ty);
        let WitnessFreePlan::Usage { can_canon: c_outer, .. } = crate::must_ok(analyze_witness_free_plan(
            &s_outer,
            blaze_build::Abi::Rust,
            true,
            "pub fn check(&self) -> bool { self.0 == 0 }",
            Some("impl<T> Outer<T>"),
            &facts,
            alloc,
            alloc,
        ), "analyze witness free plan")
        else {
            panic!("Sneaky field cmp must yield Usage");
        };
        assert!(!c_outer, "non-primitive field `== 0` (potential PartialEq<u32> on T) MUST stay Concrete");

        // (e) `impl<T> Option<T>` drop-by-value with `needs_drop`:
        let in_opt_val = [option_p0];
        let s_opt_drop = impl_test_sig(t_view, 1, 0, true, &in_opt_val, unit);
        let WitnessFreePlan::Usage { usage: u_odrop, .. } = crate::must_ok(analyze_witness_free_plan(
            &s_opt_drop,
            blaze_build::Abi::Rust,
            true,
            "pub fn discard(self) { let _ = self; }",
            Some("impl<T> Option<T>"),
            &facts,
            alloc,
            alloc,
        ), "analyze witness free plan")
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
        let WitnessFreePlan::Usage { usage: u_mhop, can_canon: c_mhop, .. } = crate::must_ok(analyze_witness_free_plan(
            &s_multi_hop,
            blaze_build::Abi::Rust,
            true,
            "fn deref(&self) -> &T { &self.lock.data }",
            Some("impl<T: ?Sized> ReentrantLockGuard<'_, T>"),
            &facts,
            alloc,
            alloc,
        ), "analyze witness free plan")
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
        let t0 = crate::must_ok(tys.intern(PNode::Param(0)), "intern type");
        let u64_ty = crate::must_ok(tys.intern(PNode::Uint(UintTy::U64)), "intern type");
        let t0_list = crate::must_ok(tys.intern_list(&[t0]), "intern type list");
        let lock_t = crate::must_ok(tys.intern(PNode::Adt(lock_k, t0_list)), "intern type");
        let ref_lock_t = crate::must_ok(tys.intern(PNode::Ref(Mutbl::Not, lock_t)), "intern type");
        let guard_t = crate::must_ok(tys.intern(PNode::Adt(guard_k, t0_list)), "intern type");
        let ref_guard_t = crate::must_ok(tys.intern(PNode::Ref(Mutbl::Not, guard_t)), "intern type");
        let ref_t0 = crate::must_ok(tys.intern(PNode::Ref(Mutbl::Not, t0)), "intern type");

        let view = tys.view();
        let defs = [
            AdtDefInput { key: lock_k, param_count: 1, field_tys: &[u64_ty, t0], has_drop_impl: false, tys: view },
            AdtDefInput { key: guard_k, param_count: 1, field_tys: &[ref_lock_t], has_drop_impl: true, tys: view },
        ];
        let summary = crate::must_ok(analyze_adt_graph(&defs, &NoFacts, alloc), "analyze adt graph");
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
            fn_mode: blaze_typeck::FnMode::Exec,
            legacy_const_generics: &[],
            using_params: &[],
            explicit_empty_using: false,
            return_region: None,
            return_regions: &[],
            param_regions: &[],
            param_views: &[],
        };
        let WitnessFreePlan::Usage { usage, .. } = crate::must_ok(analyze_witness_free_plan(
            &sig,
            blaze_build::Abi::Rust,
            true,
            "fn deref(&self) -> &T { &self.lock.data }",
            Some("impl<T: ?Sized> Deref for ReentrantLockGuard<'_, T>"),
            &facts,
            alloc,
            alloc,
        ), "analyze witness free plan")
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
