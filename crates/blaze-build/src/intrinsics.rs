//! The intrinsics table: every compiler intrinsic blaze builds in place, each with its meaning
//! quoted from the pinned `library/core/src/intrinsics/mod.rs` and the LIR it becomes
//! ([`TABLE`]). A name not in the table is refused by name ([`UnknownIntrinsic`]), never
//! guessed and never called as a function.
//!
//! # The seam
//!
//! The walk evaluates a call's arguments, then calls [`build`] with the intrinsic, its generic
//! arguments (types as ground [`PTy`]s, const generics as their values: an `AtomicOrdering` as
//! its discriminant, a `bool` as 0 or 1), the arguments as the walk holds them ([`Arg`]: a
//! scalar, or the address of an aggregate), and the call's type. [`build`] appends LIR to the
//! walk's builder and says where the result is ([`Out`]).
//!
//! # Values
//!
//! A scalar is the LIR type of its layout's primitive (`bool` an `i8` of 0 or 1, as the walk
//! holds it); an aggregate (a layout that is not one scalar, a wide pointer included) is an
//! address. A `(T, bool)` result is [`Out::Pair`]: the walk stores it by the tuple's layout.
//!
//! # Atomics
//!
//! An atomic intrinsic becomes the LIR atomic operation of the same meaning with its ordering:
//! core's `AtomicOrdering` (Relaxed 0, Release 1, Acquire 2, AcqRel 3, SeqCst 4) to LIR's
//! `Ordering`. The AArch64 instructions are the emitter's choice, by whether the target has
//! LSE (ARMv8.1 atomics; every Apple arm64 core has them), a value the emitter is given: with
//! LSE, `ldadd`/`ldclr`/`ldeor`/`ldset`/`swp`/`ldsmax`/`ldumin`... and `cas`, each with its
//! `a`/`l`/`al` suffix from the ordering; without, an `ldaxr`/`stlxr` loop; a fence is `dmb
//! ish` (`dmb ishld` for an acquire fence), a single-thread fence nothing but a compiler
//! barrier. A pointer-typed atomic computes on the address (`expose`, then `from_exposed`).
//!
//! # Hints
//!
//! `likely`, `unlikely` and `black_box` return their argument (`black_box` is "best effort";
//! the baseline tier optimises nothing away). `assume` is LIR `assume`. `cold_path` builds
//! nothing: the walk may mark the branch that reaches it.

use core::alloc::Allocator;
use core::fmt;

use blaze_lir::builder::MemAttrs;
use blaze_lir::func::SlotKind;
use blaze_lir::{AtomicRmw, Builder, Flags, IntCond, Op, Ordering, Sink, Ty, Value};
use blaze_typeck::{AdtKind, ItemKey, Name, PNode, PTy, PTys, RecordSchema};

use crate::layout::{
    LayoutCx, LayoutError, LayoutFacts, LayoutId, Layouts, Prim, PtrPlacement, TagEncoding, Tail, Variants,
};
use crate::layout::{TBI_ADDR_MASK, TBI_TAG_SHIFT};

/// The trap code of `abort_immediate`: `brk #0xfe00` on AArch64 (one home: blaze-code trap.rs).
pub const ABORT_TRAP: u32 = blaze_code::trap::ABORT;

/// An intrinsic of the table.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Which {
    SizeOf,
    AlignOf,
    SizeOfVal,
    AlignOfVal,
    NeedsDrop,
    Forget,
    Transmute,
    TransmuteUnchecked,
    Copy,
    CopyNonoverlapping,
    WriteBytes,
    VolatileCopyMemory,
    VolatileCopyNonoverlappingMemory,
    VolatileSetMemory,
    ReadViaCopy,
    WriteViaMove,
    /// alloc's `write_box_via_move::<T>(b, x)`: `x` written into the box's memory, the box
    /// returned.
    WriteBoxViaMove,
    VolatileLoad,
    VolatileStore,
    UnalignedVolatileLoad,
    UnalignedVolatileStore,
    Offset,
    ArithOffset,
    PtrOffsetFrom,
    PtrOffsetFromUnsigned,
    WrappingAdd,
    WrappingSub,
    WrappingMul,
    AddWithOverflow,
    SubWithOverflow,
    MulWithOverflow,
    SaturatingAdd,
    SaturatingSub,
    UncheckedAdd,
    UncheckedSub,
    UncheckedMul,
    UncheckedDiv,
    UncheckedRem,
    ExactDiv,
    UncheckedShl,
    UncheckedShr,
    Ctpop,
    Ctlz,
    CtlzNonzero,
    Cttz,
    CttzNonzero,
    Bswap,
    Bitreverse,
    RotateLeft,
    RotateRight,
    Likely,
    Unlikely,
    /// The validity assertions: decided at the instance by the layout (intrinsics/validity.rs),
    /// built by the walk (walk/validity.rs) as nothing or a `panic_nounwind` call.
    AssertInhabited,
    AssertZeroValid,
    AssertMemUninitializedValid,
    Assume,
    ColdPath,
    /// alloc's `__rust_no_alloc_shim_is_unstable_v2`: no rustc intrinsic, a fn rustc's
    /// allocator shim generates with an empty body (blaze-ladder front2/alloc_shim.rs).
    AllocShimMarker,
    BlackBox,
    Unreachable,
    AbortImmediate,
    DiscriminantValue,
    AtomicLoad,
    AtomicStore,
    AtomicXchg,
    AtomicXadd,
    AtomicXsub,
    AtomicAnd,
    AtomicNand,
    AtomicOr,
    AtomicXor,
    AtomicMax,
    AtomicMin,
    AtomicUmax,
    AtomicUmin,
    AtomicCxchg,
    AtomicCxchgWeak,
    AtomicFence,
    AtomicSingleThreadFence,
    CallerLocation,
    PtrMetadata,
    AggregateRawPtr,
    ConstEvalSelect,
    /// Built by the walk (walk/unwind.rs): an `invoke` and a `catch` landing block.
    CatchUnwind,
    PtrGuaranteedCmp,
    ThreeWayCompare,
    SliceGetUnchecked,
    /// `type_name::<T>()`: evaluated by blaze-consteval only (core calls it in a `const`
    /// block); its text is type_name.rs's.
    TypeName,
    /// `type_id::<T>()` (core's `intrinsics::reflection`, called in `TypeId::of`'s `const`
    /// block): the 128 bits of [`crate::instance::type_id_hash`], laid out as `TypeId`'s two
    /// `data` words; the constant evaluator and the builder both make it from that function.
    TypeId,
    /// `type_id_type_of(id)` (`#[rustc_comptime]`): `core::mem::type_info::Type` for `id`.
    TypeIdTypeOf,
    /// `type_id_variants(id)` (`#[rustc_comptime]`): variant count (enum's, or 1 for struct/union/tuple).
    TypeIdVariants,
    /// `type_id_fields(id, variant)` (`#[rustc_comptime]`): field count of `variant`.
    TypeIdFields,
    /// `type_id_field_representing_type(id, variant, field)` (`#[rustc_comptime]`): `FieldId`'s `TypeId`.
    TypeIdFieldRepresentingType,
    /// `field_representing_type_actual_type_id(frt)` (`#[rustc_comptime]`): `TypeId` of a field's type.
    FieldRepresentingTypeActualTypeId,
    /// `field_representing_type_offset(frt)` (`#[rustc_comptime]`): byte offset of a field.
    FieldRepresentingTypeOffset,
    /// `field_representing_type_name(frt)` (`#[rustc_comptime]`): a field's identifier, a
    /// tuple's (or tuple struct's) its index in decimal.
    FieldRepresentingTypeName,
    /// `type_id_variant_name(id, variant)` (`#[rustc_comptime]`): an enum variant's identifier.
    TypeIdVariantName,
    /// `type_id_function_ptr(id)` (`#[rustc_comptime]`): `Option<core::mem::type_info::FnPtr>`
    /// of a fn pointer type, `None` for any other.
    TypeIdFunctionPtr,
    /// `offset_of::<T>(variant, field)` (`#[rustc_comptime]`, the `offset_of!` lang item): the
    /// layout's byte offset of the field.
    OffsetOf,
    /// blaze's `blaze_type_name_of(id)` (`#[rustc_comptime]`, library/core/src/reflect.rs):
    /// `type_name` of the type `id` is of.
    BlazeTypeNameOf,
    /// `type_id_is_signed(id)` (`#[rustc_comptime]`): whether `id` is a signed integer.
    TypeIdIsSigned,
    /// `type_id_array_len(id)` (`#[rustc_comptime]`): array length, or 0 for non-arrays.
    TypeIdArrayLen,
    /// `type_id_element_ty(id)` (`#[rustc_comptime]`): `Option<TypeId>` of array/slice element.
    TypeIdElementTy,
    /// `type_id_size_of(id)` (`#[rustc_comptime]`): `Option<usize>` byte size (`None` if unsized).
    TypeIdSizeOf,
    /// `type_id_points_to(id)` (`#[rustc_comptime]`): `Option<TypeId>` pointee of ref/raw ptr.
    TypeIdPointsTo,
    /// `type_id_points_mutably(id)` (`#[rustc_comptime]`): whether ref/raw ptr is mutable.
    TypeIdPointsMutably,
    /// `type_id_vtable(id, trait_id)` (`#[rustc_comptime]`): `Option<DynMetadata<*const ()>>` vtable
    /// when `id` implements `trait_id`'s `dyn Trait`.
    TypeIdVtable,
    /// `float_to_int_unchecked::<F, I>(value)`: `fptosi`/`fptoui` by `I`'s signedness.
    FloatToIntUnchecked,
    /// core's `ub_checks()`: `true` in a constant (blaze-consteval machine.rs `intrinsic`); at
    /// run time the building profile's answer ([`IntrinsicCx::ub_checks`]), never its body's
    /// `cfg!(ub_checks)`, which is the library crate's.
    UbChecks,
    /// core's `overflow_checks()`: `true` in a constant (blaze-consteval machine.rs
    /// `intrinsic`), as `ub_checks`; at run time the building profile's overflow setting
    /// ([`IntrinsicCx::overflow_checks`]).
    OverflowChecks,
    /// `ptr_mask::<T>(ptr, mask)`: the address `and` the mask, the provenance kept.
    PtrMask,
    /// `variant_count::<T>()`: the number of variants of an enum type (0 for any other type).
    VariantCount,
    /// `va_arg::<T>(ap: &mut VaList<'_>) -> T`: reads the next C-variadic argument and advances `ap`.
    VaArg,
    /// `raw_eq::<T>(a, b)`: whether the `size_of::<T>()` bytes behind both are equal
    /// ([`byte_order`] the rule the constant evaluator computes).
    RawEq,
    /// `compare_bytes(left, right, bytes)`: [`byte_order`] of the two ranges.
    CompareBytes,
    /// blaze's `blaze_code_id::<F>() -> [u8; 32]`: deterministic 32-byte code identity of a
    /// concrete function item or closure (`fn` pointers refused; [`fn_code_id`] the rule).
    BlazeCodeId,
    /// blaze's `blaze_field_count::<T>() -> usize`: compile-time field count of a structural
    /// record, tuple, or struct (`0` for enums, unions, and other types; [`field_count`] the rule).
    BlazeFieldCount,
    /// blaze's `blaze_field_name::<T>(variant: usize, field: usize) -> &'static str`: identifier
    /// of field `field` of variant `variant` of `T` (`""` if out of range or no fields;
    /// consteval-only like `type_name`).
    BlazeFieldName,
    /// `blaze_fn_code_hash::<F>()`: transitive implementation and structural signature
    /// hash of a concrete function item or closure ([`crate::code_hash::hash_fn_code`]).
    BlazeFnCodeHash,
    /// blaze's `blaze_int_cast::<S, D>(x)`: `x as D` ([`int_cast_bits`] the rule).
    BlazeIntCast,
    /// blaze's `blaze_is_enum::<T>() -> bool`: whether `T` is an `enum` ADT ([`is_enum`] the rule).
    BlazeIsEnum,
    /// blaze's `blaze_is_unit_enum::<T>() -> bool`: whether `T` is a fieldless `enum` ADT
    /// ([`is_unit_enum`] the rule).
    BlazeIsUnitEnum,
    /// blaze's `blaze_record_schema_id::<T>() -> u64`: canonical structural schema hash of a
    /// record (`0` for non-records; [`record_schema_id`] the rule).
    BlazeRecordSchemaId,
    /// blaze's `blaze_records_disjoint::<A, B>() -> bool`: whether two structural record types
    /// share zero field names ([`records_disjoint`] the rule).
    BlazeRecordsDisjoint,
    /// blaze's `blaze_type_schema_hash::<T>() -> [u8; 32]`: deterministic BLAKE3 structural
    /// schema hash of persistable ground type `T` ([`crate::schema_hash::hash_type_schema`]).
    BlazeTypeSchemaHash,
    /// blaze's `blaze_variant_count::<T>() -> usize`: number of declared variants of an `enum`
    /// ADT (`0` for non-enums; [`variant_count`] the rule).
    BlazeVariantCount,
    /// blaze's `blaze_variant_name::<T>(idx: usize) -> &'static str`: display name of variant
    /// `idx` of enum `T` (`""` if out of range or non-enum; consteval-only like `type_name`).
    BlazeVariantName,
    /// A `simd_*` intrinsic: its rows and its build are intrinsics/simd.rs's.
    Simd(simd::SimdOp),
}

/// One row of the table.
#[derive(Clone, Copy)]
pub struct Entry {
    pub name: &'static str,
    pub which: Which,
    /// The first sentence of its doc comment in the pinned core.
    pub meaning: &'static str,
    /// What [`build`] makes of it.
    pub built: &'static str,
    /// Which generic argument names the element a pointer-stepping intrinsic steps by, read
    /// from its signature in the pinned core (intrinsics/element.rs).
    pub element: ElementArg,
}

const fn e(name: &'static str, which: Which, meaning: &'static str, built: &'static str) -> Entry {
    Entry { name, which, meaning, built, element: ElementArg::None }
}

impl Which {
    /// The exhaustive reverse lookup also supplies the rows of [`TABLE`].
    pub const fn entry(self) -> &'static Entry {
        match self {
            Self::AllocShimMarker => &const {
                e(
                    "__rust_no_alloc_shim_is_unstable_v2",
                    Which::AllocShimMarker,
                    "Generated by rustc's allocator shim with an empty body (alloc/src/alloc.rs declares it in `extern \"Rust\"`).",
                    "nothing",
                )
            },
            Self::AbortImmediate => &const {
                e(
                    "abort_immediate",
                    Which::AbortImmediate,
                    "Ungracefully aborts the execution of the process.",
                    "`trap` ABORT_TRAP",
                )
            },
            Self::AddWithOverflow => &const {
                e(
                    "add_with_overflow",
                    Which::AddWithOverflow,
                    "Performs checked integer addition.",
                    "`uadd_overflow`/`sadd_overflow`, the flag widened to a bool",
                )
            },
            Self::AggregateRawPtr => &const {
                e(
                    "aggregate_raw_ptr",
                    Which::AggregateRawPtr,
                    "Lowers in MIR to `Rvalue::Aggregate` with `AggregateKind::RawPtr`.",
                    "the data pointer for `()` metadata, else the two words of the wide pointer",
                )
            },
            Self::AlignOf => &const { e("align_of", Which::AlignOf, "The minimum alignment of a type.", "a constant from the layout") },
            Self::AlignOfVal => &const {
                e(
                    "align_of_val",
                    Which::AlignOfVal,
                    "The required alignment of the referenced value.",
                    "a constant: a slice tail's alignment is static; of `dyn` or a struct ending in it, the prefix's alignment and the vtable's word 2, the larger",
                )
            },
            Self::ArithOffset => &const {
                e(
                    "arith_offset",
                    Which::ArithOffset,
                    "Calculates the offset from a pointer, potentially wrapping.",
                    "`ptr_add` of `delta * size`, no promise",
                )
                .stepping(ElementArg::Is(0))
            },
            Self::AssertInhabited => &const {
                e(
                    "assert_inhabited",
                    Which::AssertInhabited,
                    "A guard for unsafe functions that cannot ever be executed if `T` is uninhabited: This will statically either panic, or do nothing.",
                    "nothing, or (T uninhabited: an enum with no variant whose fields are all inhabited) a call of `panic_nounwind` \"attempted to instantiate uninhabited type `T`\" (intrinsics/validity/exact.rs, walk/validity.rs)",
                )
            },
            Self::AssertMemUninitializedValid => &const {
                e(
                    "assert_mem_uninitialized_valid",
                    Which::AssertMemUninitializedValid,
                    "A guard for `std::mem::uninitialized`. This will statically either panic, or do nothing.",
                    "nothing, or (the value of T whose every byte is 0x01 invalid, an enum by the variant that fill selects: intrinsics/validity/exact.rs) a call of `panic_nounwind` \"attempted to leave type `T` uninitialized, which is invalid\"",
                )
            },
            Self::AssertZeroValid => &const {
                e(
                    "assert_zero_valid",
                    Which::AssertZeroValid,
                    "A guard for unsafe functions that cannot ever be executed if `T` does not permit zero-initialization: This will statically either panic, or do nothing.",
                    "nothing, or (the all-zero value of T invalid, an enum by the variant whose tag reads 0: intrinsics/validity/exact.rs) a call of `panic_nounwind` \"attempted to zero-initialize type `T`, which is invalid\"",
                )
            },
            Self::Assume => &const {
                e(
                    "assume",
                    Which::Assume,
                    "Informs the optimizer that a condition is always true. If the condition is false, the behavior is undefined.",
                    "`assume`",
                )
            },
            Self::AtomicAnd => &const {
                e(
                    "atomic_and",
                    Which::AtomicAnd,
                    "Bitwise and with the current value, returning the previous value.",
                    "`atomic_rmw and`",
                )
            },
            Self::AtomicCxchg => &const {
                e(
                    "atomic_cxchg",
                    Which::AtomicCxchg,
                    "Stores a value if the current value is the same as the `old` value, with the returned `T` being the previous value and the returned `bool` being whether the exchange was successful.",
                    "`cmpxchg` with both orderings",
                )
            },
            Self::AtomicCxchgWeak => &const {
                e(
                    "atomic_cxchgweak",
                    Which::AtomicCxchgWeak,
                    "Stores a value if the current value is the same as the `old` value, with the returned `T` being the previous value and the returned `bool` being whether the exchange was successful. The comparison may spuriously fail.",
                    "`cmpxchg weak`",
                )
            },
            Self::AtomicFence => &const { e("atomic_fence", Which::AtomicFence, "An atomic fence.", "`fence`") },
            Self::AtomicLoad => &const {
                e(
                    "atomic_load",
                    Which::AtomicLoad,
                    "Loads the current value of the pointer.",
                    "`atomic_load`, `volatile` when VOLATILE",
                )
            },
            Self::AtomicMax => &const {
                e(
                    "atomic_max",
                    Which::AtomicMax,
                    "Maximum with the current value using a signed comparison.",
                    "`atomic_rmw max`",
                )
            },
            Self::AtomicMin => &const {
                e(
                    "atomic_min",
                    Which::AtomicMin,
                    "Minimum with the current value using a signed comparison.",
                    "`atomic_rmw min`",
                )
            },
            Self::AtomicNand => &const {
                e(
                    "atomic_nand",
                    Which::AtomicNand,
                    "Bitwise nand with the current value, returning the previous value.",
                    "`atomic_rmw nand`",
                )
            },
            Self::AtomicOr => &const {
                e(
                    "atomic_or",
                    Which::AtomicOr,
                    "Bitwise or with the current value, returning the previous value.",
                    "`atomic_rmw or`",
                )
            },
            Self::AtomicSingleThreadFence => &const {
                e(
                    "atomic_singlethreadfence",
                    Which::AtomicSingleThreadFence,
                    "An atomic fence for synchronization within a single thread.",
                    "`fence single_thread`",
                )
            },
            Self::AtomicStore => &const {
                e(
                    "atomic_store",
                    Which::AtomicStore,
                    "Stores the value at the specified memory location.",
                    "`atomic_store`, `volatile` when VOLATILE",
                )
            },
            Self::AtomicUmax => &const {
                e(
                    "atomic_umax",
                    Which::AtomicUmax,
                    "Maximum with the current value using an unsigned comparison.",
                    "`atomic_rmw umax`",
                )
            },
            Self::AtomicUmin => &const {
                e(
                    "atomic_umin",
                    Which::AtomicUmin,
                    "Minimum with the current value using an unsigned comparison.",
                    "`atomic_rmw umin`",
                )
            },
            Self::AtomicXadd => &const {
                e(
                    "atomic_xadd",
                    Which::AtomicXadd,
                    "Adds to the current value, returning the previous value.",
                    "`atomic_rmw add`",
                )
            },
            Self::AtomicXchg => &const {
                e(
                    "atomic_xchg",
                    Which::AtomicXchg,
                    "Stores the value at the specified memory location, returning the old value.",
                    "`atomic_rmw xchg`",
                )
            },
            Self::AtomicXor => &const {
                e(
                    "atomic_xor",
                    Which::AtomicXor,
                    "Bitwise xor with the current value, returning the previous value.",
                    "`atomic_rmw xor`",
                )
            },
            Self::AtomicXsub => &const {
                e(
                    "atomic_xsub",
                    Which::AtomicXsub,
                    "Subtract from the current value, returning the previous value.",
                    "`atomic_rmw sub`",
                )
            },
            Self::Bitreverse => &const { e("bitreverse", Which::Bitreverse, "Reverses the bits in an integer type `T`.", "`bitrev`") },
            Self::BlackBox => &const {
                e(
                    "black_box",
                    Which::BlackBox,
                    "See documentation of [`std::hint::black_box`] for details.",
                    "its argument",
                )
            },
            Self::BlazeCodeId => &const {
                e(
                    "blaze_code_id",
                    Which::BlazeCodeId,
                    "blaze: deterministic 32-byte code identity of a concrete function item or closure (`fn` pointers refused).",
                    "a constant `[u8; 32]` evaluated in `blaze-consteval`",
                )
            },
            Self::BlazeFieldCount => &const {
                e(
                    "blaze_field_count",
                    Which::BlazeFieldCount,
                    "blaze: compile-time field count of a structural record, tuple, or struct (`0` for enums, unions, and other types).",
                    "a constant `usize` from `field_count`",
                )
            },
            Self::BlazeFieldName => &const {
                e(
                    "blaze_field_name",
                    Which::BlazeFieldName,
                    "blaze: compile-time identifier of field `field` of variant `variant` of `T` (`\"\"` when out of range or non-aggregate).",
                    "a constant `&'static str` evaluated in `blaze-consteval`",
                )
            },
            Self::BlazeFnCodeHash => &const {
                e(
                    "blaze_fn_code_hash",
                    Which::BlazeFnCodeHash,
                    "blaze: deterministic 32-byte BLAKE3 hash of a concrete function or closure and its signature.",
                    "a constant `[u8; 32]` evaluated in `blaze-consteval` via `code_hash::hash_fn_code`",
                )
            },
            Self::BlazeIntCast => &const {
                e(
                    "blaze_int_cast",
                    Which::BlazeIntCast,
                    "blaze: `x as D` between two integer types of any width, the standard ones and those of `#![blaze::arbitrary_ints]` (`u3`, `i24`): it truncates to `D`'s width, or extends by `S`'s sign, and never panics.",
                    "`trunc`, or `sext`/`zext` by `S`'s sign, or the value itself at one width (`int_cast_bits` the rule)",
                )
            },
            Self::BlazeIsEnum => &const {
                e(
                    "blaze_is_enum",
                    Which::BlazeIsEnum,
                    "blaze: compile-time check whether `T` is an `enum` ADT.",
                    "a constant `bool` from `is_enum`",
                )
            },
            Self::BlazeIsUnitEnum => &const {
                e(
                    "blaze_is_unit_enum",
                    Which::BlazeIsUnitEnum,
                    "blaze: compile-time check whether `T` is a fieldless `enum` ADT.",
                    "a constant `bool` from `is_unit_enum`",
                )
            },
            Self::BlazeRecordSchemaId => &const {
                e(
                    "blaze_record_schema_id",
                    Which::BlazeRecordSchemaId,
                    "blaze: canonical compile-time 64-bit structural schema ID of a record (`0` for non-records).",
                    "a constant `u64` from `record_schema_id`",
                )
            },
            Self::BlazeRecordsDisjoint => &const {
                e(
                    "blaze_records_disjoint",
                    Which::BlazeRecordsDisjoint,
                    "blaze: compile-time check that two structural record types share zero field names.",
                    "a constant `bool` from `records_disjoint`",
                )
            },
            Self::BlazeTypeNameOf => &const {
                e(
                    "blaze_type_name_of",
                    Which::BlazeTypeNameOf,
                    "The type `id` is of, as a diagnostic names it.",
                    "nothing at run time (`#[rustc_comptime]`): blaze-consteval prints the type as `type_name` does",
                )
            },
            Self::BlazeTypeSchemaHash => &const {
                e(
                    "blaze_type_schema_hash",
                    Which::BlazeTypeSchemaHash,
                    "blaze: deterministic 32-byte BLAKE3 structural schema hash of persistable ground type `T`.",
                    "a constant `[u8; 32]` evaluated in `blaze-consteval` via `schema_hash::hash_type_schema`",
                )
            },
            Self::BlazeVariantCount => &const {
                e(
                    "blaze_variant_count",
                    Which::BlazeVariantCount,
                    "blaze: compile-time variant count of an `enum` ADT (`0` for non-enums).",
                    "a constant `usize` from `variant_count`",
                )
            },
            Self::BlazeVariantName => &const {
                e(
                    "blaze_variant_name",
                    Which::BlazeVariantName,
                    "blaze: compile-time display name of variant `idx` of an `enum` ADT (`\"\"` when out of range or non-enum).",
                    "a constant `&'static str` evaluated in `blaze-consteval`",
                )
            },
            Self::Bswap => &const {
                e(
                    "bswap",
                    Which::Bswap,
                    "Reverses the bytes in an integer type `T`.",
                    "`bswap` (a byte: itself)",
                )
            },
            Self::CallerLocation => &const {
                e(
                    "caller_location",
                    Which::CallerLocation,
                    "Gets a reference to a static `Location` indicating where it was called.",
                    "the address of a data row of the site's `Location`, or the location a `#[track_caller]` fn was passed",
                )
            },
            Self::CatchUnwind => &const {
                e(
                    "catch_unwind",
                    Which::CatchUnwind,
                    "Rust's \"try catch\" construct for unwinding.",
                    "an `invoke` of `try_fn` whose `catch` landing block calls `catch_fn` (walk/unwind.rs); under `panic = abort` a call and `false`",
                )
            },
            Self::ColdPath => &const {
                e(
                    "cold_path",
                    Which::ColdPath,
                    "Hints to the compiler that current code path is cold.",
                    "nothing",
                )
            },
            Self::CompareBytes => &const {
                e(
                    "compare_bytes",
                    Which::CompareBytes,
                    "Lexicographically compare `[left, left + bytes)` and `[right, right + bytes)` as unsigned bytes, returning negative if `left` is less, zero if all the bytes match, or positive if `left` is greater.",
                    "one `memcmp` (`byte_order` the rule)",
                )
            },
            Self::ConstEvalSelect => &const {
                e(
                    "const_eval_select",
                    Which::ConstEvalSelect,
                    "Selects which function to call depending on the context.",
                    "the walk calls the run-time fn with the tuple's fields; the constant evaluator calls the const fn",
                )
            },
            Self::Copy => &const {
                e(
                    "copy",
                    Which::Copy,
                    "Copies `count * size_of::<T>()` bytes from `src` to `dst`. The source and destination may overlap.",
                    "`memmove` of `count * size`",
                )
            },
            Self::CopyNonoverlapping => &const {
                e(
                    "copy_nonoverlapping",
                    Which::CopyNonoverlapping,
                    "Copies `count * size_of::<T>()` bytes from `src` to `dst`. The source and destination must *not* overlap.",
                    "`memcpy` of `count * size`",
                )
            },
            Self::Ctlz => &const {
                e(
                    "ctlz",
                    Which::Ctlz,
                    "Returns the number of leading unset bits (zeroes) in an integer type `T`.",
                    "`clz`, to `u32`",
                )
            },
            Self::CtlzNonzero => &const {
                e(
                    "ctlz_nonzero",
                    Which::CtlzNonzero,
                    "Like `ctlz`, but extra-unsafe as it returns `undef` when given an `x` with value `0`.",
                    "`clz nonzero`, to `u32`",
                )
            },
            Self::Ctpop => &const {
                e(
                    "ctpop",
                    Which::Ctpop,
                    "Returns the number of bits set in an integer type `T`",
                    "`popcnt`, to `u32`",
                )
            },
            Self::Cttz => &const {
                e(
                    "cttz",
                    Which::Cttz,
                    "Returns the number of trailing unset bits (zeroes) in an integer type `T`.",
                    "`ctz`, to `u32`",
                )
            },
            Self::CttzNonzero => &const {
                e(
                    "cttz_nonzero",
                    Which::CttzNonzero,
                    "Like `cttz`, but extra-unsafe as it returns `undef` when given an `x` with value `0`.",
                    "`ctz nonzero`, to `u32`",
                )
            },
            Self::DiscriminantValue => &const {
                e(
                    "discriminant_value",
                    Which::DiscriminantValue,
                    "Returns the value of the discriminant for the variant in 'v'; if `T` has no discriminant, returns `0`.",
                    "the tag loaded and decoded by the layout's encoding, mapped to the discriminant",
                )
            },
            Self::ExactDiv => &const {
                e(
                    "exact_div",
                    Which::ExactDiv,
                    "Performs an exact division, resulting in undefined behavior where `x % y != 0` or `y == 0` or `x == T::MIN && y == -1`",
                    "`sdiv`/`udiv exact`",
                )
            },
            Self::FieldRepresentingTypeActualTypeId => &const {
                e(
                    "field_representing_type_actual_type_id",
                    Which::FieldRepresentingTypeActualTypeId,
                    "Gets the `TypeId` of the actual field type represented by a `FieldRepresentingType`.",
                    "nothing at run time (`#[rustc_comptime]`): blaze-consteval returns the field's `TypeId`",
                )
            },
            Self::FieldRepresentingTypeName => &const {
                e(
                    "field_representing_type_name",
                    Which::FieldRepresentingTypeName,
                    "Gets the name of the field represented by the `FieldRepresentingType`'s `TypeId`.",
                    "nothing at run time (`#[rustc_comptime]`): blaze-consteval returns the field's identifier (a tuple field's index)",
                )
            },
            Self::FieldRepresentingTypeOffset => &const {
                e(
                    "field_representing_type_offset",
                    Which::FieldRepresentingTypeOffset,
                    "Gets the byte offset of the field represented by a `FieldRepresentingType`.",
                    "nothing at run time (`#[rustc_comptime]`): blaze-consteval returns the layout field offset",
                )
            },
            Self::FloatToIntUnchecked => &const {
                e(
                    "float_to_int_unchecked",
                    Which::FloatToIntUnchecked,
                    "Converts with LLVM’s fptoui/fptosi, which may return undef for values out of range (<https://github.com/rust-lang/rust/issues/10184>). Stabilized as [`f32::to_int_unchecked`] and [`f64::to_int_unchecked`]: the value must not be `NaN` or infinite, and must be representable in the return type once truncated, else the behavior is undefined.",
                    "`fptosi`/`fptoui` by the integer's signedness (saturating: a defined value where Rust's is undefined)",
                )
            },
            Self::Forget => &const { e("forget", Which::Forget, "Moves a value out of scope without running drop glue.", "nothing") },
            Self::Likely => &const {
                e(
                    "likely",
                    Which::Likely,
                    "Hints to the compiler that branch condition is likely to be true. Returns the value passed to it.",
                    "its argument",
                )
            },
            Self::MulWithOverflow => &const {
                e(
                    "mul_with_overflow",
                    Which::MulWithOverflow,
                    "Performs checked integer multiplication",
                    "`umul_overflow`/`smul_overflow`",
                )
            },
            Self::NeedsDrop => &const {
                e(
                    "needs_drop",
                    Which::NeedsDrop,
                    "Returns `true` if the actual type given as `T` requires drop glue; returns `false` if the actual type provided for `T` implements `Copy`.",
                    "a constant from the drop facts",
                )
            },
            Self::Offset => &const {
                e(
                    "offset",
                    Which::Offset,
                    "Calculates the offset from a pointer.",
                    "`ptr_add inbounds` of `delta * size`",
                )
                .stepping(ElementArg::PointeeOf(0))
            },
            Self::OffsetOf => &const {
                e(
                    "offset_of",
                    Which::OffsetOf,
                    "The offset of a field inside a type.",
                    "nothing at run time (`#[rustc_comptime]`, the `offset_of!` lang item): blaze-consteval returns the layout field offset",
                )
            },
            Self::OverflowChecks => &const {
                e(
                    "overflow_checks",
                    Which::OverflowChecks,
                    "Returns whether we should perform some overflow-checking at runtime.",
                    "the building profile's `overflow-checks`, a constant; `true` in a constant",
                )
            },
            Self::PtrGuaranteedCmp => &const {
                e(
                    "ptr_guaranteed_cmp",
                    Which::PtrGuaranteedCmp,
                    "See documentation of `<*const T>::guaranteed_eq` for details.",
                    "`icmp eq` zero-extended to `u8` (never 2 at run time); wide pointers refused by name; the constant evaluator answers 2 (unknown) unless certain",
                )
            },
            Self::PtrMask => &const {
                e(
                    "ptr_mask",
                    Which::PtrMask,
                    "Masks out bits of the pointer according to a mask.",
                    "`ptr_addr`, `and` the mask, `ptr_with_addr` (the provenance kept)",
                )
            },
            Self::PtrMetadata => &const {
                e(
                    "ptr_metadata",
                    Which::PtrMetadata,
                    "Lowers in MIR to `Rvalue::UnaryOp` with `UnOp::PtrMetadata`.",
                    "a wide pointer's second word, read as `M`; `()` for a thin pointer",
                )
            },
            Self::PtrOffsetFrom => &const {
                e(
                    "ptr_offset_from",
                    Which::PtrOffsetFrom,
                    "See documentation of `<*const T>::offset_from` for details.",
                    "the address difference `sdiv exact` the size; of a zero-sized `T` (\"This function panics if `T` is a Zero-Sized Type\", checked before the call) `trap` ABORT_TRAP",
                )
            },
            Self::PtrOffsetFromUnsigned => &const {
                e(
                    "ptr_offset_from_unsigned",
                    Which::PtrOffsetFromUnsigned,
                    "See documentation of `<*const T>::offset_from_unsigned` for details.",
                    "the address difference `udiv exact` the size; of a zero-sized `T` (core asserts `0 < pointee_size` before the call) `trap` ABORT_TRAP",
                )
            },
            Self::RawEq => &const {
                e(
                    "raw_eq",
                    Which::RawEq,
                    "Determines whether the raw bytes of the two values are equal.",
                    "nothing for a zero-sized `T`; up to 16 pairs of loads `xor`ed and `or`ed, `== 0`; past that `memcmp == 0` (`byte_order` the rule)",
                )
            },
            Self::ReadViaCopy => &const {
                e(
                    "read_via_copy",
                    Which::ReadViaCopy,
                    "This is an implementation detail of [`crate::ptr::read`] and should not be used anywhere else.",
                    "a `load` of a scalar; an aggregate is the `T` at the pointer",
                )
            },
            Self::RotateLeft => &const {
                e(
                    "rotate_left",
                    Which::RotateLeft,
                    "Performs rotate left.",
                    "`rotl`, the amount at `T`'s width",
                )
            },
            Self::RotateRight => &const {
                e(
                    "rotate_right",
                    Which::RotateRight,
                    "Performs rotate right.",
                    "`rotr`, the amount at `T`'s width",
                )
            },
            Self::SaturatingAdd => &const {
                e(
                    "saturating_add",
                    Which::SaturatingAdd,
                    "Computes `a + b`, saturating at numeric bounds.",
                    "`uadd_sat`/`sadd_sat`",
                )
            },
            Self::SaturatingSub => &const {
                e(
                    "saturating_sub",
                    Which::SaturatingSub,
                    "Computes `a - b`, saturating at numeric bounds.",
                    "`usub_sat`/`ssub_sat`",
                )
            },
            Self::SizeOf => &const { e("size_of", Which::SizeOf, "The size of a type in bytes.", "a constant from the layout") },
            Self::SizeOfVal => &const {
                e(
                    "size_of_val",
                    Which::SizeOfVal,
                    "The size of the referenced value in bytes.",
                    "a constant, or the slice length times the stride plus the tail's offset (the prefix unrounded), rounded once; of `dyn`, the vtable's word 1; of a struct ending in `dyn`, the prefix rounded up to the vtable's word 2, plus word 1, rounded up to the larger alignment",
                )
            },
            Self::SliceGetUnchecked => &const {
                e(
                    "slice_get_unchecked",
                    Which::SliceGetUnchecked,
                    "Projects to the `index`-th element of `slice_ptr`, as the same kind of pointer as the slice was provided -- so `&mut [T] → &mut T`, `&[T] → &T`, `*mut [T] → *mut T`, or `*const [T] → *const T` -- without a bounds check.",
                    "the data word, `ptr_add inbounds` of `index * size_of::<T>()`; a zero-sized `T`: the data word",
                )
            },
            Self::SubWithOverflow => &const {
                e(
                    "sub_with_overflow",
                    Which::SubWithOverflow,
                    "Performs checked integer subtraction",
                    "`usub_overflow`/`ssub_overflow`",
                )
            },
            Self::ThreeWayCompare => &const {
                e(
                    "three_way_compare",
                    Which::ThreeWayCompare,
                    "Does a three-way comparison between the two arguments, which must be of character or integer (signed or unsigned) type.",
                    "two `icmp`s (`slt`/`sgt`, or `ult`/`ugt` for unsigned and `char`) and two `select`s to `Ordering`'s -1/0/1",
                )
            },
            Self::Transmute => &const {
                e(
                    "transmute",
                    Which::Transmute,
                    "Reinterprets the bits of a value of one type as another type.",
                    "the bits kept (`expose`/`from_exposed`/`bitcast` between scalar kinds); an aggregate through memory",
                )
            },
            Self::TransmuteUnchecked => &const {
                e(
                    "transmute_unchecked",
                    Which::TransmuteUnchecked,
                    "Like [`transmute`], but even less checked at compile-time: rather than giving an error for `size_of::<Src>() != size_of::<Dst>()`, it's **Undefined Behavior** at runtime.",
                    "as `transmute`; sizes must still agree here",
                )
            },
            Self::TypeId => &const {
                e(
                    "type_id",
                    Which::TypeId,
                    "Gets an identifier which is globally unique to the specified type. This function will return the same value for a type regardless of whichever crate it is invoked in.",
                    "the 128 bits of `instance::type_id_hash` (the type's ground tree, lifetimes erased) as `TypeId`'s two words, little-endian; blaze-consteval makes the same bytes from the same function",
                )
            },
            Self::TypeIdArrayLen => &const {
                e(
                    "type_id_array_len",
                    Which::TypeIdArrayLen,
                    "Gets the length of the array represented by this `TypeId`.",
                    "nothing at run time (`#[rustc_comptime]`): blaze-consteval returns the array length or 0",
                )
            },
            Self::TypeIdElementTy => &const {
                e(
                    "type_id_element_ty",
                    Which::TypeIdElementTy,
                    "Gets the element `TypeId` of an array or slice represented by this `TypeId`.",
                    "nothing at run time (`#[rustc_comptime]`): blaze-consteval returns `Option<TypeId>`",
                )
            },
            Self::TypeIdFieldRepresentingType => &const {
                e(
                    "type_id_field_representing_type",
                    Which::TypeIdFieldRepresentingType,
                    "Gets the `FieldRepresentingType` `TypeId` for a variant and field index.",
                    "nothing at run time (`#[rustc_comptime]`): blaze-consteval records and returns the field's `TypeId`",
                )
            },
            Self::TypeIdFields => &const {
                e(
                    "type_id_fields",
                    Which::TypeIdFields,
                    "Gets the number of fields at the given `variant_index` represented by this `TypeId`.",
                    "nothing at run time (`#[rustc_comptime]`): blaze-consteval returns the variant's field count",
                )
            },
            Self::TypeIdFunctionPtr => &const {
                e(
                    "type_id_function_ptr",
                    Which::TypeIdFunctionPtr,
                    "Gets the `FnPtr` description of the fn pointer type represented by this `TypeId`, `None` for any other type.",
                    "nothing at run time (`#[rustc_comptime]`): blaze-consteval builds `Option<type_info::FnPtr>`",
                )
            },
            Self::TypeIdIsSigned => &const {
                e(
                    "type_id_is_signed",
                    Which::TypeIdIsSigned,
                    "Returns whether the type represented by this `TypeId` is a signed integer.",
                    "nothing at run time (`#[rustc_comptime]`): blaze-consteval returns `bool`",
                )
            },
            Self::TypeIdPointsMutably => &const {
                e(
                    "type_id_points_mutably",
                    Which::TypeIdPointsMutably,
                    "Returns whether the pointer or reference represented by this `TypeId` is mutable.",
                    "nothing at run time (`#[rustc_comptime]`): blaze-consteval returns `bool`",
                )
            },
            Self::TypeIdPointsTo => &const {
                e(
                    "type_id_points_to",
                    Which::TypeIdPointsTo,
                    "Returns the pointee `TypeId` of a pointer or reference represented by this `TypeId`.",
                    "nothing at run time (`#[rustc_comptime]`): blaze-consteval returns `Option<TypeId>`",
                )
            },
            Self::TypeIdSizeOf => &const {
                e(
                    "type_id_size_of",
                    Which::TypeIdSizeOf,
                    "Returns the byte size of the type represented by this `TypeId`, or `None` if unsized.",
                    "nothing at run time (`#[rustc_comptime]`): blaze-consteval returns `Option<usize>`",
                )
            },
            Self::TypeIdTypeOf => &const {
                e(
                    "type_id_type_of",
                    Which::TypeIdTypeOf,
                    "Computes the compile-time `core::mem::type_info::Type` of a concrete `TypeId`.",
                    "nothing at run time (`#[rustc_comptime]`): blaze-consteval constructs `Type`",
                )
            },
            Self::TypeIdVariantName => &const {
                e(
                    "type_id_variant_name",
                    Which::TypeIdVariantName,
                    "Gets the name of the variant at `variant_index` of the enum represented by this `TypeId`.",
                    "nothing at run time (`#[rustc_comptime]`): blaze-consteval returns the variant's identifier",
                )
            },
            Self::TypeIdVariants => &const {
                e(
                    "type_id_variants",
                    Which::TypeIdVariants,
                    "Gets the number of variants of the type represented by this `TypeId`.",
                    "nothing at run time (`#[rustc_comptime]`): blaze-consteval returns the variant count",
                )
            },
            Self::TypeIdVtable => &const {
                e(
                    "type_id_vtable",
                    Which::TypeIdVtable,
                    "Check if a type represented by a `TypeId` implements a trait represented by a `TypeId`. If it implements the trait the dyn metadata gets returned for vtable access.",
                    "nothing at run time (`#[rustc_comptime]`): blaze-consteval selects the impl and returns `Option<DynMetadata<*const ()>>`",
                )
            },
            Self::TypeName => &const {
                e(
                    "type_name",
                    Which::TypeName,
                    "Gets a static string slice containing the name of a type.",
                    "nothing at run time (\"can only be called at compile-time\"): blaze-consteval evaluates it to the text of type_name.rs",
                )
            },
            Self::UbChecks => &const {
                e(
                    "ub_checks",
                    Which::UbChecks,
                    "Returns whether we should perform some UB-checking at runtime.",
                    "the building profile's `debug-assertions`, a constant; `true` in a constant",
                )
            },
            Self::UnalignedVolatileLoad => &const {
                e(
                    "unaligned_volatile_load",
                    Which::UnalignedVolatileLoad,
                    "Performs a volatile load from the `src` pointer The pointer is not required to be aligned.",
                    "`load volatile`, alignment 1",
                )
            },
            Self::UnalignedVolatileStore => &const {
                e(
                    "unaligned_volatile_store",
                    Which::UnalignedVolatileStore,
                    "Performs a volatile store to the `dst` pointer. The pointer is not required to be aligned.",
                    "`store volatile`, alignment 1",
                )
            },
            Self::UncheckedAdd => &const {
                e(
                    "unchecked_add",
                    Which::UncheckedAdd,
                    "Returns the result of an unchecked addition, resulting in undefined behavior when `x + y > T::MAX` or `x + y < T::MIN`.",
                    "`add nsw`/`add nuw`",
                )
            },
            Self::UncheckedDiv => &const {
                e(
                    "unchecked_div",
                    Which::UncheckedDiv,
                    "Performs an unchecked division, resulting in undefined behavior where `y == 0` or `x == T::MIN && y == -1`",
                    "`sdiv`/`udiv`",
                )
            },
            Self::UncheckedMul => &const {
                e(
                    "unchecked_mul",
                    Which::UncheckedMul,
                    "Returns the result of an unchecked multiplication, resulting in undefined behavior when `x * y > T::MAX` or `x * y < T::MIN`.",
                    "`mul nsw`/`mul nuw`",
                )
            },
            Self::UncheckedRem => &const {
                e(
                    "unchecked_rem",
                    Which::UncheckedRem,
                    "Returns the remainder of an unchecked division, resulting in undefined behavior when `y == 0` or `x == T::MIN && y == -1`",
                    "`srem`/`urem`",
                )
            },
            Self::UncheckedShl => &const {
                e(
                    "unchecked_shl",
                    Which::UncheckedShl,
                    "Performs an unchecked left shift, resulting in undefined behavior when `y < 0` or `y >= N`, where N is the width of T in bits.",
                    "`shl in_range`, the amount at `T`'s width",
                )
            },
            Self::UncheckedShr => &const {
                e(
                    "unchecked_shr",
                    Which::UncheckedShr,
                    "Performs an unchecked right shift, resulting in undefined behavior when `y < 0` or `y >= N`, where N is the width of T in bits.",
                    "`ashr`/`lshr in_range`",
                )
            },
            Self::UncheckedSub => &const {
                e(
                    "unchecked_sub",
                    Which::UncheckedSub,
                    "Returns the result of an unchecked subtraction, resulting in undefined behavior when `x - y > T::MAX` or `x - y < T::MIN`.",
                    "`sub nsw`/`sub nuw`",
                )
            },
            Self::Unlikely => &const {
                e(
                    "unlikely",
                    Which::Unlikely,
                    "Hints to the compiler that branch condition is likely to be false. Returns the value passed to it.",
                    "its argument",
                )
            },
            Self::Unreachable => &const {
                e(
                    "unreachable",
                    Which::Unreachable,
                    "Informs the optimizer that this point in the code is not reachable, enabling further optimizations.",
                    "`unreachable`",
                )
            },
            Self::VaArg => &const {
                e(
                    "va_arg",
                    Which::VaArg,
                    "Reads the next argument from a C variable argument list (`VaList`) and advances the cursor.",
                    "selects the ABI register bank or aligned overflow area, advances its cursor, and loads `T`",
                )
            },
            Self::VariantCount => &const {
                e(
                    "variant_count",
                    Which::VariantCount,
                    "Returns the number of variants of the type `T`, or `0` if `T` is not an enum.",
                    "a constant from the ADT's variants",
                )
            },
            Self::VolatileCopyMemory => &const {
                e(
                    "volatile_copy_memory",
                    Which::VolatileCopyMemory,
                    "Equivalent to the appropriate `llvm.memmove.p0i8.0i8.*` intrinsic, with a size of `count * size_of::<T>()` and an alignment of `align_of::<T>()`.",
                    "`memmove volatile`",
                )
            },
            Self::VolatileCopyNonoverlappingMemory => &const {
                e(
                    "volatile_copy_nonoverlapping_memory",
                    Which::VolatileCopyNonoverlappingMemory,
                    "Equivalent to the appropriate `llvm.memcpy.p0i8.0i8.*` intrinsic, with a size of `count` * `size_of::<T>()` and an alignment of `align_of::<T>()`.",
                    "`memcpy volatile`",
                )
            },
            Self::VolatileLoad => &const {
                e(
                    "volatile_load",
                    Which::VolatileLoad,
                    "Performs a volatile load from the `src` pointer.",
                    "`load volatile`; an aggregate as `load volatile`s of its alignment's width (at most 8 bytes, a pointer's word as a pointer), at most 512, into a temporary",
                )
            },
            Self::VolatileSetMemory => &const {
                e(
                    "volatile_set_memory",
                    Which::VolatileSetMemory,
                    "Equivalent to the appropriate `llvm.memset.p0i8.*` intrinsic, with a size of `count * size_of::<T>()` and an alignment of `align_of::<T>()`.",
                    "`memset volatile`",
                )
            },
            Self::VolatileStore => &const {
                e(
                    "volatile_store",
                    Which::VolatileStore,
                    "Performs a volatile store to the `dst` pointer.",
                    "`store volatile`; an aggregate as `store volatile`s of its alignment's width (at most 8 bytes), at most 512",
                )
            },
            Self::WrappingAdd => &const {
                e(
                    "wrapping_add",
                    Which::WrappingAdd,
                    "Wrapping (modular) addition. Computes `a + b`, wrapping around at the boundary of the type.",
                    "`add`",
                )
            },
            Self::WrappingMul => &const {
                e(
                    "wrapping_mul",
                    Which::WrappingMul,
                    "Wrapping (modular) multiplication. Computes `a * b`, wrapping around at the boundary of the type.",
                    "`mul`",
                )
            },
            Self::WrappingSub => &const {
                e(
                    "wrapping_sub",
                    Which::WrappingSub,
                    "Wrapping (modular) subtraction. Computes `a - b`, wrapping around at the boundary of the type.",
                    "`sub`",
                )
            },
            Self::WriteBoxViaMove => &const {
                e(
                    "write_box_via_move",
                    Which::WriteBoxViaMove,
                    "Writes `x` into `b`.",
                    "`x` stored (a scalar) or `memcpy`d (an aggregate) at the box's pointer, which is the result",
                )
            },
            Self::WriteBytes => &const {
                e(
                    "write_bytes",
                    Which::WriteBytes,
                    "Sets `count * size_of::<T>()` bytes of memory starting at `dst` to `val`.",
                    "`memset` of `count * size`",
                )
            },
            Self::WriteViaMove => &const {
                e(
                    "write_via_move",
                    Which::WriteViaMove,
                    "This is an implementation detail of [`crate::ptr::write`] and should not be used anywhere else.",
                    "a `store` of a scalar; `memcpy` of an aggregate",
                )
            },
            Self::Simd(op) => op.entry(),
        }
    }
}

/// Every scalar intrinsic blaze builds, sorted by name.
pub const TABLE: &[Entry] = &[
    *Which::AllocShimMarker.entry(),
    *Which::AbortImmediate.entry(),
    *Which::AddWithOverflow.entry(),
    *Which::AggregateRawPtr.entry(),
    *Which::AlignOf.entry(),
    *Which::AlignOfVal.entry(),
    *Which::ArithOffset.entry(),
    *Which::AssertInhabited.entry(),
    *Which::AssertMemUninitializedValid.entry(),
    *Which::AssertZeroValid.entry(),
    *Which::Assume.entry(),
    *Which::AtomicAnd.entry(),
    *Which::AtomicCxchg.entry(),
    *Which::AtomicCxchgWeak.entry(),
    *Which::AtomicFence.entry(),
    *Which::AtomicLoad.entry(),
    *Which::AtomicMax.entry(),
    *Which::AtomicMin.entry(),
    *Which::AtomicNand.entry(),
    *Which::AtomicOr.entry(),
    *Which::AtomicSingleThreadFence.entry(),
    *Which::AtomicStore.entry(),
    *Which::AtomicUmax.entry(),
    *Which::AtomicUmin.entry(),
    *Which::AtomicXadd.entry(),
    *Which::AtomicXchg.entry(),
    *Which::AtomicXor.entry(),
    *Which::AtomicXsub.entry(),
    *Which::Bitreverse.entry(),
    *Which::BlackBox.entry(),
    *Which::BlazeCodeId.entry(),
    *Which::BlazeFieldCount.entry(),
    *Which::BlazeFieldName.entry(),
    *Which::BlazeFnCodeHash.entry(),
    *Which::BlazeIntCast.entry(),
    *Which::BlazeIsEnum.entry(),
    *Which::BlazeIsUnitEnum.entry(),
    *Which::BlazeRecordSchemaId.entry(),
    *Which::BlazeRecordsDisjoint.entry(),
    *Which::BlazeTypeNameOf.entry(),
    *Which::BlazeTypeSchemaHash.entry(),
    *Which::BlazeVariantCount.entry(),
    *Which::BlazeVariantName.entry(),
    *Which::Bswap.entry(),
    *Which::CallerLocation.entry(),
    *Which::CatchUnwind.entry(),
    *Which::ColdPath.entry(),
    *Which::CompareBytes.entry(),
    *Which::ConstEvalSelect.entry(),
    *Which::Copy.entry(),
    *Which::CopyNonoverlapping.entry(),
    *Which::Ctlz.entry(),
    *Which::CtlzNonzero.entry(),
    *Which::Ctpop.entry(),
    *Which::Cttz.entry(),
    *Which::CttzNonzero.entry(),
    *Which::DiscriminantValue.entry(),
    *Which::ExactDiv.entry(),
    *Which::FieldRepresentingTypeActualTypeId.entry(),
    *Which::FieldRepresentingTypeName.entry(),
    *Which::FieldRepresentingTypeOffset.entry(),
    *Which::FloatToIntUnchecked.entry(),
    *Which::Forget.entry(),
    *Which::Likely.entry(),
    *Which::MulWithOverflow.entry(),
    *Which::NeedsDrop.entry(),
    *Which::Offset.entry(),
    *Which::OffsetOf.entry(),
    *Which::OverflowChecks.entry(),
    *Which::PtrGuaranteedCmp.entry(),
    *Which::PtrMask.entry(),
    *Which::PtrMetadata.entry(),
    *Which::PtrOffsetFrom.entry(),
    *Which::PtrOffsetFromUnsigned.entry(),
    *Which::RawEq.entry(),
    *Which::ReadViaCopy.entry(),
    *Which::RotateLeft.entry(),
    *Which::RotateRight.entry(),
    *Which::SaturatingAdd.entry(),
    *Which::SaturatingSub.entry(),
    *Which::SizeOf.entry(),
    *Which::SizeOfVal.entry(),
    *Which::SliceGetUnchecked.entry(),
    *Which::SubWithOverflow.entry(),
    *Which::ThreeWayCompare.entry(),
    *Which::Transmute.entry(),
    *Which::TransmuteUnchecked.entry(),
    *Which::TypeId.entry(),
    *Which::TypeIdArrayLen.entry(),
    *Which::TypeIdElementTy.entry(),
    *Which::TypeIdFieldRepresentingType.entry(),
    *Which::TypeIdFields.entry(),
    *Which::TypeIdFunctionPtr.entry(),
    *Which::TypeIdIsSigned.entry(),
    *Which::TypeIdPointsMutably.entry(),
    *Which::TypeIdPointsTo.entry(),
    *Which::TypeIdSizeOf.entry(),
    *Which::TypeIdTypeOf.entry(),
    *Which::TypeIdVariantName.entry(),
    *Which::TypeIdVariants.entry(),
    *Which::TypeIdVtable.entry(),
    *Which::TypeName.entry(),
    *Which::UbChecks.entry(),
    *Which::UnalignedVolatileLoad.entry(),
    *Which::UnalignedVolatileStore.entry(),
    *Which::UncheckedAdd.entry(),
    *Which::UncheckedDiv.entry(),
    *Which::UncheckedMul.entry(),
    *Which::UncheckedRem.entry(),
    *Which::UncheckedShl.entry(),
    *Which::UncheckedShr.entry(),
    *Which::UncheckedSub.entry(),
    *Which::Unlikely.entry(),
    *Which::Unreachable.entry(),
    *Which::VaArg.entry(),
    *Which::VariantCount.entry(),
    *Which::VolatileCopyMemory.entry(),
    *Which::VolatileCopyNonoverlappingMemory.entry(),
    *Which::VolatileLoad.entry(),
    *Which::VolatileSetMemory.entry(),
    *Which::VolatileStore.entry(),
    *Which::WrappingAdd.entry(),
    *Which::WrappingMul.entry(),
    *Which::WrappingSub.entry(),
    *Which::WriteBoxViaMove.entry(),
    *Which::WriteBytes.entry(),
    *Which::WriteViaMove.entry(),
];

/// An intrinsic name the table lacks: a finding that names it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct UnknownIntrinsic<'n> {
    pub name: &'n str,
}

impl fmt::Display for UnknownIntrinsic<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "intrinsic `{}` is not in blaze's intrinsics table (crates/blaze-build/src/intrinsics.rs)",
            self.name
        )
    }
}

impl core::error::Error for UnknownIntrinsic<'_> {}

impl Which {
    /// The table's row for `name` (an intrinsic fn's name, as declared).
    pub fn named(name: &str) -> Result<Which, UnknownIntrinsic<'_>> {
        match TABLE.binary_search_by(|e| e.name.cmp(name)) {
            Ok(i) => TABLE.get(i).map(|e| e.which).ok_or(UnknownIntrinsic { name }),
            // The `simd_*` rows are intrinsics/simd.rs's table.
            Err(_) => simd::named(name).ok_or(UnknownIntrinsic { name }),
        }
    }
}

/// A generic argument of the call.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum GenericArg {
    Ty(PTy),
    /// A const generic's value (an enum by its discriminant, `bool` 0 or 1).
    Const(u128),
}

/// An argument as the walk holds it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Arg {
    /// A scalar.
    Scalar(Value),
    /// The address of an aggregate (a wide pointer included).
    Place(Value),
    /// A zero-sized value.
    None,
}

/// Where the result is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Out {
    /// No value (`()`, or a zero-sized result).
    None,
    Scalar(Value),
    /// The two fields of a two-field result, each written at its offset: a `(T, bool)` (the
    /// bool as an `i8` of 0 or 1), or a wide pointer's address and metadata.
    Pair(Value, Value),
    /// The result is the value at this address: the walk copies it out by the call's layout.
    At(Value),
    /// The call does not return: the block has ended.
    Diverges,
}

/// Where `caller_location` is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Site<'s> {
    /// The intrinsic's own call site, or a tracked call's, item-relative (rule 71).
    Here(crate::CallerSite<'s>),
    /// Inside a `#[track_caller]` fn: the `&Location` it was passed.
    Passed(Value),
}

/// One intrinsic call.
pub struct Call<'c> {
    pub which: Which,
    pub generics: &'c [GenericArg],
    pub args: &'c [Arg],
    /// The call's type.
    pub ret: PTy,
    /// For `caller_location`: where, and `Location<'static>`'s ground type.
    pub site: Option<(Site<'c>, PTy)>,
}

/// How a target represents `core::ffi::VaList` (`library/core/src/ffi/va_list.rs`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VaListAbi {
    /// Single opaque pointer into the caller's stacked variadic area (Apple arm64, Windows).
    Ptr,
    /// AAPCS64 32-byte register-save-area struct `{ stack, gr_top, vr_top, gr_offs, vr_offs }`
    /// (Linux AArch64, ARM IHI0055B Appendix B).
    Aapcs64,
    /// System V AMD64 24-byte struct `{ gp_offset: u32, fp_offset: u32, overflow_arg_area,
    /// reg_save_area }` (Linux x86-64, psABI §3.5.7): the area holds `rdi..r9` (48 bytes) then
    /// `xmm0..xmm7` (16 bytes each).
    SysV64,
}

#[cfg(test)]
use self::VaListAbi as VaListKind;

impl VaListAbi {
    /// The target intrinsic a C-variadic definition fills its `VaList` place with
    /// (`blaze.va_start_*(dst: ptr)`), or `None` for [`VaListAbi::Ptr`], whose
    /// `blaze.va_start() -> ptr` returns the list itself.
    pub const fn place_start(self) -> Option<&'static str> {
        match self {
            Self::Ptr => None,
            Self::Aapcs64 => Some("blaze.va_start_aapcs64"),
            Self::SysV64 => Some("blaze.va_start_sysv64"),
        }
    }
}

/// Classifies a `core::ffi::VaList` ground layout into a supported ABI representation.
#[inline]
pub fn va_list_abi(l: crate::layout::Layout) -> Option<VaListAbi> {
    if l.size == 8 && l.scalar.map(|s| s.prim) == Some(Prim::Ptr) {
        Some(VaListAbi::Ptr)
    } else if l.size == 32 && l.align == 3 && l.scalar.is_none() {
        Some(VaListAbi::Aapcs64)
    } else if l.size == 24 && l.align == 3 && l.scalar.is_none() {
        Some(VaListAbi::SysV64)
    } else {
        None
    }
}

/// Read one promoted scalar and advance exactly the selected ABI cursor.
pub fn va_arg<LA: Allocator + Clone, S: Sink<LA>>(
    b: &mut Builder<LA, S>,
    ap: Value,
    l: crate::layout::Layout,
    abi: VaListAbi,
) -> Result<Value, IntrinsicError> {
    if b.ptr_bits() != 64 {
        return Err(IntrinsicError::Unsupported {
            which: Which::VaArg,
            why: "the supported va_list cursors require 64-bit pointers",
        });
    }
    let Some(sc) = l.scalar else {
        return Err(IntrinsicError::Unsupported { which: Which::VaArg, why: "a non-scalar `va_arg` type" });
    };
    if !matches!(l.size, 4 | 8 | 16) || matches!(sc.prim, Prim::F32 | Prim::F16) {
        return Err(IntrinsicError::Unsupported { which: Which::VaArg, why: "an unpromoted or unsupported scalar `va_arg` type" });
    }
    let (tty, _) = lir(sc.prim);
    let arg_ptr = match abi {
        VaListAbi::Ptr => va_stack_arg(b, ap, 0, l.size, None),
        VaListAbi::Aapcs64 => {
            // AAPCS64 Appendix B (`VaListInner` `{ stack: 0, gr_top: 8, vr_top: 16, gr_offs: 24, vr_offs: 28 }`),
            // branchless via `Op::Select`: reads from the GP/VR register save area while
            // `cur_offs < 0 && next_offs <= 0`, otherwise zeroes the exhausted register
            // offset and advances the overflow `stack` pointer.
            let is_fp = matches!(sc.prim, Prim::F64 | Prim::F128);
            let top_off: i32 = if is_fp { 16 } else { 8 };
            let offs_off: i32 = if is_fp { 28 } else { 24 };
            let reg_step: u128 = if is_fp || l.size == 16 { 16 } else { 8 };

            let cur_offs = b.load(Ty::I32, Flags::NONE, ap, offs_off, MemAttrs::aligned(2));
            let aligned_offs = if !is_fp && l.size == 16 {
                let fifteen = b.iconst(Ty::I32, 15);
                let mask = b.iconst(Ty::I32, u128::from(!15u32));
                let bumped = b.binary(Op::Add, Flags::NONE, cur_offs, fifteen);
                b.binary(Op::And, Flags::NONE, bumped, mask)
            } else {
                cur_offs
            };
            let zero32 = b.iconst(Ty::I32, 0);
            let step32 = b.iconst(Ty::I32, reg_step);
            let next_offs = b.binary(Op::Add, Flags::NONE, aligned_offs, step32);
            let was_neg = b.icmp(IntCond::Slt, cur_offs, zero32);
            let fits_reg = b.icmp(IntCond::Sle, next_offs, zero32);
            let use_reg = b.binary(Op::And, Flags::NONE, was_neg, fits_reg);
            let new_offs = b.select(Flags::NONE, use_reg, next_offs, zero32);
            b.store(Flags::NONE, new_offs, ap, offs_off, MemAttrs::aligned(2));

            let top = b.load(Ty::PTR, Flags::NONE, ap, top_off, MemAttrs::aligned(3));
            let offs64 = b.convert(Op::Sext, Flags::NONE, Ty::I64, aligned_offs);
            let reg_ptr = b.ptr_add(Flags::NONE, top, offs64);

            va_stack_arg(b, ap, 0, l.size, Some((use_reg, reg_ptr)))
        }
        VaListAbi::SysV64 => {
            // psABI §3.5.7's `va_arg` (`{ gp_offset: 0, fp_offset: 4, overflow_arg_area: 8,
            // reg_save_area: 16 }`), branchless via `Op::Select`: an INTEGER-class value (an
            // integer or pointer; an `i128` in two consecutive GPR slots) is read from
            // `reg_save_area + gp_offset` while `gp_offset <= 48 - 8 * slots`, an SSE-class
            // one (`f64`, `f128`: one 16-byte XMM slot) from `reg_save_area + fp_offset`
            // while `fp_offset <= 176 - 16`; otherwise from `overflow_arg_area`, aligned to
            // 16 for a 16-byte value, which advances past it. An exhausted offset is kept.
            let is_sse = matches!(sc.prim, Prim::F64 | Prim::F128);
            let offs_off: i32 = if is_sse { 4 } else { 0 };
            let (reg_step, last): (u128, u128) = if is_sse {
                (16, 176 - 16)
            } else if l.size == 16 {
                (16, 48 - 16)
            } else {
                (8, 48 - 8)
            };
            let cur_offs = b.load(Ty::I32, Flags::NONE, ap, offs_off, MemAttrs::aligned(2));
            let last32 = b.iconst(Ty::I32, last);
            let use_reg = b.icmp(IntCond::Ule, cur_offs, last32);
            let step32 = b.iconst(Ty::I32, reg_step);
            let next_offs = b.binary(Op::Add, Flags::NONE, cur_offs, step32);
            let new_offs = b.select(Flags::NONE, use_reg, next_offs, cur_offs);
            b.store(Flags::NONE, new_offs, ap, offs_off, MemAttrs::aligned(2));

            let area = b.load(Ty::PTR, Flags::NONE, ap, 16, MemAttrs::aligned(3));
            let offs64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, cur_offs);
            let reg_ptr = b.ptr_add(Flags::NONE, area, offs64);

            va_stack_arg(b, ap, 8, l.size, Some((use_reg, reg_ptr)))
        }
    };
    // An i128 in two GP slots can start at an odd slot (only 8-byte aligned).
    let align = if abi == VaListAbi::SysV64 && matches!(sc.prim, Prim::Int { .. }) {
        l.align.min(3)
    } else {
        l.align
    };
    let val = b.load(tty, Flags::NONE, arg_ptr, 0, MemAttrs::aligned(align));
    Ok(val)
}

/// Advance the overflow cursor only when no register slot is available. A 16-byte
/// argument starts at the next 16-byte boundary, even after a single spilled word.
fn va_stack_arg<LA: Allocator + Clone, S: Sink<LA>>(
    b: &mut Builder<LA, S>,
    ap: Value,
    offset: i32,
    size: u64,
    register: Option<(Value, Value)>,
) -> Value {
    let cur = b.load(Ty::PTR, Flags::NONE, ap, offset, MemAttrs::aligned(3));
    let ptr = if size == 16 {
        let addr = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, cur);
        let fifteen = b.iconst(Ty::I64, 15);
        let mask = b.iconst(Ty::I64, u128::from(!15u64));
        let bumped = b.binary(Op::Add, Flags::NONE, addr, fifteen);
        let aligned = b.binary(Op::And, Flags::NONE, bumped, mask);
        b.ptr_with_addr(cur, aligned)
    } else {
        cur
    };
    let step = b.iconst(Ty::I64, if size == 16 { 16 } else { 8 });
    let next = b.ptr_add(Flags::NONE, ptr, step);
    let (new_cursor, value) = match register {
        Some((use_reg, reg)) => (
            b.select(Flags::NONE, use_reg, cur, next),
            b.select(Flags::NONE, use_reg, reg, ptr),
        ),
        None => (next, ptr),
    };
    b.store(Flags::NONE, new_cursor, ap, offset, MemAttrs::aligned(3));
    value
}

/// What [`build`] reads besides the call.
pub struct IntrinsicCx<'c, 'g, 't, A: Allocator + Clone> {
    pub layouts: &'c mut Layouts<A>,
    pub cx: &'c mut LayoutCx<'g, 't>,
    /// Whether a ground type needs drop glue (the drop elaboration's answer).
    pub needs_drop: &'c dyn Fn(PTy) -> bool,
    /// What `ub_checks()` is in the code built ([`crate::Adts::ub_checks`]).
    pub ub_checks: crate::UbChecks,
    /// What `overflow_checks()` is in the code built ([`crate::Adts::overflow_checks`]).
    pub overflow_checks: crate::OverflowChecks,
    /// Target `VaList` representation for `Which::VaArg`.
    pub va_list: VaListAbi,
}

/// Why an intrinsic call was not built.
#[derive(Debug)]
pub enum IntrinsicError {
    /// The call's generic arguments or arguments are not of the intrinsic's signature.
    Shape { which: Which, why: &'static str },
    /// A type the intrinsic reads has no layout.
    Layout(LayoutError),
    /// A use blaze does not build yet, named.
    Unsupported { which: Which, why: &'static str },
}

impl fmt::Display for IntrinsicError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            IntrinsicError::Shape { which, why } => {
                write!(f, "intrinsic `{}`: {why}", which.entry().name)
            }
            IntrinsicError::Layout(e) => write!(f, "an intrinsic's type: {e}"),
            IntrinsicError::Unsupported { which, why } => {
                write!(f, "intrinsic `{}`: blaze does not build {why} yet", which.entry().name)
            }
        }
    }
}

impl core::error::Error for IntrinsicError {}

impl From<LayoutError> for IntrinsicError {
    fn from(e: LayoutError) -> IntrinsicError {
        IntrinsicError::Layout(e)
    }
}

/// A scalar's LIR type and signedness.
pub fn lir(prim: Prim) -> (Ty, bool) {
    match prim {
        Prim::Int { bytes: 1, signed } => (Ty::I8, signed),
        Prim::Int { bytes: 2, signed } => (Ty::I16, signed),
        Prim::Int { bytes: 4, signed } => (Ty::I32, signed),
        Prim::Int { bytes: 8, signed } => (Ty::I64, signed),
        Prim::Int { signed, .. } => (Ty::I128, signed),
        Prim::F16 => (Ty::F16, true),
        Prim::F32 => (Ty::F32, true),
        Prim::F64 => (Ty::F64, true),
        Prim::F128 => (Ty::scalar(blaze_lir::Scalar::F128), true),
        Prim::Ptr => (Ty::PTR, false),
    }
}

/// Atomic ordering from core's `AtomicOrdering` discriminant.
fn ordering(v: u128) -> Option<Ordering> {
    Some(match v {
        0 => Ordering::Relaxed,
        1 => Ordering::Release,
        2 => Ordering::Acquire,
        3 => Ordering::AcqRel,
        4 => Ordering::SeqCst,
        5..=u128::MAX => return None,
    })
}

struct B<'b, 'c, 'g, 't, LA: Allocator + Clone, S: Sink<LA>, A: Allocator + Clone> {
    b: &'b mut Builder<LA, S>,
    cx: &'b mut IntrinsicCx<'c, 'g, 't, A>,
    which: Which,
}

impl<LA: Allocator + Clone, S: Sink<LA>, A: Allocator + Clone> B<'_, '_, '_, '_, LA, S, A> {
    fn shape(&self, why: &'static str) -> IntrinsicError {
        IntrinsicError::Shape { which: self.which, why }
    }

    fn layout(&mut self, ty: PTy) -> Result<LayoutId, IntrinsicError> {
        Ok(self.cx.layouts.of(ty, self.cx.cx)?)
    }

    fn node(&self, ty: PTy) -> Option<PNode> {
        self.cx.cx.ground.view().get(ty).copied()
    }

    /// The pointee of a pointer or reference type.
    fn pointee(&self, ty: PTy) -> Result<PTy, IntrinsicError> {
        let Some(PNode::Ptr(_, t) | PNode::Ref(_, t)) = self.node(ty) else {
            return Err(self.shape("a generic argument that should be a pointer is not one"));
        };
        Ok(t)
    }

    /// A type's scalar: its LIR type and signedness.
    fn scalar(&mut self, ty: PTy) -> Result<(Ty, bool), IntrinsicError> {
        let id = self.layout(ty)?;
        let l = self.cx.layouts.get(id);
        l.scalar.map(|s| lir(s.prim)).ok_or(self.shape("a type that should be a scalar is not one"))
    }

    fn usize(&mut self, v: u64) -> Value {
        self.b.iconst(self.b.usize_ty(), u128::from(v))
    }

    /// `v` converted to `to`'s width, zero- or sign-extended.
    fn resize(&mut self, v: Value, to: Ty, signed: bool) -> Value {
        resize_in(self.b, v, to, signed)
    }
}

fn ty_arg(c: &Call<'_>, i: usize) -> Option<PTy> {
    match c.generics.get(i) {
        Some(GenericArg::Ty(t)) => Some(*t),
        Some(GenericArg::Const(_)) | None => None,
    }
}

fn const_arg(c: &Call<'_>, i: usize) -> Option<u128> {
    match c.generics.get(i) {
        Some(GenericArg::Const(v)) => Some(*v),
        Some(GenericArg::Ty(_)) | None => None,
    }
}

/// Builds intrinsic call `c` into `b`, its arguments already built.
pub fn build<LA: Allocator + Clone, S: Sink<LA>, A: Allocator + Clone>(
    b: &mut Builder<LA, S>,
    c: &Call<'_>,
    cx: &mut IntrinsicCx<'_, '_, '_, A>,
) -> Result<Out, IntrinsicError> {
    build_with_runtime_layout(b, c, cx, None)
}

/// A witness provides the element's byte size and alignment at run time.
pub(crate) struct RuntimeLayout {
    pub size: Value,
    pub align: Value,
    pub slice: bool,
}

pub(crate) fn build_with_runtime_layout<
    LA: Allocator + Clone,
    S: Sink<LA>,
    A: Allocator + Clone,
>(
    b: &mut Builder<LA, S>,
    c: &Call<'_>,
    cx: &mut IntrinsicCx<'_, '_, '_, A>,
    runtime: Option<RuntimeLayout>,
) -> Result<Out, IntrinsicError> {
    let mut s = B { b, cx, which: c.which };
    let target = s.cx.layouts.layout_target().ok_or_else(|| s.shape("invalid target pointer width"))?;
    if s.b.ptr_bits() != target.ptr_bits() {
        return Err(s.shape("layout and LIR pointer widths disagree"));
    }
    let word = s.b.usize_ty();
    let pointer_attrs = MemAttrs::aligned(match target.ptr_bytes {
        crate::layout::PtrBytes::B4 => 2,
        crate::layout::PtrBytes::B8 => 3,
    });
    let metadata = |b: &mut Builder<LA, S>, at, ty| {
        b.load(ty, Flags::NONE, at, i32::from(target.ptr_bytes.bytes()), pointer_attrs)
    };
    if let Some(layout) = &runtime {
        if s.b.ty(layout.size) != word || s.b.ty(layout.align) != word {
            return Err(s.shape("runtime layout size and alignment must be target usize values"));
        }
    }
    let t0 = ty_arg(c, 0);
    let scalar = |i: usize| match c.args.get(i) {
        Some(Arg::Scalar(v)) => Some(*v),
        Some(Arg::None | Arg::Place(_)) | None => None,
    };
    let shape = || IntrinsicError::Shape {
        which: c.which,
        why: "the arguments are not of the intrinsic's signature",
    };
    let need_t = || IntrinsicError::Shape { which: c.which, why: "a missing type argument" };
    use Which as W;
    let out = match c.which {
        W::SizeOf | W::AlignOf | W::SizeOfVal | W::AlignOfVal if runtime.is_some() => {
            let l = runtime.ok_or_else(shape)?;
            let value = if matches!(c.which, W::AlignOf | W::AlignOfVal) {
                l.align
            } else if l.slice {
                let Some(Arg::Place(at)) = c.args.first() else { return Err(shape()) };
                let len = metadata(s.b, *at, word);
                s.b.binary(Op::Mul, Flags::NONE, len, l.size)
            } else {
                l.size
            };
            Out::Scalar(value)
        }
        W::SizeOf | W::AlignOf => {
            let id = s.layout(t0.ok_or_else(need_t)?)?;
            let l = *s.cx.layouts.get(id);
            let v = if c.which == W::SizeOf { l.size } else { l.align_bytes() };
            Out::Scalar(s.usize(v))
        }
        W::VariantCount => {
            let t = t0.ok_or_else(need_t)?;
            let count = variant_count(t, s.cx.cx.ground.view(), s.cx.cx.facts).map_err(|e| match e {
                FieldCountError::MissingType => s.shape("a type argument not in the ground table"),
                FieldCountError::NoAdt(adt) => IntrinsicError::Layout(LayoutError { ty: t, why: crate::layout::Refusal::NoAdt(adt) }),
            })?;
            Out::Scalar(s.usize(count))
        }
        W::VaArg => {
            let t = t0.ok_or_else(need_t)?;
            let ap = scalar(0).ok_or_else(shape)?;
            let id = s.layout(t)?;
            let l = *s.cx.layouts.get(id);
            let val = va_arg(s.b, ap, l, s.cx.va_list)?;
            Out::Scalar(val)
        }
        W::SizeOfVal | W::AlignOfVal => {
            let id = s.layout(t0.ok_or_else(need_t)?)?;
            let l = *s.cx.layouts.get(id);
            match l.tail {
                // codegen.md "Trait objects": the vtable (the wide pointer's second word) holds the
                // size at word 1 and the alignment at word 2; a struct ending in a trait object
                // adds its sized prefix (`dyn_tail::size_and_align`; a bare `dyn` is the empty
                // prefix, so its answer is the vtable's words themselves).
                Tail::Dyn => {
                    let Some(Arg::Place(at)) = c.args.first() else { return Err(shape()) };
                    let vt = metadata(s.b, *at, Ty::PTR);
                    let prefix = s.cx.layouts.dyn_chain(id).ok_or(s.shape("a `dyn` tail whose row has no prefix"))?;
                    let (size, align) = crate::dyn_tail::size_and_align(&mut *s.b, prefix, vt);
                    Out::Scalar(if c.which == W::SizeOfVal { size } else { align })
                }
                Tail::Sized | Tail::Slice { .. } if c.which == W::AlignOfVal => Out::Scalar(s.usize(l.align_bytes())),
                Tail::Sized => Out::Scalar(s.usize(l.size)),
                Tail::Slice { stride } => {
                    // The length is the wide pointer's metadata.
                    let Some(Arg::Place(at)) = c.args.first() else { return Err(shape()) };
                    let len = metadata(s.b, *at, word);
                    // `l.size` of an unsized row is its tail's offset, unrounded (layout.rs
                    // `univariant`).
                    Out::Scalar(crate::dyn_tail::slice_size(&mut *s.b, l.size, stride, l.align, len))
                }
            }
        }
        W::NeedsDrop => {
            let t = t0.ok_or_else(need_t)?;
            let v = u128::from((s.cx.needs_drop)(t));
            Out::Scalar(s.b.iconst(Ty::I8, v))
        }
        W::Forget | W::ColdPath | W::AllocShimMarker => Out::None,
        W::Simd(op) => simd::build(&mut s, c, op)?,
        W::Transmute | W::TransmuteUnchecked => {
            let (from, to) = (t0.ok_or_else(need_t)?, ty_arg(c, 1).ok_or_else(need_t)?);
            let (fid, tid) = (s.layout(from)?, s.layout(to)?);
            let (fl, tl) = (*s.cx.layouts.get(fid), *s.cx.layouts.get(tid));
            if fl.size != tl.size {
                return Err(s.shape("a transmute between types of different sizes (rustc's E0512)"));
            }
            match (c.args.first().copied().ok_or_else(shape)?, tl.scalar) {
                (_, _) if tl.size == 0 => Out::None,
                (Arg::Scalar(v), Some(to)) => {
                    let (fty, _) = lir(fl.scalar.ok_or(s.shape("a scalar argument of a non-scalar type"))?.prim);
                    let (tty, _) = lir(to.prim);
                    // Expose and FromExposed only accept pointer-width integers.
                    // A float of that width needs a separate bitcast.
                    Out::Scalar(if fty == tty {
                        v
                    } else if fty == Ty::PTR {
                        let bits = s.b.convert(Op::Expose, Flags::NONE, word, v);
                        if tty == word { bits } else { s.b.convert(Op::Bitcast, Flags::NONE, tty, bits) }
                    } else if tty == Ty::PTR {
                        let bits = if fty == word { v } else { s.b.convert(Op::Bitcast, Flags::NONE, word, v) };
                        s.b.convert(Op::FromExposed, Flags::NONE, tty, bits)
                    } else {
                        s.b.convert(Op::Bitcast, Flags::NONE, tty, v)
                    })
                }
                (Arg::Place(at), Some(to)) => Out::Scalar(s.b.load(lir(to.prim).0, Flags::NONE, at, 0, MemAttrs::aligned(fl.align))),
                (Arg::Place(at), None) => Out::At(at),
                (Arg::Scalar(v), None) => {
                    let size = u32::try_from(tl.size).map_err(|_| s.shape("a transmute result too large for a temporary"))?;
                    let slot = s.b.slot(size, tl.align.max(fl.align), SlotKind::Temp);
                    let at = s.b.slot_addr(slot);
                    s.b.store(Flags::NONE, v, at, 0, MemAttrs::aligned(fl.align));
                    Out::At(at)
                }
                (Arg::None, _) => return Err(shape()),
            }
        }
        W::Copy | W::CopyNonoverlapping | W::WriteBytes | W::VolatileCopyMemory | W::VolatileCopyNonoverlappingMemory | W::VolatileSetMemory => {
            let (Some(a), Some(x), Some(count)) = (scalar(0), scalar(1), scalar(2)) else { return Err(shape()) };
            let (size, align) = if let Some(ref l) = runtime {
                (l.size, 0)
            } else {
                let id = s.layout(t0.ok_or_else(need_t)?)?;
                let l = *s.cx.layouts.get(id);
                (s.usize(l.size), l.align)
            };
            let len = s.b.binary(Op::Mul, Flags::NONE, count, size);
            let volatile = matches!(c.which, W::VolatileCopyMemory | W::VolatileCopyNonoverlappingMemory | W::VolatileSetMemory);
            let flags = if volatile { Flags::VOLATILE } else { Flags::NONE };
            if matches!(c.which, W::WriteBytes | W::VolatileSetMemory) {
                s.b.bulk(Op::Memset, flags, a, x, len, MemAttrs::aligned(align));
            } else {
                // `copy(src, dst, count)`, `volatile_copy_memory(dst, src, count)`.
                let (dst, src) = if volatile { (a, x) } else { (x, a) };
                let op = if matches!(c.which, W::Copy | W::VolatileCopyMemory) { Op::Memmove } else { Op::Memcpy };
                let mut attrs = MemAttrs::aligned(align);
                attrs.src_align = align;
                s.b.bulk(op, flags, dst, src, len, attrs);
            }
            Out::None
        }
        W::ReadViaCopy if runtime.is_some() => Out::At(scalar(0).ok_or_else(shape)?),
        W::ReadViaCopy | W::VolatileLoad | W::UnalignedVolatileLoad => {
            let id = s.layout(t0.ok_or_else(need_t)?)?;
            let l = *s.cx.layouts.get(id);
            let ptr = scalar(0).ok_or_else(shape)?;
            let volatile = c.which != W::ReadViaCopy;
            let align = if c.which == W::UnalignedVolatileLoad { 0 } else { l.align };
            match l.scalar {
                _ if l.is_zst() => Out::None,
                Some(sc) => {
                    let flags = if volatile { Flags::VOLATILE } else { Flags::NONE };
                    Out::Scalar(s.b.load(lir(sc.prim).0, flags, ptr, 0, MemAttrs::aligned(align)))
                }
                None if !volatile => Out::At(ptr),
                // An aggregate: `load volatile`s of the pieces of its bytes, each stored into a
                // temporary the walk copies out.
                None => {
                    let p = Pieces::volatile(l.size, align, target.ptr_bytes, s.cx.layouts.ptr_placement(l.ty)?)
                        .ok_or(IntrinsicError::Unsupported { which: c.which, why: "a volatile aggregate load requires at most 512 whole pieces and pointer alignment if it contains pointers" })?;
                    let size = u32::try_from(l.size).map_err(|_| s.shape("volatile load exceeds the slot size limit"))?;
                    let slot = s.b.slot(size, l.align, SlotKind::Temp);
                    let at = s.b.slot_addr(slot);
                    for off in p.offsets() {
                        let v = s.b.load(p.ty, Flags::VOLATILE, ptr, off, MemAttrs::aligned(p.align));
                        s.b.store(Flags::NONE, v, at, off, MemAttrs::aligned(p.align));
                    }
                    Out::At(at)
                }
            }
        }
        W::WriteViaMove if runtime.is_some() => {
            let l = runtime.ok_or_else(shape)?;
            let dst = scalar(0).ok_or_else(shape)?;
            let Some(Arg::Place(src)) = c.args.get(1) else { return Err(shape()) };
            s.b.bulk(Op::Memmove, Flags::NONE, dst, *src, l.size, MemAttrs::aligned(0));
            Out::None
        }
        W::WriteViaMove | W::VolatileStore | W::UnalignedVolatileStore => {
            let id = s.layout(t0.ok_or_else(need_t)?)?;
            let l = *s.cx.layouts.get(id);
            let ptr = scalar(0).ok_or_else(shape)?;
            let volatile = c.which != W::WriteViaMove;
            let align = if c.which == W::UnalignedVolatileStore { 0 } else { l.align };
            let flags = if volatile { Flags::VOLATILE } else { Flags::NONE };
            match c.args.get(1).copied().ok_or_else(shape)? {
                Arg::None => {}
                Arg::Scalar(v) => s.b.store(flags, v, ptr, 0, MemAttrs::aligned(align)),
                // An aggregate: each piece of its bytes loaded from the value's place (aligned
                // as `T`) and stored `volatile`.
                Arg::Place(from) if volatile => {
                    let p = Pieces::volatile(l.size, align, target.ptr_bytes, s.cx.layouts.ptr_placement(l.ty)?)
                        .ok_or(IntrinsicError::Unsupported { which: c.which, why: "a volatile aggregate store requires at most 512 whole pieces and pointer alignment if it contains pointers" })?;
                    for off in p.offsets() {
                        let v = s.b.load(p.ty, Flags::NONE, from, off, MemAttrs::aligned(p.align));
                        s.b.store(Flags::VOLATILE, v, ptr, off, MemAttrs::aligned(p.align));
                    }
                }
                Arg::Place(from) => {
                    let len = s.usize(l.size);
                    let mut attrs = MemAttrs::aligned(align);
                    attrs.src_align = l.align;
                    s.b.bulk(Op::Memcpy, Flags::NONE, ptr, from, len, attrs);
                }
            }
            Out::None
        }
        // alloc's `write_box_via_move<T>(b: Box<MaybeUninit<T>>, x: T) -> Box<MaybeUninit<T>>`:
        // "Writes `x` into `b`." A `Box` of `Global` is its one pointer word.
        W::WriteBoxViaMove => {
            let id = s.layout(t0.ok_or_else(need_t)?)?;
            let l = *s.cx.layouts.get(id);
            let Some(ptr) = scalar(0) else { return Err(s.shape("a box that is not one pointer word (an allocator that is not zero-sized)")) };
            match c.args.get(1).copied().ok_or_else(shape)? {
                Arg::None => {}
                Arg::Scalar(v) => s.b.store(Flags::NONE, v, ptr, 0, MemAttrs::aligned(l.align)),
                Arg::Place(from) => {
                    let len = s.usize(l.size);
                    let mut attrs = MemAttrs::aligned(l.align);
                    attrs.src_align = l.align;
                    s.b.bulk(Op::Memcpy, Flags::NONE, ptr, from, len, attrs);
                }
            }
            Out::Scalar(ptr)
        }
        W::Offset | W::ArithOffset => {
            // Each reads its generics by its own signature: the row says where the element is.
            let element = s.element(c)?;
            let sz = if let Some(ref l) = runtime {
                l.size
            } else {
                let id = s.layout(element)?;
                s.usize(s.cx.layouts.get(id).size)
            };
            let (Some(ptr), Some(delta)) = (scalar(0), scalar(1)) else { return Err(shape()) };
            let delta = s.resize(delta, word, true);
            let bytes = s.b.binary(Op::Mul, Flags::NONE, delta, sz);
            let flags = if c.which == W::Offset { Flags::INBOUNDS } else { Flags::NONE };
            Out::Scalar(s.b.ptr_add(flags, ptr, bytes))
        }
        W::PtrOffsetFrom | W::PtrOffsetFromUnsigned => {
            let sz = if let Some(ref l) = runtime {
                l.size
            } else {
                let id = s.layout(t0.ok_or_else(need_t)?)?;
                let size = s.cx.layouts.get(id).size;
                // The caller asserts `0 < pointee_size` before calling this intrinsic.
                if size == 0 {
                    s.b.trap(ABORT_TRAP);
                    return Ok(Out::Diverges);
                }
                s.usize(size)
            };
            let (Some(a), Some(base)) = (scalar(0), scalar(1)) else { return Err(shape()) };
            let a = s.b.convert(Op::PtrAddr, Flags::NONE, word, a);
            let base = s.b.convert(Op::PtrAddr, Flags::NONE, word, base);
            let diff = s.b.binary(Op::Sub, Flags::NONE, a, base);
            let op = if c.which == W::PtrOffsetFrom { Op::Sdiv } else { Op::Udiv };
            Out::Scalar(s.b.binary(op, Flags::EXACT, diff, sz))
        }
        W::WrappingAdd | W::WrappingSub | W::WrappingMul | W::SaturatingAdd | W::SaturatingSub | W::UncheckedAdd | W::UncheckedSub | W::UncheckedMul | W::UncheckedDiv | W::UncheckedRem | W::ExactDiv => {
            let (_, signed) = s.scalar(t0.ok_or_else(need_t)?)?;
            let (Some(x), Some(y)) = (scalar(0), scalar(1)) else { return Err(shape()) };
            let flags = if matches!(c.which, W::UncheckedAdd | W::UncheckedSub | W::UncheckedMul) {
                if signed { Flags::NSW } else { Flags::NUW }
            } else if c.which == W::ExactDiv {
                Flags::EXACT
            } else {
                Flags::NONE
            };
            let op = if matches!(c.which, W::WrappingAdd | W::UncheckedAdd) {
                Op::Add
            } else if matches!(c.which, W::WrappingSub | W::UncheckedSub) {
                Op::Sub
            } else if matches!(c.which, W::WrappingMul | W::UncheckedMul) {
                Op::Mul
            } else if c.which == W::SaturatingAdd {
                if signed { Op::SaddSat } else { Op::UaddSat }
            } else if c.which == W::SaturatingSub {
                if signed { Op::SsubSat } else { Op::UsubSat }
            } else if c.which == W::UncheckedRem {
                if signed { Op::Srem } else { Op::Urem }
            } else if signed {
                Op::Sdiv
            } else {
                Op::Udiv
            };
            Out::Scalar(s.b.binary(op, flags, x, y))
        }
        W::AddWithOverflow | W::SubWithOverflow | W::MulWithOverflow => {
            let (_, signed) = s.scalar(t0.ok_or_else(need_t)?)?;
            let (Some(x), Some(y)) = (scalar(0), scalar(1)) else { return Err(shape()) };
            let op = if c.which == W::AddWithOverflow {
                if signed { Op::SaddOverflow } else { Op::UaddOverflow }
            } else if c.which == W::SubWithOverflow {
                if signed { Op::SsubOverflow } else { Op::UsubOverflow }
            } else if signed {
                Op::SmulOverflow
            } else {
                Op::UmulOverflow
            };
            let pair = s.b.overflow(op, x, y);
            let v = s.b.project(pair, 0);
            let o = s.b.project(pair, 1);
            let o = s.b.convert(Op::Zext, Flags::NONE, Ty::I8, o);
            Out::Pair(v, o)
        }
        W::UncheckedShl | W::UncheckedShr | W::RotateLeft | W::RotateRight => {
            let (ty, signed) = s.scalar(t0.ok_or_else(need_t)?)?;
            let (Some(x), Some(y)) = (scalar(0), scalar(1)) else { return Err(shape()) };
            let y = s.resize(y, ty, false);
            let (op, flags) = if c.which == W::UncheckedShl {
                (Op::Shl, Flags::IN_RANGE)
            } else if c.which == W::UncheckedShr {
                (if signed { Op::Ashr } else { Op::Lshr }, Flags::IN_RANGE)
            } else if c.which == W::RotateLeft {
                (Op::Rotl, Flags::NONE)
            } else {
                (Op::Rotr, Flags::NONE)
            };
            Out::Scalar(s.b.binary(op, flags, x, y))
        }
        W::Ctpop | W::Ctlz | W::CtlzNonzero | W::Cttz | W::CttzNonzero => {
            let x = scalar(0).ok_or_else(shape)?;
            let flags = if matches!(c.which, W::CtlzNonzero | W::CttzNonzero) { Flags::NONZERO } else { Flags::NONE };
            let op = if c.which == W::Ctpop {
                Op::Popcnt
            } else if matches!(c.which, W::Ctlz | W::CtlzNonzero) {
                Op::Clz
            } else {
                Op::Ctz
            };
            let n = s.b.unary(op, flags, x);
            Out::Scalar(s.resize(n, Ty::I32, false))
        }
        W::Bswap | W::Bitreverse => {
            let x = scalar(0).ok_or_else(shape)?;
            if c.which == W::Bswap && s.b.ty(x) == Ty::I8 {
                Out::Scalar(x)
            } else {
                Out::Scalar(s.b.unary(if c.which == W::Bswap { Op::Bswap } else { Op::Bitrev }, Flags::NONE, x))
            }
        }
        W::Likely | W::Unlikely | W::BlackBox => match c.args.first().copied().ok_or_else(shape)? {
            Arg::Scalar(v) => Out::Scalar(v),
            Arg::Place(at) => Out::At(at),
            Arg::None => Out::None,
        },
        W::Assume => {
            let x = scalar(0).ok_or_else(shape)?;
            let zero = s.b.iconst(Ty::I8, 0);
            let cond = s.b.icmp(IntCond::Ne, x, zero);
            s.b.assume(cond);
            Out::None
        }
        W::Unreachable => {
            s.b.unreachable();
            Out::Diverges
        }
        W::AbortImmediate => {
            s.b.trap(ABORT_TRAP);
            Out::Diverges
        }
        W::DiscriminantValue => discriminant(&mut s, c, t0.ok_or_else(need_t)?)?,
        W::AtomicLoad | W::AtomicStore => {
            let (ty, _) = s.scalar(t0.ok_or_else(need_t)?)?;
            let id = s.layout(t0.ok_or_else(need_t)?)?;
            let attrs = MemAttrs::aligned(s.cx.layouts.get(id).align);
            let ord = const_arg(c, 1).and_then(ordering).ok_or(s.shape("an ordering that is not an `AtomicOrdering`"))?;
            let volatile = const_arg(c, 2).ok_or(s.shape("a missing VOLATILE argument"))? != 0;
            let flags = Flags::NONE.with_ordering(ord);
            let flags = if volatile { flags.union(Flags::VOLATILE) } else { flags };
            let ptr = scalar(0).ok_or_else(shape)?;
            if c.which == W::AtomicLoad {
                if matches!(ord, Ordering::Release | Ordering::AcqRel) {
                    return Err(s.shape("an atomic load with a release ordering"));
                }
                Out::Scalar(s.b.atomic_load(ty, flags, ptr, attrs))
            } else {
                if matches!(ord, Ordering::Acquire | Ordering::AcqRel) {
                    return Err(s.shape("an atomic store with an acquire ordering"));
                }
                s.b.atomic_store(flags, scalar(1).ok_or_else(shape)?, ptr, attrs);
                Out::None
            }
        }
        W::AtomicXchg | W::AtomicXadd | W::AtomicXsub | W::AtomicAnd | W::AtomicNand | W::AtomicOr | W::AtomicXor | W::AtomicMax | W::AtomicMin | W::AtomicUmax | W::AtomicUmin => {
            let t = t0.ok_or_else(need_t)?;
            let (ty, _) = s.scalar(t)?;
            let id = s.layout(t)?;
            let attrs = MemAttrs::aligned(s.cx.layouts.get(id).align);
            let ord = c.generics.last().and_then(|g| match g {
                GenericArg::Const(v) => ordering(*v),
                GenericArg::Ty(_) => None,
            });
            let ord = ord.ok_or(s.shape("an ordering that is not an `AtomicOrdering`"))?;
            let (Some(ptr), Some(v)) = (scalar(0), scalar(1)) else { return Err(shape()) };
            let rmw = if c.which == W::AtomicXchg {
                AtomicRmw::Xchg
            } else if c.which == W::AtomicXadd {
                AtomicRmw::Add
            } else if c.which == W::AtomicXsub {
                AtomicRmw::Sub
            } else if c.which == W::AtomicAnd {
                AtomicRmw::And
            } else if c.which == W::AtomicNand {
                AtomicRmw::Nand
            } else if c.which == W::AtomicOr {
                AtomicRmw::Or
            } else if c.which == W::AtomicXor {
                AtomicRmw::Xor
            } else if c.which == W::AtomicMax {
                AtomicRmw::Max
            } else if c.which == W::AtomicMin {
                AtomicRmw::Min
            } else if c.which == W::AtomicUmax {
                AtomicRmw::Umax
            } else {
                AtomicRmw::Umin
            };
            let v = if s.b.ty(v) == Ty::PTR { s.b.convert(Op::Expose, Flags::NONE, word, v) } else { v };
            let old = s.b.atomic_rmw(rmw, Flags::NONE.with_ordering(ord), ptr, v, attrs);
            Out::Scalar(if ty == Ty::PTR { s.b.convert(Op::FromExposed, Flags::NONE, Ty::PTR, old) } else { old })
        }
        W::AtomicCxchg | W::AtomicCxchgWeak => {
            let t = t0.ok_or_else(need_t)?;
            let (ty, _) = s.scalar(t)?;
            let id = s.layout(t)?;
            let attrs = MemAttrs::aligned(s.cx.layouts.get(id).align);
            let ok = const_arg(c, 1).and_then(ordering);
            let fail = const_arg(c, 2).and_then(ordering);
            let (Some(ok), Some(fail)) = (ok, fail) else { return Err(s.shape("orderings that are not `AtomicOrdering`s")) };
            if matches!(fail, Ordering::Release | Ordering::AcqRel) {
                return Err(s.shape("a compare-exchange failure ordering with release"));
            }
            let (Some(ptr), Some(old), Some(new)) = (scalar(0), scalar(1), scalar(2)) else { return Err(shape()) };
            let mut flags = Flags::NONE.with_ordering(ok).with_failure(fail);
            if c.which == W::AtomicCxchgWeak {
                flags = flags.union(Flags::WEAK);
            }
            let (old, new) = if ty == Ty::PTR {
                (s.b.convert(Op::Expose, Flags::NONE, word, old), s.b.convert(Op::Expose, Flags::NONE, word, new))
            } else {
                (old, new)
            };
            let pair = s.b.cmpxchg(flags, ptr, old, new, attrs);
            let v = s.b.project(pair, 0);
            let v = if ty == Ty::PTR { s.b.convert(Op::FromExposed, Flags::NONE, Ty::PTR, v) } else { v };
            let done = s.b.project(pair, 1);
            let done = s.b.convert(Op::Zext, Flags::NONE, Ty::I8, done);
            Out::Pair(v, done)
        }
        W::AtomicFence | W::AtomicSingleThreadFence => {
            let ord = const_arg(c, 0).and_then(ordering).ok_or(s.shape("an ordering that is not an `AtomicOrdering`"))?;
            if ord == Ordering::Relaxed {
                return Err(s.shape("a relaxed fence (core panics on one)"));
            }
            let flags = Flags::NONE.with_ordering(ord);
            s.b.fence(if c.which == W::AtomicSingleThreadFence { flags.union(Flags::SINGLE_THREAD) } else { flags });
            Out::None
        }
        W::CallerLocation => {
            let Some((site, loc_ty)) = c.site else { return Err(s.shape("`caller_location` without its site") ) };
            match site {
                Site::Passed(v) => Out::Scalar(v),
                Site::Here(at) => {
                    let id = s.layout(loc_ty)?;
                    Out::Scalar(caller_location_at(s.b, s.cx.layouts, id, at)?)
                }
            }
        }
        // `ptr_metadata::<P, M>(p)`: a wide pointer's second word (a slice's or str's length,
        // lib.rs "Wide pointers"), read as `M`; a thin pointer's is `()`.
        W::PtrMetadata => match c.args.first().copied().ok_or_else(shape)? {
            Arg::Scalar(_) | Arg::None => Out::None,
            Arg::Place(at) => {
                let (ty, _) = s.scalar(c.ret)?;
                if ty != word && ty != Ty::PTR {
                    return Err(s.shape("pointer metadata must be a target usize or a vtable pointer"));
                }
                Out::Scalar(metadata(s.b, at, ty))
            }
        },
        // `aggregate_raw_ptr::<P, D, M>(data, meta)`: the data pointer when the metadata is
        // `()`, else the two words of the wide pointer.
        W::AggregateRawPtr => {
            let data = scalar(0).ok_or_else(shape)?;
            match c.args.get(1).copied().ok_or_else(shape)? {
                Arg::None => Out::Scalar(data),
                Arg::Scalar(meta) => Out::Pair(data, meta),
                Arg::Place(_) => return Err(s.shape("pointer metadata that is not one word")),
            }
        }
        // `ptr_guaranteed_cmp(a, b)`: at run time the addresses are known, so the answer is
        // never 2 ("unknown"): 1 when equal, else 0.
        W::PtrGuaranteedCmp => {
            let (Some(a), Some(b)) = (scalar(0), scalar(1)) else {
                return Err(IntrinsicError::Unsupported { which: c.which, why: "it on wide pointers" });
            };
            let eq = s.b.icmp(IntCond::Eq, a, b);
            Out::Scalar(s.b.convert(Op::Zext, Flags::NONE, Ty::I8, eq))
        }
        // `three_way_compare::<T>(lhs, rhs)`: "Does a three-way comparison between the two
        // arguments, which must be of character or integer (signed or unsigned) type." The
        // result is `cmp::Ordering` (`#[repr(i8)]`: Less = -1, Equal = 0, Greater = 1), its
        // scalar the call's type; `char` compares as its unsigned code point.
        W::ThreeWayCompare => {
            let t = t0.ok_or_else(need_t)?;
            let node = s.node(t);
            if !matches!(node, Some(PNode::Int(_) | PNode::Uint(_) | PNode::Char)) {
                return Err(s.shape("`three_way_compare` of a type that is not an integer or `char`"));
            }
            let signed = matches!(node, Some(PNode::Int(_)));
            let (Some(x), Some(y)) = (scalar(0), scalar(1)) else { return Err(shape()) };
            let (rty, _) = s.scalar(c.ret)?;
            let (lt, gt) = if signed { (IntCond::Slt, IntCond::Sgt) } else { (IntCond::Ult, IntCond::Ugt) };
            let less = s.b.icmp(lt, x, y);
            let greater = s.b.icmp(gt, x, y);
            // `iconst` truncates to the width: all ones is -1.
            let minus_one = s.b.iconst(rty, u128::MAX);
            let zero = s.b.iconst(rty, 0);
            let one = s.b.iconst(rty, 1);
            let not_less = s.b.select(Flags::NONE, greater, one, zero);
            Out::Scalar(s.b.select(Flags::NONE, less, minus_one, not_less))
        }
        // `slice_get_unchecked::<ItemPtr, SlicePtr, T>(slice_ptr, index)`: "Projects to the
        // `index`-th element of `slice_ptr` ... without a bounds check" (`index <
        // PtrMetadata(slice_ptr)` is the caller's promise, so nothing is checked). The wide
        // pointer is an aggregate (its data word at 0, then its length, as `ptr_metadata` reads
        // it); the result is the thin pointer of the same kind.
        W::SliceGetUnchecked => {
            let slice_ptr = ty_arg(c, 1).ok_or_else(need_t)?;
            let pointee = s.pointee(slice_ptr)?;
            // `ItemPtr: ChangePointee<[T], Pointee = T, Output = SlicePtr>` makes it a pointer to `[T]`.
            let Some(PNode::Slice(elem)) = s.node(pointee) else {
                return Err(s.shape("`slice_get_unchecked` of a `SlicePtr` that is not a pointer to a slice"));
            };
            if matches!(ty_arg(c, 2), Some(t) if t != elem) {
                return Err(s.shape("`slice_get_unchecked`'s `T` is not the element of its `SlicePtr`"));
            }
            let (Some(Arg::Place(at)), Some(index)) = (c.args.first().copied(), scalar(1)) else { return Err(shape()) };
            let data = s.b.load(Ty::PTR, Flags::NONE, at, 0, pointer_attrs);
            let sz = if let Some(ref l) = runtime {
                l.size
            } else {
                let id = s.layout(elem)?;
                let size = s.cx.layouts.get(id).size;
                if size == 0 {
                    return Ok(Out::Scalar(data));
                }
                s.usize(size)
            };
            let index = s.resize(index, word, false);
            let bytes = s.b.binary(Op::Mul, Flags::NUW, index, sz);
            Out::Scalar(s.b.ptr_add(Flags::INBOUNDS, data, bytes))
        }
        // A call of its run-time fn, which only the walk can make (lib.rs, "Intrinsics").
        W::ConstEvalSelect => return Err(s.shape("`const_eval_select` reached the intrinsic builder: the walk calls its run-time fn")),
        W::CatchUnwind => return Err(s.shape("`catch_unwind` reached the intrinsic builder: the walk builds its landing block")),
        W::AssertInhabited | W::AssertZeroValid | W::AssertMemUninitializedValid => {
            return Err(s.shape("a validity assertion reached the intrinsic builder: the walk builds it (walk/validity.rs)"));
        }
        // core's `ub_checks()` and `overflow_checks()`: the building profile's answer, a
        // constant `bool` (the pinned core: "evaluation is delayed until monomorphization", so
        // never the body's `cfg!`, which is the LIBRARY crate's). Both settings are in every
        // code record's key (rule 21: blaze-ladder code_records.rs `Settings`).
        W::UbChecks => Out::Scalar(s.b.iconst(Ty::I8, u128::from(s.cx.ub_checks.on()))),
        W::OverflowChecks => Out::Scalar(s.b.iconst(Ty::I8, u128::from(s.cx.overflow_checks.on()))),
        // core/src/intrinsics/mod.rs: "this can only be called at compile-time as backends do
        // not have an implementation for it"; core's `type_name` wraps it in a `const` block.
        W::TypeName => return Err(s.shape("`type_name` reached the intrinsic builder: it is evaluated in its `const` block (blaze-consteval)")),
        W::TypeIdTypeOf
        | W::TypeIdVariants
        | W::TypeIdFields
        | W::TypeIdFieldRepresentingType
        | W::FieldRepresentingTypeActualTypeId
        | W::FieldRepresentingTypeOffset
        | W::TypeIdIsSigned
        | W::TypeIdArrayLen
        | W::TypeIdElementTy
        | W::TypeIdSizeOf
        | W::TypeIdPointsTo
        | W::TypeIdPointsMutably
        | W::TypeIdVtable
        | W::FieldRepresentingTypeName
        | W::TypeIdVariantName
        | W::TypeIdFunctionPtr
        | W::OffsetOf
        | W::BlazeTypeNameOf => {
            return Err(s.shape("a `#[rustc_comptime]` reflection intrinsic reached the intrinsic builder: it is evaluated at compile time (blaze-consteval)"));
        }
        // core reaches it in `TypeId::of`'s `const` block (blaze-consteval); a run-time call is
        // built from the same function, so it is the same 16 bytes.
        W::TypeId => {
            let t = t0.ok_or_else(need_t)?;
            let bits = match crate::instance::type_id_hash(t, s.cx.cx.ground.view(), s.cx.cx.scratch) {
                Ok(bits) => bits,
                Err(_) => return Err(s.shape("a type argument that is not a ground type (an alias, parameter or inference variable left)")),
            };
            let rid = s.layout(c.ret)?;
            let rl = *s.cx.layouts.get(rid);
            if rl.size != 16 {
                return Err(s.shape("a result that is not `TypeId`'s 16 bytes"));
            }
            let slot = s.b.slot(16, rl.align, SlotKind::Temp);
            let at = s.b.slot_addr(slot);
            for (off, word) in [(0, bits & u128::from(u64::MAX)), (8, bits >> 64)] {
                let v = s.b.iconst(Ty::I64, word);
                s.b.store(Flags::NONE, v, at, off, MemAttrs::aligned(rl.align.min(3)));
            }
            Out::At(at)
        }
        // The pinned core: "Converts with LLVM's fptoui/fptosi, which may return undef for values
        // out of range". Its rule (`f32::to_int_unchecked`): the value must not be NaN or
        // infinite, and must be representable in the integer type after truncation toward zero;
        // anything else is undefined behaviour. blaze's `fptosi`/`fptoui` saturate (NaN to 0),
        // a defined value where Rust's is undefined, so a refinement of the rule. f16 and f128
        // are made by blaze-lir's legalize (legalize/half.rs, quad.rs).
        W::FloatToIntUnchecked => {
            let (from, to) = (t0.ok_or_else(need_t)?, ty_arg(c, 1).ok_or_else(need_t)?);
            if !matches!(s.node(from), Some(PNode::Float(_))) {
                return Err(s.shape("a first type argument that is not a float"));
            }
            if !matches!(s.node(to), Some(PNode::Int(_) | PNode::Uint(_))) {
                return Err(s.shape("a second type argument that is not an integer"));
            }
            let x = scalar(0).ok_or_else(shape)?;
            let (ity, signed) = s.scalar(to)?;
            Out::Scalar(s.b.convert(if signed { Op::FptoSi } else { Op::FptoUi }, Flags::NONE, ity, x))
        }
        // `ptr_mask<T>(ptr: *const T, mask: usize) -> *const T`: "Masks out bits of the pointer
        // according to a mask." Safe to call, so nothing is promised: the address `and` the mask,
        // on the pointer's provenance (`<*const T>::mask`: "the returned pointer has the same
        // provenance").
        W::PtrMask => {
            let (Some(ptr), Some(mask)) = (scalar(0), scalar(1)) else { return Err(s.shape("a pointer that is not one word (`T` must be sized)")) };
            let addr = s.b.convert(Op::PtrAddr, Flags::NONE, word, ptr);
            let kept = s.b.binary(Op::And, Flags::NONE, addr, mask);
            Out::Scalar(s.b.ptr_with_addr(ptr, kept))
        }
        // `raw_eq<T>(a: &T, b: &T) -> bool`: "Determines whether the raw bytes of the two values
        // are equal"; "It's UB to call this if any of the *bytes* in `*a` or `*b` are
        // uninitialized." Small values compare piece by piece ("comparing `i96`s instead of
        // forcing `alloca`s"), larger ones by `memcmp` ("Above some backend-decided threshold
        // this will emit calls to `memcmp`").
        W::RawEq => {
            let id = s.layout(t0.ok_or_else(need_t)?)?;
            let l = *s.cx.layouts.get(id);
            let (Some(a), Some(b)) = (scalar(0), scalar(1)) else { return Err(shape()) };
            // Comparing bytes does not copy provenance.
            let eq = match Pieces::of(l.size, l.align, target.ptr_bytes, false) {
                _ if l.size == 0 => s.b.iconst(Ty::I8, 1),
                Some(p) if p.count <= RAW_EQ_PIECES => {
                    let mut differ = None;
                    for off in p.offsets() {
                        let x = s.b.load(p.int, Flags::NONE, a, off, MemAttrs::aligned(p.align));
                        let y = s.b.load(p.int, Flags::NONE, b, off, MemAttrs::aligned(p.align));
                        let d = s.b.binary(Op::Xor, Flags::NONE, x, y);
                        let d = s.resize(d, Ty::I64, false);
                        differ = Some(match differ {
                            None => d,
                            Some(prev) => s.b.binary(Op::Or, Flags::NONE, prev, d),
                        });
                    }
                    let differ = differ.ok_or(s.shape("a sized value of no pieces"))?;
                    let zero = s.b.iconst(Ty::I64, 0);
                    let same = s.b.icmp(IntCond::Eq, differ, zero);
                    s.b.convert(Op::Zext, Flags::NONE, Ty::I8, same)
                }
                Some(_) | None => {
                    let len = s.usize(l.size);
                    let mut attrs = MemAttrs::aligned(l.align);
                    attrs.src_align = l.align;
                    let order = s.b.memcmp(a, b, len, attrs);
                    let zero = s.b.iconst(Ty::I32, 0);
                    let same = s.b.icmp(IntCond::Eq, order, zero);
                    s.b.convert(Op::Zext, Flags::NONE, Ty::I8, same)
                }
            };
            Out::Scalar(eq)
        }
        // `compare_bytes(left: *const u8, right: *const u8, bytes: usize) -> i32`: "returning
        // negative if `left` is less, zero if all the bytes match, or positive if `left` is
        // greater"; "will usually lower to `memcmp`". LIR's `memcmp` is that `i32`.
        W::CompareBytes => {
            let (Some(a), Some(b), Some(len)) = (scalar(0), scalar(1), scalar(2)) else { return Err(shape()) };
            Out::Scalar(s.b.memcmp(a, b, len, MemAttrs::aligned(0)))
        }
        // blaze's `blaze_int_cast<S: Copy, D: Copy>(x: S) -> D`: "`x as D` between two integer
        // types of any width ... it truncates to `D`'s width, or extends by `S`'s sign"; "Both
        // types must be integers." The build's types are the standard widths (blaze-typeck
        // `IntTy`/`UintTy`), each an LIR integer of its width.
        W::BlazeIntCast => {
            let (from, to) = (t0.ok_or_else(need_t)?, ty_arg(c, 1).ok_or_else(need_t)?);
            for t in [from, to] {
                if !matches!(s.node(t), Some(PNode::Int(_) | PNode::Uint(_))) {
                    return Err(s.shape("a type argument that is not an integer (\"Both types must be integers.\")"));
                }
            }
            let x = scalar(0).ok_or_else(shape)?;
            let (_, signed) = s.scalar(from)?;
            let (dty, _) = s.scalar(to)?;
            Out::Scalar(s.resize(x, dty, signed))
        }
        // blaze's structural reflection intrinsics: each lowers to a compile-time constant by the
        // one rule (`field_count`, `records_disjoint`, `record_schema_id`) shared with
        // blaze-consteval.
        W::BlazeFieldCount => {
            let t = t0.ok_or_else(need_t)?;
            let count = field_count(t, s.cx.cx.ground.view(), s.cx.cx.facts).map_err(|e| match e {
                FieldCountError::MissingType => s.shape("a type argument not in the ground table"),
                FieldCountError::NoAdt(adt) => IntrinsicError::Layout(LayoutError { ty: t, why: crate::layout::Refusal::NoAdt(adt) }),
            })?;
            Out::Scalar(s.usize(count))
        }
        W::BlazeRecordsDisjoint => {
            let (a, b) = (t0.ok_or_else(need_t)?, ty_arg(c, 1).ok_or_else(need_t)?);
            let scratch = s.cx.cx.scratch;
            let disjoint = records_disjoint_by(a, b, s.cx.cx.ground.view(), |small, large| {
                // Canonical order is by spelling, not by Name's hash.
                let mut index = crate::instance::IndexSlots::new_in(scratch);
                // The first promotion indexes the entire supplied slice in one pass.
                if let Some((last, prefix)) = small.split_last() {
                    index.record_push(small, prefix.len(), last.0, |n| n.0);
                }
                !large.iter().any(|name| index.find_by(small, name.0, |n| n == name).is_some())
            }).map_err(|e| match e {
                DisjointError::MissingType => s.shape("a type argument not in the ground table"),
                DisjointError::MissingRecordNames => s.shape("a structural record type without one registered name per explicit field"),
            })?;
            Out::Scalar(s.b.iconst(Ty::I8, u128::from(disjoint)))
        }
        W::BlazeRecordSchemaId => {
            let t = t0.ok_or_else(need_t)?;
            let id = record_schema_id(t, s.cx.cx.ground.view()).ok_or(s.shape("a type argument not in the ground table"))?;
            Out::Scalar(s.b.iconst(Ty::I64, u128::from(id)))
        }
        W::BlazeIsEnum => {
            let t = t0.ok_or_else(need_t)?;
            let yes = is_enum(t, s.cx.cx.ground.view(), s.cx.cx.facts).map_err(|e| match e {
                FieldCountError::MissingType => s.shape("a type argument not in the ground table"),
                FieldCountError::NoAdt(adt) => IntrinsicError::Layout(LayoutError { ty: t, why: crate::layout::Refusal::NoAdt(adt) }),
            })?;
            Out::Scalar(s.b.iconst(Ty::I8, u128::from(yes)))
        }
        W::BlazeIsUnitEnum => {
            let t = t0.ok_or_else(need_t)?;
            let yes = is_unit_enum(t, s.cx.cx.ground.view(), s.cx.cx.facts).map_err(|e| match e {
                FieldCountError::MissingType => s.shape("a type argument not in the ground table"),
                FieldCountError::NoAdt(adt) => IntrinsicError::Layout(LayoutError { ty: t, why: crate::layout::Refusal::NoAdt(adt) }),
            })?;
            Out::Scalar(s.b.iconst(Ty::I8, u128::from(yes)))
        }
        W::BlazeVariantCount => {
            let t = t0.ok_or_else(need_t)?;
            let count = variant_count(t, s.cx.cx.ground.view(), s.cx.cx.facts).map_err(|e| match e {
                FieldCountError::MissingType => s.shape("a type argument not in the ground table"),
                FieldCountError::NoAdt(adt) => IntrinsicError::Layout(LayoutError { ty: t, why: crate::layout::Refusal::NoAdt(adt) }),
            })?;
            Out::Scalar(s.usize(count))
        }
        W::BlazeVariantName => return Err(s.shape("`blaze_variant_name` reached the intrinsic builder: evaluate it in a `const` / `where const` context (blaze-consteval)")),
        W::BlazeFieldName => return Err(s.shape("`blaze_field_name` reached the intrinsic builder: evaluate it in a `const` / `where const` context (blaze-consteval)")),
        W::BlazeTypeSchemaHash => return Err(s.shape("`blaze_type_schema_hash` reached the intrinsic builder: evaluate it in a `const` / `where const` context (blaze-consteval)")),
        W::BlazeFnCodeHash => return Err(s.shape("`blaze_fn_code_hash` reached the intrinsic builder: evaluate it in a `const` / `where const` context (blaze-consteval)")),
        W::BlazeCodeId => return Err(s.shape("`blaze_code_id` reached the intrinsic builder: evaluate it in a `const` / `where const` context (blaze-consteval)")),
    };
    Ok(out)
}

/// The most accesses a volatile access of an aggregate is built as: each is one instruction, in
/// straight-line code.
pub const MOST_PIECES: u64 = 512;

/// The most piece pairs `raw_eq` compares in line before it calls `memcmp`.
const RAW_EQ_PIECES: u64 = 16;

/// The bytes of a value of `size` bytes at alignment `2^align` as `count` pieces of `width`
/// bytes each. Pointer-bearing copies require naturally aligned target words.
/// Other copies use the widest of 8, 4, 2 and 1 bytes the alignment allows.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Pieces {
    /// Move pointer-sized pieces as pointers to preserve provenance through a volatile copy.
    pub ty: Ty,
    /// The integer of the piece's width, to compare it by.
    pub int: Ty,
    pub width: u64,
    /// Log2 of the guaranteed alignment of each access.
    pub align: u8,
    pub count: u64,
}

impl Pieces {
    /// Every pointer must start on a word boundary relative to the aggregate,
    /// even when a packed field is nested inside an aligned outer type.
    fn volatile(size: u64, align: u8, ptr_bytes: crate::layout::PtrBytes, placement: PtrPlacement) -> Option<Pieces> {
        let has_ptrs = match placement {
            PtrPlacement::Absent => false,
            PtrPlacement::Offset(0) => true,
            PtrPlacement::Offset(_) | PtrPlacement::Mixed => return None,
        };
        Self::of(size, align, ptr_bytes, has_ptrs)
    }

    /// Check the access alignment and refuse partial pieces or more than [`MOST_PIECES`] accesses.
    pub fn of(size: u64, align: u8, ptr_bytes: crate::layout::PtrBytes, has_ptrs: bool) -> Option<Pieces> {
        let log_width = if has_ptrs {
            let ptr_align = match ptr_bytes {
                crate::layout::PtrBytes::B4 => 2,
                crate::layout::PtrBytes::B8 => 3,
            };
            if align < ptr_align {
                return None;
            }
            ptr_align
        } else {
            align.min(3)
        };
        let width = 1u64 << log_width;
        let count = size / width;
        if size % width != 0 || count > MOST_PIECES {
            return None;
        }
        let int = *[Ty::I8, Ty::I16, Ty::I32, Ty::I64].get(usize::from(log_width))?;
        let ty = if width == u64::from(ptr_bytes.bytes()) { Ty::PTR } else { int };
        Some(Pieces { ty, int, width, align: log_width, count })
    }

    /// Each piece's byte offset (below 4 KiB: [`MOST_PIECES`] of at most 8 bytes).
    pub fn offsets(self) -> impl Iterator<Item = i32> {
        (0..self.count).map_while(move |k| i32::try_from(k.checked_mul(self.width)?).ok())
    }
}

/// `compare_bytes`'s rule, and `raw_eq`'s at 0: "Lexicographically compare ... as unsigned
/// bytes, returning negative if `left` is less, zero if all the bytes match, or positive if
/// `left` is greater", as -1, 0 or 1. The constant evaluator computes it (blaze-consteval
/// machine.rs `intrinsic`); the builder's `memcmp` and piece compares are tested against it.
pub fn byte_order(left: &[u8], right: &[u8]) -> i32 {
    match left.cmp(right) {
        core::cmp::Ordering::Less => -1,
        core::cmp::Ordering::Equal => 0,
        core::cmp::Ordering::Greater => 1,
    }
}

/// `blaze_int_cast`'s rule: the bits `x` of an integer of `from_bits` bits (signed when
/// `from_signed`) as an integer of `to_bits` bits: "it truncates to `D`'s width, or extends by
/// `S`'s sign". Every width from 1 to 128 (the arbitrary ones too). The constant evaluator
/// computes it; the builder's `trunc`/`sext`/`zext` are tested against it.
pub fn int_cast_bits(x: u128, from_bits: u32, from_signed: bool, to_bits: u32) -> u128 {
    let keep = |v: u128, bits: u32| if bits >= 128 { v } else { v & ((1u128 << bits) - 1) };
    let x = keep(x, from_bits);
    let sign = from_bits > 0 && from_bits < 128 && from_signed && (x >> (from_bits - 1)) & 1 == 1;
    let wide = if sign { x | !((1u128 << from_bits) - 1) } else { x };
    keep(wide, to_bits)
}

/// Why [`field_count`] could not answer for a ground type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FieldCountError {
    /// The type is not in the ground table.
    MissingType,
    /// `T` is an ADT whose definition is not loaded in `facts` yet.
    NoAdt(ItemKey),
}

/// `blaze_field_count::<T>()`'s rule: the field count of `T` as a `usize`:
/// - `PNode::Record(_, fields)` -> `fields.len`
/// - `PNode::Tuple(fields)` -> `fields.len`
/// - `PNode::Adt(adt_key, _)` -> if struct (`AdtKind::Struct` with one variant), its field count;
///   otherwise `0` (for enums/unions)
/// - any other type -> `0`.
pub fn field_count(
    ty: PTy,
    tys: PTys<'_>,
    facts: &dyn LayoutFacts,
) -> Result<u64, FieldCountError> {
    let node = tys.get(ty).copied().ok_or(FieldCountError::MissingType)?;
    if let PNode::Record(_, fields) | PNode::Tuple(fields) = node {
        return Ok(u64::from(fields.len));
    }
    if let PNode::Adt(adt_key, _) = node {
        let adt = facts.adt(adt_key).ok_or(FieldCountError::NoAdt(adt_key))?;
        if let (AdtKind::Struct, [variant]) = (adt.kind, adt.variants) {
            return Ok(u64::from(variant.fields.len));
        }
    }
    Ok(0)
}

/// Why [`records_disjoint`] could not answer for two ground types.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DisjointError {
    /// A type argument is not in the ground table.
    MissingType,
    /// A structural record does not have one registered name per explicit field in `tys`.
    MissingRecordNames,
}

/// `blaze_records_disjoint::<A, B>()`'s rule:
/// - if `A` and `B` are both `PNode::Record`: `true` iff their canonical field-name sets share
///   zero `Name` elements, including resolved row tails. An unknown tail can overlap
///   any record except a provably empty one.
/// - if either is the empty tuple `()`: `true`
/// - otherwise: `a != b`.
pub fn records_disjoint(a: PTy, b: PTy, tys: PTys<'_>) -> Result<bool, DisjointError> {
    records_disjoint_by(a, b, tys, |small, large| !large.iter().any(|name| small.contains(name)))
}

fn records_disjoint_by(
    a: PTy,
    b: PTy,
    tys: PTys<'_>,
    disjoint: impl Fn(&[Name], &[Name]) -> bool,
) -> Result<bool, DisjointError> {
    let na = tys.get(a).copied().ok_or(DisjointError::MissingType)?;
    let nb = tys.get(b).copied().ok_or(DisjointError::MissingType)?;
    if let (PNode::Record(..), PNode::Record(..)) = (na, nb) {
        // Keep borrowed name slices for the root and up to 64 resolved tails, matching
        // typeck's MAX_ROW_DEPTH. A cycle or a deeper chain leaves an unknown tail.
        let rows = |mut node: PNode| {
            let mut parts: [&[Name]; 65] = [&[]; 65];
            for part in &mut parts {
                let PNode::Record(schema, fields) = node else { break };
                let names = tys.record_names(schema).unwrap_or(&[]);
                *part = names;
                if schema != RecordSchema::of_open_sorted_names(names) {
                    if usize::try_from(fields.len) != Ok(names.len()) {
                        return Err(DisjointError::MissingRecordNames);
                    }
                    return Ok((parts, true));
                }
                if !RecordSchema::is_open_arity(names.len(), fields.len) {
                    return Err(DisjointError::MissingRecordNames);
                }
                let tail = tys.list(fields).map_err(|_| DisjointError::MissingType)?
                    .last().ok_or(DisjointError::MissingType)?;
                node = tys.get(*tail).copied().ok_or(DisjointError::MissingType)?;
            }
            Ok((parts, false))
        };
        let (left, left_closed) = rows(na)?;
        let (right, right_closed) = rows(nb)?;
        if !left_closed || !right_closed {
            return Ok((left_closed && left.iter().all(|names| names.is_empty()))
                || (right_closed && right.iter().all(|names| names.is_empty())));
        }
        for &x in &left {
            if x.is_empty() {
                continue;
            }
            for &y in &right {
                if y.is_empty() {
                    continue;
                }
                let (small, large) = if x.len() <= y.len() { (x, y) } else { (y, x) };
                if !disjoint(small, large) {
                    return Ok(false);
                }
            }
        }
        return Ok(true);
    }
    let unit = |node| matches!(node, PNode::Tuple(l) if l.len == 0);
    Ok(unit(na) || unit(nb) || a != b)
}

/// `blaze_record_schema_id::<T>()`'s rule: `schema.0` for `PNode::Record(schema, _)`, `0` for any
/// other type.
pub fn record_schema_id(ty: PTy, tys: PTys<'_>) -> Option<u64> {
    let node = tys.get(ty).copied()?;
    Some(if let PNode::Record(schema, _) = node { schema.0 } else { 0 })
}

fn enum_adt<'a>(
    ty: PTy,
    tys: PTys<'_>,
    facts: &'a dyn LayoutFacts,
) -> Result<Option<blaze_typeck::Adt<'a>>, FieldCountError> {
    let node = tys.get(ty).copied().ok_or(FieldCountError::MissingType)?;
    let PNode::Adt(key, _) = node else { return Ok(None) };
    let adt = facts.adt(key).ok_or(FieldCountError::NoAdt(key))?;
    Ok((adt.kind == AdtKind::Enum).then_some(adt))
}

/// `blaze_is_enum::<T>()`'s rule: `true` iff `T` is an `AdtKind::Enum`.
pub fn is_enum(ty: PTy, tys: PTys<'_>, facts: &dyn LayoutFacts) -> Result<bool, FieldCountError> {
    Ok(enum_adt(ty, tys, facts)?.is_some())
}

/// `blaze_is_unit_enum::<T>()`'s rule: `true` iff `T` is an `AdtKind::Enum` whose variants are all
/// unit variants (`CtorKind::Unit`).
pub fn is_unit_enum(
    ty: PTy,
    tys: PTys<'_>,
    facts: &dyn LayoutFacts,
) -> Result<bool, FieldCountError> {
    Ok(enum_adt(ty, tys, facts)?.map_or(false, |adt| {
        adt.variants.iter().all(|v| v.ctor == blaze_typeck::CtorKind::Unit)
    }))
}

/// `blaze_variant_count::<T>()`'s rule: number of declared variants if `T` is an `AdtKind::Enum`,
/// else `0`.
pub fn variant_count(
    ty: PTy,
    tys: PTys<'_>,
    facts: &dyn LayoutFacts,
) -> Result<u64, FieldCountError> {
    Ok(enum_adt(ty, tys, facts)?.map_or(0, |adt| u64::try_from(adt.variants.len()).unwrap_or(0)))
}

const CLOSURE_CODE_ID_DOMAIN: &str = "blaze-build closure code_id 1";

/// `blaze_code_id::<F>()`'s rule: deterministic 32-byte code identity for a concrete function
/// item (`closure_ordinal == None`) or closure (`closure_ordinal == Some(ordinal)`), covering
/// its item code identity (`code`) and ground generic arguments (`args`).
pub fn fn_code_id(
    code: blaze_ids::ContentId,
    closure_ordinal: Option<u32>,
    args: blaze_typeck::List,
    ground: PTys<'_>,
    scratch: blaze_own::Alloc<'_>,
) -> Result<[u8; 32], crate::BuildError> {
    let effective_code = match closure_ordinal {
        None => code,
        Some(ordinal) => {
            let mut h = blaze_ids::Hasher::new(CLOSURE_CODE_ID_DOMAIN);
            h.id(&code);
            h.update(&ordinal.to_le_bytes());
            h.finish()
        }
    };
    Ok(crate::instance::instance_key(effective_code, args, ground, scratch)?.0.0)
}

/// `discriminant_value::<T>(v)`: the tag at `v` decoded by `T`'s encoding, as the call's type.
fn discriminant<LA: Allocator + Clone, S: Sink<LA>, A: Allocator + Clone>(
    s: &mut B<'_, '_, '_, '_, LA, S, A>,
    c: &Call<'_>,
    t: PTy,
) -> Result<Out, IntrinsicError> {
    let id = s.layout(t)?;
    let (rty, _) = s.scalar(c.ret)?;
    let at = match s.cx.layouts.get(id).variants {
        Variants::Single { .. } => None,
        Variants::Multiple { .. } => match c.args.first().copied() {
            Some(Arg::Scalar(ptr)) => Some((ptr, 0)),
            Some(Arg::None | Arg::Place(_)) | None => return Err(s.shape("the arguments are not of the intrinsic's signature")),
        },
    };
    let d = read_discriminant(s.b, &*s.cx.layouts, id, at, rty)
        .ok_or(s.shape("an enum whose tag is past 2 GiB"))?;
    Ok(Out::Scalar(d))
}

/// `v` converted to `to`'s width, zero- or sign-extended.
pub fn resize_in<LA: Allocator + Clone, S: Sink<LA>>(
    b: &mut Builder<LA, S>,
    v: Value,
    to: Ty,
    signed: bool,
) -> Value {
    let (fb, tb) = (b.ty(v).bits(b.ptr_bits()), to.bits(b.ptr_bits()));
    if fb == tb {
        v
    } else if fb > tb {
        b.convert(Op::Trunc, Flags::NONE, to, v)
    } else {
        b.convert(if signed { Op::Sext } else { Op::Zext }, Flags::NONE, to, v)
    }
}

fn tbi_addr<LA: Allocator + Clone, S: Sink<LA>>(b: &mut Builder<LA, S>, bits: Value) -> Value {
    let bits = if b.ty(bits) == Ty::PTR {
        b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, bits)
    } else {
        bits
    };
    let mask = b.iconst(Ty::I64, u128::from(TBI_ADDR_MASK));
    b.binary(Op::And, Flags::NONE, bits, mask)
}

/// Recover a canonical pointer from an I64 or pointer-width tagged word.
pub fn strip_tbi_ptr<LA: Allocator + Clone, S: Sink<LA>>(
    b: &mut Builder<LA, S>,
    bits: Value,
) -> Value {
    let address = tbi_addr(b, bits);
    b.convert(Op::FromExposed, Flags::NONE, Ty::PTR, address)
}

/// Encode a pointer payload and variant in one I64 word.
pub fn pack_tbi_ptr<LA: Allocator + Clone, S: Sink<LA>>(
    b: &mut Builder<LA, S>,
    ptr: Value,
    variant: u32,
) -> Value {
    let address = tbi_addr(b, ptr);
    if variant == 0 {
        return address;
    }
    let tag = b.iconst(Ty::I64, u128::from(variant) << TBI_TAG_SHIFT);
    b.binary(Op::Or, Flags::NONE, address, tag)
}

/// The discriminant of the value of layout `id` at `at` (a pointer and a byte offset), as an
/// integer of LIR type `rty`: its tag read and decoded by the layout's encoding, or a constant
/// for a layout without a tag (`at` is then not read and may be `None`). The one decoder of a
/// tag: `discriminant_value` and the walk's `match` and enum copy all read it here (rule 30).
/// `None` when the layout has a tag and `at` is `None`, or the tag's offset overflows `i32`.
pub fn read_discriminant<LA: Allocator + Clone, S: Sink<LA>, A: Allocator + Clone>(
    b: &mut Builder<LA, S>,
    layouts: &Layouts<A>,
    id: LayoutId,
    at: Option<(Value, i32)>,
    rty: Ty,
) -> Option<Value> {
    let l = *layouts.get(id);
    let constant = |b: &mut Builder<LA, S>, d: i128| {
        b.iconst(rty, u128::from_ne_bytes(d.to_ne_bytes()) & crate::layout::mask(rty.bits(64)))
    };
    let Variants::Multiple { tag, tag_offset, encoding, count, .. } = l.variants else {
        // A struct has no discriminants: 0, as `discriminant_value` of a non-enum.
        let d = match l.variants {
            Variants::Single { index } => layouts.discriminant(id, index).unwrap_or(0),
            Variants::Multiple { .. } => 0,
        };
        return Some(constant(b, d));
    };
    let (ptr, offset) = at?;
    let offset = offset.checked_add(i32::try_from(tag_offset).ok()?)?;
    let (tty, tsigned) = lir(tag.prim);
    // A niche may come from a packed field. The address carries no stronger alignment proof.
    let bits = b.load(tty, Flags::NONE, ptr, offset, MemAttrs::aligned(0));
    let identity = (0..count).all(|v| layouts.discriminant(id, v) == Some(i128::from(v)));
    let variant = match encoding {
        // The tag is the discriminant at the tag's width: extended by the tag's sign.
        TagEncoding::Direct => return Some(resize_in(b, bits, rty, tsigned)),
        TagEncoding::TbiTopByte => {
            let shift = b.iconst(Ty::I64, u128::from(TBI_TAG_SHIFT));
            let index = b.binary(Op::Lshr, Flags::NONE, bits, shift);
            resize_in(b, index, rty, false)
        }
        TagEncoding::Niche { untagged, first, last, .. } if tty.is_ptr() => {
            // A slot pointer has provenance but no numeric address in LIR eval.
            // Compare it directly with each encoded sentinel, usually just null.
            let mut result = constant(b, layouts.discriminant(id, untagged)?);
            for v in first..=last {
                if v == untagged {
                    continue;
                }
                let value = layouts.tag_write(id, v)?.value;
                let sentinel = crate::lower_lir::pointer_tag(b, value);
                let equal = b.icmp(IntCond::Eq, bits, sentinel);
                let discriminant = constant(b, layouts.discriminant(id, v)?);
                result = b.select(Flags::NONE, equal, discriminant, result);
            }
            return Some(result);
        }
        TagEncoding::Niche { untagged, first, last, start } => {
            let start = b.iconst(tty, start);
            let rel = b.binary(Op::Sub, Flags::NONE, bits, start);
            let span = b.iconst(tty, u128::from(last.checked_sub(first)?));
            let in_niche = b.icmp(IntCond::Ule, rel, span);
            let rel = resize_in(b, rel, rty, false);
            let first = b.iconst(rty, u128::from(first));
            let niched = b.binary(Op::Add, Flags::NONE, rel, first);
            let untagged = b.iconst(rty, u128::from(untagged));
            b.select(Flags::NONE, in_niche, niched, untagged)
        }
    };
    if identity {
        return Some(variant);
    }
    // Each variant index to its discriminant, a select per variant.
    let mut out = constant(b, layouts.discriminant(id, 0).unwrap_or(0));
    for v in 1..count {
        let d = layouts.discriminant(id, v).unwrap_or(0);
        let k = b.iconst(rty, u128::from(v));
        let is = b.icmp(IntCond::Eq, variant, k);
        let d = constant(b, d);
        out = b.select(Flags::NONE, is, d, out);
    }
    Some(out)
}

/// A `Location { filename, line, col }` as a data row of the function; its address. The row
/// is the filename's wide pointer (an address relocation to a row of the path's bytes and a
/// NUL, core's `Location::file_as_c_str`, then the path's length) and, at the `line` and `col`
/// fields, a source position each of `at` (its item and item-relative byte: rule 71), which
/// placement fills from the item's present place (blaze-lir `DataPositionRec`). The bytes there
/// stay zero, so a line inserted above the item moves no record.
pub(crate) fn caller_location_at<LA: Allocator + Clone, S: Sink<LA>, A: Allocator + Clone>(
    b: &mut Builder<LA, S>,
    layouts: &Layouts<A>,
    id: LayoutId,
    at: crate::CallerSite<'_>,
) -> Result<Value, IntrinsicError> {
    let l = *layouts.get(id);
    let shape = |why| IntrinsicError::Shape { which: Which::CallerLocation, why };
    let offset = |i| {
        layouts
            .field_offset(id, i)
            .ok_or_else(|| shape("`Location` without its fields (filename, line, col)"))
    };
    let (f, ln, cl) = (offset(0)?, offset(1)?, offset(2)?);
    let width = layouts.ptr_bytes_typed().ok_or_else(|| shape("invalid target pointer width"))?;
    if width.bits() != b.ptr_bits() {
        return Err(shape("`Location` layout and LIR pointer widths disagree"));
    }
    let bad_row = || shape("a field outside the location row");
    let end = |start: u64, bytes| start.checked_add(bytes).filter(|&end| end <= l.size).ok_or_else(bad_row);
    let file_end = end(f, 2 * width.bytes_u64())?;
    let line_end = end(ln, 4)?;
    let col_end = end(cl, 4)?;
    if (ln < file_end && f < line_end) || (cl < file_end && f < col_end) || (cl < line_end && ln < col_end) {
        return Err(shape("overlapping `Location` fields"));
    }
    if l.size > 64 {
        return Err(shape("a `Location` past 64 bytes"));
    }
    let bad_path = || shape("a filename too long for a LIR data row");
    let len = u32::try_from(at.file.len()).map_err(|_| bad_path())?;
    let bytes = usize::try_from(len.checked_add(1).ok_or_else(bad_path)?).map_err(|_| bad_path())?;
    let mut short = [0u8; 256];
    let mut long = alloc::vec::Vec::new_in(layouts.alloc());
    let path = if let Some(path) = short.get_mut(..bytes) {
        path
    } else {
        long.try_reserve_exact(bytes).map_err(|_| shape("cannot allocate the caller filename"))?;
        long.resize(bytes, 0u8);
        long.as_mut_slice()
    };
    path.get_mut(..at.file.len()).ok_or_else(bad_path)?.copy_from_slice(at.file.as_bytes());
    let size = usize::try_from(l.size).map_err(|_| bad_row())?;
    let start = usize::try_from(f).map_err(|_| bad_row())?;
    let mut row = [0u8; 64];
    let row = row.get_mut(..size).ok_or_else(bad_row)?;
    let word = usize::from(width.bytes());
    let length = row.get_mut(start..).and_then(|field| field.get_mut(word..2 * word)).ok_or_else(bad_row)?;
    length.copy_from_slice(u64::from(len).to_le_bytes().get(..word).ok_or_else(bad_row)?);
    let offset = u32::try_from(f).map_err(|_| bad_row())?;
    let ln = u32::try_from(ln).map_err(|_| bad_row())?;
    let cl = u32::try_from(cl).map_err(|_| bad_row())?;
    let path = b.data(path, 0, &[]);
    let relocs = [blaze_lir::builder::DataReloc { offset, target: path, addend: 0 }];
    let line = blaze_lir::builder::DataPosition {
        offset: ln,
        item: at.item.0,
        site: at.offset,
        field: blaze_lir::PositionField::Line,
    };
    let col = blaze_lir::builder::DataPosition {
        offset: cl,
        item: at.item.0,
        site: at.offset,
        field: blaze_lir::PositionField::Col,
    };
    // By offset, as the verifier asks.
    let positions = if ln < cl { [line, col] } else { [col, line] };
    let r = b.data_with_positions(row, u32::from(l.align), &relocs, &positions);
    Ok(b.data_addr(r))
}

mod element;
pub mod simd;
mod simd_vec;
pub mod target;
#[cfg(test)]
mod tests;
pub mod validity;

pub use element::ElementArg;
