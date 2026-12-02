//! The seam: what the walk asks of the type table and the resolver. The crate names no front
//! end; a driver implements [`EffectFacts`] for one body instance (its type arguments applied:
//! a `Param` type is answered as the instance's argument), over the checked record's type table
//! and the trait solver.
//!
//! Every answer is `Result<Answer<T, Need>, Error>`: the error is the driver's, terminal and
//! reported; the need says a record is not made yet (the driver makes it and scans again), and
//! is never read as "no". The shape is blaze-query's `Answer` (query-answers.md, D225) without
//! its absent channel, which no fact here has; when blaze-query is a workspace member this
//! `Answer` is that one (a `tools/switches.txt` row).
#![blaze::sans_io]

use core::fmt;

use blaze_body::Callee;
use blaze_body::body::{ItemKey, Mutbl, PTy};
use blaze_ty::effect_ty::EffectSet;

/// A fact, or what must be made before it is known.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Answer<T, N> {
    Have(T),
    Need(N),
}

/// How memory is held along a path of pointers from a root: `Excl` when every hop is owned, a
/// `&mut` or a `Box`; `Shared` once a hop is a `&T` or a raw pointer. Joined by `max`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Mode {
    Excl,
    Shared,
}

impl Mode {
    /// Both hops: shared if either is.
    pub fn join(self, other: Mode) -> Mode {
        if self >= other { self } else { other }
    }
}

/// What a type is to the reach walk.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Shape {
    /// `&T` or `&mut T`.
    Ref { mutbl: Mutbl, pointee: PTy },
    /// `*const T` or `*mut T`.
    Ptr { mutbl: Mutbl, pointee: PTy },
    /// `Box<T>` (its deref is the body's `DerefBox` projection): an owned hop.
    Boxed { pointee: PTy },
    /// An array or a slice, and its element type.
    Elem(PTy),
    /// A value that holds no pointer: an integer, a float, `bool`, `char`, `!`, a fn item, `()`.
    Scalar,
    /// Anything else (an ADT, a tuple, a closure, a fn pointer, a `dyn`): may hold pointers in
    /// its fields.
    Other,
}

impl Shape {
    /// The hop a deref through this type makes; `None` for a type that is no pointer.
    pub fn hop(self) -> Option<Mode> {
        match self {
            Shape::Ref { mutbl: Mutbl::Mut, .. } | Shape::Boxed { .. } => Some(Mode::Excl),
            Shape::Ref { mutbl: Mutbl::Not, .. } | Shape::Ptr { .. } => Some(Mode::Shared),
            Shape::Elem(_) | Shape::Scalar | Shape::Other => None,
        }
    }

    /// The type a deref through this type reaches; `None` for a type that is no pointer.
    pub fn pointee(self) -> Option<PTy> {
        match self {
            Shape::Ref { pointee, .. } | Shape::Ptr { pointee, .. } | Shape::Boxed { pointee } => Some(pointee),
            Shape::Elem(_) | Shape::Scalar | Shape::Other => None,
        }
    }

    /// A shared pointer (`&T`, `*const T`): what the shared-to-mutable primitive starts from.
    pub fn is_shared_pointer(self) -> bool {
        matches!(self, Shape::Ref { mutbl: Mutbl::Not, .. } | Shape::Ptr { mutbl: Mutbl::Not, .. })
    }

    /// A mutable pointer (`&mut T`, `*mut T`): what the shared-to-mutable primitive makes.
    pub fn is_mut_pointer(self) -> bool {
        matches!(self, Shape::Ref { mutbl: Mutbl::Mut, .. } | Shape::Ptr { mutbl: Mutbl::Mut, .. })
    }
}

/// What a `static` is to `state`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum StaticKind {
    /// A `static` whose type is `Freeze`: its bytes never change, so reading it is not `state`.
    Frozen,
    /// A `static` whose type is not `Freeze` (an atomic, a lock, a `Cell` inside): every use of
    /// its address is `state`.
    Interior,
    /// A `static mut`: every use of its address is `state`.
    Mutable,
}

/// What a call calls, as far as effects go.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Target<I> {
    /// A body whose summary is asked: a fn item or a method resolved at the instance's
    /// arguments, a closure's body, drop glue.
    Body(I),
    /// A method of an `Allocator` impl: its summary without `state` (an allocator's bookkeeping
    /// is its own; what it does to its caller is `alloc` or nothing, by its own body).
    Allocator(I),
    /// A row taken as written: a foreign function by the foreign table, an intrinsic by the
    /// intrinsic table, a fn pointer or `dyn` method whose type declares a row, a generic
    /// bound's declared row, a `trusted` list.
    Row { row: EffectSet, from: RowFrom },
    /// What the check cannot see: it may do anything (every word, `state` through any memory).
    Unseen(Unseen),
}

/// Where a [`Target::Row`] came from, for the refusal's words.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum RowFrom {
    Foreign,
    Intrinsic,
    FnPtrType,
    DynMethod,
    Bound,
    Trusted,
}

/// Why a call is unseen.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Unseen {
    /// A foreign function the foreign table does not know.
    Foreign,
    /// A call through a fn pointer whose type declares no row.
    FnPtr,
    /// A call through a `dyn` whose method declares no row.
    Dyn,
    /// A callee with no body to walk (a body that did not lower).
    NoBody,
    /// Inline assembly.
    Asm,
    /// A method of a type parameter whose bound declares no row.
    Generic,
}

impl fmt::Display for Unseen {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Unseen::Foreign => "a foreign function the foreign table does not know",
            Unseen::FnPtr => "a call through a fn pointer whose type declares no `expect(..)` row",
            Unseen::Dyn => "a call through a `dyn` whose method declares no `expect(..)` row",
            Unseen::NoBody => "a callee whose body did not lower",
            Unseen::Asm => "inline assembly",
            Unseen::Generic => "a method of a type parameter whose bound declares no `expect(..)` row",
        })
    }
}

/// What the walk asks, for one body instance.
pub trait EffectFacts {
    /// A body instance: an item at ground arguments, or a generic body at its own parameters.
    type Inst: Copy + Ord + fmt::Debug;
    /// What must be made before a fact is known.
    type Need: Copy + fmt::Debug;
    /// The driver's own failure.
    type Error: fmt::Debug;

    /// What type `ty` (a handle of the body's table) is to the walk.
    fn shape(&self, ty: PTy) -> Result<Answer<Shape, Self::Need>, Self::Error>;

    /// What the static `key` is to `state`.
    fn static_kind(&self, key: ItemKey) -> Result<Answer<StaticKind, Self::Need>, Self::Error>;

    /// What a call of a fn item, a method or an intrinsic calls (a [`Callee::Value`] is asked
    /// through [`Self::callable`] with the value's type).
    fn callee(&self, callee: Callee) -> Result<Answer<Target<Self::Inst>, Self::Need>, Self::Error>;

    /// What calling a value of type `ty` calls: a closure's body, a fn item's, a fn pointer's
    /// declared row, or unseen.
    fn callable(&self, ty: PTy) -> Result<Answer<Target<Self::Inst>, Self::Need>, Self::Error>;

    /// The drop glue of `ty`; `None` when dropping it runs nothing.
    fn drop_glue(&self, ty: PTy) -> Result<Answer<Option<Target<Self::Inst>>, Self::Need>, Self::Error>;

    /// The row the callee's parameter `arg` (0-based, in call order) demands of the value passed
    /// to it: the `#[blaze::pure]` or `#[blaze::expect(..)]` on the type parameter it is of
    /// (effect-check.md, "The bound a library writes"); `None` when it demands none.
    fn bound(&self, callee: Callee, arg: u32) -> Result<Answer<Option<EffectSet>, Self::Need>, Self::Error>;

    /// Signedness and bit width `(is_signed, bits)` of a primitive integer type `ty`, if known.
    /// Used by the scanner to fold provably-non-panicking constant shift/division/arithmetic
    /// asserts (e.g. `x / 8`, `x >> 3`, `Self::BITS - 1`).
    fn int_width(&self, _ty: PTy) -> Option<(bool, u32)> {
        None
    }

    /// Scalar bit pattern of a `const` item (`ConstKind::Item`) if statically known, for folding
    /// provably-non-panicking constant asserts and dead constant branches (e.g. `Self::BITS - 1`,
    /// `i32::MIN as i128 <= u16::MIN as i128`, `EMULATE_ATOMIC_BOOL`).
    fn const_item_scalar(&self, _key: ItemKey) -> Result<Answer<Option<u128>, Self::Need>, Self::Error> {
        Ok(Answer::Have(None))
    }

    /// Scalar bit pattern of a specialized const generic parameter (`ConstKind::Param`) if
    /// statically known (e.g. `N = 8` in `slice::as_chunks::<8>()`).
    fn const_param_scalar(&self, _index: u32) -> Option<u128> {
        None
    }

    /// Byte size of `ty` (`Value::SizeOf`) if statically known (e.g. `size_of::<i32>() == 4`).
    fn type_size(&self, _ty: PTy) -> Option<u64> {
        None
    }
}

/// Effect row of a compiler intrinsic (`#[rustc_intrinsic]`) by its declared name in `core::intrinsics`.
///
/// Returns `None` for intrinsics whose effects depend on type/callable arguments (`transmute`,
/// `catch_unwind`, `const_eval_select`) or that are unknown to this table (which drivers treat as
/// [`Unseen::Foreign`], never silently pure; rule 3).
pub fn intrinsic_effect_row(name: &str) -> Option<EffectSet> {
    match name {
        // Integer, bit, and comparison arithmetic (pure value operations).
        "add_with_overflow"
        | "sub_with_overflow"
        | "mul_with_overflow"
        | "wrapping_add"
        | "wrapping_sub"
        | "wrapping_mul"
        | "saturating_add"
        | "saturating_sub"
        | "unchecked_add"
        | "unchecked_sub"
        | "unchecked_mul"
        | "unchecked_div"
        | "unchecked_rem"
        | "unchecked_shl"
        | "unchecked_shr"
        | "exact_div"
        | "ctpop"
        | "ctlz"
        | "ctlz_nonzero"
        | "cttz"
        | "cttz_nonzero"
        | "bswap"
        | "bitreverse"
        | "rotate_left"
        | "rotate_right"
        | "three_way_compare"
        | "disjoint_bitor"
        | "carrying_mul_add"
        | "unchecked_funnel_shl"
        | "unchecked_funnel_shr"
        | "carryless_mul"
        | "integer_min"
        | "integer_max"
        | "blaze_int_cast"
        // Floating-point arithmetic and math intrinsics.
        | "sqrt"
        | "powi"
        | "sin"
        | "cos"
        | "powf"
        | "exp"
        | "exp2"
        | "log"
        | "log10"
        | "log2"
        | "fma"
        | "fmuladd"
        | "floor"
        | "ceil"
        | "trunc"
        | "round_ties_even"
        | "round"
        | "fabs"
        | "copysign"
        | "minnum"
        | "maxnum"
        | "minimumf16"
        | "minimumf32"
        | "minimumf64"
        | "minimumf128"
        | "maximumf16"
        | "maximumf32"
        | "maximumf64"
        | "maximumf128"
        | "minimum_number_nsz_f16"
        | "minimum_number_nsz_f32"
        | "minimum_number_nsz_f64"
        | "minimum_number_nsz_f128"
        | "maximum_number_nsz_f16"
        | "maximum_number_nsz_f32"
        | "maximum_number_nsz_f64"
        | "maximum_number_nsz_f128"
        | "fadd_fast"
        | "fsub_fast"
        | "fmul_fast"
        | "fdiv_fast"
        | "frem_fast"
        | "fadd_algebraic"
        | "fsub_algebraic"
        | "fmul_algebraic"
        | "fdiv_algebraic"
        | "frem_algebraic"
        | "float_to_int_unchecked"
        | "sqrtf32"
        | "sqrtf64"
        | "fabsf32"
        | "fabsf64"
        | "copysignf32"
        | "copysignf64"
        | "floorf32"
        | "floorf64"
        | "ceilf32"
        | "ceilf64"
        | "truncf32"
        | "truncf64"
        | "roundf32"
        | "roundf64"
        | "round_ties_even_f32"
        | "round_ties_even_f64"
        | "fmaf32"
        | "fmaf64"
        | "minnumf32"
        | "minnumf64"
        | "maxnumf32"
        | "maxnumf64"
        | "sinf32"
        | "sinf64"
        | "cosf32"
        | "cosf64"
        | "powf32"
        | "powf64"
        | "powif32"
        | "powif64"
        | "expf32"
        | "expf64"
        | "exp2f32"
        | "exp2f64"
        | "logf32"
        | "logf64"
        | "log10f32"
        | "log10f64"
        | "log2f32"
        | "log2f64"
        // Type, layout, comptime, and reflection queries.
        | "size_of"
        | "align_of"
        | "size_of_val"
        | "align_of_val"
        | "needs_drop"
        | "variant_count"
        | "offset_of"
        | "field_offset"
        | "vtable_size"
        | "vtable_align"
        | "discriminant_value"
        | "type_name"
        | "type_id"
        | "type_id_type_of"
        | "type_id_variants"
        | "type_id_fields"
        | "type_id_field_representing_type"
        | "field_representing_type_actual_type_id"
        | "field_representing_type_name"
        | "field_representing_type_offset"
        | "type_id_variant_name"
        | "type_id_variant_non_exhaustive"
        | "type_id_non_exhaustive"
        | "type_id_generics"
        | "type_id_eq"
        | "type_id_function_ptr"
        | "type_id_is_signed"
        | "type_id_array_len"
        | "type_id_element_ty"
        | "type_id_size_of"
        | "type_id_points_to"
        | "type_id_points_mutably"
        | "type_id_vtable"
        | "blaze_type_name_of"
        | "blaze_code_id"
        | "blaze_field_count"
        | "blaze_field_name"
        | "blaze_is_enum"
        | "blaze_is_unit_enum"
        | "blaze_record_schema_id"
        | "blaze_records_disjoint"
        | "blaze_type_schema_hash"
        | "blaze_variant_count"
        | "blaze_variant_name"
        | "overflow_checks"
        | "ub_checks"
        | "caller_location"
        | "is_val_statically_known"
        // Optimizer hints and no-op markers.
        | "black_box"
        | "likely"
        | "unlikely"
        | "assume"
        | "cold_path"
        | "unreachable"
        | "select_unpredictable"
        | "forget"
        | "rustc_peek"
        | "prefetch_read_data"
        | "prefetch_write_data"
        | "prefetch_read_instruction"
        | "prefetch_write_instruction"
        | "__rust_no_alloc_shim_is_unstable_v2"
        // Pointer arithmetic, metadata, and raw memory ops (writing through an existing `*mut`
        // does not introduce `SharedToMut`; `UnsafeCell::get` is caught where `*mut` is created).
        | "offset"
        | "arith_offset"
        | "ptr_offset_from"
        | "ptr_offset_from_unsigned"
        | "ptr_metadata"
        | "aggregate_raw_ptr"
        | "ptr_guaranteed_cmp"
        | "ptr_mask"
        | "slice_get_unchecked"
        | "raw_eq"
        | "compare_bytes"
        | "read_via_copy"
        | "write_via_move"
        | "write_box_via_move"
        | "copy"
        | "copy_nonoverlapping"
        | "write_bytes"
        | "typed_swap_nonoverlapping"
        | "nontemporal_store"
        | "init_zeroed"
        // Static validity guards: compile-time/UB guards that statically do nothing for valid types.
        | "assert_inhabited"
        | "assert_zero_valid"
        | "assert_mem_uninitialized_valid" => Some(EffectSet::PURE),
        // SIMD lane operations.
        n if n.starts_with("simd_") => Some(EffectSet::PURE),
        // Unconditional abort.
        "abort_immediate" => Some(EffectSet::PANIC),
        // Volatile and atomic memory operations touch shared/observable state.
        "volatile_load"
        | "volatile_store"
        | "unaligned_volatile_load"
        | "unaligned_volatile_store"
        | "volatile_copy_memory"
        | "volatile_copy_nonoverlapping_memory"
        | "volatile_set_memory" => Some(EffectSet::STATE),
        n if n.starts_with("atomic_") => Some(EffectSet::STATE),
        // GPU device intrinsics: barriers, subgroup ops, quad derivatives, and implicit-LOD
        // texture sampling require convergent control flow; other device ops only require DEVICE.
        "gpu_barrier" | "workgroup_barrier" | "storage_barrier" | "gpu_tex_sample_implicit" => {
            Some(EffectSet::DEVICE.union(EffectSet::CONVERGENT))
        }
        n if n.starts_with("gpu_subgroup_") || n.starts_with("gpu_deriv_") => {
            Some(EffectSet::DEVICE.union(EffectSet::CONVERGENT))
        }
        "gpu_tex_sample_lod" | "gpu_tex_sample_grad" | "gpu_tex_load" | "gpu_discard" | "gpu_ray_query" => {
            Some(EffectSet::DEVICE)
        }
        n if n.starts_with("gpu_builtin_") => Some(EffectSet::DEVICE),
        _ => None,
    }
}
