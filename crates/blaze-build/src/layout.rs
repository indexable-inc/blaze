//! Layout: the one home for the size, alignment, field offsets, tag and niches of every ground
//! type (AGENTS.md rule 30). Every other part of blaze that needs a type's bytes (the walk,
//! constant evaluation, statics, intrinsics such as `size_of`) asks [`Layouts::of`].
//!
//! [`Layouts::ptr_bytes`] gives the target word size for pointers, `usize` and `isize`.
//! It defaults to 8 bytes and is 4 bytes on wasm32. The alignment of `i128` and `u128`
//! is 16 bytes (the AAPCS64 rule rustc adopted in 1.77).
//!
//! # The rules, each named
//!
//! - **Primitives** (Reference, "Type layout", "Primitive data layout"): an integer or float of
//!   `n` bytes has size `n` and alignment `n`; `bool` is one byte whose valid values are 0 and 1;
//!   `char` is four bytes whose valid values are `0..=0x10FFFF` (the surrogates are inside the
//!   range: its niche is the values above it, `Option<char>`'s `None` the last, `0xFFFF_FFFF`);
//!   `!` is zero-sized and uninhabited.
//! - **Pointers** to sized types occupy one target word. Wide pointers store the data
//!   address at offset 0 and metadata one target word later. For slices and `str` the
//!   metadata is a length. For `dyn` trait objects it is a vtable address. References
//!   and function pointers are non-null (their niche is 0). Raw pointers may be null.
//! - **Size is a multiple of alignment** (Reference: "The size of a value is always a multiple of
//!   its alignment"), and no layout is past `isize::MAX` bytes ([`Refusal::TooLarge`]).
//! - **Arrays**: `[T; N]` is `N` elements `size_of::<T>()` apart (the stride is the size).
//!   **Slices** `[T]` and `str` are unsized: their sized prefix is 0 bytes and their tail
//!   [`Tail::Slice`].
//! - **`repr(Rust)` structs and tuples** (blaze's own rule; Rust leaves the order unspecified):
//!   fields are placed in *decreasing alignment*, ties in declaration order, each at the next
//!   offset that is a multiple of its alignment; an unsized last field stays last. For
//!   power-of-two alignments this leaves no padding between fields. Offsets are always asked by
//!   declaration index ([`Layouts::field_offset`]).
//! - **`repr(C)`** (Reference, "The C Representation"): declaration order, each field at the
//!   next multiple of its alignment; alignment the most of the fields'; size rounded up.
//! - **`repr(packed(n))`**: each field's alignment is capped at `n`, and so is the struct's; the
//!   fields keep declaration order (blaze does not reorder a packed struct).
//! - **`repr(align(n))`**: the alignment is raised to at least `n`; the size rounds up to it.
//! - **`repr(transparent)`**: the layout of the one field that is not zero-sized (its scalar and
//!   niche too); every field is at offset 0.
//! - **Unions**: every field at offset 0; size the largest field's rounded to the alignment, the
//!   most of the fields'; no niche (any bit pattern may be valid).
//! - **Zero-sized types**: a struct or tuple of no non-zero-sized fields is zero-sized, its
//!   alignment the most of its fields' (1 when none).
//! - **Niches**: a scalar whose valid values are a proper range has a niche (its invalid
//!   values). An aggregate's niche is the one of its fields' with the most invalid values (ties:
//!   the lowest offset); an array's is its first element's. `#[rustc_layout_scalar_valid_range_*]`
//!   ([`LayoutFacts::valid_range`]) narrows the valid range of a struct around one scalar (or the
//!   first half of a wide pointer), the bounds as written replacing the scalar's (each `None`
//!   keeping its end); today's `core` writes none (its `NonNull` and `NonZero` inners are
//!   pattern types), older code and tests do. `UnsafeCell` hides its field's niche ([`ReprAttrs::hide_niche`]): a value behind a
//!   shared reference may be changed, so no outer type may read meaning into its bytes.
//! - **Pattern types** (`u32 is 1..`, core's `NonZero` inners, `NonNull`'s `*const T is !null`,
//!   `char is '\u{1}'..`): the base's layout with its scalar's valid range replaced by the
//!   pattern's one canonical range.
//! - **Enums, `repr(Rust)`**: rustc's `layout_of_enum` and `Niche::reserve` step for step (the
//!   pinned toolchain's source is crates/rustc_abi/src/layout.rs and lib.rs), so a niche value
//!   is the one rustc's code reads (`transmute::<Option<char>, u32>(None)` is `0xFFFF_FFFF`):
//!   - A variant is *absent* when it is uninhabited and every field is a 1-ZST (size 0,
//!     alignment 1): it is never built, so it needs no bytes and no tag value of its own.
//!   - No variant present: zero-sized and uninhabited. One present: the layout of that
//!     variant as a struct, no tag.
//!   - Otherwise one of two candidates: the smaller; at equal sizes the one whose own niche
//!     has more invalid values; else the tagged one.
//!     *tagged*: the tag at offset 0, the smallest integer of at least 8 bits holding
//!     `min(0, ..)..=max(0, ..)` of the discriminants of the variants with no uninhabited field
//!     (signed if one is negative), widened to the smallest alignment of any variant's first
//!     non-1-ZST field when that is a wider integer; each variant's fields after it in
//!     *increasing* alignment; the tag's valid values the smallest wrapping range holding those
//!     discriminants.
//!     *niche*: the untagged variant is the last of the largest size; variants `first..=last`
//!     (the first and last that are neither it nor absent) take the values
//!     `start + (v - first)` of its largest niche, reserved next to the niche's valid range on
//!     the side nearer zero (`Niche::reserve`); every other variant must fit before the niche's
//!     bytes or after them (its fields then moved past them), else there is no niche layout.
//!     The size is the untagged variant's, rounded to the largest alignment.
//!   - On 64-bit AArch64, eligible enums that would take more than one word put the variant
//!     index in the top byte of the thin data pointer. A zero-sized variant stores just its
//!     index in that byte. The remaining tag values form a niche for an enclosing enum.
//!   This gives the null-pointer optimisation Rust guarantees (std's `option` module doc,
//!   "Representation"): `Option<T>` has `T`'s size and `None` is all zeros at the pointer for
//!   `&T`, `&mut T`, `Box<T>`, `NonNull<T>`, `fn` pointers and `NonZero*`; tested by name.
//!   Field order inside a variant (and a struct) is still blaze's own (above), not rustc's
//!   niche-biased sort: a niche's OFFSET may differ from rustc's where a struct has two fields
//!   of one alignment (`(u8, bool)`), its values never.
//! - **Enums, `repr(C)` and `repr(<int>)`** (RFC 2195, the Reference's "Primitive
//!   representation of enums with fields"): a field-less enum is its tag (`repr(C)`: C's `int`,
//!   32 bits; refused when a discriminant does not fit); with fields, `repr(<int>)` is a union of
//!   `repr(C)` structs each starting with the tag, `repr(C)` (and `repr(C, <int>)`) a
//!   `repr(C)` struct of the tag then a union of `repr(C)` structs of the variants' fields. No
//!   niche is used to encode such an enum, but its tag's invalid values are a niche for an
//!   outer type.
//! - **Discriminants**: explicit (`= n`, [`LayoutFacts::discriminant`]) or one more than the
//!   previous variant's, the first 0.
//!
//! - **`repr(simd)`** (layout/simd.rs): a vector is its one array field `[E; N]` aligned to its
//!   size, 8 or 16 bytes (AAPCS64's short vectors); any other vector is refused by name.
//!
//! Refused by name, never guessed ([`Refusal`]): closures (their captures are
//! not in the portable form), types with no ground form (a parameter, an alias, an opaque
//! type, a hole), a type that holds itself by value, a `repr(C)` discriminant past C's `int`,
//! a valid-range attribute on a struct that is not one scalar.
//!
//! The walk over types uses a work stack: no recursion on the input.

use core::alloc::Allocator;
use core::fmt;

pub use crate::normalize::NormStep;

use blaze_own::{Alloc, Erased};
use blaze_own::cap::Vec as CapVec;
use crate::guarded::{guard, scratch as scratch_vec};
use blaze_typeck::{Adt, AdtKind, ExprId, FloatTy, IntTy, ItemKey, Name, PNode, PTy, PortableTys, UintTy};

use crate::{BuildError, ground};

pub mod simd;
mod simd_rule;
#[cfg(test)]
pub(crate) mod tests;
#[cfg(test)]
mod niche_table;

/// The default ABI's pointer size in bytes.
pub const PTR_BYTES: u64 = Prim::Ptr.size();
pub(crate) const DEFAULT_PTR_BYTES: u8 = 8;
/// Address bits left after removing an AArch64 enum tag.
pub const TBI_ADDR_MASK: u64 = 0x00ff_ffff_ffff_ffff;
pub const TBI_TAG_SHIFT: u32 = 56;
/// Leave the top byte `0xff` available as an outer enum's niche.
pub const TBI_MAX_VARIANTS: usize = 255;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LayoutArch {
    Aarch64,
    X86_64,
    Other,
}

impl LayoutArch {
    pub const fn supports_tbi_top_byte(self, ptr_bytes: u8) -> bool {
        matches!(self, Self::Aarch64) && ptr_bytes == 8
    }
}

/// log2 of the pointer alignment.
const PTR_ALIGN: u8 = 3;
const TBI_WORD: Prim = Prim::Int { bytes: 8, signed: false };
const MAX_TAIL_DEPTH: usize = 1024;
/// The most types one interior-mutability decision visits (rule 18).
const MAX_INTERIOR_MUT_TYPES: usize = 1 << 16;
/// Absolute ceiling for target-independent arithmetic and 64-bit consteval.
/// Layout publication also checks the selected target's `isize::MAX`.
pub const MAX_SIZE: u64 = u64::MAX >> 1;

/// The `repr` attributes of an ADT, as the world reads them.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct ReprAttrs {
    pub c: bool,
    /// `repr(u8)`, `repr(i32)`, ...: an enum's tag type.
    pub int: Option<IntRepr>,
    pub transparent: bool,
    /// `repr(packed(n))`: log2 of `n` (`repr(packed)` is 0).
    pub packed: Option<u8>,
    /// `repr(align(n))`: log2 of `n`.
    pub align: Option<u8>,
    /// `repr(simd)`: a vector, its one array field at the vector alignment (layout/simd.rs,
    /// layout/simd_rule.rs).
    pub simd: bool,
    /// The type hides its fields' niches: `UnsafeCell` (the `unsafe_cell` lang item) and
    /// `UnsafePinned`.
    pub hide_niche: bool,
    /// `repr(soa)`: Structure-of-Arrays columnar layout (`Layouts::soa_plan`).
    pub soa: bool,
    /// `repr(wire(vN))`: canonical zero-padding little-endian wire layout of version `N`
    /// (`v1` -> `Some(1)`).
    pub wire_version: Option<u16>,
}

impl ReprAttrs {
    fn unsigned128(self) -> bool {
        matches!(self.int, Some(IntRepr::Unsigned(UintTy::U128)))
    }

    /// Both layout and AIR pattern constants must advance in the representation's domain.
    pub(crate) fn next_discriminant(self, prev: Option<i128>, written: Option<i128>) -> Result<i128, &'static str> {
        if let Some(d) = written {
            return Ok(d);
        }
        let Some(p) = prev else { return Ok(0) };
        if self.unsigned128() {
            u128::from_le_bytes(p.to_le_bytes())
                .checked_add(1)
                .map(|bits| i128::from_le_bytes(bits.to_le_bytes()))
                .ok_or("a discriminant past u128")
        } else {
            p.checked_add(1).ok_or("a discriminant past i128")
        }
    }

    /// No attribute: `repr(Rust)`.
    pub const RUST: ReprAttrs = ReprAttrs {
        c: false,
        int: None,
        transparent: false,
        packed: None,
        align: None,
        simd: false,
        hide_niche: false,
        soa: false,
        wire_version: None,
    };
}

/// One columnar field lane in a [`SoaPlan`], derived from a `#[repr(soa)]` struct's field layouts.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SoaColumn {
    /// Declaration-order field index (`0..field_count`).
    pub field_index: u32,
    /// Ground type of this field's column elements.
    pub ty: PTy,
    /// Element byte stride (size of one field value).
    pub elem_size: u64,
    /// Element log2 byte alignment (`1 << elem_align` bytes).
    pub elem_align: u8,
    /// True iff this field is zero-sized (needs no backing column buffer).
    pub is_zst: bool,
}

/// Columnar Structure-of-Arrays layout summary for a `#[repr(soa)]` struct (zero stored
/// allocators; columns live in the caller's buffer passed to [`Layouts::soa_plan`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SoaPlan {
    /// Ground type of the `#[repr(soa)]` struct.
    pub ty: PTy,
    /// Number of columns written in declaration order.
    pub column_count: u32,
    /// Sum of non-ZST element sizes across all columns (bytes per logical row, zero inter-field padding).
    pub row_bytes: u64,
    /// Maximum log2 alignment across all columns (for single-allocation slab partitioning).
    pub max_align: u8,
}

impl SoaPlan {
    /// Computes aligned byte offsets for each column in a single contiguous slab holding `count`
    /// logical rows, writing one offset per column into `offsets_out` (must have length
    /// `columns.len()`) and returning the total slab size in bytes rounded up to `max_align`.
    ///
    /// Zero-sized columns receive offset `0` and consume zero bytes.
    pub fn slab_offsets(columns: &[SoaColumn], count: u64, offsets_out: &mut [u64]) -> Result<u64, Refusal> {
        if offsets_out.len() != columns.len() {
            return Err(Refusal::Malformed("SoA slab offset buffer length does not match column count"));
        }
        let mut cursor = 0u64;
        let mut max_align = 0u8;
        for (col, slot) in columns.iter().zip(offsets_out.iter_mut()) {
            max_align = max_align.max(col.elem_align);
            if col.is_zst || count == 0 {
                *slot = 0;
                continue;
            }
            let at = align_up(cursor, col.elem_align)?;
            let bytes = col.elem_size.checked_mul(count).filter(|&s| s <= MAX_SIZE).ok_or(Refusal::TooLarge)?;
            cursor = at.checked_add(bytes).filter(|&s| s <= MAX_SIZE).ok_or(Refusal::TooLarge)?;
            *slot = at;
        }
        align_up(cursor, max_align)
    }
}

/// An integer `repr`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IntRepr {
    Signed(IntTy),
    Unsigned(UintTy),
}

/// `#[rustc_layout_scalar_valid_range_start(s)]` and `..._end(e)`, as written.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct ValidRange {
    pub start: Option<u128>,
    pub end: Option<u128>,
}

/// What layout reads from outside the type: the ADTs' definitions and attributes. A function of
/// the records: equal questions, equal answers.
pub trait LayoutFacts {
    fn adt(&self, key: ItemKey) -> Option<Adt<'_>>;
    /// ADT `key`'s `#[repr(..)]`. `Err(Missing)` when its head is not made yet (a lazy front end
    /// asked before the ADT's head): never a default `repr(Rust)`, which would lay a packed,
    /// `simd` or niche-hiding type out wrong depending on what was asked before (D194). Its
    /// `item` is the ADT, and the asker refuses as for `adt`'s `None` ([`Missing::head`]:
    /// [`Refusal::NoAdt`], a build's `BuildError::NoAdt`), which every driver answers by making
    /// the head and asking again.
    fn repr(&self, key: ItemKey) -> Result<ReprAttrs, Missing>;
    /// The explicit discriminant `= n` of variant `variant` of enum `key`, evaluated; `None`
    /// when it is not written (it is then one more than the previous variant's).
    /// For `repr(u128)`, the signed result carries all 128 bits unchanged.
    /// `Err(Missing)` when that value's record (or the enum's head) is not made yet: the layout
    /// then refuses with [`Refusal::Missing`] and caches nothing.
    fn discriminant(&self, key: ItemKey, variant: u32) -> Result<Option<i128>, Missing>;
    /// Evaluated heads already carry their target's value. Worlds that look up
    /// records by target must select the record for the requesting layout.
    fn discriminant_for_target(&self, key: ItemKey, variant: u32, _ptr_bytes: u64) -> Result<Option<i128>, Missing> {
        self.discriminant(key, variant)
    }
    /// ADT `key`'s `rustc_layout_scalar_valid_range_*` bounds; `Err(Missing)` as [`Self::repr`].
    fn valid_range(&self, key: ItemKey) -> Result<ValidRange, Missing>;

    /// The projection `<args[0] as trait_<args[1..]>>::name` (as `PNode::Alias` holds it) at
    /// concrete arguments, normalized by the front end's solver: `args` are types of `ground`
    /// with no parameter and no projection inside; the answer is interned in `ground` and
    /// distinguishes [`NormStep::Reduced`] from [`NormStep::Irreducible`] (normalize.rs).
    /// The default, and an answer the solver cannot give: [`crate::BuildError::Projection`]
    /// naming it. The Reference, "Associated Items", "Associated types". Here, not on `Adts`,
    /// because layout grounds a field of projection type too and reads only these facts; the
    /// walk reaches it through `Adts::facts`.
    fn normalize(&self, trait_: ItemKey, name: Name, args: &[PTy], ground: &mut PortableTys<'_>) -> Result<NormStep, crate::BuildError> {
        let _ = (args, ground);
        Err(crate::BuildError::Projection { trait_, name })
    }

    /// The facts of closure `ordinal` of `owner`'s body (typeck.md, "A closure's identity";
    /// codegen.md, "Closures and the Fn traits"): its kind, signature and environment, in the
    /// owner's generic parameters, made from the owner's check record by [`closure_facts`].
    /// `None`: not answered, and the build refuses naming the closure.
    fn closure(&self, owner: ItemKey, ordinal: u32) -> Option<ClosureFacts<'_>> {
        let _ = (owner, ordinal);
        None
    }

    /// The facts of coroutine `ordinal` of `owner`'s body (coroutine.rs, the module doc: the
    /// `async` blocks of the body in expression order): its upvars' tuple and its output, in
    /// the owner's generic parameters, made from the owner's body and check record by
    /// [`crate::coroutine_facts`]. `None`: not answered, and the layout refuses naming it.
    fn coroutine(&self, owner: ItemKey, ordinal: u32) -> Option<crate::CoroutineFacts<'_>> {
        let _ = (owner, ordinal);
        None
    }

    /// The state of coroutine `ordinal` of `owner` at the owner's ground arguments `args`
    /// (types of `ground`): [`crate::StateShape::of`] the layout `blaze_lir::coroutine::split`
    /// returned for that instance's built body ([`crate::CoroutineOf`] names it). `Ok(None)`:
    /// not answered, refused by name. `Err(Missing)`: that body is not built and split yet;
    /// the layout refuses with [`Refusal::Missing`] and caches nothing, and is asked again
    /// once the record exists.
    fn coroutine_state(&self, owner: ItemKey, ordinal: u32, args: &[PTy], ground: blaze_typeck::PTys<'_>) -> Result<Option<crate::StateShape>, Missing> {
        let _ = (owner, ordinal, args, ground);
        Ok(None)
    }

    /// The tag's valid range in the state of that instance ([`crate::niche_of`] the layout the
    /// pass returned, kept beside [`LayoutFacts::coroutine_state`]'s shape): its other values
    /// are the state's niche, which an enclosing enum (`Option<impl Future>`) uses (ASYNC.md
    /// D-A7). `Ok(None)`: not answered; the state then offers no niche. `Err(Missing)`: as
    /// `coroutine_state`. A world answers both from one record or neither, so one type has one
    /// layout in a build.
    fn coroutine_niche(&self, owner: ItemKey, ordinal: u32, args: &[PTy], ground: blaze_typeck::PTys<'_>) -> Result<Option<crate::StateNiche>, Missing> {
        let _ = (owner, ordinal, args, ground);
        Ok(None)
    }

    /// The hidden type of `impl Trait` type `opaque` at `args` (the opaque's generic arguments,
    /// types of `ground`): interned in `ground`, ground, with no projection and no opaque
    /// inside, as [`LayoutFacts::normalize`] answers. The Reference, "Impl trait", "Abstract
    /// return types": the type is "an anonymous type" the fn's body fixes (the check record's
    /// `Checked::hidden`). An `async fn`'s is its coroutine, made with
    /// [`crate::coroutine_identity`] at the ordinal of the fn body's root block
    /// ([`crate::coroutines_in`]: not 0 when the body holds other `async` blocks) with these
    /// arguments (the Reference, "Async functions"). The default, and an opaque the world
    /// cannot answer: refused naming the form.
    fn opaque_hidden(&self, opaque: ItemKey, args: &[PTy], ground: &mut PortableTys<'_>) -> Result<PTy, crate::BuildError> {
        let _ = (opaque, args, ground);
        Err(crate::BuildError::UnsupportedSig { what: "an `impl Trait` type in an instance (the world's `opaque_hidden` did not answer)" })
    }
}

/// A closure's facts, of its owner's generic parameters (`Param(i)`) in `types`.
#[derive(Clone, Copy)]
pub struct ClosureFacts<'a> {
    pub types: blaze_typeck::PTys<'a>,
    /// The checker's kind (`Checked::closures`): the trait method that is its body.
    pub kind: crate::FnTrait,
    /// Its signature, a `FnPtr`: the inputs, then the output.
    pub sig: PTy,
    /// Its ENVIRONMENT: a tuple with one field per capture in the checker's order
    /// (`Checked::captures`): `&T` for `ByRef`, `&mut T` for `ByMutRef`, `T` for `ByValue`.
    pub env: PTy,
}

/// The facts of closure `ordinal` of `body`, whose record is `checked`, written into `out` (the
/// seam's own table; `generics` the owner's parameter count, parents first): the kind and
/// signature the checker recorded (`Checked::closures[ordinal]`), and the environment from its
/// captures ([`environment`]). Every type is copied AS WRITTEN ([`crate::copy_written`]): an
/// `impl Trait` capture, a projection in the signature and an `async` block the closure returns
/// stay what the record says, settled when an instance grounds them with the world's facts. The
/// answer of [`LayoutFacts::closure`]; it holds no expression id of the body.
pub fn closure_facts(
    body: &blaze_typeck::BodyView<'_>,
    checked: &blaze_typeck::Checked<'_>,
    ordinal: u32,
    generics: u32,
    out: &mut PortableTys<'_>,
    scratch: Alloc<'_>,
) -> Result<(crate::FnTrait, PTy, PTy), BuildError> {
    let row = crate::u32_to_usize(ordinal);
    let rows = &checked.closures;
    let (Some(&e), Some(&kind), Some(&sig)) = (
        rows.column::<0>().get(row),
        rows.column::<1>().get(row),
        rows.column::<2>().get(row),
    ) else {
        return Err(BuildError::Malformed { what: "a closure ordinal past its owner's `Checked::closures`" });
    };
    let from = checked.types.view();
    let malformed = BuildError::Malformed {
        what: "a closure's checked type does not identify its owner, ordinal and generic arguments",
    };
    let Some(&ty) = checked.expr_ty.get(e.ix()) else {
        return Err(malformed);
    };
    let PNode::Closure { owner, ordinal: which, args } = from.node(ty).map_err(BuildError::Erasure)? else {
        return Err(malformed);
    };
    if owner != body.owner || which != ordinal || args.len != generics {
        return Err(malformed);
    }
    let identity = from.list(args).map_err(BuildError::Erasure)?;
    let mut params = with alloc = scratch { scratch_vec(CapVec::with_capacity(identity.len()), scratch) };
    for (index, &arg) in identity.iter().enumerate() {
        let node = from.node(arg).map_err(BuildError::Erasure)?;
        if !matches!(node, PNode::Param(i) | PNode::ConstParam(i) if crate::u32_to_usize(i) == index) {
            return Err(malformed);
        }
        with alloc = scratch { params.push(out.intern(node).map_err(BuildError::Erasure)?); }
    }
    let sig = crate::copy_written(checked.types.view(), sig, &params, body, out, scratch)?;
    let env = environment(body, checked, e, &params, out, scratch)?;
    let kind = match kind {
        blaze_typeck::ClosureKind::Fn => crate::FnTrait::Fn,
        blaze_typeck::ClosureKind::FnMut => crate::FnTrait::FnMut,
        blaze_typeck::ClosureKind::FnOnce => crate::FnTrait::FnOnce,
    };
    Ok((kind, sig, env))
}

/// The WHOLE-BINDING captures of closure or `async` block `e` of the body `checked` records, in
/// the checker's order (the rows of `Checked::captures` whose first column is `e`): the binding
/// and how. An environment's fields are `Checked::env_fields` (blaze-typeck env_fields.rs, the
/// active strategy), which [`environment`] and the walk (closure.rs, coroutine.rs)
/// both read, so the two cannot disagree on a count or an order; these rows equal those fields
/// under `WholeBindings` only. Kept for the ladder's `reach_capture_copy` (front2/check.rs),
/// which moves to `env_fields` at the switch.
pub fn captures<'c>(checked: &'c blaze_typeck::Checked<'_>, e: ExprId) -> impl Iterator<Item = (blaze_typeck::PatId, blaze_typeck::CaptureKind)> + 'c {
    let caps = &checked.captures;
    caps.column::<0>().iter()
        .zip(caps.column::<1>())
        .zip(caps.column::<2>())
        .filter_map(move |((&owner, &binding), &kind)| (owner == e).then_some((binding, kind)))
}

/// The environment strategy `blaze-build` uses for layout is capture by place (RFC 2229).
///
/// Rust 2021+ closures reading through a borrowed local (e.g. `|(other, _)| id.seq_id ==
/// other.seq_id` with `id: &'b T`) rely on RFC 2229 place capture (`*id` by shared reference ->
/// `&'b T`, not `&&'b T` pointing at the enclosing function's stack slot for `id`, which dangles
/// once the closure is returned).
pub type BuildEnv = blaze_typeck::Places;

/// The ENVIRONMENT of closure or `async` block `e`: a tuple of one field per [`BuildEnv`] field,
/// in its order (the Reference, "Closure types": "approximately equivalent to a struct which
/// contains the captured values"), `&T` for `ByRef`, `&mut T` for `ByMutRef`, `T` for
/// `ByValue`, each place's type copied as written into `out` at `params`.
pub(crate) fn environment(
    body: &blaze_typeck::BodyView<'_>,
    checked: &blaze_typeck::Checked<'_>,
    e: ExprId,
    params: &[PTy],
    out: &mut PortableTys<'_>,
    scratch: Alloc<'_>,
) -> Result<PTy, BuildError> {
    environment_by::<BuildEnv>(body, checked, e, params, out, scratch)
}

/// [`environment`] under the environment strategy `R` (blaze-typeck env_fields.rs, rule 78):
/// one field per `Checked::env_fields_by::<R>` field, in its order. A place's field is the type
/// the place analysis filed (`T`, `&T` or `&mut T` of the PLACE's type: `&String` for a
/// by-reference capture of `s.name`), a whole binding's its type wrapped by how it is held.
pub(crate) fn environment_by<R: blaze_typeck::EnvRule>(
    body: &blaze_typeck::BodyView<'_>,
    checked: &blaze_typeck::Checked<'_>,
    e: ExprId,
    params: &[PTy],
    out: &mut PortableTys<'_>,
    scratch: Alloc<'_>,
) -> Result<PTy, BuildError> {
    let from = checked.types.view();
    let mut fields = scratch_vec(CapVec::new(), scratch);
    for f in checked.env_fields_by::<R>(e) {
        if let Some(stored) = f.stored {
            with alloc = scratch { fields.push(crate::copy_written(from, stored, params, body, out, scratch)?); }
            continue;
        }
        let lt = *checked.local_ty.get(f.base.ix()).ok_or(BuildError::Malformed { what: "a captured binding without a type" })?;
        let t = crate::copy_written(from, lt, params, body, out, scratch)?;
        let ty = match f.how {
            blaze_typeck::CaptureKind::ByRef => out.intern(PNode::Ref(blaze_typeck::Mutbl::Not, t)).map_err(BuildError::Erasure)?,
            blaze_typeck::CaptureKind::ByMutRef => out.intern(PNode::Ref(blaze_typeck::Mutbl::Mut, t)).map_err(BuildError::Erasure)?,
            blaze_typeck::CaptureKind::ByValue => t,
        };
        with alloc = scratch { fields.push(ty); }
    }
    let l = out.intern_list(&fields).map_err(BuildError::Erasure)?;
    out.intern(PNode::Tuple(l)).map_err(BuildError::Erasure)
}

/// What a layout reads and where it grounds field types.
pub struct LayoutCx<'g, 't> {
    pub ground: &'g mut PortableTys<'t>,
    pub facts: &'g dyn LayoutFacts,
    pub scratch: Alloc<'g>,
}

/// A primitive's kind and width.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Prim {
    Int { bytes: u8, signed: bool },
    F16,
    F32,
    F64,
    F128,
    Ptr,
}

/// Supported thin pointer widths for layout and LIR lowering.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PtrBytes {
    B4,
    B8,
}

impl PtrBytes {
    pub fn from_bytes(bytes: u8) -> Option<Self> {
        match bytes {
            4 => Some(Self::B4),
            8 => Some(Self::B8),
            0..=3 | 5..=7 | 9..=u8::MAX => None,
        }
    }

    pub fn bytes(self) -> u8 {
        match self {
            Self::B4 => 4,
            Self::B8 => 8,
        }
    }

    pub(crate) fn bytes_u64(self) -> u64 {
        u64::from(self.bytes())
    }

    pub fn bits(self) -> u32 {
        u32::from(self.bytes()) * u8::BITS
    }
}

/// Validated target facts shared by the layout table and LIR lowering.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TargetLayout {
    pub ptr_bytes: PtrBytes,
}

impl TargetLayout {
    pub fn new(ptr_bytes: PtrBytes) -> Self {
        Self { ptr_bytes }
    }

    pub fn ptr_bits(self) -> u32 {
        self.ptr_bytes.bits()
    }

    fn max_usize(self) -> u64 {
        u64::MAX >> (u64::BITS - self.ptr_bits())
    }

    fn max_size(self) -> u64 {
        self.max_usize() >> 1
    }
}

impl Prim {
    /// Target width for arithmetic on scalar values. Keep pointer tags typed as pointers.
    pub fn bits_for(self, ptr_bytes: u8) -> Option<u32> {
        if self == Prim::Ptr {
            PtrBytes::from_bytes(ptr_bytes).map(PtrBytes::bits)
        } else {
            Some(self.bits())
        }
    }

    pub fn size_for(self, ptr_bytes: u8) -> Option<u64> {
        Some(u64::from(self.bits_for(ptr_bytes)? / 8))
    }

    const fn bytes(self) -> u8 {
        match self {
            Prim::Int { bytes, .. } => bytes,
            Prim::F16 => 2,
            Prim::F32 => 4,
            Prim::F64 => 8,
            Prim::F128 => 16,
            Prim::Ptr => DEFAULT_PTR_BYTES,
        }
    }

    pub const fn size(self) -> u64 {
        u64::from_le_bytes([self.bytes(), 0, 0, 0, 0, 0, 0, 0])
    }

    /// log2 of the alignment: the size on this target, `i128` and `f128` included.
    pub const fn align(self) -> u8 {
        // A u64 has at most 64 trailing zeros, so one byte holds the full count.
        let [align, ..] = self.size().trailing_zeros().to_le_bytes();
        align
    }

    pub const fn bits(self) -> u32 {
        u32::from_le_bytes([self.bytes(), 0, 0, 0]) * 8
    }
}

/// The all-ones value of `bits` bits.
pub const fn mask(bits: u32) -> u128 {
    if bits >= 128 { u128::MAX } else { (1u128 << bits) - 1 }
}

/// Object sizes must fit the target's signed pointer offset, even when the
/// host and the layout columns can represent a larger number.
pub(crate) fn fits_object(ptr_bytes: u8, size: u64) -> bool {
    PtrBytes::from_bytes(ptr_bytes).is_some_and(|width| size <= TargetLayout::new(width).max_size())
}

/// The value of the low `bits` bits of `v` read as a two's-complement signed number.
pub const fn sign_extend(v: u128, bits: u32) -> i128 {
    if bits == 0 {
        0
    } else if bits >= 128 {
        i128::from_le_bytes(v.to_le_bytes())
    } else {
        let shift = 128 - bits;
        i128::from_le_bytes((v << shift).to_le_bytes()) >> shift
    }
}

/// An inclusive range of a scalar's values that may wrap around (`start > end`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WrappingRange {
    pub start: u128,
    pub end: u128,
}

impl WrappingRange {
    pub const fn full(bits: u32) -> WrappingRange {
        WrappingRange { start: 0, end: mask(bits) }
    }

    pub const fn contains(self, v: u128, bits: u32) -> bool {
        let m = mask(bits);
        (v.wrapping_sub(self.start) & m) <= (self.end.wrapping_sub(self.start) & m)
    }

    /// Character ranges may span the surrogate gap, but neither endpoint may lie in it.
    pub(crate) fn is_char_range(self) -> bool {
        self.start <= self.end
            && [self.start, self.end].into_iter().all(|bits| u32::try_from(bits).is_ok_and(|n| char::from_u32(n).is_some()))
    }

    /// How many values lie outside the range.
    pub const fn invalid(self, bits: u32) -> u128 {
        let m = mask(bits);
        let span = self.end.wrapping_sub(self.start) & m;
        // The valid count is span + 1; the invalid count 2^bits - span - 1 = m - span.
        m - span
    }
}

/// A primitive and its valid values.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Scalar {
    pub prim: Prim,
    pub valid: WrappingRange,
}

impl Scalar {
    pub const fn full(prim: Prim) -> Scalar {
        Scalar { prim, valid: WrappingRange::full(prim.bits()) }
    }
}

/// Invalid values of a scalar at `offset`, which an enum may use to encode its variants.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Niche {
    pub offset: u64,
    pub scalar: Scalar,
}

impl Niche {
    fn of(offset: u64, scalar: Scalar, ptr_bytes: u8) -> Option<Niche> {
        let niche = Niche { offset, scalar };
        (niche.available(ptr_bytes) > 0).then_some(niche)
    }

    fn checked_bits(&self, ptr_bytes: u8) -> Option<u32> {
        let bits = self.scalar.prim.bits_for(ptr_bytes)?;
        let max = mask(bits);
        let valid = self.scalar.valid;
        (valid.start <= max && valid.end <= max).then_some(bits)
    }

    /// A malformed scalar cannot supply any niche values on this target.
    pub fn available(&self, ptr_bytes: u8) -> u128 {
        self.checked_bits(ptr_bytes).map_or(0, |bits| self.scalar.valid.invalid(bits))
    }

    /// Takes `count` consecutive invalid values next to the valid range: the first value taken,
    /// and the scalar with them counted valid. rustc's rule exactly (`rustc_abi` `Niche::reserve`,
    /// the pinned nightly's): the values are taken either just BELOW the range's start (the
    /// start moves down) or just PAST its end (the end moves up), whichever reaches zero first:
    /// - one value (an `Option`-like enum), the scalar not `bool`'s `0..=1`: the side whose next
    ///   value is nearer zero as a SIGNED number, below on a tie (`Option<NonZero<u8>>`'s `None`
    ///   is 0; `Option<char>`'s is `0xFFFF_FFFF`, -1; `Option<Ordering>`'s is -2);
    /// - else, a range that wraps (zero is inside it): past the end;
    /// - else, when the start is nearer zero than the end's distance to the maximum: below the
    ///   start if `count` values fit between zero and the start, else past the end;
    /// - else past the end, unless that wraps past zero into the range's own values: below.
    ///
    /// `bool`'s `0..=1` is held to past the end (rustc: "this ought to work for `bool` too, but
    /// that seems to be hitting a miscompilation"): `Option<bool>`'s `None` is 2.
    pub(crate) fn reserve(&self, count: u128, ptr_bytes: u8) -> Option<(u128, Scalar)> {
        let bits = self.checked_bits(ptr_bytes)?;
        let Scalar { prim, valid: v } = self.scalar;
        if count == 0 || count > v.invalid(bits) {
            return None;
        }
        let m = mask(bits);
        let move_start = || {
            let start = v.start.wrapping_sub(count) & m;
            Some((start, Scalar { prim, valid: WrappingRange { start, end: v.end } }))
        };
        let move_end = || {
            let start = v.end.wrapping_add(1) & m;
            let end = v.end.wrapping_add(count) & m;
            Some((start, Scalar { prim, valid: WrappingRange { start: v.start, end } }))
        };
        let distance_end_zero = m - v.end;
        let is_bool = bits == 8 && v == WrappingRange { start: 0, end: 1 };
        if count == 1 && !is_bool {
            let next_up = sign_extend(v.end.wrapping_add(1) & m, bits).unsigned_abs();
            let next_down = sign_extend(v.start.wrapping_sub(1) & m, bits).unsigned_abs();
            if next_down <= next_up { move_start() } else { move_end() }
        } else if v.start > v.end {
            move_end()
        } else if v.start <= distance_end_zero {
            if count <= v.start { move_start() } else { move_end() }
        } else {
            let end = v.end.wrapping_add(count) & m;
            let overshot_zero = end >= 1 && end <= v.end;
            if overshot_zero { move_start() } else { move_end() }
        }
    }
}

/// A layout's row in [`Layouts`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct LayoutId(pub u32);

/// Where a layout's fields are.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fields {
    /// A primitive: no fields.
    Primitive,
    /// `count` elements of `elem`, `stride` apart (a slice: `count` is 0 and the tail says it).
    Array { elem: LayoutId, stride: u64, count: u64 },
    /// Fields at the offsets [`Layouts::field_offset`] gives, by declaration index.
    /// Wide pointers store metadata one target word after the data address.
    Struct { first: u32, len: u32 },
    /// `count` fields, all at offset 0.
    Union { count: u32 },
}

/// How an enum's variant is told.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TagEncoding {
    /// The tag holds the variant's discriminant, truncated to its width.
    Direct,
    /// Variants `first..=last` other than `untagged` are the values `start + (v - first)`
    /// (wrapping) of the niche scalar; every other value means `untagged`.
    Niche { untagged: u32, first: u32, last: u32, start: u128 },
    /// The variant index occupies the top byte of the payload's pointer word.
    TbiTopByte,
}

/// A layout's variants.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Variants {
    /// Not an enum, or an enum with one present variant: no tag.
    Single { index: u32 },
    /// An enum with a tag: its variants' layouts are `Layouts::variant`.
    Multiple { tag: Scalar, tag_offset: u64, encoding: TagEncoding, first: u32, count: u32 },
}

/// An unsized layout's tail.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Tail {
    Sized,
    /// A slice of elements `stride` bytes apart (`str`: 1), after the sized prefix.
    Slice { stride: u64 },
    /// A trait object (`dyn Tr`, codegen.md "Trait objects"): its size and alignment are not
    /// the type's but the value's, words 1 and 2 of the vtable its pointer carries.
    Dyn,
}

/// The static part of a layout ending in a trait object ([`Layouts::dyn_prefix`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DynPrefix {
    /// Where the sized prefix ends: the trait object's offset before it is rounded up to the
    /// vtable's alignment.
    pub tail_at: u64,
    /// log2 of the sized prefix's alignment (`repr(align)` included).
    pub align: u8,
}

/// The most structs a trait object may be nested in, each the last field of the one before
/// (`ArcInner<Mutex<UnsafeCell<dyn Tr>>>` is three): the levels a [`DynChain`] holds. A deeper
/// nesting is refused by name where it is laid out (`univariant`).
pub const DYN_DEPTH: usize = 8;

/// A layout ending in a trait object through nested structs ([`Layouts::dyn_chain`]): each
/// level's [`DynPrefix`], outermost first; the innermost ends in the `dyn` itself. Level `i`'s
/// tail (level `i + 1`, or the `dyn`) is at `round_up(levels[i].tail_at, align_of_val(tail))`,
/// two or more run-time roundings in all (crate::dyn_tail).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DynChain {
    levels: [DynPrefix; DYN_DEPTH],
    depth: u8,
}

impl DynChain {
    /// The levels, outermost first (at least one).
    pub fn levels(&self) -> &[DynPrefix] {
        self.levels.split_at(usize::from(self.depth)).0
    }
}

/// A type's layout.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Layout {
    /// The type (of the ground table); a variant's row holds its enum's type.
    pub ty: PTy,
    /// Ground type whose function-call convention this value inherits.
    pub(crate) call_ty: PTy,
    /// Target pointer width in bytes, retained when a witness takes a copy of this row.
    pub(crate) ptr_bytes: u8,
    /// The size; of an unsized layout, the offset where its tail starts, not rounded up to the
    /// alignment (`Layouts::size_of_val` rounds once, after adding the tail).
    pub size: u64,
    /// log2 of the alignment.
    pub align: u8,
    pub tail: Tail,
    /// No value of it exists.
    pub uninhabited: bool,
    /// Single-scalar niche or TBI enum ABI (inherited through transparent wrappers).
    pub(crate) niche_scalar: bool,
    /// The whole scalar holds a thin data pointer through zero or more single-field wrappers.
    thin_data_ptr: bool,
    /// The scalar originates in a function pointer, including a nullable niche payload.
    pub(crate) fn_ptr: bool,
    /// The value is one scalar at offset 0 of the whole size.
    pub scalar: Option<Scalar>,
    /// The value is two consecutive target words (a wide pointer, or a newtype of one).
    pub pair: Option<(Scalar, Scalar)>,
    pub fields: Fields,
    pub variants: Variants,
    /// The niche with the most invalid values.
    pub niche: Option<Niche>,
    /// An enum's discriminants, by variant: `Layouts::discriminant`.
    discrs: (u32, u32),
}

impl Layout {
    /// A missing row has no ground type, no inhabitants and no static size.
    /// In particular it cannot pass as a zero-sized value or a scalar.
    const INVALID: Self = Self {
        ty: PTy(u32::MAX),
        call_ty: PTy(u32::MAX),
        ptr_bytes: DEFAULT_PTR_BYTES,
        size: 0,
        align: 0,
        tail: Tail::Dyn,
        uninhabited: true,
        niche_scalar: false,
        thin_data_ptr: false,
        fn_ptr: false,
        scalar: None,
        pair: None,
        fields: Fields::Primitive,
        variants: Variants::Single { index: 0 },
        niche: None,
        discrs: (0, 0),
    };

    /// The Reference, “The transparent representation”. A transparent struct or
    /// single-variant enum has the layout and function-call ABI of its one non-1-ZST
    /// field. `call_ty` is inherited from that field, so nesting composes. Pattern
    /// types inherit their base's. A union keeps its target's union convention.
    /// Ordinary structs stay indirect even when their bytes describe a single scalar.
    pub fn rust_pass(&self, ground: blaze_typeck::PTys<'_>) -> Result<crate::abi::Pass, Refusal> {
        use crate::abi::Pass;

        if self.ty == Self::INVALID.ty {
            return Err(Refusal::Malformed("a layout ID past the layout table"));
        }
        if self.tail != Tail::Sized {
            return Err(Refusal::Unsupported("an unsized value passed by value"));
        }
        if self.is_zst() {
            // An address needed for a local destructor is supplied in that frame.
            return Ok(Pass::Ignore);
        }
        let base = ground.node(self.call_ty).map_err(Refusal::checked_type)?;
        if let (PNode::Ptr(..) | PNode::Ref(..) | PNode::OutRef(_), Some((_, metadata))) = (base, self.pair) {
            return Ok(Pass::Wide { metadata: crate::intrinsics::lir(metadata.prim).0 });
        }
        if matches!(base,
            PNode::Ptr(..) | PNode::Ref(..) | PNode::OutRef(_) | PNode::FnPtr(..) | PNode::Bool | PNode::Char
            | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
        ) || self.niche_scalar {
            // A single-scalar enum (such as niche-encoded `Result<(), Error>` where
            // `struct Error(NonZeroI32)` is a plain newtype without `#[repr(transparent)]`, as
            // in `getrandom 0.3/0.4`'s `extern "Rust"` backend linked against `wasi_rt`'s
            // `Result<(), NonZeroI32>`, or `Option<FieldlessEnum>`, and any `#[repr(transparent)]`
            // wrapper around one such as `ManuallyDrop<E>`) crosses Rust calls as its one scalar
            // register, matching rustc's `BackendRepr::Scalar` ABI.
            let s = self.scalar.ok_or(Refusal::Malformed("a scalar ABI field without a scalar layout"))?;
            let (ty, signed) = crate::intrinsics::lir(s.prim);
            return Ok(rust_scalar(ty, signed, self.fields != Fields::Primitive));
        }
        Ok(Pass::Ref)
    }

    pub fn is_zst(&self) -> bool {
        self.size == 0 && self.tail == Tail::Sized
    }

    pub fn align_bytes(&self) -> u64 {
        1u64 << self.align
    }
}

pub(crate) fn rust_scalar(ty: blaze_lir::Ty, signed: bool, agg: bool) -> crate::abi::Pass {
    use blaze_lir::{Ty, func::Ext};
    let ext = if matches!(ty, Ty::I8 | Ty::I16) {
        if signed { Ext::Sext } else { Ext::Zext }
    } else {
        Ext::None
    };
    crate::abi::Pass::Scalar { ty, ext, agg }
}

#[cfg(test)]
#[test]
fn transparent_calls_inherit_only_the_abi_fields_convention() {
    use self::tests::{F, G, World, lay};
    use crate::abi::Pass;
    use blaze_lir::{Ty, func::Ext};
    use blaze_typeck::{List, Mutbl};

    let transparent = ReprAttrs { transparent: true, ..ReprAttrs::RUST };
    let mut w = World::default();
    let wrapper = w.strukt(1, &[F::P(0)], transparent);
    let single = w.def(AdtKind::Enum, 1, &[&[F::Leaf(PNode::Tuple(List::EMPTY)), F::P(0)]], transparent);
    let plain = w.strukt(1, &[F::P(0)], ReprAttrs::RUST);
    let union = w.def(AdtKind::Union, 1, &[&[F::P(0)]], transparent);
    let option = w.option();
    let mut g = G::new();
    let u = g.n(PNode::Uint(UintTy::U64));
    let s = g.n(PNode::Str);
    let wide = g.r(s);
    let principal = g.n(PNode::ExTrait(ItemKey(0x77), List::EMPTY));
    let Ok(predicates) = g.t.intern_list(&[principal]) else { panic!("failed to intern {:?}", &[principal]) };
    let object = g.n(PNode::Dynamic(predicates));
    let receiver = g.r(object);
    let raw = g.n(PNode::Ptr(Mutbl::Not, u));
    let address = g.n(PNode::Uint(UintTy::Usize));
    let Ok(nonnull) = g.t.pattern(raw, address, 64, &[(1, u128::from(u64::MAX))]) else {
        panic!("failed to intern non-null pointer pattern")
    };
    let nn = g.adt(wrapper, &[nonnull]);
    let nullable = g.adt(option, &[nn]);
    let newtype = g.adt(plain, &[u]);
    let unit = g.tuple(&[]);
    let aggregate = g.tuple(&[u, u, u]);
    let wrapped = g.adt(wrapper, &[u]);
    let nested = g.adt(single, &[wrapped]);
    let mut ls = Layouts::new_in(blaze_own::testing::TestHeap);
    let scalar = |ty| Pass::Scalar { ty, ext: Ext::None, agg: true };
    for (ty, want) in [
        (wrapped, scalar(Ty::I64)),
        (nested, scalar(Ty::I64)),
        (g.adt(wrapper, &[unit]), Pass::Ignore),
        (nn, scalar(Ty::PTR)),
        (nullable, scalar(Ty::PTR)),
        (wide, Pass::Wide { metadata: Ty::I64 }),
        (g.adt(wrapper, &[wide]), Pass::Wide { metadata: Ty::I64 }),
        (g.adt(wrapper, &[receiver]), Pass::Wide { metadata: Ty::PTR }),
        (newtype, Pass::Ref),
        (g.adt(wrapper, &[newtype]), Pass::Ref),
        (g.adt(wrapper, &[aggregate]), Pass::Ref),
        (g.adt(union, &[u]), Pass::Ref),
    ] {
        let Ok(row) = lay(&w, &mut g, &mut ls, ty) else { panic!("expected a layout for {:?}", ty) };
        let Ok(pass) = ls.get(row).rust_pass(g.t.view()) else { panic!("expected a Rust ABI class for {ty:?}") };
        assert_eq!(pass, want, "ground type {ty:?}");
    }
    // Plant the old classification for the erased formatter's argument only. The
    // same pointer bytes now cross as the address of their storage.
    let Ok(row) = lay(&w, &mut g, &mut ls, nn) else { panic!("expected a layout for {:?}", nn) };
    let old = Layout { call_ty: nn, ..*ls.get(row) };
    let Ok(pass) = old.rust_pass(g.t.view()) else { panic!("expected a Rust ABI class for the old layout") };
    assert_eq!(pass, Pass::Ref);
    println!("transparent scalar, nullable pointer, two-word and indirect ABI classes verified");
}

#[cfg(test)]
#[test]
fn niche_single_scalar_enum_over_plain_newtype_matches_underlying_scalar_rust_pass() {
    use self::tests::{F, G, World, lay};
    use crate::abi::Pass;
    use blaze_lir::{Ty, func::Ext};

    let transparent = ReprAttrs { transparent: true, ..ReprAttrs::RUST };
    let mut w = World::default();
    let nz_wrapper = w.strukt(1, &[F::P(0)], transparent);
    let plain_err = w.strukt(1, &[F::P(0)], ReprAttrs::RUST);
    let result = w.def(AdtKind::Enum, 2, &[&[F::P(0)], &[F::P(1)]], ReprAttrs::RUST);

    let mut g = G::new();
    let i32_t = g.n(PNode::Int(IntTy::I32));
    let u32_t = g.n(PNode::Uint(UintTy::U32));
    let unit = g.tuple(&[]);
    let nonzero = &[(1, u128::from(u32::MAX))];
    let Ok(nz_i32_pat) = g.t.pattern(i32_t, i32_t, 32, nonzero) else { panic!("failed to intern nonzero i32 pattern") };
    let Ok(nz_u32_pat) = g.t.pattern(u32_t, u32_t, 32, nonzero) else { panic!("failed to intern nonzero u32 pattern") };
    let non_zero_i32 = g.adt(nz_wrapper, &[nz_i32_pat]);
    let non_zero_u32 = g.adt(nz_wrapper, &[nz_u32_pat]);
    let error_i32 = g.adt(plain_err, &[non_zero_i32]);
    let error_u32 = g.adt(plain_err, &[non_zero_u32]);

    let res_nz_i32 = g.adt(result, &[unit, non_zero_i32]);
    let res_err_i32 = g.adt(result, &[unit, error_i32]);
    let res_err_u32 = g.adt(result, &[unit, error_u32]);

    let mut ls = Layouts::new_in(blaze_own::testing::TestHeap);
    let want = Pass::Scalar { ty: Ty::I32, ext: Ext::None, agg: true };
    for ty in [res_nz_i32, res_err_i32, res_err_u32] {
        let Ok(row) = lay(&w, &mut g, &mut ls, ty) else { panic!("expected a layout for {:?}", ty) };
        let Ok(pass) = ls.get(row).rust_pass(g.t.view()) else { panic!("expected a Rust ABI class for {ty:?}") };
        assert_eq!(pass, want);
    }
    // Control: the plain newtype struct itself stays indirect (`Pass::Ref`).
    let Ok(err_row) = lay(&w, &mut g, &mut ls, error_i32) else { panic!("expected a layout for {:?}", error_i32) };
    let Ok(pass) = ls.get(err_row).rust_pass(g.t.view()) else { panic!("expected a Rust ABI class for the plain newtype") };
    assert_eq!(pass, Pass::Ref);
}

#[cfg(test)]
#[test]
fn repr_soa_plan_and_repr_wire_declaration_order() {
    use self::tests::{F, G, World, lay};
    use blaze_typeck::List;

    let soa_repr = ReprAttrs { soa: true, ..ReprAttrs::RUST };
    let wire_repr = ReprAttrs { wire_version: Some(1), ..ReprAttrs::RUST };
    let mut w = World::default();
    let particle = w.strukt(
        0,
        &[
            F::Leaf(PNode::Uint(UintTy::U8)),
            F::Leaf(PNode::Uint(UintTy::U64)),
            F::Leaf(PNode::Tuple(List::EMPTY)),
            F::Leaf(PNode::Uint(UintTy::U32)),
        ],
        soa_repr,
    );
    let plain = w.strukt(0, &[F::Leaf(PNode::Uint(UintTy::U8)), F::Leaf(PNode::Uint(UintTy::U64))], ReprAttrs::RUST);
    let wire_pkt = w.strukt(0, &[F::Leaf(PNode::Uint(UintTy::U8)), F::Leaf(PNode::Uint(UintTy::U64))], wire_repr);

    let mut g = G::new();
    let particle_ty = g.adt(particle, &[]);
    let plain_ty = g.adt(plain, &[]);
    let wire_ty = g.adt(wire_pkt, &[]);

    let heap = blaze_own::testing::heap();
    let mut ls = Layouts::new_in(blaze_own::testing::TestHeap);
    let mut cols = scratch_vec(CapVec::new(), heap.alloc());
    let plan = with alloc = heap.alloc() {
        let mut cx = LayoutCx { ground: &mut g.t, facts: &w, scratch: heap.alloc() };
        match ls.soa_plan(particle_ty, &mut cx, &mut cols) {
            Ok(plan) => plan,
            Err(err) => panic!("repr(soa) struct must produce SoaPlan: {err:?}"),
        }
    };
    assert_eq!(plan.ty, particle_ty);
    assert_eq!(plan.column_count, 4);
    assert_eq!(plan.row_bytes, 1 + 8 + 4); // ZST omitted, zero inter-field padding!
    assert_eq!(plan.max_align, 3); // 8-byte alignment (log2 = 3)
    assert_eq!(cols.len(), 4);
    assert_eq!((cols[0].field_index, cols[0].elem_size, cols[0].elem_align, cols[0].is_zst), (0, 1, 0, false));
    assert_eq!((cols[1].field_index, cols[1].elem_size, cols[1].elem_align, cols[1].is_zst), (1, 8, 3, false));
    assert_eq!((cols[2].field_index, cols[2].elem_size, cols[2].elem_align, cols[2].is_zst), (2, 0, 0, true));
    assert_eq!((cols[3].field_index, cols[3].elem_size, cols[3].elem_align, cols[3].is_zst), (3, 4, 2, false));

    // Slab offsets for 10 rows: col0 [0..10], col1 aligned to 8 -> [16..96], col2 ZST -> 0, col3 [96..136], total 136.
    let mut offsets = [0u64; 4];
    let total = match SoaPlan::slab_offsets(&cols, 10, &mut offsets) {
        Ok(total) => total,
        Err(err) => panic!("slab offsets: {err:?}"),
    };
    assert_eq!(offsets, [0, 16, 0, 96]);
    assert_eq!(total, 136);

    // Non-`#[repr(soa)]` struct is refused loudly by `soa_plan`.
    let err = with alloc = heap.alloc() {
        let mut cx = LayoutCx { ground: &mut g.t, facts: &w, scratch: heap.alloc() };
        ls.soa_plan(plain_ty, &mut cx, &mut cols)
    };
    assert!(err.is_err(), "non-repr(soa) struct must be refused by soa_plan");
    assert_eq!(cols.len(), 4);

    // `#[repr(wire(v1))]` preserves declaration field order (unlike `repr(Rust)` which reorders).
    let wire_row = match lay(&w, &mut g, &mut ls, wire_ty) {
        Ok(row) => row,
        Err(err) => panic!("wire layout: {err:?}"),
    };
    assert_eq!(ls.field_offset(wire_row, 0), Some(0));
    assert_eq!(ls.field_offset(wire_row, 1), Some(8));
    let rust_row = match lay(&w, &mut g, &mut ls, plain_ty) {
        Ok(row) => row,
        Err(err) => panic!("rust layout: {err:?}"),
    };
    assert_eq!(ls.field_offset(rust_row, 1), Some(0));
    assert_eq!(ls.field_offset(rust_row, 0), Some(8));
}

#[cfg(test)]
#[test]
fn transparent_wrappers_preserve_niche_single_scalar_enum_rust_pass() {
    use self::tests::{F, G, World, lay};
    use crate::abi::Pass;
    use blaze_lir::{Ty, func::Ext};
    use blaze_typeck::List;

    let transparent = ReprAttrs { transparent: true, ..ReprAttrs::RUST };
    let transparent_cell = ReprAttrs { transparent: true, hide_niche: true, ..ReprAttrs::RUST };
    let mut w = World::default();

    // Inner niche-carrying types and wrappers.
    let nz_wrapper = w.strukt(1, &[F::P(0)], transparent);
    let plain_newtype = w.strukt(1, &[F::P(0)], ReprAttrs::RUST);
    let result = w.def(AdtKind::Enum, 2, &[&[F::P(0)], &[F::P(1)]], ReprAttrs::RUST);
    let option = w.option();
    let fieldless_u8 = w.def(AdtKind::Enum, 0, &[&[], &[], &[]], ReprAttrs::RUST);
    let fieldless_i8 = w.def(AdtKind::Enum, 0, &[&[], &[], &[]], ReprAttrs::RUST);
    w.def_mut(fieldless_i8).discrs = vec![Some(-1), Some(0), Some(1)];
    // Niche enum whose untagged variant holds `[ZST, NicheScalar]` (`call_ty` is the enum itself).
    let zst_plus_niche = w.def(
        AdtKind::Enum,
        1,
        &[&[], &[F::Leaf(PNode::Tuple(List::EMPTY)), F::P(0)]],
        ReprAttrs::RUST,
    );

    // Transparent wrappers: ManuallyDrop<T>, nested Outer((), ManuallyDrop<T>),
    // 1-variant transparent enum, and UnsafeCell<T> (transparent + hide_niche).
    let manually_drop = w.strukt(1, &[F::P(0)], transparent);
    let nested_outer = w.strukt(1, &[F::Leaf(PNode::Tuple(List::EMPTY)), F::AdtP(manually_drop, 0)], transparent);
    let single_enum = w.def(AdtKind::Enum, 1, &[&[F::Leaf(PNode::Tuple(List::EMPTY)), F::P(0)]], transparent);
    let unsafe_cell = w.strukt(1, &[F::P(0)], transparent_cell);

    // Negative controls: plain non-transparent struct, #[repr(transparent)] union (MaybeUninit<T>),
    // and multi-field non-transparent union.
    let plain_wrap = w.strukt(1, &[F::P(0)], ReprAttrs::RUST);
    let maybe_uninit = w.def(
        AdtKind::Union,
        1,
        &[&[F::Leaf(PNode::Tuple(List::EMPTY)), F::AdtP(manually_drop, 0)]],
        transparent,
    );
    let multi_union = w.def(AdtKind::Union, 1, &[&[F::P(0), F::Leaf(PNode::Uint(UintTy::U64))]], ReprAttrs::RUST);

    let mut g = G::new();
    let i32_t = g.n(PNode::Int(IntTy::I32));
    let u32_t = g.n(PNode::Uint(UintTy::U32));
    let u64_t = g.n(PNode::Uint(UintTy::U64));
    let unit = g.tuple(&[]);
    let Ok(nz_pat) = g.t.pattern(i32_t, i32_t, 32, &[(1, u128::from(u32::MAX))]) else {
        panic!("failed to intern nonzero i32 pattern")
    };
    let non_zero_i32 = g.adt(nz_wrapper, &[nz_pat]);
    let error_i32 = g.adt(plain_newtype, &[non_zero_i32]);

    let res_err_i32 = g.adt(result, &[unit, error_i32]);
    let fl_u8_ty = g.adt(fieldless_u8, &[]);
    let opt_fieldless_u8 = g.adt(option, &[fl_u8_ty]);
    let fl_i8_ty = g.adt(fieldless_i8, &[]);
    let opt_fieldless_i8 = g.adt(option, &[fl_i8_ty]);
    let zst_niche_i32 = g.adt(zst_plus_niche, &[non_zero_i32]);

    let mut ls = Layouts::new_in(blaze_own::testing::heap().alloc());
    let cases = [
        ("Result<(), PlainNewtype(NonZeroI32)>", res_err_i32, Pass::Scalar { ty: Ty::I32, ext: Ext::None, agg: true }),
        ("Option<FieldlessU8>", opt_fieldless_u8, Pass::Scalar { ty: Ty::I8, ext: Ext::Zext, agg: true }),
        ("Option<FieldlessI8>", opt_fieldless_i8, Pass::Scalar { ty: Ty::I8, ext: Ext::Sext, agg: true }),
        ("ZstPlusNiche<NonZeroI32>", zst_niche_i32, Pass::Scalar { ty: Ty::I32, ext: Ext::None, agg: true }),
    ];

    for (label, inner_enum, want) in cases {
        let md = g.adt(manually_drop, &[inner_enum]);
        let nested = g.adt(nested_outer, &[inner_enum]);
        let one_var = g.adt(single_enum, &[inner_enum]);
        let cell = g.adt(unsafe_cell, &[inner_enum]);
        let Ok(single_arm_list) = g.t.intern_list(&[inner_enum]) else { panic!("failed to intern {:?}", &[inner_enum]) };
        let single_arm_union = g.n(PNode::Union(single_arm_list));

        for (kind, ty) in [
            ("enum", inner_enum),
            ("ManuallyDrop<E>", md),
            ("Outer((), ManuallyDrop<E>)", nested),
            ("SingleVariantEnum<E>", one_var),
            ("UnsafeCell<E>", cell),
            ("PNode::Union([E])", single_arm_union),
        ] {
            let Ok(row) = lay(&w, &mut g, &mut ls, ty) else { panic!("expected a layout for {:?}", ty) };
            let Ok(pass) = ls.get(row).rust_pass(g.t.view()) else { panic!("expected a Rust ABI class for {kind} over {label}") };
            assert_eq!(
                pass,
                want,
                "{kind} over {label} must preserve niche-scalar Rust pass"
            );
        }

        // Negative controls: non-transparent struct, Rust `union` (including #[repr(transparent)]
        // `MaybeUninit<E>`, matching `MaybeUninit<u32>`), and multi-arm structural union stay `Pass::Ref`.
        let plain = g.adt(plain_wrap, &[inner_enum]);
        let mu = g.adt(maybe_uninit, &[inner_enum]);
        let u_adt = g.adt(multi_union, &[inner_enum]);
        let Ok(multi_arm_list) = g.t.intern_list(&[inner_enum, u64_t]) else { panic!("failed to intern {:?}", &[inner_enum, u64_t]) };
        let multi_arm_union = g.n(PNode::Union(multi_arm_list));
        for (kind, ty) in [
            ("Plain(E)", plain),
            ("MaybeUninit<E>", mu),
            ("MultiUnion<E>", u_adt),
            ("PNode::Union([E, u64])", multi_arm_union),
        ] {
            let Ok(row) = lay(&w, &mut g, &mut ls, ty) else { panic!("expected a layout for {:?}", ty) };
            let Ok(pass) = ls.get(row).rust_pass(g.t.view()) else { panic!("expected a Rust ABI class for {kind} over {label}") };
            assert_eq!(
                pass,
                Pass::Ref,
                "{kind} over {label} must stay indirect (Pass::Ref)"
            );
        }
    }

    // Confirm `MaybeUninit<u32>` agrees with `MaybeUninit<E>` (`Pass::Ref`), while
    // `ManuallyDrop<u32>` agrees with `ManuallyDrop<Result<(), Error>>` (`Pass::Scalar(I32)`).
    let mu_u32_ty = g.adt(maybe_uninit, &[u32_t]);
    let Ok(mu_u32) = lay(&w, &mut g, &mut ls, mu_u32_ty) else { panic!("expected a layout for {:?}", mu_u32_ty) };
    let Ok(pass) = ls.get(mu_u32).rust_pass(g.t.view()) else { panic!("expected a Rust ABI class for MaybeUninit<u32>") };
    assert_eq!(pass, Pass::Ref);
    let md_u32_ty = g.adt(manually_drop, &[u32_t]);
    let Ok(md_u32) = lay(&w, &mut g, &mut ls, md_u32_ty) else { panic!("expected a layout for {:?}", md_u32_ty) };
    let Ok(pass) = ls.get(md_u32).rust_pass(g.t.view()) else { panic!("expected a Rust ABI class for ManuallyDrop<u32>") };
    assert_eq!(pass, Pass::Scalar { ty: Ty::I32, ext: Ext::None, agg: true });

    // Multi-word niche enum (`Option<(u64, NonZeroI32)>`) has no single scalar and stays `Pass::Ref`,
    // even inside `ManuallyDrop`.
    let pair_ty = g.tuple(&[u64_t, non_zero_i32]);
    let pair_niche = g.adt(option, &[pair_ty]);
    let md_pair_niche = g.adt(manually_drop, &[pair_niche]);
    for ty in [pair_niche, md_pair_niche] {
        let Ok(row) = lay(&w, &mut g, &mut ls, ty) else { panic!("expected a layout for {:?}", ty) };
        let Ok(pass) = ls.get(row).rust_pass(g.t.view()) else { panic!("expected a Rust ABI class for {ty:?}") };
        assert_eq!(pass, Pass::Ref);
    }
}

/// Why a type has no layout.
#[derive(Debug)]
pub enum Refusal {
    /// A type blaze does not lay out yet, named.
    Unsupported(&'static str),
    /// A type the ground table or a world should not hold.
    Malformed(&'static str),
    /// The type holds itself by value: its size is infinite.
    Recursive,
    /// Past `isize::MAX` bytes.
    TooLarge,
    /// A struct whose last field nests more than `limit` structs by their last fields
    /// (`MOST_UNSIZE_TAILS`): whether its tail may be unsized in place is not decided past
    /// that bound (`ty_may_unsize`), so its field order is not either. A bound, not a form
    /// blaze lacks (rule 18).
    UnsizeTailsPast { limit: u8 },
    /// The world does not know this ADT.
    NoAdt(ItemKey),
    /// The world does not have closure facts for `(owner, ordinal)` yet (its owner fn has not
    /// been checked in a lazy program).
    NoClosure { owner: ItemKey, ordinal: u32 },
    /// The world does not have coroutine facts for `(owner, ordinal)` yet (its owner fn has not
    /// been checked in a lazy program).
    NoCoroutine { owner: ItemKey, ordinal: u32 },
    /// Reading or grounding a checked type was refused.
    Ground(BuildError),
    /// Grounding the type of field `field` (its row in `Adt::fields`, named `name`) of ADT
    /// `adt` was refused: `error` says why (a projection no impl answers, an opaque type).
    FieldGround { adt: ItemKey, field: u32, name: Name, error: BuildError },
    /// A record the layout reads is not made yet (an explicit discriminant's value): nothing
    /// was cached, so asking again once it exists lays the type out afresh.
    Missing(Missing),
    /// An extern type (`extern { type T; }`, `PNode::Foreign`), by its item: it has no size
    /// and no alignment, so nothing lays it out by value (a pointer to it is thin:
    /// `pointee_tail`). Typeck refuses `size_of::<T>()` of one (it is not `Sized`).
    NoSize(ItemKey),
}

impl Refusal {
    pub(crate) fn checked_type(error: blaze_typeck::CheckError) -> Self {
        Self::Ground(BuildError::Erasure(error))
    }
}

/// A fact [`LayoutFacts`] cannot answer yet: the record of `item` is not made (an enum whose
/// explicit discriminant is not evaluated, or an ADT whose head is not made: its `repr`, valid
/// range or discriminants).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Missing {
    pub item: ItemKey,
}

impl Missing {
    /// A head fact's `Missing` (`repr`, `valid_range`: `item` is the ADT) as the refusal of an
    /// unanswered head, the one every driver makes and asks again: [`Refusal::NoAdt`].
    pub fn head(self) -> Refusal {
        Refusal::NoAdt(self.item)
    }
}

/// A type with no layout: the type of the ground table, and why.
#[derive(Debug)]
pub struct LayoutError {
    pub ty: PTy,
    pub why: Refusal,
}

impl fmt::Display for LayoutError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let t = self.ty.0;
        match &self.why {
            Refusal::Unsupported(what) => write!(f, "type {t}: {what} is not laid out yet"),
            Refusal::Malformed(what) => write!(f, "type {t}: a malformed type or definition: {what}"),
            Refusal::Recursive => write!(f, "type {t} holds itself by value (an infinite size)"),
            Refusal::TooLarge => write!(f, "type {t} is larger than `isize::MAX` bytes"),
            Refusal::UnsizeTailsPast { limit } => write!(
                f,
                "type {t}: a struct whose last field nests more than {limit} structs by their last fields: whether its tail may be unsized is not decided past that bound"
            ),
            Refusal::NoAdt(key) => write!(f, "type {t}: the world does not know ADT {:#x}", key.0),
            Refusal::NoClosure { owner, ordinal } => write!(f, "type {t}: closure #{ordinal} needs owner fn {:#x} checked", owner.0),
            Refusal::NoCoroutine { owner, ordinal } => write!(f, "type {t}: coroutine #{ordinal} needs owner fn {:#x} checked", owner.0),
            Refusal::Ground(error) => write!(f, "type {t}: reading or grounding a checked type: {error}"),
            Refusal::FieldGround { adt, field, name, error } => {
                write!(f, "type {t}: field {field} (name {:#x}) of ADT {:#x}: grounding its type: {error}", name.0, adt.0)
            }
            Refusal::Missing(m) => write!(f, "type {t}: the record of item {:#x} (an explicit discriminant) is not made yet", m.item.0),
            Refusal::NoSize(key) => write!(f, "type {t}: the extern type {:#x} has no size or alignment: it is never laid out by value", key.0),
        }
    }
}

impl core::error::Error for LayoutError {}

/// What to store to make a variant: `value` as `scalar` at `offset`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TagWrite {
    pub offset: u64,
    pub scalar: Scalar,
    pub value: u128,
}

const NONE: u32 = u32::MAX;

/// Pointer starts modulo the target word size. Keep a common nonzero offset
/// because an enclosing field's offset can restore alignment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PtrPlacement {
    Absent,
    Offset(u8),
    /// Different residues, or opaque storage with no alignment proof.
    Mixed,
}

impl PtrPlacement {
    fn merge(self, other: Self) -> Self {
        match (self, other) {
            (Self::Absent, p) | (p, Self::Absent) => p,
            (Self::Offset(a), Self::Offset(b)) if a == b => self,
            (Self::Offset(_), Self::Offset(_)) | (Self::Mixed, _) | (_, Self::Mixed) => Self::Mixed,
        }
    }
}

#[derive(Clone, Copy)]
enum LayoutState {
    Vacant,
    Busy,
    Done { id: LayoutId, kind: core::mem::Discriminant<PNode>, ptrs: PtrPlacement },
}

/// The order a struct-like layout places its fields in.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Order {
    Declaration,
    Decreasing,
    Increasing,
}

/// Whether `adt`'s last field (in its unsubstituted definition) can be unsized via a structural
/// `Unsize` coercion (`&S<SizedTail> -> &S<UnsizedTail>`, e.g. `PolymorphicIter<[MaybeUninit<T>; N]>`
/// -> `PolymorphicIter<[MaybeUninit<T>]>`, `ArcInner<T>`, `Mutex<T>`, `UnsafeCell<T>`).
///
/// Rust requires unsizing a struct to preserve the byte offsets of every field preceding the tail,
/// so a potentially-unsized tail field must stay last even when monomorphized with a sized,
/// higher-alignment type (such as `u128` or `[MaybeUninit<(u64, BlobParams)>; 2]`).
fn struct_tail_may_unsize<'a>(adt: &Adt<'a>, facts: &'a dyn LayoutFacts) -> Result<bool, Refusal> {
    if adt.generics == 0 {
        return Ok(false);
    }
    let [variant] = adt.variants else { return Ok(false) };
    let fields = crate::checked_lookup::list(adt.fields, variant.fields)
        .ok_or(Refusal::Malformed("a struct's fields past their column"))?;
    let Some(last) = fields.last() else {
        return Ok(false);
    };
    ty_may_unsize(last.ty, adt.types, facts)
}

/// Most struct tails [`ty_may_unsize`] follows through nested structs before it refuses.
const MOST_UNSIZE_TAILS: u8 = 16;

/// Whether `ty` (of `tys`) may be unsized in place, following the last field of each struct.
/// A type it cannot read, an ADT the world does not know, or a nest past
/// [`MOST_UNSIZE_TAILS`] is refused by name: answering "may unsize" there would pin a tail
/// field last on a guess, a layout that disagrees with any reader that answered.
fn ty_may_unsize<'a>(mut ty: PTy, mut tys: blaze_typeck::PTys<'a>, facts: &'a dyn LayoutFacts) -> Result<bool, Refusal> {
    let mut budget = MOST_UNSIZE_TAILS;
    loop {
        if budget == 0 {
            return Err(Refusal::UnsizeTailsPast { limit: MOST_UNSIZE_TAILS });
        }
        budget -= 1;
        let node = tys.node(ty).map_err(Refusal::checked_type)?;
        match node {
            PNode::Param(_)
            | PNode::Alias { .. }
            | PNode::Slice(_)
            | PNode::Str
            | PNode::Dynamic(_)
            | PNode::Foreign(_) => return Ok(true),
            PNode::Adt(inner_key, inner_args) => {
                let inner = facts.adt(inner_key).ok_or(Refusal::NoAdt(inner_key))?;
                if inner.kind != AdtKind::Struct {
                    return Ok(false);
                }
                let [v] = inner.variants else { return Ok(false) };
                let fields = crate::checked_lookup::list(inner.fields, v.fields)
                    .ok_or(Refusal::Malformed("a struct's fields past their column"))?;
                let Some(last) = fields.last() else {
                    return Ok(false);
                };
                let field = inner.types.node(last.ty).map_err(Refusal::checked_type)?;
                if let PNode::Param(p) = field {
                    let args = tys.list(inner_args).map_err(Refusal::checked_type)?;
                    let pi = usize::try_from(p).map_err(|_| Refusal::TooLarge)?;
                    ty = *args.get(pi).ok_or(Refusal::Malformed("a struct's last field names a parameter past its generic arguments"))?;
                } else {
                    ty = last.ty;
                    tys = inner.types;
                }
            }
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Never
            | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::Ref(..) | PNode::OutRef(_)
            | PNode::Ptr(..) | PNode::Array(..) | PNode::Pat(..) | PNode::FnDef(..) | PNode::FnPtr(..)
            | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Opaque(..)
            | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(_)
            | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_) => return Ok(false),
        }
    }
}

/// A struct-like layout before it is a row.
struct Uni {
    call_ty: Option<PTy>,
    niche_scalar: bool,
    thin_data_ptr: bool,
    fn_ptr: bool,
    first: u32,
    len: u32,
    size: u64,
    align: u8,
    tail: Tail,
    uninhabited: bool,
    niche: Option<Niche>,
    scalar: Option<Scalar>,
    pair: Option<(Scalar, Scalar)>,
}

/// One variant of a `repr(Rust)` enum laid out alone as a struct (`Layouts::enum_`): what
/// choosing between the tagged and niche layouts reads of it.
#[derive(Clone, Copy)]
struct Probe {
    size: u64,
    align: u8,
    niche: Option<Niche>,
    /// A field is uninhabited: its discriminant is never held.
    uninhabited: bool,
    /// Uninhabited with every field a 1-ZST: never built, given neither bytes nor a tag value.
    absent: bool,
    scalar: Option<Scalar>,
    pair: Option<(Scalar, Scalar)>,
    tail: Tail,
    thin_data_ptr: bool,
}

impl Probe {
    fn is_tbi_ptr(self) -> bool {
        // Full-range raw pointers can carry arbitrary top bytes.
        self.size == PTR_BYTES && self.align == PTR_ALIGN && self.tail == Tail::Sized
            && self.thin_data_ptr
            && matches!(self.scalar, Some(Scalar { prim: Prim::Ptr, valid }) if valid.start >= 1 && valid.start <= valid.end)
    }
}

enum PointeeLayout {
    Sized,
    Foreign,
    Wide(Tail),
}

/// The smallest wrapping range holding every one of `values` (each below `2^bits`), rustc's
/// `WrappingRange::smallest_range_containing`: `min..=max` when it spans at most half the
/// values, else the narrowest of it and each wrap-around range `(..=a) | (b..)` between two
/// neighbouring sorted values, `min..=max` first on a tie. No values: `0..=0` (rustc: "we might
/// have no inhabited variants, so pretend there's at least one"). Sorts `values`.
fn smallest_range(values: &mut [u128], bits: u32) -> WrappingRange {
    let m = mask(bits);
    let (Some(&min), Some(&max)) = (values.iter().min(), values.iter().max()) else {
        return WrappingRange { start: 0, end: 0 };
    };
    let obvious = WrappingRange { start: min, end: max };
    if max - min <= 1u128 << (bits - 1) {
        return obvious;
    }
    values.sort_unstable();
    let width = |r: WrappingRange| r.end.wrapping_sub(r.start) & m;
    let mut best = obvious;
    for (&end, &start) in values.iter().zip(values.iter().skip(1)) {
        if start != end {
            let r = WrappingRange { start, end };
            if width(r) < width(best) {
                best = r;
            }
        }
    }
    best
}

/// Exact bit placement of a field inside a bit-packed struct (`#[repr(packed)]` / `#[repr(wire)]`
/// carrying arbitrary bit-width integer fields).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BitFieldSpan {
    /// Bit offset from the start of the enclosing struct (LSB-first).
    pub bit_offset: u32,
    /// Exact logical bit width (`1..=127`).
    pub bit_width: u16,
    /// `true` for two's-complement signed (`i<N>`), `false` for unsigned (`u<N>`) or `bool`.
    pub signed: bool,
}

/// The layouts of one program's ground types, made on demand.
pub struct Layouts<A: Allocator + Clone> {
    rows: CapVec<Layout>,
    /// By ground type: its state and original node category (sparse, never
    /// `O(max_ty_index)`, so per-function `Layouts` over a large shared ground table stays tiny).
    by_ty: crate::instance::PtyMap<LayoutState, A>,
    offsets: CapVec<u64>,
    /// Sparse bit-level spans keyed by `self.offsets` slot (`first + field`) for bit-packed structs.
    bit_fields: CapVec<(u32, BitFieldSpan)>,
    variant_rows: CapVec<LayoutId>,
    discrs: CapVec<i128>,
    /// (a struct row's `Fields::Struct::first`, the row of its last field): every struct or
    /// tuple whose last field is itself a struct ending in a trait object, read by `dyn_chain`.
    dyn_inner: CapVec<(u32, LayoutId)>,
    /// Preserve malformed input from the legacy constructor until the first layout query.
    target: Result<TargetLayout, u8>,
    arch: LayoutArch,
    alloc: A,
    /// A planted bug for the control test (layout/niche_table.rs): every `repr(Rust)` enum of
    /// two or more present variants takes the tagged layout, never the niche one.
    #[cfg(test)]
    pub(crate) niche_off: bool,
}

impl<A: Allocator + Clone> Drop for Layouts<A> {
    fn drop(&mut self) {
        let erased = Erased::new(&self.alloc);
        with alloc = erased.handle() {
            self.rows.clear_and_free();
            self.offsets.clear_and_free();
            self.bit_fields.clear_and_free();
            self.variant_rows.clear_and_free();
            self.discrs.clear_and_free();
            self.dyn_inner.clear_and_free();
        }
    }
}

/// Lengths of all append-only columns used by variant layout and its probes.
#[derive(Clone, Copy, PartialEq, Eq)]
struct LayoutMark {
    rows: usize,
    offsets: usize,
    bit_fields: usize,
    variant_rows: usize,
    discrs: usize,
    dyn_inner: usize,
}

// The exclusive end must fit too, since layout readers slice by first..first+len.
fn column_span(first: usize, len: usize) -> Result<(u32, u32), Refusal> {
    let first = u32::try_from(first).map_err(|_| Refusal::TooLarge)?;
    let len = u32::try_from(len).map_err(|_| Refusal::TooLarge)?;
    first.checked_add(len).ok_or(Refusal::TooLarge)?;
    Ok((first, len))
}

fn align_up(at: u64, align: u8) -> Result<u64, Refusal> {
    let a = 1u64.checked_shl(u32::from(align)).filter(|&a| a <= MAX_SIZE).ok_or(Refusal::TooLarge)?;
    at.checked_add(a - 1).map(|v| v & !(a - 1)).filter(|&v| v <= MAX_SIZE).ok_or(Refusal::TooLarge)
}

fn int_prim_for(i: IntTy, ptr_bytes: u8) -> Prim {
    let bytes = match i {
        IntTy::I8 => 1,
        IntTy::I16 => 2,
        IntTy::I32 => 4,
        IntTy::I64 => 8,
        IntTy::Isize => ptr_bytes,
        IntTy::I128 => 16,
        IntTy::Bits(_) => i.storage_bytes(ptr_bytes * 8),
    };
    Prim::Int { bytes, signed: true }
}

fn uint_prim_for(u: UintTy, ptr_bytes: u8) -> Prim {
    let bytes = match u {
        UintTy::U8 => 1,
        UintTy::U16 => 2,
        UintTy::U32 => 4,
        UintTy::U64 => 8,
        UintTy::Usize => ptr_bytes,
        UintTy::U128 => 16,
        UintTy::Bits(_) => u.storage_bytes(ptr_bytes * 8),
    };
    Prim::Int { bytes, signed: false }
}

fn float_prim(f: FloatTy) -> Prim {
    match f {
        FloatTy::F16 => Prim::F16,
        FloatTy::F32 => Prim::F32,
        FloatTy::F64 => Prim::F64,
        FloatTy::F128 => Prim::F128,
    }
}

fn int_valid_range(i: IntTy, ptr_bytes: u8) -> Option<WrappingRange> {
    let IntTy::Bits(w) = i else { return None };
    let width = u32::from(w.get());
    let storage_bits = u32::from(i.storage_bits(ptr_bytes * 8));
    let m = mask(storage_bits);
    let max = (1u128 << (width - 1)) - 1;
    let min = !max & m;
    Some(WrappingRange { start: min, end: max })
}

fn uint_valid_range(u: UintTy) -> Option<WrappingRange> {
    let UintTy::Bits(w) = u else { return None };
    Some(WrappingRange { start: 0, end: mask(u32::from(w.get())) })
}

/// The smallest integer holding `min..=max`: signed when `min` is negative.
fn fit_int(min: i128, max: i128) -> Prim {
    let signed = min < 0;
    for bytes in [1u8, 2, 4, 8] {
        let bits = u32::from(bytes) * 8;
        let fits = if signed {
            min >= -(1i128 << (bits - 1)) && max < (1i128 << (bits - 1))
        } else {
            max < (1i128 << bits)
        };
        if fits {
            return Prim::Int { bytes, signed };
        }
    }
    Prim::Int { bytes: 16, signed }
}

/// Check the declared width before rounding up to storage bytes.
fn fits(repr: IntRepr, ptr_bits: u8, v: i128) -> bool {
    match repr {
        IntRepr::Signed(i) => {
            let max = i128::from_le_bytes(mask(u32::from(i.bit_width(ptr_bits)) - 1).to_le_bytes());
            v >= !max && v <= max
        }
        IntRepr::Unsigned(u) => u128::from_le_bytes(v.to_le_bytes()) <= mask(u32::from(u.bit_width(ptr_bits))),
    }
}

/// The better of two niches: more invalid values, then the lower offset.
fn better(a: Option<Niche>, b: Option<Niche>, ptr_bytes: u8) -> Option<Niche> {
    match (a, b) {
        (Some(x), Some(y)) => {
            let left = x.available(ptr_bytes);
            let right = y.available(ptr_bytes);
            if right > left || (right == left && y.offset < x.offset) {
                Some(y)
            } else {
                Some(x)
            }
        }
        (x, None) => x,
        (None, y) => y,
    }
}

impl<A: Allocator + Copy> Layouts<A> {
    pub fn new_in(alloc: A) -> Layouts<A> {
        Layouts::with_target_layout_in(TargetLayout::new(PtrBytes::B8), alloc)
    }

    /// Creates an architecture-neutral layout table for a validated compilation target.
    pub fn with_target_layout_in(target: TargetLayout, alloc: A) -> Layouts<A> {
        Self::from_target(Ok(target), LayoutArch::Other, alloc)
    }

    /// Creates a layout table with the given target pointer width in bytes (e.g. `4` for
    /// `wasm32-wasip1`, `8` for 64-bit targets). Other widths cause [`Self::of`] to refuse.
    pub fn with_ptr_bytes_in(ptr_bytes: u8, alloc: A) -> Layouts<A> {
        Layouts::with_target_in(ptr_bytes, LayoutArch::Other, alloc)
    }

    pub fn with_target_in(ptr_bytes: u8, arch: LayoutArch, alloc: A) -> Layouts<A> {
        Self::from_target(PtrBytes::from_bytes(ptr_bytes).map(TargetLayout::new).ok_or(ptr_bytes), arch, alloc)
    }

    fn from_target(target: Result<TargetLayout, u8>, arch: LayoutArch, alloc: A) -> Layouts<A> {
        Layouts {
            rows: CapVec::new(),
            by_ty: crate::instance::PtyMap::new_in(alloc),
            offsets: CapVec::new(),
            bit_fields: CapVec::new(),
            variant_rows: CapVec::new(),
            discrs: CapVec::new(),
            dyn_inner: CapVec::new(),
            target,
            arch,
            alloc,
            #[cfg(test)]
            niche_off: false,
        }
    }
}

impl<A: Allocator + Clone> Layouts<A> {
    /// Target pointer width in bytes (`4` for 32-bit targets, `8` for 64-bit targets).
    pub fn ptr_bytes(&self) -> u8 {
        match self.target {
            Ok(target) => target.ptr_bytes.bytes(),
            Err(bytes) => bytes,
        }
    }

    /// Returns `None` for unsupported widths supplied to a raw constructor.
    pub fn layout_target(&self) -> Option<TargetLayout> {
        match self.target {
            Ok(target) => Some(target),
            Err(_) => None,
        }
    }

    fn checked_target(&self) -> Result<TargetLayout, Refusal> {
        self.target.map_err(|_| Refusal::Malformed("invalid target pointer width"))
    }

    /// The validated width, if the raw constructor received a supported target.
    pub fn ptr_bytes_typed(&self) -> Option<PtrBytes> {
        self.layout_target().map(|target| target.ptr_bytes)
    }

    pub fn arch(&self) -> LayoutArch {
        self.arch
    }

    pub fn tbi_top_byte(&self) -> bool {
        self.arch.supports_tbi_top_byte(self.ptr_bytes())
    }

    /// The allocator the table's columns are in.
    pub fn alloc(&self) -> A {
        self.alloc.clone()
    }

    /// An out-of-range ID yields an uninhabited, unsized sentinel rejected by
    /// `Layout::rust_pass`. Fallible queries use `try_get` to report a missing row.
    pub fn get(&self, id: LayoutId) -> &Layout {
        self.try_get(id).unwrap_or(&Layout::INVALID)
    }

    pub(crate) fn try_get(&self, id: LayoutId) -> Option<&Layout> {
        let Ok(index) = usize::try_from(id.0) else { return None };
        self.rows.get(index)
    }

    /// The offset of field `field` (by declaration index) of a struct, tuple, union, wide
    /// pointer or variant row.
    #[inline]
    #[blaze::max_complexity(O(1))]
    pub fn field_offset(&self, id: LayoutId, field: u32) -> Option<u64> {
        match self.try_get(id)?.fields {
            Fields::Struct { first, len } if field < len => {
                let Ok(slot) = usize::try_from(first.checked_add(field)?) else { return None };
                self.offsets.get(slot).copied()
            }
            Fields::Union { count } if field < count => Some(0),
            Fields::Array { stride, count, .. } if u64::from(field) < count => stride.checked_mul(u64::from(field)),
            Fields::Primitive | Fields::Struct { .. } | Fields::Union { .. } | Fields::Array { .. } => None,
        }
    }

    /// Exact bit placement of field `field` inside a bit-packed struct (`None` in O(1) when no
    /// bit-packed fields exist in this table; O(log B) binary search over bit-packed field slots
    /// otherwise).
    #[inline]
    pub fn field_bit_layout(&self, id: LayoutId, field: u32) -> Option<BitFieldSpan> {
        if self.bit_fields.is_empty() {
            return None;
        }
        let Fields::Struct { first, len } = self.try_get(id)?.fields else {
            return None;
        };
        if field >= len {
            return None;
        }
        let slot = first.checked_add(field)?;
        // `bit_fields` is appended in strictly increasing `slot` order (`bit_packed_struct`).
        let Ok(idx) = self.bit_fields.binary_search_by_key(&slot, |&(k, _)| k) else { return None };
        self.bit_fields.get(idx).map(|entry| entry.1)
    }

    /// Variant `v` of an enum with a tag: its fields at their offsets in the enum. An enum of
    /// one present variant answers for that variant with its own row.
    pub fn variant(&self, id: LayoutId, v: u32) -> Option<LayoutId> {
        match self.try_get(id)?.variants {
            Variants::Multiple { first, count, .. } if v < count => {
                let Ok(slot) = usize::try_from(first.checked_add(v)?) else { return None };
                self.variant_rows.get(slot).copied()
            }
            Variants::Single { index } if index == v => Some(id),
            Variants::Single { .. } | Variants::Multiple { .. } => None,
        }
    }

    pub fn is_tbi_top_byte(&self, id: LayoutId) -> bool {
        self.try_get(id).map_or(false, |l| matches!(l.variants, Variants::Multiple { encoding: TagEncoding::TbiTopByte, .. }))
    }

    pub fn is_tbi_ptr_variant(&self, id: LayoutId, variant: u32) -> bool {
        self.is_tbi_top_byte(id) && self.variant(id, variant).and_then(|v| self.try_get(v)).map_or(false, |l| l.thin_data_ptr)
    }

    /// The discriminant of variant `v`, carrying raw bits for `repr(u128)`.
    pub fn discriminant(&self, id: LayoutId, v: u32) -> Option<i128> {
        let (first, len) = self.try_get(id)?.discrs;
        if v >= len { return None; }
        self.discrs.get(crate::u32_to_usize(first.checked_add(v)?)).copied()
    }

    /// What to store to make variant `v`; `None` when nothing is stored (one variant, or the
    /// niche encoding's untagged variant, whose own fields hold valid values there).
    pub fn tag_write(&self, id: LayoutId, v: u32) -> Option<TagWrite> {
        let l = self.try_get(id)?;
        let Variants::Multiple { tag, tag_offset, encoding, count, .. } = l.variants else { return None };
        let m = mask(tag.prim.bits_for(self.ptr_bytes())?);
        let value = match encoding {
            TagEncoding::Direct => u128::from_le_bytes(self.discriminant(id, v)?.to_le_bytes()) & m,
            TagEncoding::Niche { untagged, first, last, start } => {
                if v == untagged || v < first || v > last {
                    return None;
                }
                start.wrapping_add(u128::from(v - first)) & m
            }
            TagEncoding::TbiTopByte => {
                if v >= count {
                    return None;
                }
                let value = u128::from(v);
                return Some(if self.is_tbi_ptr_variant(id, v) {
                    TagWrite { offset: 7, scalar: Scalar::full(Prim::Int { bytes: 1, signed: false }), value }
                } else {
                    TagWrite { offset: 0, scalar: Scalar::full(TBI_WORD), value: value << TBI_TAG_SHIFT }
                });
            }
        };
        Some(TagWrite { offset: tag_offset, scalar: tag, value })
    }

    /// Where the tag is read: its offset and scalar.
    pub fn read_tag(&self, id: LayoutId) -> Option<(u64, Scalar)> {
        match self.try_get(id)?.variants {
            Variants::Multiple { tag, tag_offset, .. } => Some((tag_offset, tag)),
            Variants::Single { .. } => None,
        }
    }

    /// The variant whose tag reads `bits`; `None` for a direct tag no variant has (UB to hold).
    pub fn variant_of_tag(&self, id: LayoutId, bits: u128) -> Option<u32> {
        let l = self.try_get(id)?;
        match l.variants {
            Variants::Single { index } => Some(index),
            Variants::Multiple { tag, encoding, count, .. } => {
                let width = tag.prim.bits_for(self.ptr_bytes())?;
                let m = mask(width);
                match encoding {
                    TagEncoding::Direct => {
                        // Only inhabited variants constrain the Rust tag width. Truncating
                        // an absent variant's discriminant can alias a live variant.
                        let value = if matches!(tag.prim, Prim::Int { signed: true, .. }) {
                            sign_extend(bits, width)
                        } else {
                            i128::from_le_bytes((bits & m).to_le_bytes())
                        };
                        (0..count).find(|&v| self.discriminant(id, v) == Some(value))
                    }
                    TagEncoding::Niche { untagged, first, last, start } => {
                        let rel = bits.wrapping_sub(start) & m;
                        if rel > u128::from(last.checked_sub(first)?) {
                            return Some(untagged);
                        }
                        let Ok(delta) = u32::try_from(rel) else { return None };
                        first.checked_add(delta)
                    }
                    TagEncoding::TbiTopByte => {
                        let Ok(index) = u32::try_from((bits >> TBI_TAG_SHIFT) & 0xff) else { return None };
                        (index < count).then_some(index)
                    }
                }
            }
        }
    }

    /// The size of a value of layout `id` whose metadata (an unsized tail's length) is `len`.
    /// `None` for a trait object: its size is its vtable's word 1, read at run time. A slice or
    /// `str` tail: rustc's `size_and_align_of_dst`, `round_up(tail_at + len * stride, align)`,
    /// where `tail_at` is the row's unrounded `size` (`univariant`) and `align` already holds
    /// the element's alignment.
    pub fn size_of_val(&self, id: LayoutId, len: u64) -> Option<u64> {
        let l = self.try_get(id)?;
        match l.tail {
            Tail::Sized => Some(l.size),
            Tail::Slice { stride } => {
                let target = self.layout_target()?;
                if len > target.max_usize() {
                    return None;
                }
                let tail_at = l.size;
                let end = stride.checked_mul(len)?.checked_add(tail_at)?;
                let Ok(size) = align_up(end, l.align) else { return None };
                (size <= target.max_size()).then_some(size)
            }
            Tail::Dyn => None,
        }
    }

    /// What of a trait object or a struct ending in one (`ArcInner<dyn Tr>`) is static: the
    /// tail's offset before it is rounded up to the vtable's alignment, and the alignment of
    /// the sized prefix. `None` for a row that does not end in a trait object. A bare `dyn Tr`
    /// is the empty prefix (offset 0, alignment 1). Its run-time size and alignment are
    /// `dyn_tail::size_and_align`.
    pub fn dyn_prefix(&self, id: LayoutId) -> Option<DynPrefix> {
        let l = self.try_get(id)?;
        if l.tail != Tail::Dyn {
            return None;
        }
        let tail_at = match l.fields {
            Fields::Struct { len: 0, .. } => 0,
            Fields::Struct { first, len } => *self.offsets.get(crate::u32_to_usize(first + len - 1))?,
            Fields::Primitive | Fields::Union { .. } | Fields::Array { .. } => return None,
        };
        Some(DynPrefix { tail_at, align: l.align })
    }

    /// Every level of a layout ending in a trait object ([`DynChain`]): this row's
    /// [`Self::dyn_prefix`], then its last field's when that is itself a struct ending in one
    /// (`dyn_inner`), and so on. `None` for a row that does not end in a trait object.
    pub fn dyn_chain(&self, id: LayoutId) -> Option<DynChain> {
        let first = self.dyn_prefix(id)?;
        let mut chain = DynChain { levels: [first; DYN_DEPTH], depth: 1 };
        let mut at = id;
        loop {
            let Fields::Struct { first, len: 1.. } = self.try_get(at)?.fields else { break };
            let Some(&(_, inner)) = self.dyn_inner.iter().rev().find(|(f, _)| *f == first) else { break };
            let level = chain.levels.get_mut(usize::from(chain.depth))?;
            *level = self.dyn_prefix(inner)?;
            chain.depth += 1;
            at = inner;
        }
        Some(chain)
    }

    /// How many levels `dyn_chain` gives for row `id` (0 when it does not end in `dyn`), for
    /// `univariant`'s depth check before a new level is recorded.
    fn dyn_depth(&self, id: LayoutId) -> usize {
        self.dyn_chain(id).map_or(0, |c| usize::from(c.depth))
    }

    fn done(&self, t: PTy) -> Option<LayoutId> {
        match self.by_ty.get(t) {
            Some(LayoutState::Vacant | LayoutState::Busy) | None => None,
            Some(LayoutState::Done { id, .. }) => Some(id),
        }
    }

    /// Includes pointers nested in by-value fields, even when the aggregate has no scalar ABI.
    pub(crate) fn ptr_placement(&self, ty: PTy) -> Result<PtrPlacement, LayoutError> {
        let Some(LayoutState::Done { ptrs, .. }) = self.by_ty.get(ty) else {
            return Err(LayoutError { ty, why: Refusal::Malformed("pointer query before layout") });
        };
        Ok(ptrs)
    }

    /// Fold the children's cached placements after final field reordering and
    /// niche shifts. The layout stack visits each type once, even in a shared DAG.
    fn placed_ptrs(
        &self, id: LayoutId, node: PNode, parts: &[PTy], has_ptrs: bool, facts: &dyn LayoutFacts,
    ) -> Result<PtrPlacement, Refusal> {
        let row = self.get(id);
        if row.is_zst() {
            return Ok(PtrPlacement::Absent);
        }
        if matches!(node, PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) | PNode::FnPtr(..)) {
            return Ok(PtrPlacement::Offset(0));
        }
        if matches!(node, PNode::Coroutine { .. }) {
            return Ok(PtrPlacement::Mixed);
        }
        if !has_ptrs {
            return Ok(PtrPlacement::Absent);
        }
        let child = |ty| self.ptr_placement(ty).map_err(|e| e.why);
        if let PNode::Pat(base, _) = node {
            return child(base);
        }
        let word = u64::from(row.ptr_bytes);
        if let Fields::Array { elem, stride, count } = row.fields {
            // Two consecutive elements suffice to distinguish equal residues.
            if (count > 1 || row.tail != Tail::Sized) && stride % word != 0 {
                return Ok(PtrPlacement::Mixed);
            }
            return child(self.get(elem).ty);
        }
        let adt = if let PNode::Adt(key, _) = node {
            Some(facts.adt(key).ok_or(Refusal::NoAdt(key))?)
        } else {
            None
        };
        let indices = match row.variants {
            Variants::Single { index } => index..=index,
            Variants::Multiple { count, .. } => 0..=count.checked_sub(1).ok_or(Refusal::Malformed("no variant rows"))?,
        };
        let mut ptrs = PtrPlacement::Absent;
        for index in indices {
            let variant = self.variant(id, index).ok_or(Refusal::Malformed("missing pointer placement variant"))?;
            let v = crate::u32_to_usize(index);
            let fields = if let Some(def) = &adt {
                if def.kind == AdtKind::Union {
                    parts
                } else {
                    let case = def.variants.get(v).ok_or(Refusal::Malformed("a variant past its column"))?;
                    crate::checked_lookup::list(parts, case.fields).ok_or(Refusal::Malformed("variant fields past their column"))?
                }
            } else if matches!(node, PNode::Union(_)) {
                core::slice::from_ref(parts.get(v).ok_or(Refusal::Malformed("a union variant past its parts"))?)
            } else {
                parts
            };
            for (i, &ty) in fields.iter().enumerate() {
                let mut placement = child(ty)?;
                if let PtrPlacement::Offset(inner) = placement {
                    let field = u32::try_from(i).map_err(|_| Refusal::TooLarge)?;
                    let offset = self.field_offset(variant, field).ok_or(Refusal::Malformed("missing pointer field offset"))?;
                    let residue = (offset % word + u64::from(inner)) % word;
                    placement = PtrPlacement::Offset(u8::try_from(residue).map_err(|_| Refusal::TooLarge)?);
                }
                ptrs = ptrs.merge(placement);
            }
        }
        Ok(ptrs)
    }

    /// Ground indices are table-local. A pattern or niche can change the valid
    /// range, so check integer widths against the original call row.
    pub(crate) fn matches_call_type(&self, layout: &Layout, node: PNode) -> bool {
        let Some(LayoutState::Done { id, kind, .. }) = self.by_ty.get(layout.call_ty) else { return false };
        if kind != core::mem::discriminant(&node) {
            return false;
        }
        let scalar = |prim| layout.scalar.map_or(false, |s| s.prim == prim) && layout.pair.is_none();
        let integer = |prim: Prim, valid: Option<WrappingRange>| {
            scalar(prim) && self.get(id).scalar == Some(Scalar {
                prim, valid: valid.unwrap_or(WrappingRange::full(prim.bits())),
            })
        };
        match node {
            PNode::Int(i) => integer(int_prim_for(i, self.ptr_bytes()), int_valid_range(i, self.ptr_bytes())),
            PNode::Uint(u) => integer(uint_prim_for(u, self.ptr_bytes()), uint_valid_range(u)),
            PNode::Float(f) => scalar(float_prim(f)),
            PNode::Bool => scalar(Prim::Int { bytes: 1, signed: false }),
            PNode::Char => scalar(Prim::Int { bytes: 4, signed: false }),
            PNode::FnPtr(..) => layout.fn_ptr && !layout.thin_data_ptr && scalar(Prim::Ptr),
            PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) => {
                !layout.fn_ptr && (scalar(Prim::Ptr) || (!layout.thin_data_ptr && layout.scalar.is_none()
                    && layout.pair.map_or(false, |(data, _)| data.prim == Prim::Ptr)))
            }
            // Aggregates can contain a single pointer without using its call ABI.
            PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::Array(..)
            | PNode::Slice(_) | PNode::Pat(..) | PNode::Closure { .. } | PNode::Coroutine { .. }
            | PNode::Adt(..) | PNode::Str | PNode::Never | PNode::FnDef(..) | PNode::Dynamic(_)
            | PNode::Foreign(_) => true,
            PNode::Future(..) | PNode::Param(_) | PNode::Alias { .. } | PNode::Opaque(..)
            | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(_)
            | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_) => false,
        }
    }

    fn push(&mut self, l: Layout) -> Result<LayoutId, Refusal> {
        let target = self.checked_target()?;
        if l.size > target.max_size() || u32::from(l.align) >= target.ptr_bits() - 1 {
            return Err(Refusal::TooLarge);
        }
        let id = u32::try_from(self.rows.len()).map_err(|_| Refusal::TooLarge)?;
        if id == NONE { return Err(Refusal::TooLarge); }
        let erased = Erased::new(&self.alloc);
        with alloc = erased.handle() { self.rows.push(l); }
        Ok(LayoutId(id))
    }

    /// Append directly to the variant column. The enclosing discriminant walk
    /// rolls back both columns if a later variant fails.
    fn push_variant(&mut self, row: Layout) -> Result<(), Refusal> {
        let id = self.push(row)?;
        let erased = Erased::new(&self.alloc);
        with alloc = erased.handle() { self.variant_rows.push(id); }
        Ok(())
    }

    /// The layout of ground type `ty`, the types it holds by value first, by a work stack.
    pub fn of(&mut self, ty: PTy, cx: &mut LayoutCx<'_, '_>) -> Result<LayoutId, LayoutError> {
        self.checked_target().map_err(|why| LayoutError { ty, why })?;
        if let Some(id) = self.done(ty) {
            return Ok(id);
        }
        let mut todo = with alloc = cx.scratch {
            let mut todo = guard(CapVec::<(PTy, Option<(usize, usize)>)>::new(), cx.scratch);
            todo.0.push((ty, None));
            todo
        };
        let walked = self.of_stack(&mut todo.0, cx);
        if walked.is_err() {
            // A refusal caches nothing: the types still on the stack are marked busy, and a
            // later `of` must lay them out afresh (a missing record may be made by then).
            for &(t, _) in todo.0.iter() {
                if matches!(self.by_ty.get(t), Some(LayoutState::Busy)) {
                    self.by_ty.set(t, LayoutState::Vacant);
                }
            }
        }
        walked?;
        self.done(ty).ok_or(LayoutError { ty, why: Refusal::Malformed("a layout that was not made") })
    }

    /// `of`'s work stack: lays out the top of `todo` until it is empty, or stops at a refusal
    /// with the types being laid out still on it.
    fn of_stack(&mut self, todo: &mut CapVec<(PTy, Option<(usize, usize, bool)>)>, cx: &mut LayoutCx<'_, '_>) -> Result<(), LayoutError> {
        let mut parts = guard(CapVec::<PTy>::new(), cx.scratch);
        while let Some(frame) = todo.last_mut() {
            let (t, cursor) = *frame;
            let err = |why| LayoutError { ty: t, why };
            // Each active type owns a contiguous suffix until it descends. Save
            // its next edge so a wide ADT grounds each field exactly once.
            let (first, mut next, mut has_ptrs) = match cursor {
                Some(range) => range,
                None => {
                    self.by_ty.set(t, LayoutState::Busy);
                    let first = parts.0.len();
                    let scratch = cx.scratch;
                    self.parts(t, cx, |p| with alloc = scratch { parts.0.push(p) }).map_err(err)?;
                    (first, first, false)
                }
            };
            while let Some(&p) = parts.0.get(next) {
                let Some(LayoutState::Done { ptrs, .. }) = self.by_ty.get(p) else { break };
                has_ptrs |= ptrs != PtrPlacement::Absent;
                next += 1;
            }
            if let Some(&p) = parts.0.get(next) {
                if matches!(self.by_ty.get(p), Some(LayoutState::Busy)) {
                    return Err(err(Refusal::Recursive));
                }
                // Resume on this child to pick up its pointer information once it is laid out.
                frame.1 = Some((first, next, has_ptrs));
                with alloc = cx.scratch {
                    todo.push((p, None));
                }
                continue;
            }
            let fields = parts.0.get(first..).ok_or_else(|| err(Refusal::Malformed("layout parts past the work stack")))?;
            let node = cx.ground.view().node(t).map_err(|e| err(Refusal::checked_type(e)))?;
            // Completed children precede the mark. Publish this type only after
            // both its checked layout and its pointer placement succeed.
            let mark = self.mark();
            let (id, ptrs) = self.compute(t, node, cx, fields)
                .and_then(|id| self.placed_ptrs(id, node, fields, has_ptrs, cx.facts).map(|ptrs| (id, ptrs)))
                .map_err(|why| {
                    self.rollback(mark);
                    err(why)
                })?;
            parts.0.truncate(first);
            self.by_ty.set(t, LayoutState::Done { id, kind: core::mem::discriminant(&node), ptrs });
            todo.pop();
        }
        Ok(())
    }

    /// Whether `ty` has interior mutability: it is not `Freeze` (core/src/marker.rs: `unsafe
    /// auto trait Freeze`, `impl<T: PointeeSized> !Freeze for UnsafeCell<T>`), decided
    /// structurally over what it holds BY VALUE: an `UnsafeCell` (or `UnsafePinned`: the ADTs
    /// whose repr hides their fields' niches, [`ReprAttrs::hide_niche`]) anywhere among its
    /// fields, its variants' fields, its elements, its closure's environment. A reference or
    /// pointer is `Freeze` whatever it points at (its pointee is another allocation), and so is
    /// `PhantomData` (it holds nothing). The Reference, "Static items": a static of such a type
    /// is written in place, so it is never placed in read-only memory.
    ///
    /// A coroutine is answered by its upvars alone (its saved locals are not parts here):
    /// TO BUILD when a static holds one.
    pub fn interior_mut(&mut self, ty: PTy, cx: &mut LayoutCx<'_, '_>) -> Result<bool, LayoutError> {
        let scratch = cx.scratch;
        let mut todo = guard(CapVec::<PTy>::new(), scratch);
        let mut seen: crate::instance::PtyMap<(), Alloc<'_>> = crate::instance::PtyMap::new_in(scratch);
        with alloc = scratch {
            todo.0.push(ty);
        }
        while let Some(t) = todo.0.pop() {
            if seen.get(t).is_some() {
                continue;
            }
            if seen.len() >= MAX_INTERIOR_MUT_TYPES {
                return Err(LayoutError { ty, why: Refusal::TooLarge });
            }
            seen.set(t, ());
            let node = cx.ground.view().node(t).map_err(|e| LayoutError { ty: t, why: Refusal::checked_type(e) })?;
            if let PNode::Adt(key, _) = node {
                if cx.facts.repr(key).map_err(|m| LayoutError { ty: t, why: m.head() })?.hide_niche {
                    return Ok(true);
                }
            }
            self.parts(t, cx, |p| with alloc = scratch { todo.0.push(p) }).map_err(|why| LayoutError { ty: t, why })?;
        }
        Ok(false)
    }

    /// The types `ty` holds by value, appended to `out`, each laid out: a struct's, tuple's or
    /// union's fields by declaration index, an array's or slice's element once, an enum's
    /// variants' fields one variant after another; nothing for a primitive.
    pub fn field_types(
        &mut self, ty: PTy, cx: &mut LayoutCx<'_, '_>, out: &mut CapVec<PTy>,
    ) -> Result<(), LayoutError> using alloc: Alloc<'_> {
        let from = out.len();
        self.parts(ty, cx, |p| with alloc = alloc { out.push(p) }).map_err(|why| LayoutError { ty, why })?;
        for &field in out.iter().skip(from) {
            self.of(field, cx)?;
        }
        Ok(())
    }

    /// Computes the Structure-of-Arrays columnar plan for a concrete sized `#[repr(soa)]` struct
    /// `ty`, appending one [`SoaColumn`] per declaration-order field into `columns_out` and
    /// returning the [`SoaPlan`] summary.
    ///
    /// Refuses non-ADT types, non-struct ADTs (enums/unions), unsized structs, and structs
    /// without `#[repr(soa)]` loudly with [`LayoutError`].
    pub fn soa_plan(
        &mut self,
        ty: PTy,
        cx: &mut LayoutCx<'_, '_>,
        columns_out: &mut CapVec<SoaColumn>,
    ) -> Result<SoaPlan, LayoutError> using alloc: Alloc<'_> {
        let layout_id = self.of(ty, cx)?;
        if self.get(layout_id).tail != Tail::Sized {
            return Err(LayoutError {
                ty,
                why: Refusal::Unsupported("an unsized `#[repr(soa)]` struct"),
            });
        }
        let node = cx
            .ground
            .view()
            .node(ty)
            .map_err(|e| LayoutError { ty, why: Refusal::checked_type(e) })?;
        let PNode::Adt(key, _) = node else {
            return Err(LayoutError {
                ty,
                why: Refusal::Unsupported("`soa_plan` on a non-ADT type"),
            });
        };
        let adt = cx.facts.adt(key).ok_or(LayoutError { ty, why: Refusal::NoAdt(key) })?;
        if adt.kind != AdtKind::Struct {
            return Err(LayoutError {
                ty,
                why: Refusal::Unsupported("`#[repr(soa)]` on an enum or union (only structs supported)"),
            });
        }
        let attrs = cx.facts.repr(key).map_err(|m| LayoutError { ty, why: m.head() })?;
        if !attrs.soa {
            return Err(LayoutError {
                ty,
                why: Refusal::Unsupported("`soa_plan` on a struct without `#[repr(soa)]`"),
            });
        }

        let scratch = cx.scratch;
        let mut field_tys = guard(CapVec::new(), scratch);
        self.parts(ty, cx, |p| with alloc = scratch { field_tys.0.push(p) }).map_err(|why| LayoutError { ty, why })?;

        let mut row_bytes = 0u64;
        let max_size = self.checked_target().map_err(|why| LayoutError { ty, why })?.max_size();
        let mut max_align = 0u8;
        for (idx, &fty) in field_tys.0.iter().enumerate() {
            let flay_id = self.of(fty, cx)?;
            let flay = *self.get(flay_id);
            if flay.tail != Tail::Sized {
                return Err(LayoutError {
                    ty,
                    why: Refusal::Unsupported("an unsized field inside `#[repr(soa)]`"),
                });
            }
            let field_index = u32::try_from(idx)
                .map_err(|_| LayoutError { ty, why: Refusal::TooLarge })?;
            let is_zst = flay.is_zst();
            if !is_zst {
                row_bytes = row_bytes
                    .checked_add(flay.size)
                    .filter(|&s| s <= max_size)
                    .ok_or(LayoutError { ty, why: Refusal::TooLarge })?;
            }
            max_align = max_align.max(flay.align);
            columns_out.push(SoaColumn {
                field_index,
                ty: fty,
                elem_size: flay.size,
                elem_align: flay.align,
                is_zst,
            });
        }
        let column_count = u32::try_from(field_tys.0.len())
            .map_err(|_| LayoutError { ty, why: Refusal::TooLarge })?;
        Ok(SoaPlan { ty, column_count, row_bytes, max_align })
    }

    /// The types `t` holds by value, whose layouts its own needs: in declaration order, an
    /// enum's variants one after another.
    fn parts(&mut self, t: PTy, cx: &mut LayoutCx<'_, '_>, mut out: impl FnMut(PTy)) -> Result<(), Refusal> {
        let view = cx.ground.view();
        let node = view.node(t).map_err(Refusal::checked_type)?;
        match node {
            PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) => {
                for &p in view.list(l).map_err(Refusal::checked_type)? {
                    out(p);
                }
            }
            PNode::Array(e, _) | PNode::Slice(e) | PNode::Pat(e, _) => out(e),
            // A closure (codegen.md, "Closures and the Fn traits"): a struct of one field, its
            // environment, a fact of its identity grounded at the owner's arguments.
            PNode::Closure { owner, ordinal, args: l } => {
                let facts = cx.facts;
                let c = facts.closure(owner, ordinal).ok_or(Refusal::NoClosure { owner, ordinal })?;
                let args = view.list(l).map_err(Refusal::checked_type)?;
                let args = with alloc = cx.scratch {
                    crate::guarded::guard(blaze_own::cap::Vec::from_slice(args), cx.scratch)
                };
                out(ground(c.types, c.env, args.0.as_slice(), cx.ground, cx.scratch, facts).map_err(Refusal::Ground)?);
            }
            // A coroutine's state (coroutine.rs): its upvars' tuple first, a fact of its
            // identity grounded at the owner's arguments; the rest is the pass's (`compute`).
            PNode::Coroutine { .. } => {
                let facts = cx.facts;
                let of = crate::coroutine_of(view, t).ok_or(Refusal::Malformed("a coroutine node `coroutine_of` does not read"))?;
                let c = facts.coroutine(of.owner, of.ordinal).ok_or(Refusal::NoCoroutine { owner: of.owner, ordinal: of.ordinal })?;
                let args = view.list(of.owner_args).map_err(Refusal::checked_type)?;
                let args = with alloc = cx.scratch {
                    crate::guarded::guard(blaze_own::cap::Vec::from_slice(args), cx.scratch)
                };
                out(ground(c.types, c.env, args.0.as_slice(), cx.ground, cx.scratch, facts).map_err(Refusal::Ground)?);
            }
            PNode::Adt(key, l) => {
                let facts = cx.facts;
                let adt = facts.adt(key).ok_or(Refusal::NoAdt(key))?;
                let args = view.list(l).map_err(Refusal::checked_type)?;
                let args = with alloc = cx.scratch {
                    guard(CapVec::from_slice(args), cx.scratch)
                };
                if crate::u32_to_usize(adt.generics) != args.0.len() {
                    return Err(Refusal::Malformed("an ADT type whose argument count is not its generic count"));
                }
                for (i, f) in adt.fields.iter().enumerate() {
                    let field = u32::try_from(i).map_err(|_| Refusal::TooLarge)?;
                    let named = |error| Refusal::FieldGround { adt: key, field, name: f.name, error };
                    out(ground(adt.types, f.ty, &args.0, cx.ground, cx.scratch, cx.facts).map_err(named)?);
                }
            }
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str
            | PNode::Never | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) | PNode::FnDef(..)
            | PNode::FnPtr(..) | PNode::Future(..) | PNode::Param(_) | PNode::Alias { .. } | PNode::Opaque(..)
            | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(_) | PNode::Dynamic(_)
            | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_) => {}
        }
        Ok(())
    }

    fn compute(&mut self, t: PTy, node: PNode, cx: &mut LayoutCx<'_, '_>, parts: &[PTy]) -> Result<LayoutId, Refusal> {
        let target = self.checked_target()?;
        let width = target.ptr_bytes;
        let ptr_bytes_u8 = width.bytes();
        let prim = |p: Prim, valid: Option<WrappingRange>| {
            let scalar = Scalar { prim: p, valid: valid.unwrap_or(WrappingRange::full(p.bits())) };
            Layout {
                ty: t,
                call_ty: t,
                ptr_bytes: ptr_bytes_u8,
                size: p.size(),
                align: p.align(),
                tail: Tail::Sized,
                uninhabited: false,
                niche_scalar: false,
                thin_data_ptr: false,
                fn_ptr: false,
                scalar: Some(scalar),
                pair: None,
                fields: Fields::Primitive,
                variants: Variants::Single { index: 0 },
                niche: Niche::of(0, scalar, ptr_bytes_u8),
                discrs: (0, 0),
            }
        };
        let zst = |uninhabited| Layout {
            ty: t,
            call_ty: t,
            ptr_bytes: ptr_bytes_u8,
            size: 0,
            align: 0,
            tail: Tail::Sized,
            uninhabited,
            niche_scalar: false,
            thin_data_ptr: false,
            fn_ptr: false,
            scalar: None,
            pair: None,
            fields: Fields::Struct { first: 0, len: 0 },
            variants: Variants::Single { index: 0 },
            niche: None,
            discrs: (0, 0),
        };
        let ptr_bytes = width.bytes_u64();
        let ptr_bits = width.bits();
        let ptr_align = u8::try_from(ptr_bytes_u8.trailing_zeros()).map_err(|_| Refusal::TooLarge)?;
        let nonnull = Some(WrappingRange { start: 1, end: mask(ptr_bits) });
        let thin_ptr = |valid: WrappingRange, thin_data_ptr| {
            let scalar = Scalar { prim: Prim::Ptr, valid };
            Layout {
                ty: t,
                call_ty: t,
                ptr_bytes: ptr_bytes_u8,
                size: ptr_bytes,
                align: ptr_align,
                tail: Tail::Sized,
                uninhabited: false,
                niche_scalar: false,
                thin_data_ptr,
                fn_ptr: matches!(node, PNode::FnPtr(..)),
                scalar: Some(scalar),
                pair: None,
                fields: Fields::Primitive,
                variants: Variants::Single { index: 0 },
                niche: Niche::of(0, scalar, ptr_bytes_u8),
                discrs: (0, 0),
            }
        };
        let layout = match node {
            PNode::Bool => prim(Prim::Int { bytes: 1, signed: false }, Some(WrappingRange { start: 0, end: 1 })),
            PNode::Char => prim(Prim::Int { bytes: 4, signed: false }, Some(WrappingRange { start: 0, end: 0x10FFFF })),
            PNode::Int(i) => prim(int_prim_for(i, ptr_bytes_u8), int_valid_range(i, ptr_bytes_u8)),
            PNode::Uint(u) => prim(uint_prim_for(u, ptr_bytes_u8), uint_valid_range(u)),
            PNode::Float(f) => prim(float_prim(f), None),
            PNode::Never => zst(true),
            PNode::FnDef(..) => zst(false),
            PNode::Future(..) => {
                return Err(Refusal::Unsupported(
                    "an async block's future named by its expression in a ground type (only its identity, `PNode::Coroutine`, crosses a body: coroutine.rs)",
                ));
            }
            PNode::FnPtr(..) => thin_ptr(nonnull.unwrap_or(WrappingRange::full(ptr_bits)), false),
            // Only a concrete range contributes a niche (`Option<NonZero<u32>>` is 4 bytes).
            PNode::Pat(base_ty, l) => {
                let base = *self.get(parts.first().and_then(|&part| self.done(part)).ok_or(Refusal::Malformed("a pattern type's base not laid out"))?);
                let view = cx.ground.view();
                // Structural digests identify members but convey no scalar validity bounds.
                if view.const_set_parts(t).is_some() {
                    return self.push(Layout { ty: t, ..base });
                }
                let values = view.list(l).map_err(Refusal::checked_type)?;
                // Match typeck's decode_len_refined_idx. The u32 names a symbolic
                // length, so its bits say nothing about the index's valid values.
                if let [symbol] = values {
                    let PNode::ConstValue { ty, bits } = view.node(*symbol).map_err(Refusal::checked_type)? else {
                        return Err(Refusal::Malformed("a symbolic index bound without a constant length ID"));
                    };
                    let index = view.node(base_ty).map_err(Refusal::checked_type)?;
                    if !matches!(index, PNode::Int(_) | PNode::Uint(_))
                        || matches!(index, PNode::Int(IntTy::Bits(_)) | PNode::Uint(UintTy::Bits(_)))
                        || !matches!(view.node(ty).map_err(Refusal::checked_type)?, PNode::Uint(UintTy::U32))
                        || u32::try_from(bits).is_err()
                    {
                        return Err(Refusal::Malformed("a symbolic index requires an integer base and a u32 length ID"));
                    }
                    return self.push(Layout { ty: t, ..base });
                }
                if values.is_empty() || values.len() % 2 != 0 || values.len() > 2 * blaze_typeck::MAX_PATTERN_RANGES {
                    return Err(Refusal::Malformed("a pattern type without a bounded list of range pairs"));
                }
                let base_node = view.node(base_ty).map_err(Refusal::checked_type)?;
                let disjoint = values.len() > 2;
                let logical_width = if let PNode::Int(IntTy::Bits(w)) | PNode::Uint(UintTy::Bits(w)) = base_node {
                    Some(u32::from(w.get()))
                } else {
                    None
                };
                // The range replaces the base's (rustc's `layout_of_uncached` for `ty::Pat`), so
                // `char is '\u{1}'..` (core's `NonZeroCharInner`) is `1..=0x10FFFF`. Its ends are
                // kept to the scalar's width (a signed bound may arrive sign-extended).
                // Only narrow when the storage range stays within the base's valid values.
                let narrowed = |s: Scalar, pair: &[PTy]| -> Result<Scalar, Refusal> {
                    let [start, end] = pair else {
                        return Err(Refusal::Malformed("an unpaired pattern range bound"));
                    };
                    let bits = s.prim.bits_for(ptr_bytes_u8).ok_or(Refusal::Malformed("invalid target pointer width"))?;
                    let m = mask(bits);
                    let width = logical_width.unwrap_or(bits);
                    let bound_mask = mask(width);
                    let bound = |v: PTy| {
                        let PNode::ConstValue { ty, bits } = view.node(v).map_err(Refusal::checked_type)? else {
                            return Err(Refusal::Malformed("a pattern type's range end that is not a value"));
                        };
                        let bits = if matches!(base_node, PNode::Int(_)) && bits > bound_mask {
                            if sign_extend(bits, width) != i128::from_le_bytes(bits.to_le_bytes()) {
                                return Err(Refusal::Malformed("a signed pattern bound with invalid sign extension"));
                            }
                            bits & bound_mask
                        } else {
                            bits
                        };
                        // Typeck encodes `!null` as a range of usize addresses.
                        let valid_type = if matches!(base_node, PNode::Ptr(..) | PNode::Ref(..) | PNode::OutRef(_)) {
                            matches!(view.node(ty).map_err(Refusal::checked_type)?, PNode::Uint(UintTy::Usize))
                        } else {
                            ty == base_ty
                        };
                        if !valid_type || bits > bound_mask {
                            return Err(Refusal::Malformed("a pattern bound that does not fit its base"));
                        }
                        if matches!(base_node, PNode::Char) {
                            // Keep the full endpoint for Unicode scalar validation.
                            return Ok(bits);
                        }
                        // Constants use logical bits, but scalar validity uses storage bits.
                        if let PNode::Int(IntTy::Bits(w)) = base_node {
                            return Ok(u128::from_le_bytes(sign_extend(bits, u32::from(w.get())).to_le_bytes()) & m);
                        }
                        Ok(bits & m)
                    };
                    let r = WrappingRange { start: bound(*start)?, end: bound(*end)? };
                    if matches!(base_node, PNode::Char) && !r.is_char_range() {
                        return Err(Refusal::Malformed("a char range without ordered Unicode scalar endpoints"));
                    }
                    let rel = |v: u128| v.wrapping_sub(s.valid.start) & m;
                    if s.valid.invalid(bits) != 0 && (rel(r.start) > rel(r.end) || rel(r.end) > rel(s.valid.end)) {
                        // Both endpoints fit the logical width. A canonical run can cross
                        // the storage gap, so only the base niche is safe to advertise.
                        if logical_width.is_some() {
                            return Ok(s);
                        }
                        return Err(Refusal::Malformed("a pattern type whose range reaches outside its base's valid values"));
                    }
                    Ok(Scalar { prim: s.prim, valid: r })
                };
                if disjoint {
                    if !matches!(base_node, PNode::Int(_) | PNode::Uint(_) | PNode::Char) {
                        return Err(Refusal::Unsupported("disjoint ranges require an integer or char base"));
                    }
                    let scalar = base.scalar.ok_or(Refusal::Malformed("a disjoint pattern base without a scalar layout"))?;
                    for pair in values.chunks_exact(2) {
                        let _ = narrowed(scalar, pair)?;
                    }
                    // One WrappingRange cannot describe the union. Keep only the base's niches.
                    return self.push(Layout { ty: t, ..base });
                }
                match (base.scalar, base.pair) {
                    (Some(s), _) => {
                        let scalar = narrowed(s, values)?;
                        // Core's `NonNull` uses the non-null pattern over its raw pointer.
                        let thin_data_ptr = base.thin_data_ptr && scalar.valid.start == 1 && scalar.valid.end == mask(ptr_bits);
                        Layout { ty: t, thin_data_ptr, scalar: Some(scalar), niche: Niche::of(0, scalar, ptr_bytes_u8), ..base }
                    }
                    (None, Some((addr, len))) => {
                        let addr = narrowed(addr, values)?;
                        Layout { ty: t, pair: Some((addr, len)), niche: Niche::of(0, addr, ptr_bytes_u8), ..base }
                    }
                    (None, None) => return Err(Refusal::Unsupported("a pattern type over a base that is not a scalar")),
                }
            }
            PNode::Ref(_, p) | PNode::OutRef(p) | PNode::Ptr(_, p) => {
                let is_ref = matches!(node, PNode::Ref(..) | PNode::OutRef(_));
                let addr = Scalar { prim: Prim::Ptr, valid: if is_ref { nonnull.unwrap_or(WrappingRange::full(ptr_bits)) } else { WrappingRange::full(ptr_bits) } };
                let pointee = self.pointee_layout(p, cx)?;
                if let PointeeLayout::Wide(tail) = pointee {
                    // The metadata: a length, or a trait object's vtable address (codegen.md,
                    // "Trait objects"); the niche stays in the data word, as a thin pointer's.
                    let len = match tail {
                        Tail::Dyn => Scalar { prim: Prim::Ptr, valid: WrappingRange::full(ptr_bits) },
                        Tail::Slice { .. } | Tail::Sized => Scalar::full(Prim::Int { bytes: ptr_bytes_u8, signed: false }),
                    };
                    let (first, _) = column_span(self.offsets.len(), 2)?;
                    let erased = Erased::new(&self.alloc);
                    with alloc = erased.handle() { self.offsets.extend_from_slice(&[0, ptr_bytes]); }
                    Layout {
                        ty: t,
                        call_ty: t,
                        ptr_bytes: ptr_bytes_u8,
                        size: 2 * ptr_bytes,
                        align: ptr_align,
                        tail: Tail::Sized,
                        uninhabited: false,
                        niche_scalar: false,
                        thin_data_ptr: false,
                        fn_ptr: false,
                        scalar: None,
                        pair: Some((addr, len)),
                        fields: Fields::Struct { first, len: 2 },
                        variants: Variants::Single { index: 0 },
                        niche: Niche::of(0, addr, ptr_bytes_u8),
                        discrs: (0, 0),
                    }
                } else {
                    thin_ptr(addr.valid, matches!(pointee, PointeeLayout::Sized))
                }
            }
            PNode::Str | PNode::Slice(_) => {
                let (stride, align, elem) = if let PNode::Slice(_) = node {
                    let e = parts.first().and_then(|&part| self.done(part)).ok_or(Refusal::Malformed("an element not laid out"))?;
                    let el = self.get(e);
                    if el.tail != Tail::Sized {
                        return Err(Refusal::Malformed("a slice of an unsized element"));
                    }
                    (el.size, el.align, e)
                } else {
                    (1, 0, LayoutId(NONE))
                };
                Layout {
                    ty: t,
                    call_ty: t,
                    ptr_bytes: ptr_bytes_u8,
                    size: 0,
                    align,
                    tail: Tail::Slice { stride },
                    uninhabited: false,
                    niche_scalar: false,
                    thin_data_ptr: false,
                    fn_ptr: false,
                    scalar: None,
                    pair: None,
                    fields: Fields::Array { elem, stride, count: 0 },
                    variants: Variants::Single { index: 0 },
                    niche: None,
                    discrs: (0, 0),
                }
            }
            PNode::Array(_, n) => {
                let n = cx.ground.view().value_u64(n).ok_or(Refusal::Malformed("an array length that is not a value"))?;
                if n > target.max_usize() {
                    return Err(Refusal::Malformed("an array length larger than target `usize::MAX`"));
                }
                let e = parts.first().and_then(|&part| self.done(part)).ok_or(Refusal::Malformed("an element not laid out"))?;
                let el = *self.get(e);
                if el.tail != Tail::Sized {
                    return Err(Refusal::Malformed("an array of an unsized element"));
                }
                let size = el.size.checked_mul(n).filter(|&s| s <= target.max_size()).ok_or(Refusal::TooLarge)?;
                Layout {
                    ty: t,
                    call_ty: t,
                    ptr_bytes: ptr_bytes_u8,
                    size,
                    align: el.align,
                    tail: Tail::Sized,
                    uninhabited: n > 0 && el.uninhabited,
                    niche_scalar: false,
                    thin_data_ptr: false,
                    fn_ptr: false,
                    scalar: None,
                    pair: None,
                    fields: Fields::Array { elem: e, stride: el.size, count: n },
                    variants: Variants::Single { index: 0 },
                    niche: if n > 0 { el.niche } else { None },
                    discrs: (0, 0),
                }
            }
            PNode::Tuple(_) | PNode::Record(..) | PNode::Closure { .. } => {
                let mut u = self.univariant(parts, Order::Decreasing, ReprAttrs::RUST, 0, 0, false, cx.scratch)?;
                u.thin_data_ptr &= !matches!(node, PNode::Closure { .. });
                self.struct_row(t, u)
            }
            PNode::Union(_) => {
                for &p in parts {
                    let lid = self.done(p).ok_or(Refusal::Malformed("a union member not laid out"))?;
                    if self.get(lid).tail != Tail::Sized {
                        return Err(Refusal::Malformed("a union of an unsized member"));
                    }
                }
                return self.with_discriminants(parts.len(), |v| Ok(i128::from(v)), |layouts, discrs| {
                    if parts.is_empty() {
                        let mut l = layouts.zst_row(t, true);
                        l.discrs = discrs;
                        return layouts.push(l);
                    }
                    if let [only] = parts {
                        let inner = *layouts.get(layouts.done(*only).ok_or(Refusal::Malformed("a union member not laid out"))?);
                        let u = layouts.univariant(parts, Order::Decreasing, ReprAttrs::RUST, 0, 0, false, cx.scratch)?;
                        let mut row = layouts.struct_row(t, u);
                        row.call_ty = inner.call_ty;
                        row.niche_scalar = inner.niche_scalar;
                        row.thin_data_ptr = false;
                        row.variants = Variants::Single { index: 0 };
                        row.discrs = discrs;
                        return layouts.push(row);
                    }
                    let fields_of = |v: usize| {
                        v.checked_add(1)
                            .and_then(|end| parts.get(v..end))
                            .ok_or(Refusal::Malformed("a union variant past its parts"))
                    };
                    layouts.repr_rust_variants(t, parts.len(), ReprAttrs::RUST, &fields_of, discrs, false, cx.scratch)
                });
            }
            PNode::Adt(key, _) => return self.adt(t, key, cx, parts),
            // A coroutine's state (coroutine.rs): a struct of one field, its upvars' tuple at
            // offset 0, in the size and alignment the pass gave the instance's built body. No
            // scalar form: the bytes past the upvars are the pass's. Its niche is the tag's
            // invalid values (coroutine_niche.rs), when the world answers the tag's range.
            PNode::Coroutine { .. } => {
                let view = cx.ground.view();
                let of = crate::coroutine_of(view, t).ok_or(Refusal::Malformed("a coroutine node `coroutine_of` does not read"))?;
                let args = view.list(of.owner_args).map_err(Refusal::checked_type)?;
                let state = match cx.facts.coroutine_state(of.owner, of.ordinal, args, view) {
                    Err(missing) => return Err(Refusal::Missing(missing)),
                    Ok(None) => return Err(Refusal::Unsupported("a coroutine whose state the world did not answer")),
                    Ok(Some(state)) => state,
                };
                let u = self.univariant(parts, Order::Decreasing, ReprAttrs::RUST, 0, 0, false, cx.scratch)?;
                if u64::from(state.size) < u.size || state.align < u.align || u64::from(state.tag_offset) < u.size {
                    return Err(Refusal::Malformed("a coroutine's state smaller than its upvars"));
                }
                let mut row = self.struct_row(t, u);
                let size = u64::from(state.size);
                let tag = crate::coroutine_niche::tag_prim(state.tag_ty)
                    .map_err(|refused| Refusal::Malformed(refused.what()))?;
                if align_up(size, state.align)? != size || state.align < tag.align()
                    || u64::from(state.tag_offset) % tag.size() != 0 || u64::from(state.tag_offset) + tag.size() > size
                {
                    return Err(Refusal::Malformed("a misaligned coroutine state or out-of-bounds tag"));
                }
                row.size = size;
                row.align = state.align;
                row.scalar = None;
                row.pair = None;
                row.niche = match cx.facts.coroutine_niche(of.owner, of.ordinal, args, view) {
                    Err(missing) => return Err(Refusal::Missing(missing)),
                    Ok(None) => None,
                    Ok(Some(n)) => match crate::coroutine_niche::state_row_niche(n, state) {
                        Ok(niche) => niche,
                        Err(refused) => return Err(Refusal::Malformed(refused.what())),
                    },
                };
                row
            }
            // codegen.md "Trait objects": unsized, its size and alignment the vtable's words 1
            // and 2; no field is visible through it.
            PNode::Dynamic(_) => Layout {
                ty: t,
                call_ty: t,
                ptr_bytes: ptr_bytes_u8,
                size: 0,
                align: 0,
                tail: Tail::Dyn,
                uninhabited: false,
                niche_scalar: false,
                thin_data_ptr: false,
                fn_ptr: false,
                scalar: None,
                pair: None,
                fields: Fields::Struct { first: u32::try_from(self.offsets.len()).map_err(|_| Refusal::TooLarge)?, len: 0 },
                variants: Variants::Single { index: 0 },
                niche: None,
                discrs: (0, 0),
            },
            PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_) => {
                return Err(Refusal::Malformed("a trait object's predicate row as a type"));
            }
            PNode::Foreign(key) => return Err(Refusal::NoSize(key)),
            PNode::Param(_) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error => {
                return Err(Refusal::Malformed("a type with no ground form"));
            }
            PNode::ConstValue { .. } | PNode::ConstParam(_) => {
                return Err(Refusal::Malformed("a const generic argument where a type is laid out"));
            }
        };
        self.push(layout)
    }

    fn struct_row(&self, t: PTy, u: Uni) -> Layout {
        Layout {
            ty: t,
            call_ty: u.call_ty.unwrap_or(t),
            ptr_bytes: self.ptr_bytes(),
            size: u.size,
            align: u.align,
            tail: u.tail,
            uninhabited: u.uninhabited,
            niche_scalar: u.niche_scalar,
            thin_data_ptr: u.thin_data_ptr,
            fn_ptr: u.fn_ptr,
            scalar: u.scalar,
            pair: u.pair,
            fields: Fields::Struct { first: u.first, len: u.len },
            variants: Variants::Single { index: 0 },
            niche: u.niche,
            discrs: (0, 0),
        }
    }

    /// Whether a pointer to `p` is wide, and with which metadata: its pointee is a slice or
    /// `str` (a length) or a trait object (a vtable), or ends in one.
    /// Only the kind is read: a slice's stride here is a placeholder, its row has the real one.
    fn pointee_layout(&mut self, mut p: PTy, cx: &mut LayoutCx<'_, '_>) -> Result<PointeeLayout, Refusal> {
        // Each step grounds the last field of a struct into `cx.ground`, which can grow `cx.ground`
        // beyond its initial length (e.g. a small const-eval table starting with only a few types
        // while walking a deep struct chain like `crossbeam_epoch::Local`). Track visited `PTy`s
        // up to a generous depth bound so valid chains succeed regardless of initial table size
        // while malformed recursive tails are still rejected immediately.
        let mut seen: crate::instance::PtyMap<(), Alloc<'_>> = crate::instance::PtyMap::new_in(cx.scratch);
        for _ in 0..MAX_TAIL_DEPTH {
            if seen.get(p).is_some() {
                return Err(Refusal::Malformed("a pointee tail that does not end"));
            }
            seen.set(p, ());
            let view = cx.ground.view();
            match view.node(p).map_err(Refusal::checked_type)? {
                PNode::Str => return Ok(PointeeLayout::Wide(Tail::Slice { stride: 1 })),
                PNode::Slice(_) => return Ok(PointeeLayout::Wide(Tail::Slice { stride: 0 })),
                PNode::Dynamic(_) => return Ok(PointeeLayout::Wide(Tail::Dyn)),
                PNode::Foreign(_) => return Ok(PointeeLayout::Foreign),
                PNode::Tuple(l) | PNode::Record(_, l) => match view.list(l).map_err(Refusal::checked_type)?.last() {
                    Some(&last) => p = last,
                    None => return Ok(PointeeLayout::Sized),
                },
                PNode::Adt(key, l) => {
                    let facts = cx.facts;
                    let adt = facts.adt(key).ok_or(Refusal::NoAdt(key))?;
                    if adt.kind != AdtKind::Struct {
                        return Ok(PointeeLayout::Sized);
                    }
                    let [variant] = adt.variants else { return Err(Refusal::Malformed("a struct without exactly one variant")) };
                    let fields = crate::checked_lookup::list(adt.fields, variant.fields)
                        .ok_or(Refusal::Malformed("a struct's fields past their column"))?;
                    let args = view.list(l).map_err(Refusal::checked_type)?;
                    if args.len() != crate::u32_to_usize(adt.generics) {
                        return Err(Refusal::Malformed("an ADT type whose argument count is not its generic count"));
                    }
                    let Some(last) = fields.last() else { return Ok(PointeeLayout::Sized) };
                    let args = with alloc = cx.scratch {
                        guard(CapVec::from_slice(args), cx.scratch)
                    };
                    let field = variant.fields.start + (variant.fields.len - 1);
                    let named = |error| Refusal::FieldGround { adt: key, field, name: last.name, error };
                    p = ground(adt.types, last.ty, &args.0, cx.ground, cx.scratch, cx.facts).map_err(named)?;
                }
                PNode::Param(_) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error => {
                    return Err(Refusal::Malformed("a pointee with no ground form"));
                }
                PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Never
                | PNode::Union(_) | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Array(..)
                | PNode::Pat(..) | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. }
                | PNode::Future(..) | PNode::Coroutine { .. } | PNode::ConstValue { .. } | PNode::ConstParam(_)
                | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_) => return Ok(PointeeLayout::Sized),
            }
        }
        Err(Refusal::Malformed("a pointee tail that does not end"))
    }

    /// Fields `parts` (by declaration) placed in `order` from offset `start`, the alignment at
    /// least `min_align`, with `attrs`' packing and alignment. A sized result's size is rounded
    /// up to the alignment; an unsized one's is its tail's offset, unrounded.
    fn univariant(&mut self, parts: &[PTy], order: Order, attrs: ReprAttrs, start: u64, min_align: u8, fix_last: bool, scratch: Alloc<'_>) -> Result<Uni, Refusal> {
        let (first, len) = column_span(self.offsets.len(), parts.len())?;
        let mut place = with alloc = scratch { scratch_vec(CapVec::with_capacity(parts.len()), scratch) };
        for (i, &p) in (0..len).zip(parts) {
            let id = self.done(p).ok_or(Refusal::Malformed("a field not laid out"))?;
            if self.get(id).tail != Tail::Sized && i + 1 != len {
                return Err(Refusal::Malformed("an unsized field that is not the last"));
            }
            with alloc = scratch { place.push((i, id)); }
        }
        let field_align = |l: &Layout| match attrs.packed {
            Some(pack) => l.align.min(pack),
            None => l.align,
        };
        // Preserve a potentially unsized tail's position across structural unsizing.
        let sortable = match place.last() {
            Some(&(_, last)) if fix_last || self.get(last).tail != Tail::Sized => place.len() - 1,
            Some(_) | None => place.len(),
        };
        let prefix = place.get_mut(..sortable).ok_or(Refusal::Malformed("a sortable prefix past the fields"))?;
        let order = if attrs.c || attrs.packed.is_some() || attrs.wire_version.is_some() {
            Order::Declaration
        } else {
            order
        };
        match order {
            Order::Declaration => {}
            Order::Decreasing => prefix.sort_by_key(|&(_, id)| core::cmp::Reverse(field_align(self.get(id)))),
            Order::Increasing => prefix.sort_by_key(|&(_, id)| field_align(self.get(id))),
        }
        let erased = Erased::new(&self.alloc);
        with alloc = erased.handle() { self.offsets.resize(crate::u32_to_usize(first + len), 0); }
        let mut at = start;
        let max_size = self.checked_target()?.max_size();
        let mut align = min_align;
        let mut niche = None;
        let mut uninhabited = false;
        let mut tail = Tail::Sized;
        for &(i, id) in place.iter() {
            let l = *self.get(id);
            if l.tail == Tail::Dyn {
                // `struct S { a: u8, t: dyn Tr }` (`ArcInner<dyn Tr>`): the trait object's offset
                // is the prefix's end rounded up to the vtable's alignment, a run-time value
                // (`dyn_tail`). Its row here is that end unrounded: `dyn`'s own alignment is 1
                // and its size 0, so the plain placement below puts it there.
                if !matches!(l.fields, Fields::Struct { len: 0, .. }) {
                    // `struct Outer { a: u8, inner: S<dyn Tr> }`: `inner`'s own offset depends
                    // on the vtable's alignment too (`align_of_val(inner)`, the larger of `S`'s
                    // and the vtable's): its row here is placed at `S`'s static alignment, and
                    // the run-time rounding of each level is `dyn_chain`'s (crate::dyn_tail).
                    if self.dyn_depth(id) + 1 > DYN_DEPTH {
                        return Err(Refusal::Unsupported("a trait object (`dyn`) at the end of more than eight nested structs"));
                    }
                    let erased = Erased::new(&self.alloc);
                    with alloc = erased.handle() { self.dyn_inner.push((first, id)); }
                }
                if attrs.packed.is_some() {
                    // The Reference, `[layout.repr.alignment.packed-fields]`: the vtable's
                    // alignment would be capped by the packing, which `dyn_tail` does not read.
                    return Err(Refusal::Unsupported("a `repr(packed)` struct ending in a trait object (`dyn`)"));
                }
            }
            let a = field_align(&l);
            let off = align_up(at, a)?;
            *self.offsets.get_mut(crate::u32_to_usize(first + i)).ok_or(Refusal::Malformed("a field offset past its column"))? = off;
            at = off.checked_add(l.size).filter(|&s| s <= max_size).ok_or(Refusal::TooLarge)?;
            align = align.max(a);
            uninhabited |= l.uninhabited;
            if l.tail != Tail::Sized {
                tail = l.tail;
            }
            niche = better(niche, l.niche.map(|n| Niche { offset: n.offset + off, scalar: n.scalar }), self.ptr_bytes());
        }
        if let Some(pack) = attrs.packed {
            align = align.min(pack);
        }
        if let Some(raise) = attrs.align {
            align = align.max(raise);
        }
        // An unsized layout's `size` is where its tail starts (`Layout::size`), never rounded:
        // rustc's `size_and_align_of_dst` rounds `tail_at + len * stride` once, so rounding the
        // prefix here first would answer 24, not 16, for `{ u64, u8, [u8] }` of length 3. The
        // tail's own row has size 0, so `at` is its offset, or, for a struct ending in an unsized
        // struct, that struct's offset plus its own tail's start.
        let size = if tail == Tail::Sized {
            align_up(at, align)?
        } else {
            // Validate the exponent even though the unsized prefix must stay unrounded.
            align_up(0, align)?;
            at
        };
        // A newtype (one field of the whole size at offset 0, the rest zero-sized) carries its
        // field's scalar or pair.
        let mut scalar = None;
        let mut pair = None;
        let mut thin_data_ptr = false;
        let mut fn_ptr = false;
        let mut big = place.iter().filter(|&&(_, id)| !self.get(id).is_zst());
        if let (Some(&(only, id)), None) = (big.next(), big.next()) {
            let l = self.get(id);
            let offset = self.offsets.get(crate::u32_to_usize(first + only)).ok_or(Refusal::Malformed("a field offset past its column"))?;
            if *offset == 0 && l.size == size && l.tail == Tail::Sized {
                scalar = l.scalar;
                pair = l.pair;
                thin_data_ptr = l.thin_data_ptr;
                fn_ptr = l.fn_ptr;
            }
        }
        Ok(Uni { call_ty: None, niche_scalar: false, thin_data_ptr, fn_ptr, first, len, size, align, tail, uninhabited, niche, scalar, pair })
    }

    fn adt(&mut self, t: PTy, key: ItemKey, cx: &mut LayoutCx<'_, '_>, parts: &[PTy]) -> Result<LayoutId, Refusal> {
        let facts = cx.facts;
        let adt = facts.adt(key).ok_or(Refusal::NoAdt(key))?;
        let attrs = facts.repr(key).map_err(Missing::head)?;
        // A vector (layout/simd.rs): its array at the target's short-vector alignment.
        if attrs.simd {
            return self.simd(t, &adt, attrs, cx, parts);
        }
        match adt.kind {
            AdtKind::Struct => {
                let [variant] = adt.variants else { return Err(Refusal::Malformed("a struct without exactly one variant")) };
                let fields = crate::checked_lookup::list(parts, variant.fields).ok_or(Refusal::Malformed("a struct's fields past their column"))?;
                let fix_last = struct_tail_may_unsize(&adt, facts)?;
                let bit_packed = !attrs.transparent
                    && (attrs.packed == Some(0) || attrs.wire_version.is_some())
                    && fields.iter().any(|&p| {
                        matches!(
                            cx.ground.view().node(p),
                            Ok(PNode::Int(IntTy::Bits(_)) | PNode::Uint(UintTy::Bits(_)))
                        )
                    });
                let mut u = if attrs.transparent {
                    self.transparent(fields)?
                } else if bit_packed {
                    self.bit_packed_struct(fields, attrs, cx)?
                } else {
                    self.univariant(fields, Order::Decreasing, attrs, 0, 0, fix_last, cx.scratch)?
                };
                let range = facts.valid_range(key).map_err(Missing::head)?;
                if range.start.is_some() || range.end.is_some() {
                    let narrow = |s: Scalar| -> Result<Scalar, Refusal> {
                        let m = mask(s.prim.bits_for(self.ptr_bytes()).ok_or(Refusal::Malformed("invalid target pointer width"))?);
                        Ok(Scalar { prim: s.prim, valid: WrappingRange { start: range.start.unwrap_or(s.valid.start) & m, end: range.end.unwrap_or(s.valid.end) & m } })
                    };
                    if let Some(s) = u.scalar {
                        let s = narrow(s)?;
                        u.scalar = Some(s);
                        u.niche = Niche::of(0, s, self.ptr_bytes());
                    } else if let Some((a, b)) = u.pair {
                        let a = narrow(a)?;
                        u.pair = Some((a, b));
                        u.niche = Niche::of(0, a, self.ptr_bytes());
                    } else {
                        return Err(Refusal::Unsupported("a valid-range attribute on a struct that is not one scalar or one wide pointer"));
                    }
                }
                if attrs.hide_niche {
                    u.niche = None;
                    u.thin_data_ptr = false;
                    let full = |s: Scalar| -> Result<Scalar, Refusal> {
                        let bits = s.prim.bits_for(self.ptr_bytes()).ok_or(Refusal::Malformed("invalid target pointer width"))?;
                        Ok(Scalar { prim: s.prim, valid: WrappingRange::full(bits) })
                    };
                    u.scalar = u.scalar.map(full).transpose()?;
                    if let Some((a, b)) = u.pair {
                        u.pair = Some((full(a)?, full(b)?));
                    }
                }
                let row = self.struct_row(t, u);
                self.push(row)
            }
            AdtKind::Union => {
                let mut size = 0u64;
                let mut align = 0u8;
                for &p in parts {
                    let id = self.done(p).ok_or(Refusal::Malformed("a field not laid out"))?;
                    let l = self.get(id);
                    if l.tail != Tail::Sized {
                        return Err(Refusal::Malformed("an unsized union field"));
                    }
                    size = size.max(l.size);
                    align = align.max(match attrs.packed {
                        Some(p) => l.align.min(p),
                        None => l.align,
                    });
                }
                if let Some(p) = attrs.packed {
                    align = align.min(p);
                }
                if let Some(raise) = attrs.align {
                    align = align.max(raise);
                }
                let size = align_up(size, align)?;
                self.push(Layout {
                    ty: t,
                    call_ty: t,
                    ptr_bytes: self.ptr_bytes(),
                    size,
                    align,
                    tail: Tail::Sized,
                    uninhabited: false,
                    niche_scalar: false,
                    thin_data_ptr: false,
                    fn_ptr: false,
                    scalar: None,
                    pair: None,
                    fields: Fields::Union { count: u32::try_from(parts.len()).map_err(|_| Refusal::TooLarge)? },
                    variants: Variants::Single { index: 0 },
                    niche: None,
                    discrs: (0, 0),
                })
            }
            AdtKind::Enum => self.enum_(t, key, &adt, attrs, facts, parts, cx.scratch),
        }
    }

    /// Exact LSB-first bit-packed struct layout for `#[repr(packed)]` / `#[repr(wire)]` structs
    /// carrying arbitrary bit-width integer fields (`u1`..`u127` / `i1`..`i127`).
    fn bit_packed_struct(&mut self, parts: &[PTy], attrs: ReprAttrs, cx: &LayoutCx<'_, '_>) -> Result<Uni, Refusal> {
        let (first, len) = column_span(self.offsets.len(), parts.len())?;
        let erased = Erased::new(&self.alloc);
        with alloc = erased.handle() { self.offsets.resize(crate::u32_to_usize(first + len), 0); }
        let ptr_bits = self.ptr_bytes() * 8;
        let view = cx.ground.view();
        let mut bit_cursor: u32 = 0;
        let mut uninhabited = false;
        for (i, &p) in parts.iter().enumerate() {
            let id = self.done(p).ok_or(Refusal::Malformed("a field not laid out"))?;
            let l = *self.get(id);
            if l.tail != Tail::Sized {
                return Err(Refusal::Unsupported("an unsized field in a bit-packed struct"));
            }
            uninhabited |= l.uninhabited;
            let slot = first + u32::try_from(i).map_err(|_| Refusal::TooLarge)?;
            let offset = self.offsets.get_mut(crate::u32_to_usize(slot)).ok_or(Refusal::Malformed("a bit-packed field offset past its column"))?;
            let (bit_width, signed) = match view.node(p).map_err(Refusal::checked_type)? {
                PNode::Bool => (1, false),
                PNode::Int(int_ty) => (u16::from(int_ty.bit_width(ptr_bits)), true),
                PNode::Uint(uint_ty) => (u16::from(uint_ty.bit_width(ptr_bits)), false),
                PNode::Char | PNode::Float(_) | PNode::Str | PNode::Never | PNode::Tuple(_) | PNode::Record(..)
                | PNode::Union(_) | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Array(..)
                | PNode::Slice(_) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..)
                | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(_)
                | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
                | PNode::ConstParam(_) | PNode::Dynamic(_) | PNode::ExTrait(..) | PNode::ExProj { .. }
                | PNode::ExAuto(_) | PNode::Foreign(_) => {
                    bit_cursor = bit_cursor.checked_add(7).ok_or(Refusal::TooLarge)? & !7;
                    *offset = u64::from(bit_cursor / 8);
                    let field_bits = u32::try_from(l.size)
                        .ok()
                        .and_then(|b| b.checked_mul(8))
                        .ok_or(Refusal::TooLarge)?;
                    bit_cursor = bit_cursor.checked_add(field_bits).ok_or(Refusal::TooLarge)?;
                    continue;
                }
            };
            *offset = u64::from(bit_cursor / 8);
            let span = BitFieldSpan { bit_offset: bit_cursor, bit_width, signed };
            bit_cursor = bit_cursor.checked_add(u32::from(bit_width)).ok_or(Refusal::TooLarge)?;
            with alloc = erased.handle() { self.bit_fields.push((slot, span)); }
        }
        let raw_bytes = u64::from(bit_cursor.checked_add(7).ok_or(Refusal::TooLarge)? / 8);
        let align = attrs.align.unwrap_or(0);
        let size = align_up(raw_bytes, align)?;
        Ok(Uni {
            call_ty: None,
            niche_scalar: false,
            thin_data_ptr: false,
            fn_ptr: false,
            first,
            len,
            size,
            align,
            tail: Tail::Sized,
            uninhabited,
            niche: None,
            scalar: None,
            pair: None,
        })
    }

    fn transparent(&mut self, fields: &[PTy]) -> Result<Uni, Refusal> {
        let mut inner = None;
        // Even a field ignored for the ABI can make the wrapper impossible to construct.
        let mut uninhabited = false;
        let mut align = 0u8;
        for (i, &p) in fields.iter().enumerate() {
            let id = self.done(p).ok_or(Refusal::Malformed("a field not laid out"))?;
            let l = *self.get(id);
            if l.tail != Tail::Sized && i + 1 != fields.len() {
                return Err(Refusal::Malformed("an unsized field that is not the last"));
            }
            align = align.max(l.align);
            uninhabited |= l.uninhabited;
            if !l.is_zst() || l.align != 0 {
                if inner.is_some() {
                    return Err(Refusal::Malformed("a transparent type with two fields other than size zero and alignment one"));
                }
                inner = Some(l);
            }
        }
        let (first, len) = column_span(self.offsets.len(), fields.len())?;
        let erased = Erased::new(&self.alloc);
        with alloc = erased.handle() { self.offsets.resize(crate::u32_to_usize(first + len), 0); }
        // A wrapper of a struct ending in a trait object is one more level of it (`dyn_chain`).
        if inner.map_or(false, |l| l.tail == Tail::Dyn && !matches!(l.fields, Fields::Struct { len: 0, .. })) {
            let &last = fields.last().ok_or(Refusal::Malformed("a transparent dyn wrapper without a field"))?;
            let id = self.done(last).ok_or(Refusal::Malformed("a field not laid out"))?;
            if self.dyn_depth(id) + 1 > DYN_DEPTH {
                return Err(Refusal::Unsupported("a trait object (`dyn`) at the end of more than eight nested structs"));
            }
            let erased = Erased::new(&self.alloc);
            with alloc = erased.handle() { self.dyn_inner.push((first, id)); }
        }
        Ok(match inner {
            Some(l) => Uni {
                call_ty: Some(l.call_ty),
                niche_scalar: l.niche_scalar,
                thin_data_ptr: l.thin_data_ptr,
                fn_ptr: l.fn_ptr,
                first,
                len,
                size: l.size,
                align: l.align,
                tail: l.tail,
                uninhabited,
                niche: l.niche,
                scalar: l.scalar,
                pair: l.pair,
            },
            None => Uni { call_ty: None, niche_scalar: false, thin_data_ptr: false, fn_ptr: false, first, len, size: 0, align, tail: Tail::Sized, uninhabited, niche: None, scalar: None, pair: None },
        })
    }

    fn mark(&self) -> LayoutMark {
        LayoutMark {
            rows: self.rows.len(),
            offsets: self.offsets.len(),
            bit_fields: self.bit_fields.len(),
            variant_rows: self.variant_rows.len(),
            discrs: self.discrs.len(),
            dyn_inner: self.dyn_inner.len(),
        }
    }

    fn rollback(&mut self, mark: LayoutMark) {
        self.rows.truncate(mark.rows);
        self.offsets.truncate(mark.offsets);
        self.bit_fields.truncate(mark.bit_fields);
        self.variant_rows.truncate(mark.variant_rows);
        self.discrs.truncate(mark.discrs);
        self.dyn_inner.truncate(mark.dyn_inner);
    }

    /// Discriminants and their referring rows share the enclosing type's rollback.
    fn with_discriminants(
        &mut self,
        len: usize,
        mut next: impl FnMut(u32) -> Result<i128, Refusal>,
        build: impl FnOnce(&mut Self, (u32, u32)) -> Result<LayoutId, Refusal>,
    ) -> Result<LayoutId, Refusal> {
        let (discr_first, count) = column_span(self.discrs.len(), len)?;
        {
            let erased = Erased::new(&self.alloc);
            with alloc = erased.handle() {
                for v in 0..count {
                    self.discrs.push(next(v)?);
                }
            }
        }
        build(self, (discr_first, count))
    }

    fn enum_(&mut self, t: PTy, key: ItemKey, adt: &Adt<'_>, attrs: ReprAttrs, facts: &dyn LayoutFacts, parts: &[PTy], scratch: Alloc<'_>) -> Result<LayoutId, Refusal> {
        let mut prev = None;
        let ptr_bytes = self.ptr_bytes_typed().ok_or(Refusal::Malformed("invalid target pointer width"))?.bytes_u64();
        self.with_discriminants(
            adt.variants.len(),
            |v| {
                let written = facts.discriminant_for_target(key, v, ptr_bytes).map_err(Refusal::Missing)?;
                let d = attrs.next_discriminant(prev, written).map_err(Refusal::Malformed)?;
                prev = Some(d);
                Ok(d)
            },
            |layouts, discrs| layouts.enum_layout(t, adt, attrs, parts, scratch, discrs),
        )
    }

    fn enum_layout(&mut self, t: PTy, adt: &Adt<'_>, attrs: ReprAttrs, parts: &[PTy], scratch: Alloc<'_>, discrs: (u32, u32)) -> Result<LayoutId, Refusal> {
        let n = adt.variants.len();
        let discr_first = discrs.0;
        let fields_of = |v: usize| {
            let variant = adt.variants.get(v).ok_or(Refusal::Malformed("a variant past its column"))?;
            crate::checked_lookup::list(parts, variant.fields)
                .ok_or(Refusal::Malformed("a variant's fields past their column"))
        };

        if attrs.transparent {
            if n != 1 {
                return Err(Refusal::Malformed("a transparent enum without exactly one variant"));
            }
            let u = self.transparent(fields_of(0)?)?;
            let mut row = self.struct_row(t, u);
            row.discrs = discrs;
            return self.push(row);
        }

        if n == 0 {
            let mut l = self.zst_row(t, true);
            l.discrs = discrs;
            return self.push(l);
        }

        // repr(C) and repr(<int>): explicit tagged layouts (RFC 2195).
        if attrs.c || attrs.int.is_some() {
            let first = usize::try_from(discr_first).map_err(|_| Refusal::TooLarge)?;
            let ds = self.discrs.get(first..).ok_or(Refusal::Malformed("an enum's discriminants past their column"))?;
            let repr = attrs.int.unwrap_or(IntRepr::Signed(IntTy::I32));
            let prim = match repr {
                IntRepr::Signed(i) => int_prim_for(i, self.ptr_bytes()),
                IntRepr::Unsigned(u) => uint_prim_for(u, self.ptr_bytes()),
            };
            let valid = if attrs.unsigned128() {
                ds.iter().copied().map(|d| u128::from_le_bytes(d.to_le_bytes())).fold(
                    WrappingRange { start: u128::MAX, end: 0 },
                    |r, d| WrappingRange { start: r.start.min(d), end: r.end.max(d) },
                )
            } else {
                let min = ds.iter().copied().min().unwrap_or(0);
                let max = ds.iter().copied().max().unwrap_or(0);
                if !fits(repr, self.ptr_bytes() * 8, min) || !fits(repr, self.ptr_bytes() * 8, max) {
                    return Err(if attrs.int.is_none() {
                        Refusal::Unsupported("a `repr(C)` enum whose discriminant does not fit C's `int`")
                    } else {
                        Refusal::Malformed("a discriminant past its `repr` integer")
                    });
                }
                let m = mask(prim.bits());
                WrappingRange {
                    start: u128::from_le_bytes(min.to_le_bytes()) & m,
                    end: u128::from_le_bytes(max.to_le_bytes()) & m,
                }
            };
            let tag = Scalar { prim, valid };
            let tag_size = prim.size();
            // `repr(C)` (with or without an int): the variants' structs start where their union
            // starts, after the tag at the union's alignment; `repr(<int>)` alone: each variant's
            // struct starts with the tag.
            let start = if attrs.c {
                let mut union_align = 0u8;
                let mark = self.mark();
                for v in 0..n {
                    let u = self.univariant(fields_of(v)?, Order::Declaration, ReprAttrs { c: true, ..ReprAttrs::RUST }, 0, 0, false, scratch)?;
                    union_align = union_align.max(u.align);
                    self.rollback(mark);
                }
                align_up(tag_size, union_align)?
            } else {
                tag_size
            };
            let c_attrs = ReprAttrs { c: true, align: attrs.align, ..ReprAttrs::RUST };
            return self.tagged(t, n, tag, 0, start, c_attrs, Order::Declaration, &fields_of, discrs, scratch);
        }

        self.repr_rust_variants(t, n, attrs, &fields_of, discrs, true, scratch)
    }

    /// `repr(Rust)` multi-variant layout: rustc's `layout_of_enum`
    /// (`crates/rustc_abi/src/layout.rs`), shared by `repr(Rust)` enums and `PNode::Union`.
    fn repr_rust_variants<'p>(
        &mut self,
        t: PTy,
        n: usize,
        attrs: ReprAttrs,
        fields_of: &dyn Fn(usize) -> Result<&'p [PTy], Refusal>,
        discrs: (u32, u32),
        data_enum: bool,
        scratch: Alloc<'_>,
    ) -> Result<LayoutId, Refusal> {
        let discr_first = discrs.0;
        // repr(Rust): rustc's `layout_of_enum` (crates/rustc_abi/src/layout.rs, the pinned
        // toolchain's), each step named there. Each variant alone, as a struct.
        let mut probes = with alloc = scratch { scratch_vec(CapVec::with_capacity(n), scratch) };
        let mark = self.mark();
        for v in 0..n {
            let fs = fields_of(v)?;
            let mut one_zst = true;
            for &p in fs {
                let l = self.get(self.done(p).ok_or(Refusal::Malformed("a field not laid out"))?);
                one_zst &= l.is_zst() && l.align == 0;
            }
            let u = self.univariant(fs, Order::Decreasing, attrs, 0, 0, false, scratch)?;
            self.rollback(mark);
            // `absent`: uninhabited and every field a 1-ZST (size 0 AND alignment 1: a variant
            // holding `([u64; 0], !)` keeps the enum's alignment, so it is laid out).
            let absent = u.uninhabited && one_zst;
            with alloc = scratch {
                probes.push(Probe {
                    size: u.size, align: u.align, niche: u.niche, uninhabited: u.uninhabited, absent,
                    scalar: u.scalar, pair: u.pair, tail: u.tail, thin_data_ptr: u.thin_data_ptr,
                });
            }
        }
        let present_count = probes.iter().filter(|p| !p.absent).count();
        if present_count == 0 {
            let mut l = self.zst_row(t, true);
            l.discrs = discrs;
            return self.push(l);
        }
        if present_count == 1 {
            let v = probes.iter().position(|p| !p.absent).ok_or(Refusal::Malformed("an enum's one present variant not found"))?;
            let u = self.univariant(fields_of(v)?, Order::Decreasing, attrs, 0, 0, false, scratch)?;
            let mut l = self.struct_row(t, u);
            l.variants = Variants::Single { index: u32::try_from(v).map_err(|_| Refusal::TooLarge)? };
            l.thin_data_ptr = false;
            l.discrs = discrs;
            return self.push(l);
        }

        // Either the widening probe or final placement can exceed the target size
        // while the untagged payload still fits.
        let mut probe_tagged = || {
            // The tagged candidate. The tag holds the discriminants of the variants with no
            // uninhabited field (`necessary_discriminants`; the others are never built): the
            // smallest integer of at least 8 bits holding `min(0, ..)..=max(0, ..)` of them, signed
            // when one is negative (`discr_range_of_repr`).
            let mut values = with alloc = scratch { scratch_vec(CapVec::with_capacity(n), scratch) };
            let (mut lo, mut hi) = (0i128, 0i128);
            for (v, p) in probes.iter().enumerate() {
                if !p.uninhabited {
                    let slot = crate::u32_to_usize(discr_first).checked_add(v).ok_or(Refusal::TooLarge)?;
                    let d = *self.discrs.get(slot).ok_or(Refusal::Malformed("a discriminant past its column"))?;
                    lo = lo.min(d);
                    hi = hi.max(d);
                    with alloc = scratch { values.push(u128::from_le_bytes(d.to_le_bytes())); }
                }
            }
            let min_prim = fit_int(lo, hi);
            let Prim::Int { bytes: min_bytes, signed } = min_prim else {
                return Err(Refusal::Malformed("an enum tag that is not an integer"));
            };
            // Tag widening: the tag grows to the smallest alignment of any variant's first field
            // (by offset) that is not a 1-ZST, when that is a wider integer (`Integer::for_align`:
            // 1, 2, 4, 8 or 16 bytes), so the bytes before that field are the tag's, not padding.
            let mut start_align: Option<u8> = None;
            for v in 0..n {
                let fs = fields_of(v)?;
                let u = self.univariant(fs, Order::Increasing, ReprAttrs { align: None, ..attrs }, min_prim.size(), min_prim.align(), false, scratch)?;
                let mut lowest: Option<(u64, u8)> = None;
                for (i, &p) in fs.iter().enumerate() {
                    let l = *self.get(self.done(p).ok_or(Refusal::Malformed("a field not laid out"))?);
                    if l.is_zst() && l.align == 0 {
                        continue;
                    }
                    let slot = crate::u32_to_usize(u.first).checked_add(i).ok_or(Refusal::TooLarge)?;
                    let off = *self.offsets.get(slot).ok_or(Refusal::Malformed("a field offset past its column"))?;
                    if lowest.map_or(true, |(o, _)| off < o) {
                        lowest = Some((off, l.align));
                    }
                }
                self.rollback(mark);
                if let Some((_, a)) = lowest {
                    start_align = Some(start_align.map_or(a, |s| s.min(a)));
                }
            }
            let tag_prim = match start_align {
                Some(a) if a <= 4 && (1u8 << a) > min_bytes => Prim::Int { bytes: 1u8 << a, signed },
                Some(_) | None => min_prim,
            };
            // Its valid values: the smallest wrapping range holding every necessary discriminant at
            // the tag's width (`WrappingRange::smallest_range_containing`).
            let tag_bits = tag_prim.bits();
            for value in values.iter_mut() {
                *value &= mask(tag_bits);
            }
            let tag = Scalar { prim: tag_prim, valid: smallest_range(&mut values, tag_bits) };
            self.tagged(t, n, tag, 0, tag_prim.size(), attrs, Order::Increasing, fields_of, discrs, scratch)
        };
        let tagged = match probe_tagged() {
            Ok(id) => Some(id),
            Err(Refusal::TooLarge) => {
                self.rollback(mark);
                None
            }
            Err(error) => return Err(error),
        };
        #[cfg(test)]
        if self.niche_off {
            return tagged.ok_or(Refusal::TooLarge);
        }

        // When these variants fit a standard niche layout, it already fits in one word.
        // Only the direct candidate may need replacing, after the niche candidate is rejected.
        let tbi_or_tagged = |layouts: &mut Self| {
            if !data_enum || !layouts.tbi_top_byte() || tagged.is_some_and(|id| layouts.get(id).size <= PTR_BYTES)
                || n > TBI_MAX_VARIANTS || !probes.iter().any(|p| p.is_tbi_ptr())
                || !probes.iter().all(|p| p.absent || p.is_tbi_ptr() || (p.size == 0 && p.align <= PTR_ALIGN && p.tail == Tail::Sized))
            {
                return tagged.ok_or(Refusal::TooLarge);
            }
            layouts.rollback(mark);
            let (first, count) = column_span(layouts.variant_rows.len(), n)?;
            for v in 0..n {
                let u = layouts.univariant(fields_of(v)?, Order::Decreasing, attrs, 0, 0, false, scratch)?;
                let mut row = layouts.struct_row(t, u);
                row.size = PTR_BYTES;
                row.align = PTR_ALIGN;
                row.variants = Variants::Single { index: u32::try_from(v).map_err(|_| Refusal::TooLarge)? };
                layouts.push_variant(row)?;
            }
            let start = u128::from(probes.first().ok_or(Refusal::Malformed("a TBI enum without variants"))?.is_tbi_ptr());
            let end = (u128::from(count) << TBI_TAG_SHIFT) - 1;
            let tag = Scalar { prim: TBI_WORD, valid: WrappingRange { start, end } };
            layouts.push(Layout {
                ty: t,
                call_ty: t,
                ptr_bytes: layouts.ptr_bytes(),
                size: PTR_BYTES,
                align: PTR_ALIGN,
                tail: Tail::Sized,
                uninhabited: probes.iter().all(|p| p.uninhabited),
                niche_scalar: true,
                thin_data_ptr: false,
                fn_ptr: false,
                scalar: Some(tag),
                pair: None,
                fields: Fields::Struct { first: 0, len: 0 },
                variants: Variants::Multiple { tag, tag_offset: 0, encoding: TagEncoding::TbiTopByte, first, count },
                niche: Niche::of(0, tag, layouts.ptr_bytes()),
                discrs,
            })
        };

        // The niche candidate (`calculate_niche_filling_layout`). The untagged variant is the
        // LAST of the largest size (`max_by_key`); the tagged ones are `first..=last`, the
        // first and last variants that are neither it nor absent; their count of values is
        // reserved next to its largest niche's valid range.
        let mut largest = 0usize;
        let mut largest_probe = probes.first().ok_or(Refusal::Malformed("an enum without variants"))?;
        let mut align = largest_probe.align;
        for (v, p) in probes.iter().enumerate().skip(1) {
            align = align.max(p.align);
            if p.size >= largest_probe.size {
                largest = v;
                largest_probe = p;
            }
        }
        let mut tagged_variants = probes.iter().enumerate().filter(|&(v, p)| v != largest && !p.absent);
        let (first_v, _) = tagged_variants.next().ok_or(Refusal::Malformed("an enum of two present variants with none to tag"))?;
        let last_v = tagged_variants.next_back().map_or(first_v, |(v, _)| v);
        let Some(niche) = largest_probe.niche else { return tbi_or_tagged(self) };
        let needed = u128::try_from(last_v - first_v + 1).map_err(|_| Refusal::TooLarge)?;
        let Some((start, reserved)) = niche.reserve(needed, self.ptr_bytes()) else { return tbi_or_tagged(self) };
        let size = align_up(largest_probe.size, align)?;
        // Every other variant fits before the niche (it ends at or before the niche's offset) or
        // after it (from the niche's end rounded up to its own alignment), or there is no niche
        // layout; one placed after has all its fields moved by that offset.
        let niche_size = reserved.prim.size_for(self.ptr_bytes()).ok_or(Refusal::Malformed("invalid target pointer width"))?;
        let niche_end = niche.offset.checked_add(niche_size).ok_or(Refusal::TooLarge)?;
        if niche_end > largest_probe.size {
            return Err(Refusal::Malformed("an enum niche outside its payload"));
        }
        let mut shift = with alloc = scratch { scratch_vec(CapVec::with_capacity(n), scratch) };
        for (v, p) in probes.iter().enumerate() {
            if v == largest || p.size <= niche.offset {
                with alloc = scratch { shift.push(0); }
                continue;
            }
            let at = align_up(niche_end, p.align)?;
            if at.checked_add(p.size).map_or(true, |end| end > size) {
                return tbi_or_tagged(self);
            }
            with alloc = scratch { shift.push(at); }
        }
        let enum_niche = Niche::of(niche.offset, reserved, self.ptr_bytes());
        // The smaller layout; at equal sizes the one with the larger niche; else the tagged one.
        if let Some(id) = tagged {
            let direct = self.get(id);
            let available = |x: Niche| x.available(self.ptr_bytes());
            if direct.size < size || (direct.size == size && direct.niche.map_or(0, available) >= enum_niche.map_or(0, available)) {
                return tbi_or_tagged(self);
            }
        }
        // The niche layout wins: drop the tagged candidate's rows (the last ones made), then lay
        // each variant out again at its place.
        self.rollback(mark);
        let (variants_first, count) = column_span(self.variant_rows.len(), n)?;
        for (v, (probe, &delta)) in probes.iter().zip(shift.iter()).enumerate() {
            let u = self.univariant(fields_of(v)?, Order::Decreasing, attrs, 0, 0, false, scratch)?;
            let slots = crate::u32_to_usize(u.first)..crate::u32_to_usize(u.first + u.len);
            for off in self.offsets.get_mut(slots).ok_or(Refusal::Malformed("variant offsets past their column"))? {
                *off += delta;
            }
            self.push_variant(Layout {
                ty: t,
                call_ty: t,
                ptr_bytes: self.ptr_bytes(),
                size,
                align,
                tail: Tail::Sized,
                uninhabited: probe.uninhabited,
                niche_scalar: false,
                thin_data_ptr: false,
                fn_ptr: false,
                scalar: None,
                pair: None,
                fields: Fields::Struct { first: u.first, len: u.len },
                variants: Variants::Single { index: u32::try_from(v).map_err(|_| Refusal::TooLarge)? },
                niche: if v == largest { enum_niche } else { None },
                discrs: (0, 0),
            })?;
        }
        // The untagged variant's scalar or pair, with the niche's values counted valid, when it
        // is the whole enum: the same size and alignment, every other variant zero-sized. Only
        // the niche's half of a pair is always initialized: the other is its full range.
        let others_zst = probes.iter().enumerate().all(|(v, p)| v == largest || p.size == 0);
        let whole = size == largest_probe.size && align == largest_probe.align && others_zst;
        let with_reserved = |s: Scalar| Scalar { valid: reserved.valid, ..s };
        let scalar = largest_probe.scalar.filter(|_| whole && niche.offset == 0).map(with_reserved);
        // Both words of a wide pointer use the target width, including a dyn vtable pointer.
        let width = self.ptr_bytes_typed().ok_or(Refusal::Malformed("invalid target pointer width"))?;
        let full_word = WrappingRange::full(width.bits());
        let pair = match largest_probe.pair {
            Some((a, b)) if whole && niche.offset == 0 && a.prim == reserved.prim => {
                Some((with_reserved(a), Scalar { valid: full_word, ..b }))
            }
            Some((a, b)) if whole && niche.offset == width.bytes_u64() && b.prim == reserved.prim => {
                Some((Scalar { valid: full_word, ..a }, with_reserved(b)))
            }
            Some(_) | None => None,
        };
        // A nullable scalar payload, including Option<NonNull<u8>>, has the
        // payload's ABI. A wide payload can leave its metadata uninitialized in
        // the empty variant. Do not read that word as a live pointer or length.
        let (call_ty, fn_ptr) = if let (Some(_), [field]) = (scalar, fields_of(largest)?) {
            let payload = self.get(self.done(*field).ok_or(Refusal::Malformed("an enum payload without its layout"))?);
            (payload.call_ty, payload.fn_ptr)
        } else {
            (t, false)
        };
        self.push(Layout {
            ty: t,
            call_ty,
            ptr_bytes: self.ptr_bytes(),
            size,
            align,
            tail: Tail::Sized,
            uninhabited: probes.iter().all(|p| p.uninhabited),
            niche_scalar: scalar.is_some(),
            thin_data_ptr: false,
            fn_ptr,
            scalar,
            pair,
            fields: Fields::Struct { first: 0, len: 0 },
            variants: Variants::Multiple {
                tag: reserved,
                tag_offset: niche.offset,
                encoding: TagEncoding::Niche {
                    untagged: u32::try_from(largest).map_err(|_| Refusal::TooLarge)?,
                    first: u32::try_from(first_v).map_err(|_| Refusal::TooLarge)?,
                    last: u32::try_from(last_v).map_err(|_| Refusal::TooLarge)?,
                    start,
                },
                first: variants_first,
                count,
            },
            niche: enum_niche,
            discrs,
        })
    }

    fn zst_row(&self, t: PTy, uninhabited: bool) -> Layout {
        Layout {
            ty: t,
            call_ty: t,
            ptr_bytes: self.ptr_bytes(),
            size: 0,
            align: 0,
            tail: Tail::Sized,
            uninhabited,
            niche_scalar: false,
            thin_data_ptr: false,
            fn_ptr: false,
            scalar: None,
            pair: None,
            fields: Fields::Struct { first: 0, len: 0 },
            variants: Variants::Single { index: 0 },
            niche: None,
            discrs: (0, 0),
        }
    }

    /// A tagged layout: the tag at `tag_offset`, each variant's fields placed from `start` in
    /// `order`.
    #[expect(clippy::too_many_arguments, reason = "tagged enum layout takes tag, start, attrs, order, fields and scratch")]
    fn tagged<'p>(
        &mut self,
        t: PTy,
        n: usize,
        tag: Scalar,
        tag_offset: u64,
        start: u64,
        attrs: ReprAttrs,
        order: Order,
        fields_of: &dyn Fn(usize) -> Result<&'p [PTy], Refusal>,
        discrs: (u32, u32),
        scratch: Alloc<'_>,
    ) -> Result<LayoutId, Refusal> {
        let tag_align = tag.prim.align();
        let mut unis = with alloc = scratch { scratch_vec(CapVec::with_capacity(n), scratch) };
        let mut size = 0u64;
        let mut align = tag_align;
        let mut uninhabited = true;
        for v in 0..n {
            let u = self.univariant(fields_of(v)?, order, ReprAttrs { align: None, ..attrs }, start, tag_align, false, scratch)?;
            size = size.max(u.size);
            align = align.max(u.align);
            uninhabited &= u.uninhabited;
            with alloc = scratch { unis.push(u); }
        }
        if let Some(raise) = attrs.align {
            align = align.max(raise);
        }
        let size = align_up(size, align)?;
        let (first, count) = column_span(self.variant_rows.len(), n)?;
        for (v, u) in unis.iter().enumerate() {
            self.push_variant(Layout {
                ty: t,
                call_ty: t,
                ptr_bytes: self.ptr_bytes(),
                size,
                align,
                tail: Tail::Sized,
                uninhabited: u.uninhabited,
                niche_scalar: false,
                thin_data_ptr: false,
                fn_ptr: false,
                scalar: None,
                pair: None,
                fields: Fields::Struct { first: u.first, len: u.len },
                variants: Variants::Single { index: u32::try_from(v).map_err(|_| Refusal::TooLarge)? },
                niche: None,
                discrs: (0, 0),
            })?;
        }
        let scalar = (size == tag.prim.size()).then_some(tag);
        self.push(Layout {
            ty: t,
            call_ty: t,
            ptr_bytes: self.ptr_bytes(),
            size,
            align,
            tail: Tail::Sized,
            uninhabited,
            niche_scalar: false,
            thin_data_ptr: false,
            fn_ptr: false,
            scalar,
            pair: None,
            fields: Fields::Struct { first: 0, len: 0 },
            variants: Variants::Multiple { tag, tag_offset, encoding: TagEncoding::Direct, first, count },
            niche: Niche::of(tag_offset, tag, self.ptr_bytes()),
            discrs,
        })
    }
}
