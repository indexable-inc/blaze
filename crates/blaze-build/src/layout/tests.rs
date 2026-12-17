//! Layout's rules, each test naming the rule it checks (the module doc), the layouts Rust
//! guarantees by name, and one property test over random types.

use alloc::alloc::Global;
use crate::test_fixtures::Fixture;

use blaze_own::Alloc;
use blaze_sim::{Broke, Config, Tape};
use blaze_typeck::{Adt, AdtKind, CtorKind, Field, IntTy, ItemKey, List, Mutbl, Name, PNode, PTy, PortableTys, UintTy, Variant};

use super::{
    DynPrefix, IntRepr, LayoutArch, LayoutCx, LayoutFacts, LayoutId, Layouts, Prim, PtrBytes, Refusal, ReprAttrs, Scalar, TBI_MAX_VARIANTS,
    TBI_TAG_SHIFT, TagEncoding, TagWrite, Tail, TargetLayout, ValidRange, Variants,
};

/// One ADT of the test world: its own type table, its variants' field types in it.
pub(crate) struct Def {
    key: ItemKey,
    kind: AdtKind,
    generics: u32,
    pub(crate) variants: Vec<Variant>,
    pub(crate) fields: Vec<Field>,
    pub(crate) types: PortableTys<'static>,
    repr: ReprAttrs,
    pub(crate) discrs: Vec<Option<i128>>,
    pub(super) valid: ValidRange,
}

#[derive(Default)]
pub(crate) struct Definitions {
    defs: Vec<Def>,
    adt_reads: core::cell::Cell<usize>,
    /// An enum whose explicit discriminants' records are not made yet.
    missing: core::cell::Cell<Option<ItemKey>>,
    /// An ADT whose head is not made yet: its `repr`, valid range and discriminants are
    /// `Missing` (a lazy front end asked before the head, D194).
    unmade: core::cell::Cell<Option<ItemKey>>,
}

pub(crate) type World = Fixture<Definitions>;

impl Default for World {
    fn default() -> Self {
        Self {
            adt: |w, key| {
                w.data.adt_reads.set(w.data.adt_reads.get() + 1);
                let d = w.data.defs.iter().find(|d| d.key == key)?;
                Some(Adt { kind: d.kind, generics: d.generics, variants: &d.variants, fields: &d.fields, types: d.types.view() })
            },
            repr: |w, key| {
                if w.data.unmade.get() == Some(key) {
                    return Err(super::Missing { item: key });
                }
                Ok(w.data.defs.iter().find(|d| d.key == key).map_or(ReprAttrs::RUST, |d| d.repr))
            },
            discriminant: |w, key, variant| {
                if w.data.missing.get() == Some(key) || w.data.unmade.get() == Some(key) {
                    return Err(super::Missing { item: key });
                }
                Ok(w.data.defs.iter().find(|d| d.key == key)
                    .and_then(|d| d.discrs.get(crate::u32_to_usize(variant)).copied().flatten()))
            },
            valid_range: |w, key| {
                if w.data.unmade.get() == Some(key) {
                    return Err(super::Missing { item: key });
                }
                Ok(w.data.defs.iter().find(|d| d.key == key).map_or(ValidRange::default(), |d| d.valid))
            },
            ..Fixture::new(Definitions::default())
        }
    }
}

/// A field type of a definition, written in the definition's own table.
#[derive(Clone, Copy)]
pub(crate) enum F {
    /// Generic parameter `i`.
    P(u32),
    /// A ground-free node with no children (`u8`, `bool`, ...).
    Leaf(PNode),
    /// `*const P(i)`.
    RawP(u32),
    /// Another ADT applied to `P(i)`.
    AdtP(ItemKey, u32),
    /// Another ADT with no arguments.
    Adt0(ItemKey),
}

impl World {
    /// Defines an ADT: `variants` lists each variant's field types.
    pub(crate) fn def(&mut self, kind: AdtKind, generics: u32, variants: &[&[F]], repr: ReprAttrs) -> ItemKey {
        let Ok(index) = u128::try_from(self.data.defs.len()) else { panic!("definition index out of range") };
        let key = ItemKey(0x1000 + index);
        let mut types = PortableTys::new_in(Alloc::global());
        let mut vs = Vec::new();
        let mut fields = Vec::new();
        for (vi, fs) in variants.iter().enumerate() {
            let Ok(start) = u32::try_from(fields.len()) else { panic!("field offset out of range") };
            for (fi, f) in fs.iter().enumerate() {
                let node = match *f {
                    F::P(i) => PNode::Param(i),
                    F::Leaf(n) => n,
                    F::RawP(i) => {
                        let Ok(p) = types.intern(PNode::Param(i)) else { panic!("failed to intern type") };
                        PNode::Ptr(Mutbl::Not, p)
                    }
                    F::AdtP(k, i) => {
                        let Ok(p) = types.intern(PNode::Param(i)) else { panic!("failed to intern type") };
                        let Ok(l) = types.intern_list(&[p]) else { panic!("failed to intern type list") };
                        PNode::Adt(k, l)
                    }
                    F::Adt0(k) => PNode::Adt(k, List::EMPTY),
                };
                let Ok(ty) = types.intern(node) else { panic!("failed to intern field type") };
                let Ok(name) = u64::try_from(fi) else { panic!("field index out of range") };
                fields.push(Field { name: Name(name), ty });
            }
            let Ok(vi) = u64::try_from(vi) else { panic!("variant index out of range") };
            let Ok(len) = u32::try_from(fs.len()) else { panic!("field count out of range") };
            vs.push(Variant {
                key: ItemKey(key.0 * 64 + u128::from(vi)),
                name: Name(vi),
                ctor: CtorKind::Tuple,
                is_cold: false,
                fields: List { start, len },
            });
        }
        let discrs = vec![None; variants.len()];
        self.data.defs.push(Def { key, kind, generics, variants: vs, fields, types, repr, discrs, valid: ValidRange::default() });
        key
    }

    pub(crate) fn strukt(&mut self, generics: u32, fields: &[F], repr: ReprAttrs) -> ItemKey {
        self.def(AdtKind::Struct, generics, &[fields], repr)
    }

    pub(crate) fn def_mut(&mut self, key: ItemKey) -> &mut Def {
        let Some(def) = self.data.defs.iter_mut().find(|d| d.key == key) else { panic!("missing definition for {key:?}") };
        def
    }

    /// `enum Option<T> { None, Some(T) }`.
    pub(crate) fn option(&mut self) -> ItemKey {
        self.def(AdtKind::Enum, 1, &[&[], &[F::P(0)]], ReprAttrs::RUST)
    }
}

/// The ground table and its interning, for building test types.
pub(crate) struct G {
    pub(crate) t: PortableTys<'static>,
}

impl G {
    pub(crate) fn new() -> G {
        G { t: PortableTys::new_in(Alloc::global()) }
    }
    pub(crate) fn n(&mut self, n: PNode) -> PTy {
        match self.t.intern(n) {
            Ok(ty) => ty,
            Err(err) => panic!("failed to intern type: {err:?}"),
        }
    }
    /// `[elem; n]`.
    pub(crate) fn array(&mut self, elem: PTy, n: u64) -> PTy {
        match self.t.array_n(elem, n) {
            Ok(ty) => ty,
            Err(err) => panic!("failed to intern array: {err:?}"),
        }
    }
    pub(crate) fn adt(&mut self, k: ItemKey, args: &[PTy]) -> PTy {
        let Ok(l) = self.t.intern_list(args) else { panic!("failed to intern type list") };
        self.n(PNode::Adt(k, l))
    }
    pub(crate) fn tuple(&mut self, args: &[PTy]) -> PTy {
        let Ok(l) = self.t.intern_list(args) else { panic!("failed to intern type list") };
        self.n(PNode::Tuple(l))
    }
    fn pattern(&mut self, base: PTy, bounds: &[PTy]) -> PTy {
        let Ok(list) = self.t.intern_list(bounds) else { panic!("failed to intern pattern bounds") };
        self.n(PNode::Pat(base, list))
    }
    pub(crate) fn r(&mut self, t: PTy) -> PTy {
        self.n(PNode::Ref(Mutbl::Not, t))
    }
}

const U8: PNode = PNode::Uint(UintTy::U8);
const U16: PNode = PNode::Uint(UintTy::U16);
const U32: PNode = PNode::Uint(UintTy::U32);
const U64: PNode = PNode::Uint(UintTy::U64);

#[test]
fn sign_extension_handles_empty_and_full_widths() {
    assert_eq!(super::sign_extend(u128::MAX, 0), 0);
    assert_eq!(super::sign_extend(1, 1), -1);
    assert_eq!(super::sign_extend(1 << 127, 128), i128::MIN);
}

#[test]
fn layout_reports_the_missing_type_on_each_attempt() {
    let mut g = G::new();
    let w = World::default();
    let mut ls = Layouts::new_in(Global);
    for _ in 0..2 {
        let Err(error) = lay(&w, &mut g, &mut ls, PTy(9000)) else { panic!("expected layout refusal") };
        assert!(matches!(error.why, Refusal::Ground(crate::BuildError::Erasure(
            blaze_typeck::CheckError::Malformed(blaze_typeck::Malformed::TypeOrder { node: 9000, child: 9000 })
        ))));
    }
}

#[test]
fn layout_resumes_at_each_unseen_field_without_regrounding_siblings() {
    let mut w = World::default();
    let fields = [F::Leaf(U8), F::Leaf(U16), F::Leaf(U32), F::Leaf(U64), F::Leaf(U16)];
    let key = w.strukt(0, &fields, ReprAttrs { c: true, ..ReprAttrs::RUST });
    let mut g = G::new();
    let t = g.adt(key, &[]);
    let mut ls = Layouts::new_in(Global);
    let Ok(id) = lay(&w, &mut g, &mut ls, t) else { panic!("expected valid layout") };
    assert_eq!(w.data.adt_reads.get(), 2, "one parts lookup and one layout lookup");
    assert_eq!(size_align(&ls, id), (24, 8));
    assert_eq!(ls.field_offset(id, 4), Some(16));
}

#[test]
fn slab_offsets_reject_unrepresentable_alignments_even_for_empty_slabs() {
    let mut g = G::new();
    let mut col = super::SoaColumn { field_index: 0, ty: g.n(U8), elem_size: 1, elem_align: 0, is_zst: false };
    for align in [63, 64, u8::MAX] {
        col.elem_align = align;
        for count in [0, 1] {
            assert!(matches!(super::SoaPlan::slab_offsets(&[col], count, &mut [0]), Err(Refusal::TooLarge)));
        }
    }
}

#[test]
fn shared_tail_walks_reach_the_last_distinct_type() {
    let mut w = World::default();
    let cell = w.strukt(0, &[F::Leaf(U8)], ReprAttrs { hide_niche: true, ..ReprAttrs::RUST });
    let mut g = G::new();
    let mut ty = g.adt(cell, &[]);
    let mut tail = g.n(PNode::Str);
    let byte = g.n(U8);
    for _ in 0..64 {
        ty = g.tuple(&[ty, ty]);
        tail = g.tuple(&[byte, tail]);
    }
    let ptr = g.r(tail);
    let mut ls = Layouts::new_in(Global);
    let mut cx = LayoutCx { ground: &mut g.t, facts: &w, scratch: Alloc::global() };
    assert!(matches!(ls.interior_mut(ty, &mut cx), Ok(true)));
    let Ok(id) = ls.of(ptr, &mut cx) else { panic!("expected valid layout") };
    assert!(ls.get(id).pair.is_some());
}

pub(crate) fn lay<A: core::alloc::Allocator + Clone>(
    w: &World,
    g: &mut G,
    ls: &mut Layouts<A>,
    t: PTy,
) -> Result<LayoutId, super::LayoutError> {
    let mut cx = LayoutCx { ground: &mut g.t, facts: w, scratch: Alloc::global() };
    ls.of(t, &mut cx)
}

fn size_align<A: core::alloc::Allocator + Clone>(ls: &Layouts<A>, id: LayoutId) -> (u64, u64) {
    let l = ls.get(id);
    (l.size, l.align_bytes())
}

#[test]
fn tbi_result_refs_shrinks_16_to_8_on_aarch64_stays_16_on_x86_64() {
    let mut w = World::default();
    let result = w.def(AdtKind::Enum, 2, &[&[F::P(0)], &[F::P(1)]], ReprAttrs::RUST);
    let mut g = G::new();
    let u64_ = g.n(U64);
    let u32_ = g.n(U32);
    let a = g.r(u64_);
    let b = g.r(u32_);
    let ty = g.adt(result, &[a, b]);

    let mut arm = Layouts::with_target_in(8, LayoutArch::Aarch64, Global);
    let Ok(id) = lay(&w, &mut g, &mut arm, ty) else { panic!("expected valid layout") };
    assert_eq!(size_align(&arm, id), (8, 8));
    assert!(arm.is_tbi_top_byte(id));
    for v in 0..2 {
        assert!(arm.is_tbi_ptr_variant(id, v));
        let Some(variant) = arm.variant(id, v) else { panic!("missing variant {v}") };
        assert_eq!(arm.field_offset(variant, 0), Some(0));
        assert_eq!(arm.variant_of_tag(id, (u128::from(v) << TBI_TAG_SHIFT) | 0x1234), Some(v));
        assert_eq!(arm.tag_write(id, v), Some(TagWrite { offset: 7, scalar: Scalar::full(Prim::Int { bytes: 1, signed: false }), value: u128::from(v) }));
    }
    let Some((offset, tag)) = arm.read_tag(id) else { panic!("expected a readable tag") };
    assert_eq!(offset, 0);
    assert_eq!(tag.valid.start, 1);
    assert_eq!(tag.valid.end, (2u128 << TBI_TAG_SHIFT) - 1);
    assert_eq!(arm.variant_of_tag(id, 2u128 << TBI_TAG_SHIFT), None);
    assert_eq!(arm.tag_write(id, 2), None);

    let mut x86 = Layouts::with_target_in(8, LayoutArch::X86_64, Global);
    let Ok(id) = lay(&w, &mut g, &mut x86, ty) else { panic!("expected valid layout") };
    assert_eq!(size_align(&x86, id), (16, 8));
    assert!(matches!(x86.get(id).variants, Variants::Multiple { encoding: TagEncoding::Direct, .. }));
    assert!(!LayoutArch::Aarch64.supports_tbi_top_byte(4));
}

#[test]
fn tbi_node_enum_thin_ptrs_and_unit_vs_wide_str() {
    let mut w = World::default();
    let node = w.def(AdtKind::Enum, 2, &[&[F::P(0)], &[F::P(1)], &[]], ReprAttrs::RUST);
    let mut g = G::new();
    let u64_ = g.n(U64);
    let u32_ = g.n(U32);
    let str_ = g.n(PNode::Str);
    let a = g.r(u64_);
    let b = g.r(u32_);
    let wide = g.r(str_);
    let ty = g.adt(node, &[a, b]);
    let wide_ty = g.adt(node, &[a, wide]);

    let mut arm = Layouts::with_target_in(8, LayoutArch::Aarch64, Global);
    let Ok(id) = lay(&w, &mut g, &mut arm, ty) else { panic!("expected valid layout") };
    assert_eq!(size_align(&arm, id), (8, 8));
    assert!(arm.is_tbi_top_byte(id));
    assert!(!arm.is_tbi_ptr_variant(id, 2));
    let Some(unit) = arm.tag_write(id, 2) else { panic!("expected a tag write") };
    assert_eq!(unit, TagWrite { offset: 0, scalar: Scalar::full(Prim::Int { bytes: 8, signed: false }), value: 2u128 << TBI_TAG_SHIFT });
    assert_eq!(arm.variant_of_tag(id, unit.value), Some(2));
    let Ok(wide_id) = lay(&w, &mut g, &mut arm, wide_ty) else { panic!("expected valid layout") };
    assert!(!arm.is_tbi_top_byte(wide_id));
    assert_eq!(size_align(&arm, wide_id), (24, 8));

    let mut x86 = Layouts::with_target_in(8, LayoutArch::X86_64, Global);
    let Ok(id) = lay(&w, &mut g, &mut x86, ty) else { panic!("expected valid layout") };
    assert_eq!(size_align(&x86, id), (16, 8));
}

#[test]
fn tbi_nonnull_box_option_niche_and_exclusions() {
    let mut w = World::default();
    let option = w.option();
    let result = w.def(AdtKind::Enum, 2, &[&[F::P(0)], &[F::P(1)]], ReprAttrs::RUST);
    let result_c = w.def(AdtKind::Enum, 2, &[&[F::P(0)], &[F::P(1)]], ReprAttrs { c: true, ..ReprAttrs::RUST });
    let node = w.def(AdtKind::Enum, 2, &[&[F::P(0)], &[F::P(1)], &[]], ReprAttrs::RUST);
    let transparent = ReprAttrs { transparent: true, ..ReprAttrs::RUST };
    let nonnull = w.strukt(1, &[F::RawP(0)], transparent);
    w.def_mut(nonnull).valid = ValidRange { start: Some(1), end: None };
    let phantom = w.strukt(1, &[], ReprAttrs::RUST);
    let unique = w.strukt(1, &[F::AdtP(nonnull, 0), F::AdtP(phantom, 0)], transparent);
    let global = w.strukt(0, &[], ReprAttrs::RUST);
    let boxed = w.strukt(1, &[F::AdtP(unique, 0), F::Adt0(global)], ReprAttrs::RUST);
    let manually_drop = w.strukt(1, &[F::P(0)], transparent);
    let mut variants: [&[F]; TBI_MAX_VARIANTS + 1] = [&[]; TBI_MAX_VARIANTS + 1];
    variants[0] = &[F::P(0)];
    variants[1] = &[F::P(1)];
    let limit = w.def(AdtKind::Enum, 2, &variants[..TBI_MAX_VARIANTS], ReprAttrs::RUST);
    let too_many = w.def(AdtKind::Enum, 2, &variants, ReprAttrs::RUST);

    let mut g = G::new();
    let u64_ = g.n(U64);
    let u32_ = g.n(U32);
    let a = g.r(u64_);
    let b = g.r(u32_);
    let nn = g.adt(nonnull, &[u64_]);
    let bx = g.adt(boxed, &[u32_]);
    let md = g.adt(manually_drop, &[bx]);
    let unit = g.tuple(&[]);
    let wrapped = g.tuple(&[unit, md]);
    let raw = g.n(PNode::Ptr(Mutbl::Not, u64_));
    let addr = g.n(PNode::Uint(UintTy::Usize));
    let Ok(nonnull_raw) = g.t.pattern(raw, addr, 64, &[(1, u128::from(u64::MAX))]) else { panic!("failed to intern non-null pattern") };
    let patterned = g.adt(manually_drop, &[nonnull_raw]);
    let refs = g.adt(result, &[a, b]);
    let ptrs = g.adt(result, &[nn, bx]);
    let ptr_pattern = g.adt(result, &[patterned, bx]);
    let raw_u32 = g.n(PNode::Ptr(Mutbl::Not, u32_));
    let u8_ = g.n(U8);
    let raw_u8 = g.n(PNode::Ptr(Mutbl::Not, u8_));
    let raw_option = g.adt(option, &[raw_u8]);
    let raw_result = g.adt(result, &[raw, raw_u32]);
    let node = g.adt(node, &[a, b]);
    let wrappers = g.adt(result, &[nn, wrapped]);
    let max_tbi = g.adt(limit, &[a, b]);
    let mut arm = Layouts::with_target_in(8, LayoutArch::Aarch64, Global);
    for t in [refs, ptrs, node, ptr_pattern, wrappers, max_tbi] {
        let Ok(id) = lay(&w, &mut g, &mut arm, t) else { panic!("expected valid layout") };
        assert!(arm.is_tbi_top_byte(id));
        assert_eq!(size_align(&arm, id), (8, 8));
        assert_eq!(arm.variant_of_tag(id, 0xffu128 << TBI_TAG_SHIFT), None);
    }
    for t in [refs, a, nn, bx] {
        let opt = g.adt(option, &[t]);
        let Ok(id) = lay(&w, &mut g, &mut arm, opt) else { panic!("expected valid layout") };
        assert_eq!(size_align(&arm, id), (8, 8));
        assert!(matches!(arm.get(id).variants, Variants::Multiple { encoding: TagEncoding::Niche { .. }, .. }));
        assert_eq!(arm.tag_write(id, 0).map(|write| write.value), Some(0));
    }

    let Ok(fn_args) = g.t.intern_list(&[unit]) else { panic!("failed to intern type list") };
    let fn_ptr = g.n(PNode::FnPtr(fn_args, blaze_typeck::FnPtrHeader::RUST));
    let fn_wrapper = g.tuple(&[unit, fn_ptr]);
    let nullable = g.adt(option, &[fn_wrapper]);
    for ty in [fn_ptr, fn_wrapper, nullable] {
        let Ok(id) = lay(&w, &mut g, &mut arm, ty) else { panic!("expected valid layout") };
        assert!(arm.get(id).fn_ptr);
    }
    let c = g.adt(result_c, &[a, b]);
    let fn_result = g.adt(result, &[a, fn_wrapper]);
    let over_limit = g.adt(too_many, &[a, b]);
    // Nullable raw pointers can carry arbitrary address bits, including the top byte.
    for t in [raw_option, raw_result, c, fn_result, over_limit] {
        let Ok(id) = lay(&w, &mut g, &mut arm, t) else { panic!("expected valid layout") };
        assert_eq!(size_align(&arm, id), (16, 8));
        assert!(matches!(arm.get(id).variants, Variants::Multiple { encoding: TagEncoding::Direct, .. }));
    }
}

/// `None`'s write: what Rust guarantees is all-zero bytes at the pointer, for `Option<T>` of
/// the guaranteed types (std's `option` module doc, "Representation").
fn none_is_zero_at(ls: &Layouts<Global>, opt: LayoutId, offset: u64) {
    let Some(w) = ls.tag_write(opt, 0) else { panic!("None writes its tag") };
    assert_eq!((w.offset, w.value), (offset, 0), "None is zero at the pointer");
    assert_eq!(ls.variant_of_tag(opt, 0), Some(0));
    assert_eq!(ls.variant_of_tag(opt, 0x1000), Some(1), "a non-null pointer is Some");
    assert_eq!(ls.tag_write(opt, 1), None, "Some writes no tag: its pointer is the value");
}

#[test]
fn primitives_have_their_sizes_and_valid_ranges() {
    let w = World::default();
    let mut g = G::new();
    let mut ls = Layouts::new_in(Global);
    for (n, size) in [
        (U8, 1),
        (U16, 2),
        (U32, 4),
        (U64, 8),
        (PNode::Uint(UintTy::U128), 16),
        (PNode::Int(IntTy::Isize), 8),
        (PNode::Bool, 1),
        (PNode::Char, 4),
    ] {
        let t = g.n(n);
        let Ok(id) = lay(&w, &mut g, &mut ls, t) else { panic!("expected valid layout") };
        assert_eq!(size_align(&ls, id), (size, size), "{n:?}: size and alignment are its width");
    }
    let b = g.n(PNode::Bool);
    let Ok(id) = lay(&w, &mut g, &mut ls, b) else { panic!("expected valid layout") };
    let Some(niche) = ls.get(id).niche else { panic!("expected bool niche") };
    assert_eq!(niche.available(ls.ptr_bytes()), 254, "bool: 0 and 1 are valid, 254 values are a niche");
    let never = g.n(PNode::Never);
    let Ok(id) = lay(&w, &mut g, &mut ls, never) else { panic!("expected valid layout") };
    assert!(ls.get(id).is_zst() && ls.get(id).uninhabited, "`!` is zero-sized and uninhabited");
}

#[test]
fn null_pointer_optimisation_holds_for_every_guaranteed_type() {
    let mut w = World::default();
    let option = w.option();
    // `core`'s shapes: `NonNull<T> { pointer: *const T }` with
    // `rustc_layout_scalar_valid_range_start(1)`; `Unique<T> { pointer: NonNull<T>,
    // _marker: PhantomData<T> }`; `Box<T, A = Global>(Unique<T>, A)`;
    // `NonZero<u32>(NonZeroU32Inner)`, the inner `struct(u32)` with the range start 1.
    let phantom = w.strukt(1, &[], ReprAttrs::RUST);
    let nonnull = w.strukt(1, &[F::RawP(0)], ReprAttrs { transparent: true, ..ReprAttrs::RUST });
    w.def_mut(nonnull).valid = ValidRange { start: Some(1), end: None };
    let unique = w.strukt(1, &[F::AdtP(nonnull, 0), F::AdtP(phantom, 0)], ReprAttrs { transparent: true, ..ReprAttrs::RUST });
    let global = w.strukt(0, &[], ReprAttrs::RUST);
    let boxed = w.strukt(1, &[F::AdtP(unique, 0), F::Adt0(global)], ReprAttrs::RUST);
    let inner = w.strukt(0, &[F::Leaf(U32)], ReprAttrs::RUST);
    w.def_mut(inner).valid = ValidRange { start: Some(1), end: None };
    let nonzero = w.strukt(0, &[F::Adt0(inner)], ReprAttrs { transparent: true, ..ReprAttrs::RUST });

    let mut g = G::new();
    let mut ls = Layouts::new_in(Global);
    let u8_ = g.n(U8);
    let u32_ = g.n(U32);
    let slice = g.n(PNode::Slice(u8_));
    let s = g.n(PNode::Str);
    let unit = g.tuple(&[]);
    let Ok(fn_args) = g.t.intern_list(&[unit]) else { panic!("failed to intern type list") };
    let cases: Vec<(&str, PTy, u64)> = vec![
        ("&T", g.r(u8_), 8),
        ("&mut T", g.n(PNode::Ref(Mutbl::Mut, u32_)), 8),
        ("Box<T>", g.adt(boxed, &[u8_]), 8),
        ("NonNull<T>", g.adt(nonnull, &[u8_]), 8),
        ("fn()", g.n(PNode::FnPtr(fn_args, blaze_typeck::FnPtrHeader::RUST)), 8),
        ("NonZero<u32>", g.adt(nonzero, &[]), 4),
        ("&[u8]", g.r(slice), 16),
        ("&str", g.r(s), 16),
        ("NonNull<[u8]>", g.adt(nonnull, &[slice]), 16),
    ];
    for (name, t, size) in cases {
        let opt = g.adt(option, &[t]);
        let Ok(tid) = lay(&w, &mut g, &mut ls, t) else { panic!("expected valid layout") };
        let Ok(oid) = lay(&w, &mut g, &mut ls, opt) else { panic!("expected valid layout") };
        assert_eq!(ls.get(tid).size, size, "{name}: its size");
        assert_eq!(ls.get(oid).size, size, "Option<{name}> has {name}'s size (the guaranteed niche)");
        assert_eq!(ls.get(oid).align, ls.get(tid).align, "Option<{name}> has {name}'s alignment");
        none_is_zero_at(&ls, oid, 0);
    }
    // A raw pointer has no null niche.
    let raw = g.n(PNode::Ptr(Mutbl::Not, u8_));
    let opt = g.adt(option, &[raw]);
    let Ok(oid) = lay(&w, &mut g, &mut ls, opt) else { panic!("expected valid layout") };
    assert_eq!(ls.get(oid).size, 16, "a raw pointer may be null: Option<*const T> needs a tag");
}

/// Trait objects (codegen.md, "Trait objects: vtables and dynamic calls"; the Reference,
/// "Trait objects" and "Dynamically sized types": a pointer to a trait object is a wide pointer,
/// the data address and the vtable's): `&dyn Tr`, `&mut dyn Tr`, `*const dyn Tr` and
/// `Box<dyn Tr>` are 16 bytes aligned to 8, the vtable word at 8 a full-range address; the
/// niche of `Option<&dyn Tr>` and `Option<Box<dyn Tr>>` is the data word (the guaranteed
/// null-pointer optimisation, std's `option` "Representation"), as a thin pointer's; a raw one
/// has none. `dyn Tr + Send` lays out as `dyn Tr`. `dyn Tr` itself is unsized ([`Tail::Dyn`]):
/// no static size (`size_of_val` is the vtable's); a struct ending in one keeps its prefix's
/// end (`dyn_tails_keep_the_prefix_end_unrounded`).
#[test]
fn trait_object_pointers_are_two_words_with_the_niche_in_the_data_word() {
    let mut w = World::default();
    let option = w.option();
    let phantom = w.strukt(1, &[], ReprAttrs::RUST);
    let nonnull = w.strukt(1, &[F::RawP(0)], ReprAttrs { transparent: true, ..ReprAttrs::RUST });
    w.def_mut(nonnull).valid = ValidRange { start: Some(1), end: None };
    let unique = w.strukt(1, &[F::AdtP(nonnull, 0), F::AdtP(phantom, 0)], ReprAttrs { transparent: true, ..ReprAttrs::RUST });
    let global = w.strukt(0, &[], ReprAttrs::RUST);
    let boxed = w.strukt(1, &[F::AdtP(unique, 0), F::Adt0(global)], ReprAttrs::RUST);
    let tail = w.strukt(1, &[F::Leaf(U8), F::P(0)], ReprAttrs::RUST);
    let mut g = G::new();
    let mut ls = Layouts::new_in(Global);
    let principal = g.n(PNode::ExTrait(ItemKey(0x77), List::EMPTY));
    let send = g.n(PNode::ExAuto(ItemKey(0x78)));
    let Ok(l) = g.t.intern_list(&[principal]) else { panic!("failed to intern type list") };
    let dyn_tr = g.n(PNode::Dynamic(l));
    let Ok(l) = g.t.intern_list(&[principal, send]) else { panic!("failed to intern type list") };
    let dyn_send = g.n(PNode::Dynamic(l));
    let cases: Vec<(&str, PTy, bool)> = vec![
        ("&dyn Tr", g.r(dyn_tr), true),
        ("&mut dyn Tr", g.n(PNode::Ref(Mutbl::Mut, dyn_tr)), true),
        ("&(dyn Tr + Send)", g.r(dyn_send), true),
        ("Box<dyn Tr>", g.adt(boxed, &[dyn_tr]), true),
        ("*const dyn Tr", g.n(PNode::Ptr(Mutbl::Not, dyn_tr)), false),
    ];
    for (name, t, niche) in cases {
        let Ok(tid) = lay(&w, &mut g, &mut ls, t) else { panic!("expected valid layout") };
        assert_eq!(size_align(&ls, tid), (16, 8), "{name}: two words");
        let (addr, meta) = ls.get(tid).pair.unwrap_or_else(|| panic!("{name}: a pair"));
        assert_eq!(meta, Scalar::full(Prim::Ptr), "{name}: the vtable word is an address");
        assert_eq!(addr.prim, Prim::Ptr, "{name}: the data word is an address");
        let opt = g.adt(option, &[t]);
        let Ok(oid) = lay(&w, &mut g, &mut ls, opt) else { panic!("expected valid layout") };
        if niche {
            assert_eq!(ls.get(oid).size, 16, "Option<{name}> is {name}'s size");
            none_is_zero_at(&ls, oid, 0);
        } else {
            assert_eq!(ls.get(oid).size, 24, "a raw {name} may be null: Option of it needs a tag");
        }
    }
    let Ok(did) = lay(&w, &mut g, &mut ls, dyn_tr) else { panic!("expected valid layout") };
    assert_eq!(ls.get(did).tail, Tail::Dyn, "dyn Tr is unsized");
    assert_eq!(ls.size_of_val(did, 0), None, "dyn Tr's size is its vtable's, never the type's");
    assert_eq!(ls.dyn_prefix(did), Some(DynPrefix { tail_at: 0, align: 0 }), "a bare dyn Tr is the empty prefix");
    let ends_in_dyn = g.adt(tail, &[dyn_tr]);
    let r = g.r(ends_in_dyn);
    assert!(lay(&w, &mut g, &mut ls, r).is_ok(), "a pointer to it is still two words: it lays out no tail");
    dyn_tails_keep_the_prefix_end_unrounded(&mut w, &mut g, &mut ls, tail, dyn_tr);
}

/// "Type layout": a struct ending in a trait object (`ArcInner<dyn Tr>`) places its sized fields
/// at static offsets, and the trait object at the prefix's end rounded up to the vtable's
/// alignment, a run-time value (crate::dyn_tail). Its row keeps the end unrounded and the
/// prefix's alignment: `S<dyn Tr> { a: u8, t: dyn Tr }` ends at 1 aligned to 1; `ArcInner<dyn
/// Tr> { strong: u64, weak: u8, data: dyn Tr }` ends at 9 aligned to 8 (not 16: the rounding is
/// the vtable's). A struct whose last field is itself such a struct is a chain of two levels
/// (`dyn_chain`; its run-time size is crate::dyn_tail's, run in
/// tests/objects/nested_dyn_tail.rs); a packed one is refused by name. A wrong version that rounded the prefix's end to its own alignment would
/// give 16 for the second; one that kept the old refusal fails the first `unwrap`.
fn dyn_tails_keep_the_prefix_end_unrounded(w: &mut World, g: &mut G, ls: &mut Layouts<Global>, tail: ItemKey, dyn_tr: PTy) {
    let ends_in_dyn = g.adt(tail, &[dyn_tr]);
    let Ok(id) = lay(w, g, ls, ends_in_dyn) else { panic!("expected valid layout") };
    assert_eq!(ls.get(id).tail, Tail::Dyn, "S<dyn Tr> ends in a trait object");
    assert_eq!(ls.dyn_prefix(id), Some(DynPrefix { tail_at: 1, align: 0 }), "S<dyn Tr>: the u8 ends at 1");
    assert_eq!(ls.size_of_val(id, 0), None, "its size is the vtable's, read at run time");
    let arc_inner = w.strukt(1, &[F::Leaf(U64), F::Leaf(U8), F::P(0)], ReprAttrs::RUST);
    let t = g.adt(arc_inner, &[dyn_tr]);
    let Ok(id) = lay(w, g, ls, t) else { panic!("expected valid layout") };
    assert_eq!(ls.field_offset(id, 0), Some(0), "the u64 first");
    assert_eq!(ls.field_offset(id, 1), Some(8), "then the u8");
    assert_eq!(ls.dyn_prefix(id), Some(DynPrefix { tail_at: 9, align: 3 }), "ArcInner<dyn Tr>: ends at 9, aligned to 8");
    let outer = w.strukt(1, &[F::Leaf(U8), F::AdtP(tail, 0)], ReprAttrs::RUST);
    let t = g.adt(outer, &[dyn_tr]);
    let Ok(id) = lay(w, g, ls, t) else { panic!("expected valid layout") };
    let Some(chain) = ls.dyn_chain(id) else { panic!("Outer<dyn Tr> ends in a trait object") };
    assert_eq!(
        chain.levels(),
        [DynPrefix { tail_at: 1, align: 0 }, DynPrefix { tail_at: 1, align: 0 }],
        "Outer<dyn Tr>: its S at 1 (S's static alignment 1), then S's own level"
    );
    // The variant records its nested dyn tail before packed placement refuses it.
    let bad = w.def(AdtKind::Enum, 1, &[&[F::P(0)], &[]], ReprAttrs { packed: Some(0), ..ReprAttrs::RUST });
    let t = g.adt(bad, &[ends_in_dyn]);
    let before = ls.mark();
    let Err(refused) = lay(w, g, ls, t) else { panic!("expected layout refusal") };
    assert!(matches!(refused.why, Refusal::Unsupported(what) if what.contains("packed")), "{refused:?}");
    assert!(ls.mark() == before);
    let packed = w.strukt(1, &[F::Leaf(U8), F::P(0)], ReprAttrs { packed: Some(0), ..ReprAttrs::RUST });
    let t = g.adt(packed, &[dyn_tr]);
    let Err(refused) = lay(w, g, ls, t) else { panic!("expected layout refusal") };
    assert!(matches!(refused.why, Refusal::Unsupported(what) if what.contains("packed")), "{refused:?}");
}

/// rustc's `size_and_align_of_dst` for a slice or `str` tail: `round_up(tail_at + len * stride,
/// align)`, where `tail_at` is the tail field's own offset and `align` includes the element's.
/// The row's `size` is that offset, unrounded: `P { a: u64, b: u8, t: [u8] }` keeps 9 (not 16),
/// so lengths 0, 3, 7, 8 are 16, 16, 16, 24; `Q { a: u8, t: [u32] }` has its tail at 4 and length
/// 2 is 12; a bare `[u16]` of 5 is 10. Nesting adds offsets: `Outer { a: u8, p: P<[u8]> }` has
/// `p` at 8 and its tail at 17, so length 3 is 24; a `repr(transparent)` wrapper of `P` keeps
/// 9, so length 3 is 16 (the last field's offset, 0, would give 8). A version that rounded the
/// prefix first gives 24 for `P` of 3. Prints nothing; a failure names the case.
#[test]
fn slice_tails_round_once_from_the_tails_offset() {
    let mut w = World::default();
    let s3 = w.strukt(1, &[F::Leaf(U64), F::Leaf(U8), F::P(0)], ReprAttrs::RUST);
    let s2 = w.strukt(1, &[F::Leaf(U8), F::P(0)], ReprAttrs::RUST);
    let outer = w.strukt(1, &[F::Leaf(U8), F::AdtP(s3, 0)], ReprAttrs::RUST);
    let wrap = w.strukt(1, &[F::AdtP(s3, 0)], ReprAttrs { transparent: true, ..ReprAttrs::RUST });
    let mut g = G::new();
    let mut ls = Layouts::new_in(Global);
    let (u8_, u16_, u32_) = (g.n(U8), g.n(U16), g.n(U32));
    let (bytes, halves, words) = (g.n(PNode::Slice(u8_)), g.n(PNode::Slice(u16_)), g.n(PNode::Slice(u32_)));
    let p = g.adt(s3, &[bytes]);
    let Ok(pid) = lay(&w, &mut g, &mut ls, p) else { panic!("expected valid layout") };
    assert_eq!((ls.field_offset(pid, 2), ls.get(pid).size, ls.get(pid).align_bytes()), (Some(9), 9, 8), "P: the tail at 9, unrounded, aligned to 8");
    for (len, want) in [(0, 16), (3, 16), (7, 16), (8, 24)] {
        assert_eq!(ls.size_of_val(pid, len), Some(want), "P of length {len}");
    }
    let q = g.adt(s2, &[words]);
    let Ok(qid) = lay(&w, &mut g, &mut ls, q) else { panic!("expected valid layout") };
    assert_eq!(ls.field_offset(qid, 1), Some(4), "Q: the [u32] at 4");
    assert_eq!(ls.size_of_val(qid, 2), Some(12), "Q of length 2");
    let Ok(hid) = lay(&w, &mut g, &mut ls, halves) else { panic!("expected valid layout") };
    assert_eq!(ls.size_of_val(hid, 5), Some(10), "[u16] of length 5");
    let o = g.adt(outer, &[bytes]);
    let Ok(oid) = lay(&w, &mut g, &mut ls, o) else { panic!("expected valid layout") };
    assert_eq!((ls.field_offset(oid, 1), ls.get(oid).size), (Some(8), 17), "Outer: p at 8, its tail at 17");
    assert_eq!(ls.size_of_val(oid, 3), Some(24), "Outer of length 3");
    let t = g.adt(wrap, &[bytes]);
    let Ok(tid) = lay(&w, &mut g, &mut ls, t) else { panic!("expected valid layout") };
    assert_eq!(ls.size_of_val(tid, 3), Some(16), "transparent P of length 3");
}

/// Pattern types (typeck.md, "Pattern types") narrow their base's valid range, so an enclosing
/// enum finds the niche: core's `NonZero<u32>` holds `u32 is 1..=u32::MAX`, `NonNull<u8>`
/// `*const u8 is !null` (the address `1..=usize::MAX`), and `Option` of either is its size.
/// A signed bound sign-extended past the width (`i8 is -1..=-1`) is kept to the width, and a
/// base with its own valid range (`bool is 1..=1`) is refused rather than widened.
#[test]
fn pattern_types_give_their_range_as_a_niche() {
    let mut w = World::default();
    let option = w.option();
    let mut g = G::new();
    let mut ls = Layouts::new_in(Global);
    let range = |g: &mut G, base: PNode, start: u128, end: u128| {
        let b = g.n(base);
        let s = g.n(PNode::ConstValue { ty: b, bits: start });
        let e = g.n(PNode::ConstValue { ty: b, bits: end });
        let Ok(l) = g.t.intern_list(&[s, e]) else { panic!("failed to intern type list") };
        g.n(PNode::Pat(b, l))
    };
    let nz = range(&mut g, U32, 1, u128::from(u32::MAX));
    let o = g.adt(option, &[nz]);
    let Ok(oid) = lay(&w, &mut g, &mut ls, o) else { panic!("expected valid layout") };
    assert_eq!(ls.get(oid).size, 4, "Option<u32 is 1..> is four bytes");
    none_is_zero_at(&ls, oid, 0);
    let u8_ = g.n(U8);
    let raw = g.n(PNode::Ptr(Mutbl::Not, u8_));
    let addr = g.n(PNode::Uint(UintTy::Usize));
    let Ok(nn) = g.t.pattern(raw, addr, 64, &[(1, u128::from(u64::MAX))]) else { panic!("failed to intern non-null pattern") };
    let o = g.adt(option, &[nn]);
    let Ok(oid) = lay(&w, &mut g, &mut ls, o) else { panic!("expected valid layout") };
    assert_eq!(ls.get(oid).size, 8, "Option<*const u8 is !null> is one pointer");
    none_is_zero_at(&ls, oid, 0);
    // `i8 is -1..=-1` with its bound sign-extended to 128 bits: kept to 8 bits, one valid value.
    let minus_one = range(&mut g, PNode::Int(blaze_typeck::IntTy::I8), u128::MAX, u128::MAX);
    let Ok(id) = lay(&w, &mut g, &mut ls, minus_one) else { panic!("expected valid layout") };
    let Some(s) = ls.get(id).scalar else { panic!("expected scalar layout") };
    assert_eq!((s.valid.start, s.valid.end), (0xff, 0xff));
    let b = range(&mut g, PNode::Bool, 1, 1);
    assert!(lay(&w, &mut g, &mut ls, b).is_ok(), "a bool base takes the pattern's range");
}

#[test]
fn disjoint_patterns_and_structural_digests_keep_the_base_abi() -> Result<(), super::LayoutError> {
    let w = World::default();
    let mut g = G::new();
    let mut ls = Layouts::new_in(Global);
    let byte = g.n(U8);
    let tuple = g.tuple(&[byte, byte]);
    let error = |ty, e| super::LayoutError { ty, why: Refusal::checked_type(e) };
    let ranges = g.t.pattern(byte, byte, 8, &[(1, 2), (7, 8)]).map_err(|e| error(byte, e))?;
    let set = g.t.pattern_const_set(tuple, &[u128::MAX]).map_err(|e| error(tuple, e))?;
    for (ty, base) in [(ranges, byte), (set, tuple)] {
        let id = lay(&w, &mut g, &mut ls, ty)?;
        let original = lay(&w, &mut g, &mut ls, base)?;
        assert_eq!(size_align(&ls, id), size_align(&ls, original));
        assert_eq!(ls.get(id).call_ty, base);
        assert_eq!(ls.get(id).niche, None);
    }
    Ok(())
}

#[test]
fn pointer_patterns_require_usize_bounds() -> Result<(), super::LayoutError> {
    let w = World::default();
    let mut g = G::new();
    let byte = g.n(U8);
    let addr = g.n(PNode::Uint(UintTy::Usize));
    let pointers = [g.n(PNode::Ptr(Mutbl::Not, byte)), g.r(byte), g.n(PNode::OutRef(byte))];
    for (width, integer) in [(PtrBytes::B4, g.n(U32)), (PtrBytes::B8, g.n(U64))] {
        let mut ls = Layouts::with_target_layout_in(TargetLayout::new(width), Global);
        let max = super::mask(width.bits());
        let [lo, hi] = [1, max].map(|bits| g.n(PNode::ConstValue { ty: addr, bits }));
        for base in pointers {
            let refined = g.pattern(base, &[lo, hi]);
            let id = lay(&w, &mut g, &mut ls, refined)?;
            assert_eq!(ls.get(id).scalar.map(|s| s.valid), Some(super::WrappingRange { start: 1, end: max }));
            for ty in [base, integer] {
                let wrong = g.n(PNode::ConstValue { ty, bits: max });
                let bad = g.pattern(base, &[lo, wrong]);
                assert!(matches!(lay(&w, &mut g, &mut ls, bad), Err(super::LayoutError { why: Refusal::Malformed(_), .. })));
            }
        }
    }
    Ok(())
}

#[test]
fn niches_of_bool_and_char_and_nesting() {
    let mut w = World::default();
    let option = w.option();
    let mut g = G::new();
    let mut ls = Layouts::new_in(Global);
    let b = g.n(PNode::Bool);
    let ob = g.adt(option, &[b]);
    let Ok(id) = lay(&w, &mut g, &mut ls, ob) else { panic!("expected valid layout") };
    assert_eq!(ls.get(id).size, 1);
    assert_eq!(ls.tag_write(id, 0).map(|write| write.value), Some(2), "Option<bool>::None is the first value past 1");
    let oob = g.adt(option, &[ob]);
    let Ok(id2) = lay(&w, &mut g, &mut ls, oob) else { panic!("expected valid layout") };
    assert_eq!(ls.get(id2).size, 1, "Option<Option<bool>> still fits a byte");
    // rustc's `Niche::reserve` for one value: the side nearer zero as a signed number
    // (compiler/rustc_abi, `count == 1`): below 0 is -1, nearer than 3.
    assert_eq!(ls.tag_write(id2, 0).map(|write| write.value), Some(0xff));
    assert_eq!(ls.variant_of_tag(id2, 2), Some(1), "2 is Some(None)");
    let c = g.n(PNode::Char);
    let oc = g.adt(option, &[c]);
    let Ok(id) = lay(&w, &mut g, &mut ls, oc) else { panic!("expected valid layout") };
    assert_eq!(ls.get(id).size, 4);
    assert_eq!(ls.tag_write(id, 0).map(|write| write.value), Some(0xFFFF_FFFF), "Option<char>::None is rustc's -1 (next down is nearer zero)");
}

#[test]
fn unsafe_cell_hides_its_niche() {
    let mut w = World::default();
    let option = w.option();
    let cell = w.strukt(1, &[F::P(0)], ReprAttrs { transparent: true, hide_niche: true, ..ReprAttrs::RUST });
    let mut g = G::new();
    let mut ls = Layouts::new_in(Global);
    let u8_ = g.n(U8);
    let r = g.r(u8_);
    let c = g.adt(cell, &[r]);
    let oc = g.adt(option, &[c]);
    let Ok(id) = lay(&w, &mut g, &mut ls, oc) else { panic!("expected valid layout") };
    assert_eq!(ls.get(id).size, 16, "Option<UnsafeCell<&u8>> uses no niche of its field");

    let mut wasm = Layouts::with_ptr_bytes_in(4, Global);
    let Ok(id) = lay(&w, &mut g, &mut wasm, c) else { panic!("expected a cell layout") };
    assert_eq!(wasm.get(id).scalar, Some(Scalar { prim: Prim::Ptr, valid: super::WrappingRange::full(32) }));
    assert!(wasm.get(id).niche.is_none());
}

#[test]
fn pointer_placement_accounts_for_array_stride_and_enclosing_offsets() -> Result<(), super::LayoutError> {
    let mut w = World::default();
    let packed = ReprAttrs { c: true, packed: Some(0), ..ReprAttrs::RUST };
    let first = w.strukt(1, &[F::RawP(0), F::Leaf(U8)], packed);
    let last = w.strukt(1, &[F::Leaf(U8), F::RawP(0)], packed);
    let outer = w.strukt(2, &[F::P(0), F::P(1)], ReprAttrs { c: true, align: Some(3), ..ReprAttrs::RUST });
    let mut g = G::new();
    let mut ls = Layouts::with_target_layout_in(TargetLayout::new(PtrBytes::B8), Global);
    let byte = g.n(U8);
    let elem = g.adt(first, &[byte]);
    let array = g.array(elem, 2);
    let id = lay(&w, &mut g, &mut ls, array)?;
    assert_eq!(ls.field_offset(id, 1), Some(9));
    assert!(matches!(ls.ptr_placement(array)?, super::PtrPlacement::Mixed));

    let prefix = g.array(byte, 7);
    let inner = g.adt(last, &[byte]);
    let aligned = g.adt(outer, &[prefix, inner]);
    let id = lay(&w, &mut g, &mut ls, aligned)?;
    assert_eq!(ls.field_offset(id, 1), Some(7));
    assert!(matches!(ls.ptr_placement(aligned)?, super::PtrPlacement::Offset(0)));
    Ok(())
}

#[test]
fn repr_rust_orders_by_decreasing_alignment_and_repr_c_by_declaration() {
    let mut w = World::default();
    let fs = [F::Leaf(U8), F::Leaf(U32), F::Leaf(U16)];
    let rust = w.strukt(0, &fs, ReprAttrs::RUST);
    let c = w.strukt(0, &fs, ReprAttrs { c: true, ..ReprAttrs::RUST });
    let packed = w.strukt(0, &fs, ReprAttrs { packed: Some(0), ..ReprAttrs::RUST });
    let packed2 = w.strukt(0, &fs, ReprAttrs { packed: Some(1), ..ReprAttrs::RUST });
    let aligned = w.strukt(0, &fs, ReprAttrs { align: Some(4), ..ReprAttrs::RUST });
    let mut g = G::new();
    let mut ls = Layouts::new_in(Global);
    let offs = |ls: &Layouts<Global>, id| [0, 1, 2].map(|f| match ls.field_offset(id, f) {
        Some(offset) => offset,
        None => panic!("missing offset for field {f}"),
    });

    let t = g.adt(rust, &[]);
    let Ok(id) = lay(&w, &mut g, &mut ls, t) else { panic!("expected valid layout") };
    assert_eq!((offs(&ls, id), size_align(&ls, id)), ([6, 0, 4], (8, 4)), "repr(Rust): u32, u16, u8");
    let t = g.adt(c, &[]);
    let Ok(id) = lay(&w, &mut g, &mut ls, t) else { panic!("expected valid layout") };
    assert_eq!((offs(&ls, id), size_align(&ls, id)), ([0, 4, 8], (12, 4)), "repr(C): declaration order, padded");
    let t = g.adt(packed, &[]);
    let Ok(id) = lay(&w, &mut g, &mut ls, t) else { panic!("expected valid layout") };
    assert_eq!((offs(&ls, id), size_align(&ls, id)), ([0, 1, 5], (7, 1)), "repr(packed): no padding");
    let t = g.adt(packed2, &[]);
    let Ok(id) = lay(&w, &mut g, &mut ls, t) else { panic!("expected valid layout") };
    assert_eq!((offs(&ls, id), size_align(&ls, id)), ([0, 2, 6], (8, 2)), "repr(packed(2)): alignment capped at 2");
    let t = g.adt(aligned, &[]);
    let Ok(id) = lay(&w, &mut g, &mut ls, t) else { panic!("expected valid layout") };
    assert_eq!(size_align(&ls, id), (16, 16), "repr(align(16)) raises the alignment and rounds the size");
}

#[test]
fn unions_arrays_tuples_and_zero_sized_types() {
    let mut w = World::default();
    let un = w.def(AdtKind::Union, 0, &[&[F::Leaf(U8), F::Leaf(U64)]], ReprAttrs::RUST);
    let unit = w.strukt(0, &[], ReprAttrs::RUST);
    let mut g = G::new();
    let mut ls = Layouts::new_in(Global);
    let t = g.adt(un, &[]);
    let Ok(id) = lay(&w, &mut g, &mut ls, t) else { panic!("expected valid layout") };
    assert_eq!((size_align(&ls, id), ls.field_offset(id, 1)), ((8, 8), Some(0)), "a union: fields at 0, the largest size");
    assert!(ls.get(id).niche.is_none(), "a union has no niche");
    let u16_ = g.n(U16);
    let arr = g.array(u16_, 3);
    let Ok(id) = lay(&w, &mut g, &mut ls, arr) else { panic!("expected valid layout") };
    assert_eq!((size_align(&ls, id), ls.field_offset(id, 2)), ((6, 2), Some(4)), "[u16; 3]: stride 2");
    let empty = g.array(u16_, 0);
    let Ok(id) = lay(&w, &mut g, &mut ls, empty) else { panic!("expected valid layout") };
    assert_eq!(size_align(&ls, id), (0, 2), "[u16; 0] is zero-sized with u16's alignment");
    let u = g.adt(unit, &[]);
    let t0 = g.tuple(&[]);
    for t in [u, t0] {
        let Ok(id) = lay(&w, &mut g, &mut ls, t) else { panic!("expected valid layout") };
        assert!(ls.get(id).is_zst(), "a unit struct and () are zero-sized");
    }
    let u8_ = g.n(U8);
    let u64_ = g.n(U64);
    let tup = g.tuple(&[u8_, u64_, u8_]);
    let Ok(id) = lay(&w, &mut g, &mut ls, tup) else { panic!("expected valid layout") };
    assert_eq!(size_align(&ls, id), (16, 8), "(u8, u64, u8): reordered, 16 bytes");
    let slice = g.n(PNode::Slice(u64_));
    let Ok(id) = lay(&w, &mut g, &mut ls, slice) else { panic!("expected valid layout") };
    assert_eq!(ls.get(id).tail, Tail::Slice { stride: 8 });
    assert_eq!(ls.size_of_val(id, 3), Some(24), "size_of_val of [u64] of length 3");
}

#[test]
fn transparent_fields_and_direct_tags_preserve_uninhabited_variants() {
    let mut w = World::default();
    let repr = ReprAttrs { transparent: true, ..ReprAttrs::RUST };
    let empty = w.strukt(0, &[F::Leaf(PNode::Never)], repr);
    let wrapped = w.strukt(0, &[F::Leaf(U32), F::Leaf(PNode::Never)], repr);
    let key = w.def(AdtKind::Enum, 0, &[&[F::Adt0(empty)], &[], &[]], ReprAttrs::RUST);
    w.def_mut(key).discrs = vec![Some(256), Some(0), Some(1)];
    let mut g = G::new();
    let mut ls = Layouts::new_in(Global);
    for k in [empty, wrapped] {
        let t = g.adt(k, &[]);
        let Ok(id) = lay(&w, &mut g, &mut ls, t) else { panic!("expected valid layout") };
        assert!(ls.get(id).uninhabited);
    }
    let t = g.adt(key, &[]);
    let Ok(id) = lay(&w, &mut g, &mut ls, t) else { panic!("expected valid layout") };
    assert_eq!(ls.get(id).size, 1);
    assert_eq!(ls.variant_of_tag(id, 0), Some(1));
}

#[test]
fn enum_tags_follow_their_rules() {
    let mut w = World::default();
    let option = w.option();
    let three = w.def(AdtKind::Enum, 0, &[&[], &[], &[]], ReprAttrs::RUST);
    let ordering = w.def(AdtKind::Enum, 0, &[&[], &[], &[]], ReprAttrs { int: Some(IntRepr::Signed(IntTy::I8)), ..ReprAttrs::RUST });
    w.def_mut(ordering).discrs = vec![Some(-1), Some(0), Some(1)];
    let c_less = w.def(AdtKind::Enum, 0, &[&[], &[]], ReprAttrs { c: true, ..ReprAttrs::RUST });
    let u8_fields = w.def(AdtKind::Enum, 0, &[&[F::Leaf(U32)], &[F::Leaf(U8)]], ReprAttrs { int: Some(IntRepr::Unsigned(UintTy::U8)), ..ReprAttrs::RUST });
    let c_fields = w.def(AdtKind::Enum, 0, &[&[F::Leaf(U8)], &[F::Leaf(U64)]], ReprAttrs { c: true, ..ReprAttrs::RUST });
    let rust_fields = w.def(AdtKind::Enum, 0, &[&[F::Leaf(U8), F::Leaf(U64)], &[F::Leaf(U16)]], ReprAttrs::RUST);
    let result_never = w.def(AdtKind::Enum, 0, &[&[F::Leaf(U64)], &[F::Leaf(PNode::Never)]], ReprAttrs::RUST);
    let mut g = G::new();
    let mut ls = Layouts::new_in(Global);

    let t = g.adt(three, &[]);
    let Ok(id) = lay(&w, &mut g, &mut ls, t) else { panic!("expected valid layout") };
    assert_eq!(ls.get(id).size, 1, "a field-less enum of 3 variants: a u8 tag");
    assert_eq!(ls.tag_write(id, 2).map(|write| write.value), Some(2));
    let t = g.adt(ordering, &[]);
    let Ok(id) = lay(&w, &mut g, &mut ls, t) else { panic!("expected valid layout") };
    assert_eq!(ls.tag_write(id, 0).map(|write| write.value), Some(0xff), "repr(i8) -1 is 0xff");
    assert_eq!(ls.discriminant(id, 0), Some(-1));
    let o = g.adt(option, &[t]);
    let Ok(oid) = lay(&w, &mut g, &mut ls, o) else { panic!("expected valid layout") };
    assert_eq!(ls.get(oid).size, 1, "Option<Ordering> uses the tag's niche");
    assert_eq!(ls.tag_write(oid, 0).map(|write| write.value), Some(0xfe), "None is -2, the tie below");
    let t = g.adt(c_less, &[]);
    let Ok(id) = lay(&w, &mut g, &mut ls, t) else { panic!("expected valid layout") };
    assert_eq!(size_align(&ls, id), (4, 4), "a field-less repr(C) enum is C's int");
    let t = g.adt(u8_fields, &[]);
    let Ok(id) = lay(&w, &mut g, &mut ls, t) else { panic!("expected valid layout") };
    let Some(a) = ls.variant(id, 0) else { panic!("expected variant layout") };
    assert_eq!((size_align(&ls, id), ls.field_offset(a, 0)), ((8, 4), Some(4)), "repr(u8): each variant a repr(C) struct after the tag");
    let t = g.adt(c_fields, &[]);
    let Ok(id) = lay(&w, &mut g, &mut ls, t) else { panic!("expected valid layout") };
    let Some(a) = ls.variant(id, 0) else { panic!("expected variant layout") };
    assert_eq!((size_align(&ls, id), ls.field_offset(a, 0)), ((16, 8), Some(8)), "repr(C): tag, then the union at its alignment");
    let t = g.adt(rust_fields, &[]);
    let Ok(id) = lay(&w, &mut g, &mut ls, t) else { panic!("expected valid layout") };
    let Some(a) = ls.variant(id, 0) else { panic!("expected variant layout") };
    assert_eq!(
        (size_align(&ls, id), ls.field_offset(a, 0), ls.field_offset(a, 1)),
        ((16, 8), Some(1), Some(8)),
        "repr(Rust) tagged: after the tag, increasing alignment"
    );
    let t = g.adt(result_never, &[]);
    let Ok(id) = lay(&w, &mut g, &mut ls, t) else { panic!("expected valid layout") };
    assert_eq!((ls.get(id).size, ls.get(id).variants), (8, Variants::Single { index: 0 }), "an absent variant takes no tag");
}

#[test]
fn a_type_that_holds_itself_by_value_is_refused() {
    let mut w = World::default();
    let key = ItemKey(0x1000);
    let s = w.strukt(0, &[F::Leaf(U8), F::Adt0(key)], ReprAttrs::RUST);
    assert_eq!(s, key);
    let by_ref = w.def(AdtKind::Struct, 0, &[&[F::Leaf(U8)]], ReprAttrs::RUST);
    let mut g = G::new();
    let mut ls = Layouts::new_in(Global);
    let t = g.adt(s, &[]);
    let Err(error) = lay(&w, &mut g, &mut ls, t) else { panic!("expected layout refusal") };
    assert!(matches!(error.why, Refusal::Recursive), "{error}");
    let t = g.adt(by_ref, &[]);
    assert!(lay(&w, &mut g, &mut ls, t).is_ok());
}

#[test]
fn string_const_set_keeps_the_wide_reference_layout() -> Result<(), super::LayoutError> {
    let w = World::default();
    let mut g = G::new();
    let mut ls = Layouts::new_in(Global);
    let text = g.n(PNode::Str);
    let ty = g.r(text);
    let Ok(refined) = g.t.pattern_const_set(ty, &[17, u128::MAX]) else { panic!("failed to intern string value set") };
    let id = lay(&w, &mut g, &mut ls, refined)?;
    let base = lay(&w, &mut g, &mut ls, ty)?;
    assert_eq!(*ls.get(id), super::Layout { ty: refined, ..*ls.get(base) });
    Ok(())
}

#[test]
fn disjoint_isize_accepts_sign_extended_negative_bounds_at_both_pointer_widths() -> Result<(), super::LayoutError> {
    let w = World::default();
    let mut g = G::new();
    let ty = g.n(PNode::Int(IntTy::Isize));
    let [neg, pos] = [u128::from_le_bytes((-2_i128).to_le_bytes()), 3].map(|bits| g.n(PNode::ConstValue { ty, bits }));
    let refined = g.pattern(ty, &[neg, neg, pos, pos]);
    for width in [PtrBytes::B4, PtrBytes::B8] {
        let mut ls = Layouts::with_target_layout_in(TargetLayout::new(width), Global);
        let base = lay(&w, &mut g, &mut ls, ty)?;
        let id = lay(&w, &mut g, &mut ls, refined)?;
        assert_eq!(*ls.get(id), super::Layout { ty: refined, ..*ls.get(base) });

        // All high bits are set, but the target sign bit is clear.
        let invalid = g.n(PNode::ConstValue { ty, bits: !super::mask(width.bits()) });
        let bad = g.pattern(ty, &[invalid, invalid, pos, pos]);
        assert!(matches!(lay(&w, &mut g, &mut ls, bad), Err(super::LayoutError { why: Refusal::Malformed(_), .. })));
    }
    Ok(())
}

#[test]
fn single_u8_range_rejects_oversized_and_mistyped_bounds() {
    let w = World::default();
    let mut g = G::new();
    let mut ls = Layouts::new_in(Global);
    let byte = g.n(U8);
    let word = g.n(U32);
    let zero = g.n(PNode::ConstValue { ty: byte, bits: 0 });
    let oversized = g.n(PNode::ConstValue { ty: byte, bits: 256 });
    let mistyped = g.n(PNode::ConstValue { ty: word, bits: 1 });
    for end in [oversized, mistyped] {
        let bad = g.pattern(byte, &[zero, end]);
        assert!(matches!(lay(&w, &mut g, &mut ls, bad), Err(super::LayoutError { why: Refusal::Malformed(_), .. })));
    }
}

#[test]
fn disjoint_ranges_validate_every_bound_and_keep_the_base_layout() -> Result<(), super::LayoutError> {
    let w = World::default();
    let mut g = G::new();
    let mut ls = Layouts::new_in(Global);
    let byte = g.n(U8);
    let [lo, hi, next, end] = [1, 3, 7, 9].map(|bits| g.n(PNode::ConstValue { ty: byte, bits }));
    let refined = g.pattern(byte, &[lo, hi, next, end]);
    let base = lay(&w, &mut g, &mut ls, byte)?;
    let id = lay(&w, &mut g, &mut ls, refined)?;
    assert_eq!(*ls.get(id), super::Layout { ty: refined, ..*ls.get(base) });

    let invalid: [&[PTy]; 3] = [&[], &[lo, hi, next], &[lo, hi, next, byte]];
    for bounds in invalid {
        let bad = g.pattern(byte, bounds);
        assert!(matches!(lay(&w, &mut g, &mut ls, bad), Err(super::LayoutError { why: Refusal::Malformed(_), .. })));
    }
    Ok(())
}

#[test]
fn i7_pattern_bounds_sign_extend_only_after_logical_width_validation() -> Result<(), super::LayoutError> {
    let w = World::default();
    let mut g = G::new();
    let mut ls = Layouts::new_in(Global);
    let Some(i7) = IntTy::bits(7) else { panic!("expected a seven-bit integer") };
    let ty = g.n(PNode::Int(i7));
    let [neg, pos, oversized] = [0x7e, 2, 0xfe].map(|bits| g.n(PNode::ConstValue { ty, bits }));
    let range = g.pattern(ty, &[neg, pos]);
    let id = lay(&w, &mut g, &mut ls, range)?;
    assert_eq!(ls.get(id).scalar.map(|s| s.valid), Some(super::WrappingRange { start: 0xfe, end: 2 }));

    let disjoint = g.pattern(ty, &[neg, neg, pos, pos]);
    let base = lay(&w, &mut g, &mut ls, ty)?;
    let id = lay(&w, &mut g, &mut ls, disjoint)?;
    assert_eq!(*ls.get(id), super::Layout { ty: disjoint, ..*ls.get(base) });
    let bad = g.pattern(ty, &[oversized, oversized, pos, pos]);
    assert!(matches!(lay(&w, &mut g, &mut ls, bad), Err(super::LayoutError { why: Refusal::Malformed(_), .. })));
    Ok(())
}

#[test]
fn canonical_seven_bit_patterns_crossing_the_storage_gap_keep_the_base_niche() -> Result<(), super::LayoutError> {
    let w = World::default();
    let mut g = G::new();
    let mut ls = Layouts::new_in(Global);
    let Some(i7) = IntTy::bits(7) else { panic!("expected a seven-bit integer") };
    let Some(u7) = UintTy::bits(7) else { panic!("expected a seven-bit integer") };
    // Canonicalization turns -64..=63 into (0, 127) and 0 | 127 into (127, 0).
    let cases: [(PNode, &[(u128, u128)]); 2] = [
        (PNode::Int(i7), &[(0x40, 0x3f)]),
        (PNode::Uint(u7), &[(0, 0), (127, 127)]),
    ];
    for (node, ranges) in cases {
        let ty = g.n(node);
        let Ok(refined) = g.t.pattern(ty, ty, 7, ranges) else { panic!("failed to canonicalize seven-bit pattern") };
        let base = lay(&w, &mut g, &mut ls, ty)?;
        let id = lay(&w, &mut g, &mut ls, refined)?;
        assert!(ls.get(id).niche.is_some());
        assert_eq!(*ls.get(id), super::Layout { ty: refined, ..*ls.get(base) });
    }
    Ok(())
}

#[test]
fn single_char_range_requires_ordered_unicode_scalar_endpoints() {
    let w = World::default();
    let mut g = G::new();
    let mut ls = Layouts::new_in(Global);
    let ty = g.n(PNode::Char);
    for pair in [[0xd800, 0xe000], [0x41, 0xdfff], [0x5a, 0x41], [0x41, 0x1_0000_005a]] {
        let bounds = pair.map(|bits| g.n(PNode::ConstValue { ty, bits }));
        let bad = g.pattern(ty, &bounds);
        assert!(matches!(lay(&w, &mut g, &mut ls, bad), Err(super::LayoutError { why: Refusal::Malformed(_), .. })));
    }
}

#[test]
fn disjoint_char_ranges_require_ordered_unicode_scalar_endpoints() -> Result<(), super::LayoutError> {
    let w = World::default();
    let mut g = G::new();
    let mut ls = Layouts::new_in(Global);
    let ty = g.n(PNode::Char);
    let [lo, hi, next, end, surrogate, beyond] =
        [0, 0xd7ff, 0xe000, 0x10ffff, 0xd800, 0x110000].map(|bits| g.n(PNode::ConstValue { ty, bits }));
    let refined = g.pattern(ty, &[lo, hi, next, end]);
    let base = lay(&w, &mut g, &mut ls, ty)?;
    let id = lay(&w, &mut g, &mut ls, refined)?;
    assert_eq!(*ls.get(id), super::Layout { ty: refined, ..*ls.get(base) });
    for bounds in [[lo, surrogate, next, end], [lo, hi, surrogate, end], [lo, hi, next, beyond], [lo, hi, end, next]] {
        let bad = g.pattern(ty, &bounds);
        assert!(matches!(lay(&w, &mut g, &mut ls, bad), Err(super::LayoutError { why: Refusal::Malformed(_), .. })));
    }
    Ok(())
}

#[test]
fn symbolic_index_preserves_the_target_integer_layout() -> Result<(), super::LayoutError> {
    let w = World::default();
    let mut g = G::new();
    let word = g.n(PNode::Uint(UintTy::Usize));
    let id_ty = g.n(U32);
    let symbol = g.n(PNode::ConstValue { ty: id_ty, bits: 7 });
    let Ok(list) = g.t.intern_list(&[symbol]) else { panic!("failed to intern length ID") };
    let refined = g.n(PNode::Pat(word, list));
    for width in [PtrBytes::B4, PtrBytes::B8] {
        let mut ls = Layouts::with_target_layout_in(TargetLayout::new(width), Global);
        let base = lay(&w, &mut g, &mut ls, word)?;
        let index = lay(&w, &mut g, &mut ls, refined)?;
        assert_eq!(*ls.get(index), super::Layout { ty: refined, ..*ls.get(base) });
    }
    let mut ls = Layouts::new_in(Global);
    let boolean = g.n(PNode::Bool);
    let oversized = g.n(PNode::ConstValue { ty: id_ty, bits: 1_u128 << 32 });
    let wrong_ty = g.n(PNode::ConstValue { ty: word, bits: 7 });
    for (base, elem) in [(boolean, symbol), (word, oversized), (word, wrong_ty), (word, id_ty)] {
        let Ok(list) = g.t.intern_list(&[elem]) else { panic!("failed to intern invalid bound") };
        let bad = g.n(PNode::Pat(base, list));
        assert!(matches!(lay(&w, &mut g, &mut ls, bad), Err(super::LayoutError { why: Refusal::Malformed(_), .. })));
    }
    Ok(())
}

#[test]
fn caller_location_b4_keeps_line_and_column_after_two_words() -> Result<(), super::LayoutError> {
    use blaze_lir::builder::{Param, Variadic};
    use blaze_lir::func::{BlockKind, Conv, DataId};
    use blaze_lir::{Builder, Full, PositionField, Ty};

    let mut w = World::default();
    let mut g = G::new();
    let loc = w.strukt(1, &[F::RawP(0), F::Leaf(U32), F::Leaf(U32)], ReprAttrs::RUST);
    let path = g.n(PNode::Str);
    let ty = g.adt(loc, &[path]);
    let mut ls = Layouts::with_target_layout_in(TargetLayout::new(PtrBytes::B4), Global);
    let id = lay(&w, &mut g, &mut ls, ty)?;
    let mut b = Builder::<Global, Full>::new_in(32, Global);
    let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::PTR)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let site = crate::CallerSite { file: "src/main.rs", item: ItemKey(9), offset: 30 };
    let addr = match crate::intrinsics::caller_location_at(&mut b, &ls, id, site) {
        Ok(addr) => addr,
        Err(error) => panic!("B4 caller location: {error:?}"),
    };
    b.ret(&[addr]);
    let func = match b.finish_checked() {
        Ok(func) => func,
        Err(error) => panic!("invalid B4 caller location: {error:?}"),
    };
    let view = func.view();
    let row = DataId(1);
    assert_eq!(view.data_bytes_of(DataId(0)), b"src/main.rs\0");
    assert_eq!(view.data_bytes_of(row), &[0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    let [file] = view.data_relocs_of(row) else { panic!("expected one filename relocation") };
    assert_eq!(file.offset, 0);
    let [line, col] = view.data_positions_of(row) else { panic!("expected two source positions") };
    assert_eq!((line.offset, PositionField::from_word(line.field)), (8, Some(PositionField::Line)));
    assert_eq!((col.offset, PositionField::from_word(col.field)), (12, Some(PositionField::Col)));
    Ok(())
}

#[test]
fn array_size_and_element_count_obey_distinct_target_limits() -> Result<(), super::LayoutError> {
    let w = World::default();
    let mut g = G::new();
    let word = g.n(U32);
    let unit = g.tuple(&[]);
    let words = g.array(word, 536_870_912);
    let units = g.array(unit, u64::from(u32::MAX) + 1);
    let mut narrow = Layouts::with_target_layout_in(TargetLayout::new(PtrBytes::B4), Global);
    let mut wide = Layouts::with_target_layout_in(TargetLayout::new(PtrBytes::B8), Global);
    assert!(matches!(lay(&w, &mut g, &mut narrow, words), Err(super::LayoutError { why: Refusal::TooLarge, .. })));
    assert!(matches!(lay(&w, &mut g, &mut narrow, units), Err(super::LayoutError { why: Refusal::Malformed(_), .. })));
    for (ty, size) in [(words, 1u64 << 31), (units, 0)] {
        let id = lay(&w, &mut g, &mut wide, ty)?;
        assert_eq!(wide.get(id).size, size);
    }
    let last = g.array(unit, u64::from(u32::MAX));
    let id = lay(&w, &mut g, &mut narrow, last)?;
    assert!(narrow.get(id).is_zst());
    Ok(())
}

#[test]
fn b4_niche_fits_when_an_explicit_tag_would_overflow() -> Result<(), super::LayoutError> {
    let mut w = World::default();
    let key = w.def(AdtKind::Enum, 2, &[&[], &[F::P(0), F::P(1)]], ReprAttrs::RUST);
    let mut g = G::new();
    let mut ls = Layouts::with_target_layout_in(TargetLayout::new(PtrBytes::B4), Global);
    let byte = g.n(U8);
    let boolean = g.n(PNode::Bool);
    let bytes = g.array(byte, 2_147_483_646);
    let with_niche = g.adt(key, &[boolean, bytes]);
    let id = lay(&w, &mut g, &mut ls, with_niche)?;
    assert_eq!(ls.get(id).size, 2_147_483_647);
    assert!(matches!(ls.get(id).variants, Variants::Multiple { encoding: TagEncoding::Niche { untagged: 1, .. }, .. }));
    let without_niche = g.adt(key, &[byte, bytes]);
    assert!(matches!(lay(&w, &mut g, &mut ls, without_niche), Err(super::LayoutError { why: Refusal::TooLarge, .. })));
    Ok(())
}

#[test]
fn b4_checks_aggregate_size_after_static_and_dynamic_padding() -> Result<(), super::LayoutError> {
    let mut w = World::default();
    let key = w.strukt(1, &[F::Leaf(U32), F::P(0)], ReprAttrs { c: true, ..ReprAttrs::RUST });
    let mut g = G::new();
    let mut ls = Layouts::with_target_layout_in(TargetLayout::new(PtrBytes::B4), Global);
    let byte = g.n(U8);
    let len = (1u64 << 31) - 1 - 4;
    let bytes = g.array(byte, len);
    let sized = g.adt(key, &[bytes]);
    assert!(matches!(lay(&w, &mut g, &mut ls, sized), Err(super::LayoutError { why: Refusal::TooLarge, .. })));
    let slice = g.n(PNode::Slice(byte));
    let dst = g.adt(key, &[slice]);
    let id = lay(&w, &mut g, &mut ls, dst)?;
    assert_eq!(ls.size_of_val(id, len - 3), Some((1u64 << 31) - 4));
    assert_eq!(ls.size_of_val(id, len), None);
    Ok(())
}

#[test]
fn typed_and_raw_targets_agree_on_pointer_layout() -> Result<(), super::LayoutError> {
    let w = World::default();
    let mut g = G::new();
    let byte = g.n(U8);
    let thin = g.r(byte);
    let slice = g.n(PNode::Slice(byte));
    let wide = g.r(slice);
    let word = g.n(PNode::Uint(UintTy::Usize));
    for (bytes, width) in [(4, PtrBytes::B4), (8, PtrBytes::B8)] {
        let target = TargetLayout::new(width);
        for mut ls in [Layouts::with_target_layout_in(target, Global), Layouts::with_ptr_bytes_in(bytes, Global)] {
            assert_eq!(ls.layout_target(), Some(target));
            assert_eq!(ls.ptr_bytes_typed(), Some(width));
            assert_eq!(ls.ptr_bytes(), bytes);
            for (ty, words) in [(thin, 1), (wide, 2), (word, 1)] {
                let id = lay(&w, &mut g, &mut ls, ty)?;
                assert_eq!(ls.get(id).size, words * width.bytes_u64());
                assert_eq!(u32::from(ls.get(id).align), bytes.trailing_zeros());
            }
        }
    }
    Ok(())
}

#[test]
fn raw_layout_rejects_unsupported_pointer_widths() {
    let w = World::default();
    let mut g = G::new();
    let ty = g.n(PNode::Uint(UintTy::Usize));
    for bytes in (0..=u8::MAX).filter(|&bytes| bytes != 4 && bytes != 8) {
        let mut ls = Layouts::with_ptr_bytes_in(bytes, Global);
        assert_eq!(ls.layout_target(), None);
        assert_eq!(ls.ptr_bytes_typed(), None);
        assert_eq!(ls.ptr_bytes(), bytes);
        assert!(matches!(lay(&w, &mut g, &mut ls, ty), Err(super::LayoutError {
            why: Refusal::Malformed("invalid target pointer width"), ..
        })));
    }
}

#[test]
fn fixed_width_option_niches_ignore_pointer_width() -> Result<(), super::LayoutError> {
    let mut w = World::default();
    let option = w.option();
    let nonzero = w.strukt(0, &[F::Leaf(U32)], ReprAttrs::RUST);
    w.def_mut(nonzero).valid = ValidRange { start: Some(1), end: None };
    let mut g = G::new();
    for (payload, size, none) in [
        (g.n(PNode::Bool), 1, 2),
        (g.n(PNode::Char), 4, u128::from(u32::MAX)),
        (g.adt(nonzero, &[]), 4, 0),
    ] {
        let ty = g.adt(option, &[payload]);
        for bytes in [4, 8] {
            let mut ls = Layouts::with_ptr_bytes_in(bytes, Global);
            let id = lay(&w, &mut g, &mut ls, ty)?;
            assert_eq!(ls.get(id).size, size);
            assert_eq!(ls.tag_write(id, 0).map(|tag| tag.value), Some(none));
        }
    }
    Ok(())
}

#[test]
fn target_object_limit_applies_after_padding_and_before_caching() -> Result<(), super::LayoutError> {
    let w = World::default();
    let mut g = G::new();
    let byte = g.n(U8);
    let unit = g.tuple(&[]);
    let max = u64::from(u32::MAX) >> 1;
    let full = g.array(byte, max);
    let too_long = g.array(byte, max + 1);
    let pair = g.tuple(&[full, byte]);
    let too_many = g.array(unit, u64::from(u32::MAX) + 1);
    let mut ls = Layouts::with_ptr_bytes_in(4, Global);
    let mut wide = Layouts::with_ptr_bytes_in(8, Global);
    lay(&w, &mut g, &mut ls, full)?;
    lay(&w, &mut g, &mut ls, unit)?;
    let before = ls.mark();
    for ty in [too_long, pair] {
        assert!(matches!(lay(&w, &mut g, &mut ls, ty), Err(super::LayoutError { why: Refusal::TooLarge, .. })));
        assert!(ls.mark() == before);
        lay(&w, &mut g, &mut wide, ty)?;
    }
    assert!(matches!(lay(&w, &mut g, &mut ls, too_many), Err(super::LayoutError { why: Refusal::Malformed(_), .. })));
    assert!(ls.mark() == before);
    lay(&w, &mut g, &mut wide, too_many)?;
    let slice = g.n(PNode::Slice(byte));
    let word = g.n(U32);
    let tail = g.tuple(&[word, slice]);
    let id = lay(&w, &mut g, &mut ls, tail)?;
    assert_eq!(ls.size_of_val(id, max - 7), Some(max - 3));
    assert_eq!(ls.size_of_val(id, max - 6), None);
    Ok(())
}

#[test]
fn pointer_niche_reserves_only_target_values() {
    use super::{Niche, WrappingRange};

    let pointer = |start, end| Niche {
        offset: 0,
        scalar: Scalar { prim: Prim::Ptr, valid: WrappingRange { start, end } },
    };
    for bytes in [4, 8] {
        let bits = u32::from(bytes) * 8;
        let nonnull = pointer(1, super::mask(bits));
        let Some(niche) = Niche::of(0, nonnull.scalar, bytes) else { panic!("expected null niche") };
        assert_eq!(niche.scalar.prim, Prim::Ptr);
        assert_eq!(niche.available(bytes), 1);
        let Some((start, reserved)) = niche.reserve(1, bytes) else { panic!("expected null reservation") };
        assert_eq!(reserved.prim, Prim::Ptr);
        assert_eq!((start, reserved.valid), (0, WrappingRange::full(bits)));
    }
    for bytes in [0, 1, 2, 3, 16, 32] {
        assert_eq!(pointer(1, 255).reserve(1, bytes), None);
        let boolean = Scalar { prim: Prim::Int { bytes: 1, signed: false }, valid: WrappingRange { start: 0, end: 1 } };
        assert_eq!(Niche::of(0, boolean, bytes).and_then(|n| n.reserve(1, bytes)).map(|(start, _)| start), Some(2));
    }
    let max = u128::from(u32::MAX);
    let full = pointer(0, max);
    assert_eq!(full.reserve(1, 4), None);
    assert_eq!(full.reserve(1, 8).map(|(start, _)| start), Some(u128::from(u64::MAX)));
    assert_eq!(pointer(0, max + 1).reserve(1, 4), None);
    assert_eq!(pointer(max + 1, 0).reserve(1, 4), None);
    assert_eq!(pointer(0, 0).reserve(max + 1, 4), None);
    let nonnull = pointer(1, max);
    assert_eq!(nonnull.reserve(0, 4), None);
    assert_eq!(nonnull.reserve(2, 4), None);
    // For 0..=MAX-2 the nearest invalid signed value is -1.
    let Some((start, reserved)) = pointer(0, max - 2).reserve(1, 4) else { panic!("expected a niche") };
    assert_eq!(start, max);
    assert_eq!(reserved, Scalar { prim: Prim::Ptr, valid: WrappingRange { start: max, end: max - 2 } });
    assert_eq!(pointer(max, max - 2).reserve(1, 4).map(|(start, _)| start), Some(max - 1));
}

/// 32-bit target layouts (`Layouts::with_ptr_bytes_in(4, ..)`, used for `Side::Macro` on
/// `wasm32-wasip1`): `usize`, `isize`, thin references/pointers, and `fn()` are 4 bytes (align 4),
/// and wide slice references `&[u8]` are 8 bytes (align 4), while 64-bit `Layouts::new_in` keeps
/// them at 8 and 16 bytes.
#[test]
fn pointer_width_32_lays_out_usize_isize_and_pointers_at_4_bytes() {
    let mut w = World::default();
    let option = w.option();
    let mut g = G::new();
    let usize_ = g.n(PNode::Uint(UintTy::Usize));
    let isize_ = g.n(PNode::Int(IntTy::Isize));
    let u8_ = g.n(U8);
    let thin = g.r(u8_);
    let slice = g.n(PNode::Slice(u8_));
    let wide = g.r(slice);

    let alloc = blaze_own::testing::heap().alloc();
    let mut ls32 = Layouts::with_ptr_bytes_in(4, alloc);
    let mut ls64 = Layouts::new_in(alloc);
    for (ty, want32, want64) in [
        (usize_, (4u64, 2u8), (8u64, 3u8)),
        (isize_, (4, 2), (8, 3)),
        (thin, (4, 2), (8, 3)),
        (wide, (8, 2), (16, 3)),
    ] {
        let Ok(id32) = lay(&w, &mut g, &mut ls32, ty) else { panic!("32-bit layout") };
        let l32 = ls32.get(id32);
        assert_eq!((l32.size, l32.align), want32, "32-bit layout of {ty:?}");
        let Ok(id64) = lay(&w, &mut g, &mut ls64, ty) else { panic!("64-bit layout") };
        let l64 = ls64.get(id64);
        assert_eq!((l64.size, l64.align), want64, "64-bit layout of {ty:?}");
    }
    let raw = g.n(PNode::Ptr(Mutbl::Not, u8_));
    let Ok(raw_id) = lay(&w, &mut g, &mut ls32, raw) else { panic!("expected valid layout") };
    assert!(ls32.get(raw_id).niche.is_none());
    let principal = g.n(PNode::ExTrait(ItemKey(0x77), List::EMPTY));
    let Ok(predicates) = g.t.intern_list(&[principal]) else { panic!("failed to intern type list") };
    let object = g.n(PNode::Dynamic(predicates));
    for payload in [thin, wide, g.r(object)] {
        let t = g.adt(option, &[payload]);
        let Ok(id) = lay(&w, &mut g, &mut ls32, t) else { panic!("expected valid layout") };
        let Some(none) = ls32.tag_write(id, 0) else { panic!("expected a tag write") };
        assert_eq!((none.offset, none.scalar.prim, none.value), (0, Prim::Ptr, 0));
        assert_eq!(none.scalar.prim.size_for(ls32.ptr_bytes()), Some(4));
        assert_eq!(ls32.read_tag(id), Some((0, none.scalar)));
        assert_eq!(ls32.variant_of_tag(id, 1u128 << 32), Some(0));
        assert_eq!(ls32.variant_of_tag(id, 1), Some(1));
        assert!(ls32.get(id).niche.is_none());
        let Ok(native) = lay(&w, &mut g, &mut ls64, t) else { panic!("expected native layout") };
        assert_eq!(ls64.read_tag(native).map(|(_, tag)| tag.prim), Some(Prim::Ptr));
        assert_eq!(ls64.variant_of_tag(native, 1u128 << 32), Some(1));
        if payload != thin {
            let Some((_, metadata)) = ls32.get(id).pair else { panic!("expected scalar pair") };
            assert_eq!(metadata.valid, super::WrappingRange::full(32));
        }
    }
}

/// A random ground type from a pool of shapes, and the checks every layout must pass.
fn random_types(tape: &Tape) -> Result<(), Broke> {
    let mut w = World::default();
    let option = w.option();
    let reprs = [
        ReprAttrs::RUST,
        ReprAttrs { c: true, ..ReprAttrs::RUST },
        ReprAttrs { packed: Some(0), ..ReprAttrs::RUST },
        ReprAttrs { packed: Some(1), ..ReprAttrs::RUST },
        ReprAttrs { align: Some(4), ..ReprAttrs::RUST },
    ];
    // Structs of 1..=3 parameter fields in every repr; enums of 2..=3 variants, each with up to
    // two parameter fields; a union of two.
    let mut structs = Vec::new();
    for n in 1..=3u32 {
        let fs: Vec<F> = (0..n).map(F::P).collect();
        for r in reprs {
            structs.push((w.strukt(n, &fs, r), n));
        }
    }
    let mut enums = Vec::new();
    for r in [ReprAttrs::RUST, ReprAttrs { c: true, ..ReprAttrs::RUST }, ReprAttrs { int: Some(IntRepr::Unsigned(UintTy::U16)), ..ReprAttrs::RUST }] {
        enums.push((w.def(AdtKind::Enum, 3, &[&[F::P(0)], &[], &[F::P(1), F::P(2)]], r), 3));
        enums.push((w.def(AdtKind::Enum, 2, &[&[F::P(0), F::P(1)], &[F::P(1)]], r), 2));
    }
    let union = w.def(AdtKind::Union, 2, &[&[F::P(0), F::P(1)]], ReprAttrs::RUST);
    let mut g = G::new();
    let leaves = [U8, U16, U32, U64, PNode::Bool, PNode::Char, PNode::Uint(UintTy::U128)];
    let mut pool: Vec<PTy> = leaves.iter().map(|&n| g.n(n)).collect();
    let steps = tape.int_in(1..=12usize, "steps");
    for _ in 0..steps {
        let pick = |tape: &Tape, pool: &Vec<PTy>| pool[tape.index(pool.len(), "part")];
        let t = match tape.index(7, "shape") {
            0 => {
                let n = tape.int_in(0..=3usize, "tuple len");
                let parts: Vec<PTy> = (0..n).map(|_| pick(tape, &pool)).collect();
                g.tuple(&parts)
            }
            1 => {
                let e = pick(tape, &pool);
                g.array(e, tape.int_in(0..=3u64, "array len"))
            }
            2 => {
                let e = pick(tape, &pool);
                g.r(e)
            }
            3 => {
                let (k, n) = structs[tape.index(structs.len(), "struct")];
                let args: Vec<PTy> = (0..n).map(|_| pick(tape, &pool)).collect();
                g.adt(k, &args)
            }
            4 => {
                let (k, n) = enums[tape.index(enums.len(), "enum")];
                let args: Vec<PTy> = (0..n).map(|_| pick(tape, &pool)).collect();
                g.adt(k, &args)
            }
            5 => {
                let (a, b) = (pick(tape, &pool), pick(tape, &pool));
                g.adt(union, &[a, b])
            }
            _ => {
                let e = pick(tape, &pool);
                g.adt(option, &[e])
            }
        };
        pool.push(t);
    }
    let mut ls = Layouts::new_in(Global);
    let oracle = |s: String| Broke::Oracle(s);
    for &t in pool.iter() {
        let id = lay(&w, &mut g, &mut ls, t).map_err(|e| oracle(format!("{e}")))?;
        let l = *ls.get(id);
        if l.size % l.align_bytes() != 0 {
            return Err(oracle(format!("type {t:?}: size {} is not a multiple of alignment {}", l.size, l.align_bytes())));
        }
        // The fields of each variant: inside the size, aligned, and never overlapping each
        // other or the tag.
        let node = g.t.view().node(t).map_err(|e| oracle(format!("type {t:?}: {e:?}")))?;
        let (parts, packed, adt_kind): (Vec<PTy>, Option<u8>, Option<AdtKind>) =
            if let PNode::Tuple(lst) = node {
                let fields = g.t.view().list(lst).map_err(|e| oracle(format!("type {t:?}: {e:?}")))?;
                (fields.to_vec(), None, None)
            } else if let PNode::Adt(k, lst) = node {
                let args = g.t.view().list(lst).map_err(|e| oracle(format!("type {t:?}: {e:?}")))?.to_vec();
                let adt = w.adt(k).ok_or_else(|| oracle(format!("missing ADT {k:?}")))?;
                let mut ps = Vec::new();
                for f in adt.fields {
                    let ty = crate::ground(adt.types, f.ty, &args, &mut g.t, Alloc::global(), &w)
                        .map_err(|e| oracle(format!("type {t:?}: {e:?}")))?;
                    ps.push(ty);
                }
                let Ok(repr) = w.repr(k) else { panic!("every head of the random world is made") };
                (ps, repr.packed, Some(adt.kind))
            } else {
                continue;
            };
        if adt_kind == Some(AdtKind::Union) {
            continue;
        }
        let variant_fields: Vec<(LayoutId, Vec<usize>)> = if let (PNode::Adt(k, _), Some(AdtKind::Enum)) = (node, adt_kind) {
            let adt = w.adt(k).ok_or_else(|| oracle(format!("missing ADT {k:?}")))?;
            match l.variants {
                Variants::Multiple { count, .. } => {
                    (0..count).map(|v| {
                        let Some(row) = ls.variant(id, v) else { panic!("missing variant {v}") };
                        (row, adt.variants[crate::u32_to_usize(v)].fields.range().collect())
                    }).collect()
                }
                Variants::Single { index } => {
                    if adt.variants.is_empty() {
                        continue;
                    }
                    vec![(id, adt.variants[crate::u32_to_usize(index)].fields.range().collect())]
                }
            }
        } else {
            vec![(id, (0..parts.len()).collect())]
        };
        let tag = if let Some((o, s)) = ls.read_tag(id) {
            let width = s.prim.size_for(ls.ptr_bytes()).ok_or_else(|| oracle(format!("invalid tag width for {t:?}")))?;
            Some((o, o + width))
        } else {
            None
        };
        for (row, fields) in variant_fields {
            let mut spans = Vec::new();
            if let Some(tag) = tag.filter(|_| adt::kind(&l) == adt::Kind::Direct) {
                spans.push(tag);
            }
            for (i, &f) in fields.iter().enumerate() {
                let fid = lay(&w, &mut g, &mut ls, parts[f]).map_err(|e| oracle(format!("{e}")))?;
                let fl = *ls.get(fid);
                let field = u32::try_from(i).map_err(|e| oracle(format!("field {i}: {e:?}")))?;
                let off = ls.field_offset(row, field).ok_or_else(|| oracle(format!("type {t:?}: no offset for field {i}")))?;
                let want = packed.map_or(fl.align, |p| fl.align.min(p));
                if off % (1u64 << want) != 0 {
                    return Err(oracle(format!("type {t:?}: field {i} at {off} breaks its alignment {}", 1u64 << want)));
                }
                if off + fl.size > l.size {
                    return Err(oracle(format!("type {t:?}: field {i} at {off} of size {} is past the size {}", fl.size, l.size)));
                }
                if fl.size > 0 {
                    spans.push((off, off + fl.size));
                }
            }
            spans.sort();
            for pair in spans.windows(2) {
                if pair[0].1 > pair[1].0 {
                    return Err(oracle(format!("type {t:?}: fields overlap: {:?} and {:?}", pair[0], pair[1])));
                }
            }
        }
        // A niche-carrying T: Option<T> has T's size, and every variant round-trips its tag.
        let o = g.adt(option, &[t]);
        let oid = lay(&w, &mut g, &mut ls, o).map_err(|e| oracle(format!("{e}")))?;
        if l.niche.is_some() && !l.uninhabited && ls.get(oid).size != l.size {
            return Err(oracle(format!("type {t:?} has a niche but Option of it is {} bytes, not {}", ls.get(oid).size, l.size)));
        }
        for v in 0..2 {
            if let Some(write) = ls.tag_write(oid, v) {
                let back = ls.variant_of_tag(oid, write.value);
                if back != Some(v) {
                    return Err(oracle(format!("Option<{t:?}>: variant {v} writes {} which reads as {back:?}", write.value)));
                }
            }
        }
    }
    Ok(())
}

/// Whether a tagged layout's tag occupies bytes no field of a variant may share (a direct
/// tag), or lives inside the untagged variant's own field (a niche).
mod field_ground;

mod adt {
    use super::super::{Layout, TagEncoding, Variants};

    #[derive(PartialEq, Eq)]
    pub enum Kind {
        Direct,
        NicheOrNone,
    }

    pub fn kind(l: &Layout) -> Kind {
        match l.variants {
            Variants::Multiple { encoding: TagEncoding::Direct, .. } => Kind::Direct,
            Variants::Multiple { encoding: TagEncoding::Niche { .. } | TagEncoding::TbiTopByte, .. }
            | Variants::Single { .. } => Kind::NicheOrNone,
        }
    }
}

#[test]
fn every_layout_keeps_fields_apart_aligned_and_sized() {
    blaze_sim::check(Config::cases(400), random_types);
}

#[test]
fn unsigned_discriminants_cross_the_sign_bit_and_round_trip() {
    let mut w = World::default();
    let repr = ReprAttrs { int: Some(IntRepr::Unsigned(UintTy::U128)), ..ReprAttrs::RUST };
    let e = w.def(AdtKind::Enum, 0, &[&[], &[], &[]], repr);
    w.def_mut(e).discrs = vec![Some(i128::MAX), None, Some(-1)];
    let mut g = G::new();
    let ty = g.adt(e, &[]);
    let mut ls = Layouts::new_in(Global);
    let Ok(id) = lay(&w, &mut g, &mut ls, ty) else { panic!("expected valid layout") };
    let Some((_, tag)) = ls.read_tag(id) else { panic!("expected a readable tag") };
    let low = i128::MAX.cast_unsigned();
    assert_eq!(tag.prim, Prim::Int { bytes: 16, signed: false });
    assert_eq!(tag.valid, super::WrappingRange { start: low, end: u128::MAX });
    for (v, bits) in [(0, low), (1, low + 1), (2, u128::MAX)] {
        assert!(super::fits(IntRepr::Unsigned(UintTy::U128), 64, bits.cast_signed()));
        assert_eq!(ls.discriminant(id, v), Some(bits.cast_signed()));
        let Some(write) = ls.tag_write(id, v) else { panic!("expected a tag write") };
        assert_eq!(write.value, bits);
        assert_eq!(ls.variant_of_tag(id, write.value), Some(v));
    }
    assert_eq!(ls.variant_of_tag(id, 0), None);
}

#[test]
fn discriminants_use_declared_bits_even_in_sixteen_byte_storage() {
    let Some(unsigned) = UintTy::bits(65) else { panic!("expected u65") };
    let Some(signed) = IntTy::bits(65) else { panic!("expected i65") };
    let u65 = IntRepr::Unsigned(unsigned);
    let i65 = IntRepr::Signed(signed);
    for (int, value, accepted) in [
        (u65, (1i128 << 65) - 1, true),
        (u65, 1i128 << 65, false),
        (i65, -(1i128 << 64), true),
        (i65, -(1i128 << 64) - 1, false),
        (i65, (1i128 << 64) - 1, true),
        (i65, 1i128 << 64, false),
    ] {
        let mut w = World::default();
        let e = w.def(AdtKind::Enum, 0, &[&[], &[]], ReprAttrs { int: Some(int), ..ReprAttrs::RUST });
        w.def_mut(e).discrs = vec![Some(0), Some(value)];
        let mut g = G::new();
        let ty = g.adt(e, &[]);
        let mut ls = Layouts::new_in(Global);
        let result = lay(&w, &mut g, &mut ls, ty);
        if accepted {
            let Ok(id) = result else { panic!("expected valid discriminant {value}") };
            assert_eq!(ls.discriminant(id, 1), Some(value));
        } else {
            let Err(err) = result else { panic!("expected invalid discriminant {value}") };
            assert!(matches!(err.why, Refusal::Malformed("a discriminant past its `repr` integer")));
        }
    }
}

#[test]
fn only_repr_u128_treats_negative_unsigned_discriminants_as_raw_bits() {
    for width in 65..128 {
        let mut w = World::default();
        let Some(uint) = UintTy::bits(width) else { panic!("expected u{width}") };
        let int = IntRepr::Unsigned(uint);
        let e = w.def(AdtKind::Enum, 0, &[&[], &[]], ReprAttrs { int: Some(int), ..ReprAttrs::RUST });
        w.def_mut(e).discrs = vec![Some(-1), Some(0)];
        let mut g = G::new();
        let ty = g.adt(e, &[]);
        let mut ls = Layouts::new_in(Global);
        let Err(err) = lay(&w, &mut g, &mut ls, ty) else { panic!("expected layout refusal") };
        assert!(matches!(err.why, Refusal::Malformed("a discriminant past its `repr` integer")), "u{width}: {err}");
    }
}

#[test]
fn implicit_discriminants_cannot_overflow_their_representation() {
    for (int, first, why) in [
        (Some(IntRepr::Unsigned(UintTy::U128)), -1, "a discriminant past u128"),
        (Some(IntRepr::Signed(IntTy::I128)), i128::MAX, "a discriminant past i128"),
        (Some(IntRepr::Unsigned(UintTy::U64)), i128::from(u64::MAX), "a discriminant past its `repr` integer"),
        (None, i128::from(i32::MAX), "a `repr(C)` enum whose discriminant does not fit C's `int`"),
    ] {
        let mut w = World::default();
        let repr = ReprAttrs { int, c: int.is_none(), ..ReprAttrs::RUST };
        let e = w.def(AdtKind::Enum, 0, &[&[], &[]], repr);
        w.def_mut(e).discrs = vec![Some(first), None];
        let mut g = G::new();
        let ty = g.adt(e, &[]);
        let mut ls = Layouts::new_in(Global);
        let Err(err) = lay(&w, &mut g, &mut ls, ty) else { panic!("expected layout refusal") };
        assert!(ls.discrs.is_empty(), "failed layout retained discriminants for {repr:?}");
        if repr.c {
            assert!(matches!(err.why, Refusal::Unsupported(reason) if reason == why), "{err}");
        } else {
            assert!(matches!(err.why, Refusal::Malformed(reason) if reason == why), "{err}");
        }
    }
}

#[test]
fn a_refused_transparent_enum_preserves_only_prior_discriminants() {
    let mut w = World::default();
    let good = w.def(AdtKind::Enum, 0, &[&[], &[]], ReprAttrs::RUST);
    let bad = w.def(AdtKind::Enum, 0, &[&[], &[]], ReprAttrs { transparent: true, ..ReprAttrs::RUST });
    let mut g = G::new();
    let good_ty = g.adt(good, &[]);
    let bad_ty = g.adt(bad, &[]);
    let mut ls = Layouts::new_in(Global);
    let Ok(id) = lay(&w, &mut g, &mut ls, good_ty) else { panic!("expected valid layout") };
    let Err(err) = lay(&w, &mut g, &mut ls, bad_ty) else { panic!("expected layout refusal") };
    assert!(matches!(err.why, Refusal::Malformed("a transparent enum without exactly one variant")));
    assert_eq!(ls.discrs.len(), 2);
    assert_eq!(ls.discriminant(id, 1), Some(1));
}

/// A discriminant whose record is not made refuses with `Missing` and caches nothing: the same
/// `Layouts` asked again once it exists lays the enum (and the struct holding it) out with it.
#[test]
fn a_missing_discriminant_caches_nothing() {
    let mut w = World::default();
    let e = w.def(AdtKind::Enum, 0, &[&[], &[]], ReprAttrs::RUST);
    w.def_mut(e).discrs = vec![Some(300), None];
    let mut g = G::new();
    let et = g.adt(e, &[]);
    let holder = w.def(AdtKind::Struct, 1, &[&[F::P(0)]], ReprAttrs::RUST);
    let ht = g.adt(holder, &[et]);
    let mut ls = Layouts::new_in(Global);
    w.data.missing.set(Some(e));
    let Err(err) = lay(&w, &mut g, &mut ls, ht) else { panic!("expected layout refusal") };
    assert!(matches!(err.why, super::Refusal::Missing(super::Missing { item }) if item == e), "{err}");
    w.data.missing.set(None);
    let Ok(id) = lay(&w, &mut g, &mut ls, ht) else { panic!("laid out once the record exists") };
    assert_eq!(size_align(&ls, id), (2, 2), "300 and 301 need a 2-byte tag");
    let Ok(eid) = lay(&w, &mut g, &mut ls, et) else { panic!("expected valid layout") };
    assert_eq!(ls.discriminant(eid, 1), Some(301));
}

/// D194: a `repr` asked before the ADT's head is made (`Missing`) refuses as an unanswered head
/// (`Refusal::NoAdt`, which every driver makes and asks again) and caches nothing, so the same `Layouts` asked again once the head exists lays the packed struct (and
/// the struct holding it) out packed: the answer does not depend on which was asked first.
/// The planted control answers the unmade head with a default `repr(Rust)` (the old reading):
/// the holder is then laid out padded, and the order would change the layout.
#[test]
fn a_repr_asked_before_its_head_caches_nothing() {
    let mut w = World::default();
    let packed = w.strukt(0, &[F::Leaf(U8), F::Leaf(U32)], ReprAttrs { packed: Some(0), ..ReprAttrs::RUST });
    let mut g = G::new();
    let pt = g.adt(packed, &[]);
    let holder = w.strukt(1, &[F::P(0)], ReprAttrs::RUST);
    let ht = g.adt(holder, &[pt]);
    let heap = blaze_own::testing::heap();

    // Asked first, before the head: refused by name, nothing kept.
    let mut ls = Layouts::new_in(heap.alloc());
    w.data.unmade.set(Some(packed));
    let mut cx = LayoutCx { ground: &mut g.t, facts: &w, scratch: heap.alloc() };
    let Err(err) = ls.of(ht, &mut cx) else { panic!("expected layout refusal") };
    assert!(matches!(err.why, Refusal::NoAdt(item) if item == packed), "{err}");
    w.data.unmade.set(None);
    let mut cx = LayoutCx { ground: &mut g.t, facts: &w, scratch: heap.alloc() };
    let Ok(id) = ls.of(ht, &mut cx) else { panic!("laid out once the head exists") };
    let asked_first = size_align(&ls, id);
    assert_eq!(asked_first, (5, 1), "repr(packed) u8, u32: no padding, held unpadded");

    // Asked after the head: the same answer.
    let mut fresh = Layouts::new_in(heap.alloc());
    let mut cx = LayoutCx { ground: &mut g.t, facts: &w, scratch: heap.alloc() };
    let Ok(id) = fresh.of(ht, &mut cx) else { panic!("expected valid layout") };
    assert_eq!(size_align(&fresh, id), asked_first, "the order of asking changes nothing");

    // Planted: the unmade head read as `repr(Rust)` lays the holder out padded.
    w.data.unmade.set(Some(packed));
    let planted = Fixture::<&World> {
        adt: |f, key| f.data.adt(key),
        repr: |f, key| {
            if f.data.data.unmade.get() == Some(key) {
                return Ok(ReprAttrs::RUST);
            }
            f.data.repr(key)
        },
        discriminant: |f, key, variant| f.data.discriminant(key, variant),
        valid_range: |f, key| {
            if f.data.data.unmade.get() == Some(key) {
                return Ok(ValidRange::default());
            }
            f.data.valid_range(key)
        },
        ..Fixture::new(&w)
    };
    let mut wrong = Layouts::new_in(heap.alloc());
    let mut cx = LayoutCx { ground: &mut g.t, facts: &planted, scratch: heap.alloc() };
    let Ok(id) = wrong.of(ht, &mut cx) else { panic!("the planted reading answers") };
    assert_eq!(size_align(&wrong, id), (8, 4), "the planted default is caught: a padded layout");
}

#[test]
fn niche_encoding_decodes_every_value() {
    // The untagged variant's valid values decode to it; the reserved ones to their variant.
    let mut w = World::default();
    let five = w.def(AdtKind::Enum, 0, &[&[], &[F::Leaf(PNode::Bool)], &[], &[]], ReprAttrs::RUST);
    let mut g = G::new();
    let mut ls = Layouts::new_in(Global);
    let t = g.adt(five, &[]);
    let Ok(id) = lay(&w, &mut g, &mut ls, t) else { panic!("expected valid layout") };
    let Variants::Multiple { encoding: TagEncoding::Niche { untagged, .. }, .. } = ls.get(id).variants else {
        panic!("expected a niche layout, got {:?}", ls.get(id).variants)
    };
    assert_eq!((untagged, ls.get(id).size), (1, 1));
    assert_eq!(ls.variant_of_tag(id, 0), Some(1));
    assert_eq!(ls.variant_of_tag(id, 1), Some(1));
    for v in [0, 2, 3] {
        let Some(wr) = ls.tag_write(id, v) else { panic!("expected a tag write") };
        assert_eq!(ls.variant_of_tag(id, wr.value), Some(v));
    }
}

#[test]
fn record_and_union_layouts() {
    use crate::abi::Pass;
    use crate::intrinsics::validity::{Check, permits};
    use blaze_lir::{Ty, func::Ext};

    let w = World::default();
    let mut g = G::new();
    let h = blaze_own::testing::heap();
    let mut ls = Layouts::new_in(h.alloc());
    let u64_t = g.n(PNode::Uint(UintTy::U64));
    let u8_t = g.n(U8);
    let bool_t = g.n(PNode::Bool);
    let char_t = g.n(PNode::Char);
    let unit_t = g.tuple(&[]);
    let never_t = g.n(PNode::Never);
    let ref_u64_t = g.r(u64_t);
    let ref_u8_t = g.r(u8_t);

    // PNode::Record([u64, u8]) -> size 16, align 8
    let Ok(rec_list) = g.t.intern_list(&[u64_t, u8_t]) else { panic!("failed to intern type list") };
    let rec_ty = g.n(PNode::Record(blaze_typeck::RecordSchema::EMPTY, rec_list));
    let Ok(rec_id) = lay(&w, &mut g, &mut ls, rec_ty) else { panic!("expected valid layout") };
    assert_eq!(size_align(&ls, rec_id), (16, 8));
    assert!(!ls.get(rec_id).uninhabited);

    // PNode::Union([&u64, ()]) -> size 8, align 8 (pointer niche optimization)
    let Ok(u_ref_unit_list) = g.t.intern_list(&[ref_u64_t, unit_t]) else { panic!("failed to intern type list") };
    let u_ref_unit_ty = g.n(PNode::Union(u_ref_unit_list));
    let Ok(u_ref_unit_id) = lay(&w, &mut g, &mut ls, u_ref_unit_ty) else { panic!("expected valid layout") };
    assert_eq!(size_align(&ls, u_ref_unit_id), (8, 8));
    assert!(!ls.get(u_ref_unit_id).uninhabited);
    assert!(ls.get(u_ref_unit_id).scalar.is_some());
    assert_eq!(
        match ls.get(u_ref_unit_id).rust_pass(g.t.view()) {
            Ok(pass) => pass,
            Err(err) => panic!("unexpected pass error: {err:?}"),
        },
        Pass::Scalar { ty: Ty::PTR, ext: Ext::None, agg: true }
    );
    assert!(matches!(
        ls.get(u_ref_unit_id).variants,
        Variants::Multiple { tag_offset: 0, encoding: TagEncoding::Niche { untagged: 0, first: 1, last: 1, start: 0 }, .. }
    ));
    assert_eq!(ls.tag_write(u_ref_unit_id, 0), None);
    let Some(unit_write) = ls.tag_write(u_ref_unit_id, 1) else { panic!("expected a tag write") };
    assert_eq!((unit_write.offset, unit_write.value), (0, 0));
    assert_eq!(ls.variant_of_tag(u_ref_unit_id, 0), Some(1));
    assert_eq!(ls.variant_of_tag(u_ref_unit_id, 0x1000), Some(0));

    // PNode::Union([bool, ()]) -> size 1, align 1 (bool niche optimization)
    let Ok(u_bool_unit_list) = g.t.intern_list(&[bool_t, unit_t]) else { panic!("failed to intern type list") };
    let u_bool_unit_ty = g.n(PNode::Union(u_bool_unit_list));
    let Ok(u_bool_unit_id) = lay(&w, &mut g, &mut ls, u_bool_unit_ty) else { panic!("expected valid layout") };
    assert_eq!(size_align(&ls, u_bool_unit_id), (1, 1));
    assert!(!ls.get(u_bool_unit_id).uninhabited);
    assert_eq!(ls.tag_write(u_bool_unit_id, 0), None);
    let Some(bool_unit_write) = ls.tag_write(u_bool_unit_id, 1) else { panic!("expected a tag write") };
    assert_eq!((bool_unit_write.offset, bool_unit_write.value), (0, 2));
    assert_eq!(ls.variant_of_tag(u_bool_unit_id, 0), Some(0));
    assert_eq!(ls.variant_of_tag(u_bool_unit_id, 1), Some(0));
    assert_eq!(ls.variant_of_tag(u_bool_unit_id, 2), Some(1));

    // PNode::Union([char, ()]) -> size 4, align 4 (char niche optimization)
    let Ok(u_char_unit_list) = g.t.intern_list(&[char_t, unit_t]) else { panic!("failed to intern type list") };
    let u_char_unit_ty = g.n(PNode::Union(u_char_unit_list));
    let Ok(u_char_unit_id) = lay(&w, &mut g, &mut ls, u_char_unit_ty) else { panic!("expected valid layout") };
    assert_eq!(size_align(&ls, u_char_unit_id), (4, 4));
    assert!(!ls.get(u_char_unit_id).uninhabited);
    assert_eq!(ls.tag_write(u_char_unit_id, 0), None);
    let Some(char_unit_write) = ls.tag_write(u_char_unit_id, 1) else { panic!("expected a tag write") };
    assert_eq!(char_unit_write.offset, 0);
    assert_eq!(ls.variant_of_tag(u_char_unit_id, char_unit_write.value), Some(1));
    assert_eq!(ls.variant_of_tag(u_char_unit_id, u128::from(u32::from('a'))), Some(0));

    // PNode::Union([u64, !]) -> size 8, align 8 (uninhabited member collapsed)
    let Ok(u_64_never_list) = g.t.intern_list(&[u64_t, never_t]) else { panic!("failed to intern type list") };
    let u_64_never_ty = g.n(PNode::Union(u_64_never_list));
    let Ok(u_64_never_id) = lay(&w, &mut g, &mut ls, u_64_never_ty) else { panic!("expected valid layout") };
    assert_eq!(size_align(&ls, u_64_never_id), (8, 8));
    assert!(!ls.get(u_64_never_id).uninhabited);
    assert_eq!(ls.get(u_64_never_id).variants, Variants::Single { index: 0 });
    assert_eq!(ls.tag_write(u_64_never_id, 0), None);
    assert_eq!(ls.variant_of_tag(u_64_never_id, 0), Some(0));

    // PNode::Union([u64, u8]) -> size 16, align 8 (direct tagged, round-trip both variants)
    let Ok(u_64_8_list) = g.t.intern_list(&[u64_t, u8_t]) else { panic!("failed to intern type list") };
    let u_64_8_ty = g.n(PNode::Union(u_64_8_list));
    let Ok(u_64_8_id) = lay(&w, &mut g, &mut ls, u_64_8_ty) else { panic!("expected valid layout") };
    assert_eq!(size_align(&ls, u_64_8_id), (16, 8));
    assert!(!ls.get(u_64_8_id).uninhabited);
    for v in 0..2u32 {
        let Some(wr) = ls.tag_write(u_64_8_id, v) else { panic!("expected a tag write") };
        assert_eq!(ls.variant_of_tag(u_64_8_id, wr.value), Some(v));
    }

    // PNode::Union([u8, bool]) -> size 2, align 1 (direct tagged, round-trip both variants)
    let Ok(u_8_bool_list) = g.t.intern_list(&[u8_t, bool_t]) else { panic!("failed to intern type list") };
    let u_8_bool_ty = g.n(PNode::Union(u_8_bool_list));
    let Ok(u_8_bool_id) = lay(&w, &mut g, &mut ls, u_8_bool_ty) else { panic!("expected valid layout") };
    assert_eq!(size_align(&ls, u_8_bool_id), (2, 1));
    assert!(!ls.get(u_8_bool_id).uninhabited);
    for v in 0..2u32 {
        let Some(wr) = ls.tag_write(u_8_bool_id, v) else { panic!("expected a tag write") };
        assert_eq!(ls.variant_of_tag(u_8_bool_id, wr.value), Some(v));
    }

    // PNode::Union([u64]) -> size 8, align 8 (transparent)
    let Ok(u_64_list) = g.t.intern_list(&[u64_t]) else { panic!("failed to intern type list") };
    let u_64_ty = g.n(PNode::Union(u_64_list));
    let Ok(u_64_id) = lay(&w, &mut g, &mut ls, u_64_ty) else { panic!("expected valid layout") };
    assert_eq!(size_align(&ls, u_64_id), (8, 8));
    assert!(!ls.get(u_64_id).uninhabited);
    assert_eq!(ls.get(u_64_id).variants, Variants::Single { index: 0 });
    assert_eq!(ls.field_offset(u_64_id, 0), Some(0));

    // PNode::Union([]) -> size 0, uninhabited
    let u_empty_ty = g.n(PNode::Union(List::EMPTY));
    let Ok(u_empty_id) = lay(&w, &mut g, &mut ls, u_empty_ty) else { panic!("expected valid layout") };
    assert_eq!(ls.get(u_empty_id).size, 0);
    assert!(ls.get(u_empty_id).uninhabited);

    // Zero-validity and inhabitedness checks on niche-tagged vs non-zero-valid unions
    let Ok(u_refs_list) = g.t.intern_list(&[ref_u64_t, ref_u8_t]) else { panic!("failed to intern type list") };
    let u_refs_ty = g.n(PNode::Union(u_refs_list));
    let Ok(u_nevers_list) = g.t.intern_list(&[never_t, never_t]) else { panic!("failed to intern type list") };
    let u_nevers_ty = g.n(PNode::Union(u_nevers_list));
    for (check, ty, want) in [
        (Check::Zero, u_ref_unit_ty, true),
        (Check::Zero, u_refs_ty, false),
        (Check::Ones, u_ref_unit_ty, false),
        (Check::Zero, u_bool_unit_ty, true),
        (Check::Ones, u_bool_unit_ty, true),
        (Check::Inhabited, u_64_never_ty, true),
        (Check::Inhabited, u_nevers_ty, false),
        (Check::Inhabited, u_empty_ty, false),
    ] {
        let mut cx = LayoutCx { ground: &mut g.t, facts: &w, scratch: h.alloc() };
        let Ok(allowed) = permits(check, ty, &mut ls, &mut cx) else { panic!("failed validity query for {ty:?}") };
        assert_eq!(allowed, want, "{check:?} of union type {}", ty.0);
    }
}

/// Regression test for structural `Unsize` prefix-offset preservation (`core::array::iter::PolymorphicIter`):
/// a generic struct whose last field may be unsized (`struct S<T: ?Sized> { alive: (u64, u64), data: T }`)
/// must keep its tail field last even when instantiated with a higher-alignment sized type (such as
/// `[u128; 2]`, align 16) so `&S<[u128; 2]>` and `&S<[u128]>` place `alive` at the exact same offset.
#[test]
fn unsizable_generic_tail_preserves_prefix_offsets_when_instantiated_with_high_align_sized_type() {
    let mut w = World::default();
    let mut g = G::new();
    let h = blaze_own::testing::heap();
    let mut ls = Layouts::new_in(h.alloc());

    // `struct Poly<DATA: ?Sized> { start: u64, end: u64, data: DATA }`
    let poly = w.strukt(1, &[F::Leaf(U64), F::Leaf(U64), F::P(0)], ReprAttrs::RUST);
    // Nested wrapper: `struct Outer<T: ?Sized> { tag: u8, inner: Poly<T> }`
    let outer = w.strukt(1, &[F::Leaf(U8), F::AdtP(poly, 0)], ReprAttrs::RUST);

    let u128_ty = g.n(PNode::Uint(UintTy::U128));
    let usize_ty = g.n(PNode::Uint(UintTy::Usize));
    let two = g.n(PNode::ConstValue { ty: usize_ty, bits: 2 });
    let arr_u128 = g.n(PNode::Array(u128_ty, two));
    let slice_u128 = g.n(PNode::Slice(u128_ty));

    let poly_sized_ty = g.adt(poly, &[arr_u128]);
    let poly_unsized_ty = g.adt(poly, &[slice_u128]);
    let Ok(poly_sized) = lay(&w, &mut g, &mut ls, poly_sized_ty) else { panic!("expected valid layout") };
    let Ok(poly_unsized) = lay(&w, &mut g, &mut ls, poly_unsized_ty) else { panic!("expected valid layout") };

    assert_eq!(ls.field_offset(poly_sized, 0), Some(0), "start stays at 0 in sized Poly<[u128; 2]>");
    assert_eq!(ls.field_offset(poly_sized, 1), Some(8), "end stays at 8 in sized Poly<[u128; 2]>");
    assert_eq!(ls.field_offset(poly_sized, 2), Some(16), "data stays last at 16 in sized Poly<[u128; 2]>");
    assert_eq!(ls.field_offset(poly_sized, 0), ls.field_offset(poly_unsized, 0));
    assert_eq!(ls.field_offset(poly_sized, 1), ls.field_offset(poly_unsized, 1));
    assert_eq!(ls.field_offset(poly_sized, 2), ls.field_offset(poly_unsized, 2));

    let outer_sized_ty = g.adt(outer, &[arr_u128]);
    let outer_unsized_ty = g.adt(outer, &[slice_u128]);
    let Ok(outer_sized) = lay(&w, &mut g, &mut ls, outer_sized_ty) else { panic!("expected valid layout") };
    let Ok(outer_unsized) = lay(&w, &mut g, &mut ls, outer_unsized_ty) else { panic!("expected valid layout") };
    assert_eq!(ls.field_offset(outer_sized, 0), Some(0), "tag stays at 0 in sized Outer<[u128; 2]>");
    assert_eq!(ls.field_offset(outer_sized, 1), Some(16), "inner stays last at 16 in sized Outer<[u128; 2]>");
    assert_eq!(ls.field_offset(outer_sized, 0), ls.field_offset(outer_unsized, 0));
    assert_eq!(ls.field_offset(outer_sized, 1), ls.field_offset(outer_unsized, 1));
}

/// `S0<T> { a: u8, t: T }`, `Sk<T> { a: u8, t: S(k-1)<T> }`: a struct whose last field nests
/// `n` structs by their last fields. `ty_may_unsize` follows the tails to decide whether the
/// last field may be unsized; past its bound (`MOST_UNSIZE_TAILS`, 16) the refusal is the
/// bound by name, `Refusal::UnsizeTailsPast { limit: 16 }`, never `Unsupported` (a bound is not
/// a form blaze lacks, rule 18). A four-deep nest is laid out. Mapping the `budget == 0` exit
/// back to `Refusal::Unsupported` makes the first assertion fail.
#[test]
fn a_struct_tail_nest_past_the_bound_is_refused_by_the_bound() {
    fn nest(w: &mut World, n: usize) -> ItemKey {
        let mut s = w.strukt(1, &[F::Leaf(U8), F::P(0)], ReprAttrs::RUST);
        for _ in 0..n {
            s = w.strukt(1, &[F::Leaf(U8), F::AdtP(s, 0)], ReprAttrs::RUST);
        }
        s
    }
    let mut w = World::default();
    let deep = nest(&mut w, 20);
    let shallow = nest(&mut w, 4);
    let mut g = G::new();
    let mut ls = Layouts::new_in(Global);
    let u64_ty = g.n(U64);
    let t = g.adt(deep, &[u64_ty]);
    let Err(error) = lay(&w, &mut g, &mut ls, t) else { panic!("expected layout refusal") };
    assert!(matches!(error.why, Refusal::UnsizeTailsPast { limit: 16 }), "{error}");
    let t = g.adt(shallow, &[u64_ty]);
    lay(&w, &mut g, &mut ls, t).unwrap_or_else(|e| panic!("a four-deep tail nest is laid out: {e}"));
}

#[test]
fn bit_packed_header_and_arbitrary_bit_width_layouts() {
    let Some(u1_ty) = UintTy::bits(1) else { panic!("u1") };
    let Some(u2_ty) = UintTy::bits(2) else { panic!("u2") };
    let Some(u3_ty) = UintTy::bits(3) else { panic!("u3") };
    let Some(u4_ty) = UintTy::bits(4) else { panic!("u4") };
    let Some(u6_ty) = UintTy::bits(6) else { panic!("u6") };
    let Some(u7_ty) = UintTy::bits(7) else { panic!("u7") };
    let Some(u24_ty) = UintTy::bits(24) else { panic!("u24") };
    let Some(u65_ty) = UintTy::bits(65) else { panic!("u65") };
    let Some(i3_ty) = IntTy::bits(3) else { panic!("i3") };
    let Some(i5_ty) = IntTy::bits(5) else { panic!("i5") };

    let mut w = World::default();
    let packed = ReprAttrs { packed: Some(0), ..ReprAttrs::RUST };
    // `#[repr(packed)] struct Header { version: u4, ihl: u4, dscp: u6, ecn: u2 }` -> exact 2 bytes!
    let header = w.strukt(
        0,
        &[
            F::Leaf(PNode::Uint(u4_ty)),
            F::Leaf(PNode::Uint(u4_ty)),
            F::Leaf(PNode::Uint(u6_ty)),
            F::Leaf(PNode::Uint(u2_ty)),
        ],
        packed,
    );
    // `#[repr(packed)] struct Flags { present: bool, writable: bool, level: u3, delta: i3 }` -> exact 1 byte!
    let flags = w.strukt(
        0,
        &[
            F::Leaf(PNode::Bool),
            F::Leaf(PNode::Bool),
            F::Leaf(PNode::Uint(u3_ty)),
            F::Leaf(PNode::Int(i3_ty)),
        ],
        packed,
    );
    // Standard Rust `#[repr(packed)] struct Standard { flag: bool, a: u8, b: u32 }` stays byte-packed (6 bytes).
    let standard = w.strukt(
        0,
        &[F::Leaf(PNode::Bool), F::Leaf(U8), F::Leaf(U32)],
        packed,
    );
    // `enum Option<T> { None, Some(T) }` to verify arbitrary-width high-bit niches.
    let option = w.def(AdtKind::Enum, 1, &[&[], &[F::P(0)]], ReprAttrs::RUST);

    let mut g = G::new();
    let mut ls = Layouts::new_in(Global);

    // 1. Exact Header layout: size == 2, align == 1 (log2 == 0), exact bit offsets 0, 4, 8, 14.
    let header_ty = g.adt(header, &[]);
    let Ok(header_id) = lay(&w, &mut g, &mut ls, header_ty) else { panic!("expected valid layout") };
    let header_layout = ls.get(header_id);
    assert_eq!(header_layout.size, 2, "Header must pack into exactly 2 bytes");
    assert_eq!(header_layout.align, 0, "Header must have 1-byte alignment");
    assert_eq!(
        ls.field_bit_layout(header_id, 0),
        Some(super::BitFieldSpan { bit_offset: 0, bit_width: 4, signed: false })
    );
    assert_eq!(
        ls.field_bit_layout(header_id, 1),
        Some(super::BitFieldSpan { bit_offset: 4, bit_width: 4, signed: false })
    );
    assert_eq!(
        ls.field_bit_layout(header_id, 2),
        Some(super::BitFieldSpan { bit_offset: 8, bit_width: 6, signed: false })
    );
    assert_eq!(
        ls.field_bit_layout(header_id, 3),
        Some(super::BitFieldSpan { bit_offset: 14, bit_width: 2, signed: false })
    );

    // 2. Mixed bool + u3 + i3 packs into 1 byte with exact signedness & offsets.
    let flags_ty = g.adt(flags, &[]);
    let Ok(flags_id) = lay(&w, &mut g, &mut ls, flags_ty) else { panic!("expected valid layout") };
    assert_eq!(ls.get(flags_id).size, 1);
    assert_eq!(
        ls.field_bit_layout(flags_id, 0),
        Some(super::BitFieldSpan { bit_offset: 0, bit_width: 1, signed: false })
    );
    assert_eq!(
        ls.field_bit_layout(flags_id, 3),
        Some(super::BitFieldSpan { bit_offset: 5, bit_width: 3, signed: true })
    );

    // 3. Plain Rust `#[repr(packed)]` without arbitrary bit-width fields keeps standard byte layout.
    let std_ty = g.adt(standard, &[]);
    let Ok(std_id) = lay(&w, &mut g, &mut ls, std_ty) else { panic!("expected valid layout") };
    assert_eq!(ls.get(std_id).size, 6);
    assert_eq!(ls.field_offset(std_id, 0), Some(0));
    assert_eq!(ls.field_offset(std_id, 1), Some(1));
    assert_eq!(ls.field_offset(std_id, 2), Some(2));
    assert_eq!(ls.field_bit_layout(std_id, 0), None);

    // 4. Standalone arbitrary-width sizes & niche optimization (`Option<u7>`, `Option<u1>`, `Option<i5>` = 1 byte).
    let t_u1 = g.n(PNode::Uint(u1_ty));
    let t_u3 = g.n(PNode::Uint(u3_ty));
    let t_u7 = g.n(PNode::Uint(u7_ty));
    let t_u24 = g.n(PNode::Uint(u24_ty));
    let t_u65 = g.n(PNode::Uint(u65_ty));
    let t_i5 = g.n(PNode::Int(i5_ty));

    for (ty, size) in [(t_u1, 1), (t_u3, 1), (t_u24, 4), (t_u65, 16), (t_i5, 1)] {
        let Ok(id) = lay(&w, &mut g, &mut ls, ty) else { panic!("expected valid layout") };
        assert_eq!(ls.get(id).size, size, "{ty:?}");
    }

    let opt_u7 = g.adt(option, &[t_u7]);
    let opt_u1 = g.adt(option, &[t_u1]);
    let opt_i5 = g.adt(option, &[t_i5]);
    for (ty, name) in [(opt_u7, "u7"), (opt_u1, "u1"), (opt_i5, "i5")] {
        let Ok(id) = lay(&w, &mut g, &mut ls, ty) else { panic!("expected valid layout") };
        assert_eq!(ls.get(id).size, 1, "Option<{name}> niche must fit in 1 byte");
    }
}

#[test]
fn union_layout_is_canonical_and_order_independent() {
    let w = World::default();
    let mut g = G::new();
    let h = blaze_own::testing::heap();
    let mut ls = Layouts::new_in(h.alloc());

    let unit_t = g.tuple(&[]);
    let bool_t = g.n(PNode::Bool);
    let u8_t = g.n(U8);
    let u16_t = g.n(PNode::Uint(UintTy::U16));
    let u32_t = g.n(PNode::Uint(UintTy::U32));
    let u64_t = g.n(PNode::Uint(UintTy::U64));
    let never_t = g.n(PNode::Never);
    let ref_u64_t = g.r(u64_t);

    // Direct-tagged pairs: `u64 | u8` vs `u8 | u64` have identical size, align, and tag width.
    let Ok(ab) = g.t.intern_list(&[u64_t, u8_t]) else { panic!("failed to intern type list") };
    let Ok(ba) = g.t.intern_list(&[u8_t, u64_t]) else { panic!("failed to intern type list") };
    let ab_ty = g.n(PNode::Union(ab));
    let ba_ty = g.n(PNode::Union(ba));
    let Ok(lay_ab) = lay(&w, &mut g, &mut ls, ab_ty) else { panic!("expected valid layout") };
    let Ok(lay_ba) = lay(&w, &mut g, &mut ls, ba_ty) else { panic!("expected valid layout") };
    assert_eq!(size_align(&ls, lay_ab), (16, 8));
    assert_eq!(size_align(&ls, lay_ba), size_align(&ls, lay_ab));
    assert_eq!(ls.discriminant(lay_ab, 0), Some(0));
    assert_eq!(ls.discriminant(lay_ab, 1), Some(1));
    assert_eq!(ls.discriminant(lay_ba, 0), Some(0));
    assert_eq!(ls.discriminant(lay_ba, 1), Some(1));

    // 3-member direct-tagged unions: `u32 | u16 | u8` vs `u8 | u16 | u32`.
    let Ok(abc) = g.t.intern_list(&[u32_t, u16_t, u8_t]) else { panic!("failed to intern type list") };
    let Ok(cba) = g.t.intern_list(&[u8_t, u16_t, u32_t]) else { panic!("failed to intern type list") };
    let abc_ty = g.n(PNode::Union(abc));
    let cba_ty = g.n(PNode::Union(cba));
    let Ok(lay_abc) = lay(&w, &mut g, &mut ls, abc_ty) else { panic!("expected valid layout") };
    let Ok(lay_cba) = lay(&w, &mut g, &mut ls, cba_ty) else { panic!("expected valid layout") };
    assert_eq!(size_align(&ls, lay_abc), (8, 4));
    assert_eq!(size_align(&ls, lay_cba), size_align(&ls, lay_abc));

    // Niche-optimized pairs: `bool | ()` vs `() | bool` and `&u64 | ()` vs `() | &u64`.
    let Ok(bu) = g.t.intern_list(&[bool_t, unit_t]) else { panic!("failed to intern type list") };
    let Ok(ub) = g.t.intern_list(&[unit_t, bool_t]) else { panic!("failed to intern type list") };
    let bu_ty = g.n(PNode::Union(bu));
    let ub_ty = g.n(PNode::Union(ub));
    let Ok(lay_bu) = lay(&w, &mut g, &mut ls, bu_ty) else { panic!("expected valid layout") };
    let Ok(lay_ub) = lay(&w, &mut g, &mut ls, ub_ty) else { panic!("expected valid layout") };
    assert_eq!(size_align(&ls, lay_bu), (1, 1));
    assert_eq!(size_align(&ls, lay_ub), (1, 1));

    let Ok(ru) = g.t.intern_list(&[ref_u64_t, unit_t]) else { panic!("failed to intern type list") };
    let Ok(ur) = g.t.intern_list(&[unit_t, ref_u64_t]) else { panic!("failed to intern type list") };
    let ru_ty = g.n(PNode::Union(ru));
    let ur_ty = g.n(PNode::Union(ur));
    let Ok(lay_ru) = lay(&w, &mut g, &mut ls, ru_ty) else { panic!("expected valid layout") };
    let Ok(lay_ur) = lay(&w, &mut g, &mut ls, ur_ty) else { panic!("expected valid layout") };
    assert_eq!(size_align(&ls, lay_ru), (8, 8));
    assert_eq!(size_align(&ls, lay_ur), (8, 8));

    // Uninhabited collapse: `u64 | !` vs `! | u64`.
    let Ok(un) = g.t.intern_list(&[u64_t, never_t]) else { panic!("failed to intern type list") };
    let Ok(nu) = g.t.intern_list(&[never_t, u64_t]) else { panic!("failed to intern type list") };
    let un_ty = g.n(PNode::Union(un));
    let nu_ty = g.n(PNode::Union(nu));
    let Ok(lay_un) = lay(&w, &mut g, &mut ls, un_ty) else { panic!("expected valid layout") };
    let Ok(lay_nu) = lay(&w, &mut g, &mut ls, nu_ty) else { panic!("expected valid layout") };
    assert_eq!(size_align(&ls, lay_un), (8, 8));
    assert_eq!(size_align(&ls, lay_nu), (8, 8));
    assert_eq!(ls.get(lay_un).variants, Variants::Single { index: 0 });
    assert_eq!(ls.get(lay_nu).variants, Variants::Single { index: 1 });
}
