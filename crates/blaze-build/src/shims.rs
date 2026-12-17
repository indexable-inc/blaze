//! Synthetic LIR functions built from their instance, layout, and ABI facts.
//!
//! - [`build_drop_glue`]: `core::ptr::drop_in_place::<T>` for sized types (structs, tuples,
//!   closures, enums, arrays, unions, `Box<T>`), slices `[U]` / `str`, `dyn Trait`, and custom
//!   DST structs/tuples ending in an unsized tail, with full `Panic::Unwind` unwind ladders and
//!   `Panic::Abort` direct calls.
//! - [`build_closure_shim`]: thin `FnMut::call_mut` / `FnOnce::call_once` entry over a closure
//!   whose own kind is stronger (`Fn` -> `FnMut`/`FnOnce`, `FnMut` -> `FnOnce`), dropping the
//!   closure value on normal return and unwind for `FnOnce`.
//! - [`build_fn_shim`]: `Fn::call` / `FnMut::call_mut` / `FnOnce::call_once` shim for a fn item
//!   (`FnDef`) or fn pointer (`FnPtr`), bridging Rust ABI and C ABI plus `#[track_caller]`.
//! - [`build_ctor_fn`]: constructor function for a tuple struct or tuple enum variant.
//! - [`build_reify_shim`]: plain fn-pointer entry point (`ReifyShim`) for a `#[track_caller]` fn.
//! - [`build_vtable_shim`]: by-value `self` `VTableShim` taking `(data_ptr, args..)` from a
//!   dynamic call (e.g. `Box<dyn FnOnce>`).
//! - [`build_builtin_clone`]: language-provided `Clone::clone` for tuples, records, closures,
//!   structs, structural unions, fn items, and fn pointers.
//! - [`build_builtin_from`]: language-provided `From::from` for structural error unions.
//! - [`build_test_report_shim`]: `#[test]` `Termination::report` C `main` wrapper.
//! - [`build_builtin_fn_ptr`]: pointer and address projections for the `FnPtr` trait.
//! - [`build_witness_trampoline`]: concrete entry to a body compiled with witness tables.

use alloc::vec::Vec;
use core::alloc::Allocator;
use blaze_own::{Alloc, cap::Vec as CapVec};
use crate::guarded::{Guarded, guard, scratch as scratch_vec};

use crate::cabi;
use crate::drop_facts::needs_drop;
use crate::intrinsics::{
    IntrinsicError, caller_location_at, lir, pack_tbi_ptr, read_discriminant, resize_in,
    strip_tbi_ptr,
};
use crate::layout::{Fields, LayoutCx, LayoutError, LayoutId, Layouts, Tail, Variants, mask};
use crate::vtable::VtableRef;
use crate::{Abi, Adts, Built, FnTrait, Instance, Panic, Subst, abi, ground};
use blaze_lir::builder::{MemAttrs, Param, Variadic};
use blaze_lir::func::{BlockKind, Conv, Ext, RefId, RefKind, SigId, SlotId, SlotKind};
use blaze_lir::{Builder, Flags, Full, IntCond, Op, Ty, Value};
use blaze_typeck::{AdtKind, FnSig, ItemKey, LangItem, List, Mutbl, PNode, PTy};

use crate::BuildError;
use crate::abi::Pass;
use crate::drop_facts::NeedsDropError;
use crate::layout::{Prim, Refusal};
use blaze_code::record::{TrapKind, TrapSource};

fn shim_scratch<'a, T>(
    capacity: usize,
    arena: Alloc<'a>,
) -> blaze_own::LinearGuard<CapVec<T>, impl FnOnce(CapVec<T>) + 'a> {
    with alloc = arena { scratch_vec(CapVec::with_capacity(capacity), arena) }
}

mod witness;
pub use witness::build_witness_trampoline;

// A sub-union conversion needs a destination for every possible source tag.
// Resolve the whole mapping before emitting even a single switch arm.
fn union_remap<'a>(src: &[PTy], dst: &[PTy], alloc: Alloc<'a>) -> Result<Guarded<'a, CapVec<u32>>, BuildError> {
    let mut index = crate::instance::PtyMap::new_in(alloc);
    for (i, &ty) in dst.iter().enumerate() {
        let tag = u32::try_from(i).map_err(|_| BuildError::Malformed { what: "a union variant index past u32" })?;
        // Distinct generic members may ground to one type. Preserve the first tag.
        if index.get(ty).is_none() {
            index.set(ty, tag);
        }
    }
    let mut tags = with alloc = alloc { guard(CapVec::with_capacity(src.len()), alloc) };
    for &ty in src {
        let tag = index.get(ty).ok_or(BuildError::Malformed { what: "a remapped union missing a source member" })?;
        with alloc = alloc { tags.0.push(tag); }
    }
    Ok(tags)
}

// Pads in order of increasing cleanup depth share the older suffix. Each
// segment emits just the new steps, newest first, then joins its predecessor.
fn cleanup_segments<T: Copy>(pads: &[(usize, T)]) -> impl Iterator<Item = (T, core::ops::Range<usize>)> + '_ {
    let mut previous = 0;
    pads.iter().map(move |&(depth, pad)| {
        let segment = previous..depth;
        previous = depth;
        (pad, segment)
    })
}

#[cfg(test)]
mod shim_plan_tests {
    use super::{BuildError, PTy, Prim, ShimCx, Subst, cleanup_segments, second, union_remap};

    #[test]
    fn shim_builder_and_wide_pointer_offsets_follow_target() -> Result<(), BuildError> {
        use crate::layout::{PtrBytes, TargetLayout, tests::{G, World}};

        let alloc = blaze_own::testing::heap().alloc();
        let mut g = G::new();
        let mut subst = Subst { args: &[], ground: &mut g.t, scratch: alloc };
        for width in [PtrBytes::B4, PtrBytes::B8] {
            let facts = World { target_layout: TargetLayout::new(width), ..World::default() };
            let cx = ShimCx::new(&mut subst, &facts, alloc);
            assert_eq!(cx.b.ptr_bits(), width.bits());
            assert_eq!(cx.layouts.ptr_bytes(), width.bytes());
            assert_eq!(second(0, Prim::Ptr, Prim::Ptr, cx.layouts.ptr_bytes())?, i32::from(width.bytes()));
        }
        Ok(())
    }

    #[test]
    fn shared_cleanup_emits_each_drop_once_even_for_equal_depths_and_gaps() {
        let pads = [(0, 0), (2, 1), (2, 2), (5, 3)];
        let mut segments = cleanup_segments(&pads);
        assert_eq!(segments.next(), Some((0, 0..0)));
        assert_eq!(segments.next(), Some((1, 0..2)));
        assert_eq!(segments.next(), Some((2, 2..2)));
        assert_eq!(segments.next(), Some((3, 2..5)));
        assert_eq!(segments.next(), None);
    }

    #[test]
    fn union_remap_is_total_and_keeps_source_order() -> Result<(), BuildError> {
        let a = blaze_own::testing::heap().alloc();
        let dst = [PTy(9), PTy(2), PTy(8), PTy(3), PTy(7), PTy(4), PTy(6), PTy(5), PTy(1)];
        let tags = union_remap(&[PTy(1), PTy(9), PTy(3)], &dst, a)?;
        assert_eq!(tags.0.as_slice(), &[8, 0, 3]);
        assert!(union_remap(&[PTy(2), PTy(0)], &dst, a).is_err());
        assert_eq!(union_remap(&[PTy(1)], &[PTy(1), PTy(1)], a)?.0.first().copied(), Some(0));
        Ok(())
    }
}

/// Preserve the fact a driver can produce before asking for this instance again.
pub(crate) fn layout_error(error: LayoutError) -> BuildError {
    let ty = error.ty;
    match error.why {
        Refusal::Unsupported(what) => BuildError::UnsupportedSig { what },
        Refusal::Malformed(what) => BuildError::Malformed { what },
        Refusal::Recursive => {
            BuildError::Malformed { what: "an aggregate that contains itself by value" }
        }
        Refusal::TooLarge => {
            BuildError::UnsupportedSig { what: "a type larger than isize::MAX bytes" }
        }
        Refusal::UnsizeTailsPast { limit } => BuildError::UnsizeTailsPast { ty, limit },
        Refusal::NoAdt(adt) => BuildError::NoAdt { adt },
        Refusal::NoClosure { owner, ordinal } => {
            BuildError::ClosureOwnerUnchecked { owner, ordinal }
        }
        Refusal::NoCoroutine { owner, ordinal } => {
            BuildError::CoroutineOwnerUnchecked { owner, ordinal }
        }
        Refusal::Ground(error) => error,
        Refusal::FieldGround { adt, field, error, .. } => error.in_field(adt, field),
        Refusal::Missing(missing) => BuildError::MissingRecord { item: missing.item },
        Refusal::NoSize(_) => BuildError::UnsupportedSig { what: "an extern type held by value" },
    }
}

/// Resolves the owned box pointer through the first field of its storage wrappers.
pub(crate) fn box_pointer_offset<A: Allocator + Copy>(
    mut ty: PTy,
    layouts: &mut Layouts<A>,
    cx: &mut LayoutCx<'_, '_>,
    fields: &mut CapVec<PTy>,
) -> Result<u64, BuildError> using alloc: Alloc<'_> {
    let bad = || BuildError::Malformed { what: "an owned box without its wrapped pointer field" };
    let mut offset = 0u64;
    for _ in 0..16 {
        let node = cx.ground.view().node(ty).map_err(BuildError::Erasure)?;
        if matches!(node, PNode::Ptr(..) | PNode::Ref(..) | PNode::OutRef(_)) {
            return Ok(offset);
        }
        if let PNode::Pat(base, _) = node {
            ty = base;
            continue;
        }
        let id = layouts.of(ty, cx).map_err(layout_error)?;
        if !matches!(layouts.get(id).fields, Fields::Struct { .. }) {
            return Err(bad());
        }
        let field_offset = layouts.field_offset(id, 0).ok_or_else(bad)?;
        offset = offset.checked_add(field_offset).ok_or_else(bad)?;
        fields.clear();
        layouts.field_types(ty, cx, fields).map_err(layout_error)?;
        ty = *fields.first().ok_or_else(bad)?;
    }
    Err(bad())
}

pub(crate) fn needs_drop_error(error: NeedsDropError<BuildError>) -> BuildError {
    match error {
        NeedsDropError::Ask(error) | NeedsDropError::Ground(error) => error,
        NeedsDropError::NotGround { what, .. } => BuildError::UnsupportedSig { what },
        NeedsDropError::ArrayLength { .. } => {
            BuildError::Malformed { what: "an array length that is not a ground usize" }
        }
        NeedsDropError::NoAdt { adt } => BuildError::NoAdt { adt },
        NeedsDropError::NoClosure { owner, ordinal } => {
            BuildError::ClosureOwnerUnchecked { owner, ordinal }
        }
        NeedsDropError::Malformed { what } => BuildError::Malformed { what },
        NeedsDropError::TooManyTypes { .. } => BuildError::UnsupportedSig {
            what: "drop analysis exceeded its bound on distinct types",
        },
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum V {
    None,
    One(Value),
    Two(Value, Value),
    Mem { ptr: Value, off: i32, lay: LayoutId },
}

fn second(base: i32, first: Prim, second: Prim, ptr_bytes: u8) -> Result<i32, BuildError> {
    let invalid = || BuildError::Malformed { what: "a scalar pair with an invalid second offset" };
    let mask = second.size_for(ptr_bytes).and_then(|size| size.checked_sub(1)).ok_or_else(invalid)?;
    let delta = first.size_for(ptr_bytes).ok_or_else(invalid)?.checked_add(mask).ok_or_else(invalid)? & !mask;
    base.checked_add(i32::try_from(delta).map_err(|_| invalid())?).ok_or_else(invalid)
}

fn hfa_offset(base: i32, ty: Ty, lane: u8) -> Result<i32, BuildError> {
    let invalid = || BuildError::Malformed { what: "a C HFA element offset past i32" };
    let delta = Pass::hfa_elem_bytes(ty).checked_mul(u32::from(lane)).ok_or_else(invalid)?;
    base.checked_add(i32::try_from(delta).map_err(|_| invalid())?).ok_or_else(invalid)
}

/// What a shim call targets.
#[derive(Clone, Copy)]
enum ShimTarget {
    Direct(RefId),
    Pointer(Value),
}

/// One step in a drop-glue unwind ladder.
#[derive(Clone, Copy)]
enum DropStep {
    /// Call `<T as Drop>::drop(p)` (thin pointer when `meta` is `None`, wide when `Some`).
    DropImpl { instance: Instance, p: Value, meta: Option<(Value, Ty)>, may_unwind: bool },
    /// Call `drop_in_place::<ty>` on `p + off` (sized).
    DropSized { ty: PTy, p: Value, off: i32 },
    /// Call `drop_in_place::<ty>` on wide pointer `(data, meta)` (unsized).
    DropWide { ty: PTy, data: Value, meta: Value, meta_ty: Ty },
    /// Drop the contents of `Box<T>` at `p` (`list` is `Box`'s generic args `[T, A]`).
    BoxContents { list: List, p: Value, pointer_offset: i32 },
    /// Drop the fields/variants/elements of `ty` (of layout `lay`) at `p`.
    Parts { ty: PTy, lay: LayoutId, p: Value },
}

/// State for building one synthetic LIR function without a body.
struct ShimCx<'a, 'g, 't, A: Allocator + Copy> {
    subst: &'a mut Subst<'g, 't>,
    adts: &'a dyn Adts,
    alloc: A,
    b: Builder<A, Full>,
    layouts: Layouts<A>,
    panic: Panic,
    refs: Vec<Instance, A>,
    ref_slots: crate::instance::IndexSlots<A>,
    traps: Vec<TrapSource, A>,
    vtables: Vec<VtableRef, A>,
    vtable_slots: crate::instance::IndexSlots<A>,
}

impl<'a, 'g, 't, A: Allocator + Copy> ShimCx<'a, 'g, 't, A> {
    fn new(subst: &'a mut Subst<'g, 't>, adts: &'a dyn Adts, alloc: A) -> Self {
        let target = adts.target_layout();
        Self {
            subst,
            adts,
            alloc,
            b: Builder::new_in(target.ptr_bits(), alloc),
            layouts: Layouts::with_target_layout_in(target, alloc),
            panic: adts.panic(),
            refs: Vec::new_in(alloc),
            ref_slots: crate::instance::IndexSlots::new_in(alloc),
            traps: Vec::new_in(alloc),
            vtables: Vec::new_in(alloc),
            vtable_slots: crate::instance::IndexSlots::new_in(alloc),
        }
    }

    fn finish(self) -> Result<Built<A>, BuildError> {
        let func = self.b.finish_verified().map_err(BuildError::Lir)?;
        Ok(Built {
            func,
            refs: self.refs,
            statics: Vec::new_in(self.alloc),
            thread_locals: Vec::new_in(self.alloc),
            traps: self.traps,
            vtables: self.vtables,
            copy_insts: 0,
        })
    }

    fn trap(&mut self, kind: TrapKind) -> Result<(), BuildError> {
        let ordinal = u32::try_from(self.traps.len())
            .map_err(|_| self.malformed("a shim trap ordinal past u32"))?;
        self.traps.push(TrapSource { ordinal, kind, site: None, subject: None });
        self.b.unreachable();
        Ok(())
    }

    fn malformed(&self, what: &'static str) -> BuildError {
        BuildError::Malformed { what }
    }

    fn node(&self, g: PTy) -> Result<PNode, BuildError> {
        self.subst.ground.view().node(g).map_err(BuildError::Erasure)
    }

    fn layout(&mut self, g: PTy) -> Result<LayoutId, BuildError> {
        let mut cx = LayoutCx {
            ground: self.subst.ground,
            facts: self.adts.facts(),
            scratch: self.subst.scratch,
        };
        self.layouts.of(g, &mut cx).map_err(layout_error)
    }

    fn needs_drop_of(&mut self, g: PTy) -> Result<bool, BuildError> {
        let manually_drop = self.adts.lang_adt(LangItem::ManuallyDrop);
        let adts = self.adts;
        needs_drop(
            g,
            self.subst.ground,
            adts.facts(),
            manually_drop,
            &mut |t, ground| adts.drop_impl(t, ground),
            self.subst.scratch,
        )
        .map_err(needs_drop_error)
    }

    fn pass_of(&mut self, g: PTy) -> Result<Pass, BuildError> {
        let id = self.layout(g)?;
        let layout = *self.layouts.get(id);
        layout
            .rust_pass(self.subst.ground.view())
            .map_err(|why| layout_error(LayoutError { ty: g, why }))
    }

    fn pass_of_abi(&mut self, g: PTy, abi: Abi) -> Result<Pass, BuildError> {
        match abi {
            Abi::Rust | Abi::RustCall => return self.pass_of(g),
            Abi::C => {}
            Abi::SysV64 | Abi::Win64 | Abi::Aapcs | Abi::RustCold => {
                return Err(BuildError::UnsupportedSig {
                    what: "a generated function shim requiring an explicit machine calling convention",
                });
            }
        }
        let mut cx = LayoutCx {
            ground: &mut *self.subst.ground,
            facts: self.adts.facts(),
            scratch: self.subst.scratch,
        };
        cabi::pass_of(&mut self.layouts, g, &mut cx, self.alloc, Conv::C, None)
    }

    fn func_ref(&mut self, instance: Instance) -> Result<RefId, BuildError> {
        let hash = crate::instance::hash_instance(instance);
        let place = if let Some(place) = self.ref_slots.find_by(&self.refs, hash, |&old| old == instance) {
            place
        } else {
            let place = self.refs.len();
            self.refs.push(instance);
            self.ref_slots.record_push(&self.refs, place, hash, |&old| {
                crate::instance::hash_instance(old)
            });
            place
        };
        let place = u32::try_from(place)
            .map_err(|_| self.malformed("too many shim function references"))?;
        Ok(self.b.reference(RefKind::Func, place))
    }

    fn new_slot(&mut self, lay: LayoutId, kind: SlotKind) -> Result<SlotId, BuildError> {
        let l = *self.layouts.get(lay);
        let size =
            u32::try_from(l.size).map_err(|_| self.malformed("a shim slot larger than 4 GiB"))?;
        Ok(self.b.slot(size, l.align, kind))
    }

    fn prim_align(&self, prim: Prim) -> Result<u8, BuildError> {
        if prim == Prim::Ptr {
            return u8::try_from(self.layouts.ptr_bytes().trailing_zeros())
                .map_err(|_| self.malformed("a pointer alignment past u8"));
        }
        Ok(prim.align())
    }

    fn offset_addr(&mut self, ptr: Value, off: i32) -> Value {
        if off == 0 {
            return ptr;
        }
        let bits = u64::from_ne_bytes(i64::from(off).to_ne_bytes());
        let delta = self.b.iconst(self.b.usize_ty(), u128::from(bits));
        self.b.ptr_add(Flags::NONE, ptr, delta)
    }

    fn load_at(&mut self, ptr: Value, off: i32, lay: LayoutId) -> Result<V, BuildError> {
        let l = *self.layouts.get(lay);
        if l.is_zst() {
            return Ok(V::None);
        }
        if let Some(s) = l.scalar {
            let ty = lir(s.prim).0;
            return Ok(V::One(self.b.load(
                ty,
                Flags::NONE,
                ptr,
                off,
                MemAttrs::aligned(self.prim_align(s.prim)?.min(l.align)),
            )));
        }
        if let Some((a, b)) = l.pair {
            let x = self.b.load(
                lir(a.prim).0,
                Flags::NONE,
                ptr,
                off,
                MemAttrs::aligned(self.prim_align(a.prim)?.min(l.align)),
            );
            let y = self.b.load(
                lir(b.prim).0,
                Flags::NONE,
                ptr,
                second(off, a.prim, b.prim, self.layouts.ptr_bytes())?,
                MemAttrs::aligned(self.prim_align(b.prim)?.min(l.align)),
            );
            return Ok(V::Two(x, y));
        }
        Ok(V::Mem { ptr, off, lay })
    }

    fn store_v(&mut self, ptr: Value, off: i32, lay: LayoutId, x: V) -> Result<(), BuildError> {
        self.store_v_aligned(ptr, off, lay, self.layouts.get(lay).align, x)
    }

    fn store_v_aligned(
        &mut self,
        ptr: Value,
        off: i32,
        lay: LayoutId,
        align: u8,
        x: V,
    ) -> Result<(), BuildError> {
        let l = *self.layouts.get(lay);
        match x {
            V::None => {}
            V::One(v) => self.b.store(Flags::NONE, v, ptr, off, MemAttrs::aligned(align)),
            V::Two(a, b) => {
                let (sa, sb) = l
                    .pair
                    .ok_or(self.malformed("two values stored as a type that is not a pair"))?;
                self.b.store(
                    Flags::NONE,
                    a,
                    ptr,
                    off,
                    MemAttrs::aligned(self.prim_align(sa.prim)?.min(align)),
                );
                self.b.store(
                    Flags::NONE,
                    b,
                    ptr,
                    second(off, sa.prim, sb.prim, self.layouts.ptr_bytes())?,
                    MemAttrs::aligned(self.prim_align(sb.prim)?.min(align)),
                );
            }
            V::Mem { ptr: from, off: from_off, .. } => {
                if from == ptr && from_off == off {
                    return Ok(());
                }
                let dst = self.offset_addr(ptr, off);
                let src = self.offset_addr(from, from_off);
                let len = self.b.iconst(Ty::I64, u128::from(l.size));
                self.b.bulk(Op::Memcpy, Flags::NONE, dst, src, len, MemAttrs::aligned(align));
            }
        }
        Ok(())
    }

    fn discriminant_bits(&self, layout: LayoutId, variant: u32, mask: u128) -> Result<u128, BuildError> {
        let value = self.layouts.discriminant(layout, variant)
            .ok_or(self.malformed("an enum variant without a layout discriminant"))?;
        Ok(u128::from_ne_bytes(value.to_ne_bytes()) & mask)
    }

    fn field_alignment(&self, parent: LayoutId, offset: i32) -> Result<u8, BuildError> {
        let align = u8::try_from(offset.trailing_zeros())
            .map_err(|_| self.malformed("a field alignment past u8"))?;
        Ok(self.layouts.get(parent).align.min(align))
    }

    fn check_field_alignment(
        &mut self,
        parent: LayoutId,
        offset: i32,
        field_ty: PTy,
    ) -> Result<(), BuildError> {
        let field = self.layout(field_ty)?;
        if self.field_alignment(parent, offset)? < self.layouts.get(field).align {
            return Err(BuildError::UnsupportedSig {
                what: "a shim that would form a reference to an unaligned packed field",
            });
        }
        Ok(())
    }

    fn in_memory(&mut self, x: V, lay: LayoutId) -> Result<(Value, i32), BuildError> {
        if let V::Mem { ptr, off, .. } = x {
            return Ok((ptr, off));
        }
        let slot = self.new_slot(lay, SlotKind::Temp)?;
        let ptr = self.b.slot_addr(slot);
        self.store_v(ptr, 0, lay, x)?;
        Ok((ptr, 0))
    }

    fn scalar(&self, x: V) -> Result<Value, BuildError> {
        match x {
            V::One(v) => Ok(v),
            V::None | V::Two(..) | V::Mem { .. } => Err(self.malformed("a scalar expected in a shim")),
        }
    }

    fn load_if_mem(&mut self, x: V) -> Result<V, BuildError> {
        match x {
            V::Mem { ptr, off, lay } => self.load_at(ptr, off, lay),
            V::None | V::One(_) | V::Two(..) => Ok(x),
        }
    }

    fn wide_values(&mut self, x: V) -> Result<[Value; 2], BuildError> {
        let x = self.load_if_mem(x)?;
        let V::Two(a, b) = x else {
            return Err(self.malformed("a wide value expected in a shim"));
        };
        Ok([a, b])
    }

    fn read_word(
        &mut self,
        ptr: Value,
        off: i32,
        start: u32,
        size: u32,
        align: u8,
    ) -> Result<Value, BuildError> {
        let mut word = None;
        if size > 8 || start > 8 {
            return Err(self.malformed("a C register outside a two-word composite"));
        }
        let mut pos = 0u32;
        while pos < size {
            let log = (31 - (size - pos).leading_zeros()).min(3);
            let ty = match log {
                0 => Ty::I8,
                1 => Ty::I16,
                2 => Ty::I32,
                _ => Ty::I64,
            };
            let a = u8::try_from(log.min((start + pos).trailing_zeros()).min(u32::from(align)))
                .map_err(|_| self.malformed("a C register alignment past u8"))?;
            let delta = i32::try_from(start + pos)
                .map_err(|_| self.malformed("a C register offset past i32"))?;
            let at = off.checked_add(delta).ok_or(self.malformed("a C register offset past i32"))?;
            let x = self.b.load(ty, Flags::NONE, ptr, at, MemAttrs::aligned(a));
            let mut x = resize_in(&mut self.b, x, Ty::I64, false);
            if pos > 0 {
                let by = self.b.iconst(Ty::I64, u128::from(pos * 8));
                x = self.b.binary(Op::Shl, Flags::NONE, x, by);
            }
            word = Some(match word {
                None => x,
                Some(w) => self.b.binary(Op::Or, Flags::NONE, w, x),
            });
            pos += 1 << log;
        }
        word.ok_or(self.malformed("a C register of no bytes"))
    }

    fn write_word(&mut self, word: Value, ptr: Value, start: u32, size: u32, align: u8) -> Result<(), BuildError> {
        if size > 8 || start > 8 {
            return Err(self.malformed("a C register outside a two-word composite"));
        }
        let mut pos = 0u32;
        while pos < size {
            let log = (31 - (size - pos).leading_zeros()).min(3);
            let ty = match log {
                0 => Ty::I8,
                1 => Ty::I16,
                2 => Ty::I32,
                _ => Ty::I64,
            };
            let a = u8::try_from(log.min((start + pos).trailing_zeros()).min(u32::from(align)))
                .map_err(|_| self.malformed("a C register alignment past u8"))?;
            let mut x = word;
            if pos > 0 {
                let by = self.b.iconst(Ty::I64, u128::from(pos * 8));
                x = self.b.binary(Op::Lshr, Flags::NONE, x, by);
            }
            let x = resize_in(&mut self.b, x, ty, false);
            let delta = i32::try_from(start + pos)
                .map_err(|_| self.malformed("a C register offset past i32"))?;
            self.b.store(Flags::NONE, x, ptr, delta, MemAttrs::aligned(a));
            pos += 1 << log;
        }
        Ok(())
    }

    /// Reads one parameter value from the function's entry parameter iterator according to `pass`.
    fn take_param(
        &mut self,
        lay: LayoutId,
        pass: Pass,
        next: &mut impl Iterator<Item = Value>,
    ) -> Result<V, BuildError> {
        match pass {
            Pass::Ignore => Ok(V::None),
            Pass::Scalar { .. } => Ok(V::One(
                next.next().ok_or(self.malformed("a shim parameter missing its register"))?,
            )),
            Pass::Wide { .. } => {
                let lo =
                    next.next().ok_or(self.malformed("a wide shim parameter missing its data"))?;
                let hi =
                    next.next().ok_or(self.malformed("a wide shim parameter missing its meta"))?;
                Ok(V::Two(lo, hi))
            }
            Pass::Ref | Pass::Memory { .. } => {
                let ptr = next
                    .next()
                    .ok_or(self.malformed("an indirect shim parameter missing its pointer"))?;
                Ok(V::Mem { ptr, off: 0, lay })
            }
            Pass::Words { size } => {
                let w0 = next
                    .next()
                    .ok_or(self.malformed("a C composite shim parameter missing its first word"))?;
                let w1 = if size > 8 {
                    Some(next.next().ok_or(
                        self.malformed("a C composite shim parameter missing its second word"),
                    )?)
                } else {
                    None
                };
                let slot = self.new_slot(lay, SlotKind::Temp)?;
                let ptr = self.b.slot_addr(slot);
                let align = self.layouts.get(lay).align;
                self.write_word(w0, ptr, 0, size.min(8), align)?;
                if let Some(w1) = w1 {
                    self.write_word(w1, ptr, 8, size - 8, align)?;
                }
                self.load_at(ptr, 0, lay)
            }
            Pass::Hfa { ty, count } => {
                let slot = self.new_slot(lay, SlotKind::Temp)?;
                let ptr = self.b.slot_addr(slot);
                let elem_align = Pass::hfa_elem_align(ty);
                for k in 0..count {
                    let lane = next.next().ok_or(
                        self.malformed("a C HFA shim parameter missing its float register"),
                    )?;
                    self.b.store(
                        Flags::NONE,
                        lane,
                        ptr,
                        hfa_offset(0, ty, k)?,
                        MemAttrs::aligned(elem_align),
                    );
                }
                self.load_at(ptr, 0, lay)
            }
        }
    }

    /// Appends call-argument registers for `x` of layout `lay` under `pass`.
    fn pass_arg(
        &mut self,
        x: V,
        lay: LayoutId,
        pass: Pass,
        out: &mut CapVec<Value>,
    ) -> Result<(), BuildError> {
        match pass {
            Pass::Ignore => {}
            Pass::Scalar { .. } => {
                let x = self.load_if_mem(x)?;
                with alloc = self.subst.scratch { out.push(self.scalar(x)?); }
            }
            Pass::Wide { .. } => with alloc = self.subst.scratch { out.extend_from_iter(self.wide_values(x)?) },
            Pass::Ref | Pass::Memory { .. } => {
                let (ptr, off) = self.in_memory(x, lay)?;
                with alloc = self.subst.scratch { out.push(self.offset_addr(ptr, off)); }
            }
            Pass::Words { size } => {
                let align = self.layouts.get(lay).align;
                let (ptr, off) = self.in_memory(x, lay)?;
                let w0 = self.read_word(ptr, off, 0, size.min(8), align)?;
                with alloc = self.subst.scratch { out.push(w0); }
                if size > 8 {
                    let w1 = self.read_word(ptr, off, 8, size - 8, align)?;
                    with alloc = self.subst.scratch { out.push(w1); }
                }
            }
            Pass::Hfa { ty, count } => {
                let (ptr, off) = self.in_memory(x, lay)?;
                let elem_align = Pass::hfa_elem_align(ty);
                for k in 0..count {
                    with alloc = self.subst.scratch {
                        out.push(self.b.load(
                            ty,
                            Flags::NONE,
                            ptr,
                            hfa_offset(off, ty, k)?,
                            MemAttrs::aligned(elem_align),
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    /// Returns `x` (of layout `lay`) via `ret_pass` and optional hidden `sret` pointer.
    fn ret_value(
        &mut self,
        x: V,
        lay: LayoutId,
        ret_pass: Pass,
        sret: Option<Value>,
    ) -> Result<(), BuildError> {
        match ret_pass {
            Pass::Ignore => self.b.ret(&[]),
            Pass::Scalar { .. } => {
                let x = self.load_if_mem(x)?;
                let v = self.scalar(x)?;
                self.b.ret(&[v]);
            }
            Pass::Wide { .. } => {
                let [a, b] = self.wide_values(x)?;
                self.b.ret(&[a, b]);
            }
            Pass::Ref | Pass::Memory { .. } => {
                let dst =
                    sret.ok_or(self.malformed("an indirect return without its result pointer"))?;
                self.store_v(dst, 0, lay, x)?;
                self.b.ret(&[]);
            }
            Pass::Words { size } => {
                let align = self.layouts.get(lay).align;
                let (ptr, off) = self.in_memory(x, lay)?;
                let w0 = self.read_word(ptr, off, 0, size.min(8), align)?;
                if size > 8 {
                    let w1 = self.read_word(ptr, off, 8, size - 8, align)?;
                    self.b.ret(&[w0, w1]);
                } else {
                    self.b.ret(&[w0]);
                }
            }
            Pass::Hfa { ty, count } => {
                let (ptr, off) = self.in_memory(x, lay)?;
                let elem_align = Pass::hfa_elem_align(ty);
                let mut vals = shim_scratch::<Value>(usize::from(count), self.subst.scratch);
                for k in 0..count {
                    with alloc = self.subst.scratch {
                        vals.push(self.b.load(
                            ty,
                            Flags::NONE,
                            ptr,
                            hfa_offset(off, ty, k)?,
                            MemAttrs::aligned(elem_align),
                        ));
                    }
                }
                self.b.ret(&vals);
            }
        }
        Ok(())
    }

    /// Emits a call to `target` with `arg_vals`, `arg_lays`, `arg_passes`, returning the result
    /// value `V` (of `ret_lay`, `ret_pass`). Uses `sret_reuse` when the shim's own sret matches
    /// the callee's indirect return.
    fn call_value(
        &mut self,
        target: ShimTarget,
        arg_vals: &[V],
        arg_lays: &[LayoutId],
        arg_passes: &[Pass],
        ret_lay: LayoutId,
        ret_pass: Pass,
        sret_reuse: Option<Value>,
        extra_loc: Option<Value>,
    ) -> Result<V, BuildError> {
        let mut passes = shim_scratch::<Pass>(arg_passes.len() + usize::from(extra_loc.is_some()), self.subst.scratch);
        let mut values = shim_scratch::<Value>(arg_passes.len() + 2, self.subst.scratch);
        let sret_slot = match ret_pass {
            Pass::Ref | Pass::Memory { .. } => {
                let ptr = match sret_reuse {
                    Some(p) => p,
                    None => {
                        let slot = self.new_slot(ret_lay, SlotKind::Temp)?;
                        self.b.slot_addr(slot)
                    }
                };
                with alloc = self.subst.scratch { values.push(ptr); }
                Some(ptr)
            }
            Pass::Ignore | Pass::Scalar { .. } | Pass::Wide { .. } | Pass::Words { .. } | Pass::Hfa { .. } => None,
        };
        for ((&v, &lay), &pass) in arg_vals.iter().zip(arg_lays.iter()).zip(arg_passes.iter()) {
            self.pass_arg(v, lay, pass, &mut values)?;
            with alloc = self.subst.scratch { passes.push(pass); }
        }
        if let Some(loc) = extra_loc {
            with alloc = self.subst.scratch {
                values.push(loc);
                passes.push(Pass::Scalar { ty: Ty::PTR, ext: Ext::None, agg: false });
            }
        }
        abi::check_c_hfa_args(&passes).map_err(|why| BuildError::CAbi { item: None, why })?;
        let (params, rets) = abi::sig_scratch(&passes, &[], ret_pass, self.subst.scratch);
        let sig = self.b.sig(Conv::C, Variadic::No, &params.0, &rets.0);
        let r = match target {
            ShimTarget::Direct(rf) => self.b.call(Flags::NONE, rf, sig, &values),
            ShimTarget::Pointer(p) => self.b.call_indirect(Flags::NONE, p, sig, &values),
        };
        self.unpack_call_result(r, ret_lay, ret_pass, sret_slot)
    }

    fn unpack_call_result(
        &mut self,
        r: Value,
        ret_lay: LayoutId,
        ret_pass: Pass,
        sret_slot: Option<Value>,
    ) -> Result<V, BuildError> {
        match ret_pass {
            Pass::Ignore => Ok(V::None),
            Pass::Scalar { .. } => Ok(V::One(r)),
            Pass::Wide { .. } => {
                let a = self.b.project(r, 0);
                let b = self.b.project(r, 1);
                Ok(V::Two(a, b))
            }
            Pass::Ref | Pass::Memory { .. } => {
                let ptr =
                    sret_slot.ok_or(self.malformed("an indirect call without its sret pointer"))?;
                Ok(V::Mem { ptr, off: 0, lay: ret_lay })
            }
            Pass::Words { size } => {
                let slot = self.new_slot(ret_lay, SlotKind::Temp)?;
                let ptr = self.b.slot_addr(slot);
                let align = self.layouts.get(ret_lay).align;
                if size > 8 {
                    let w0 = self.b.project(r, 0);
                    let w1 = self.b.project(r, 1);
                    self.write_word(w0, ptr, 0, 8, align)?;
                    self.write_word(w1, ptr, 8, size - 8, align)?;
                } else {
                    self.write_word(r, ptr, 0, size, align)?;
                }
                self.load_at(ptr, 0, ret_lay)
            }
            Pass::Hfa { ty, count } => {
                let slot = self.new_slot(ret_lay, SlotKind::Temp)?;
                let ptr = self.b.slot_addr(slot);
                let elem_align = Pass::hfa_elem_align(ty);
                if count == 1 {
                    self.b.store(Flags::NONE, r, ptr, 0, MemAttrs::aligned(elem_align));
                } else {
                    for k in 0..count {
                        let lane = self.b.project(r, u32::from(k));
                        let off = hfa_offset(0, ty, k)?;
                        self.b.store(Flags::NONE, lane, ptr, off, MemAttrs::aligned(elem_align));
                    }
                }
                self.load_at(ptr, 0, ret_lay)
            }
        }
    }

    /// Materializes a `&'static Location<'static>` for `site_item`'s definition site when `callee`
    /// is `#[track_caller]`.
    fn def_site_caller_arg(
        &mut self,
        callee: Instance,
        site_item: ItemKey,
        sig: Option<&FnSig<'_>>,
    ) -> Result<Option<Value>, BuildError> {
        if !sig.map_or(false, FnSig::tracks_caller)
            && !self.adts.using_caps(callee, self.subst.ground)?.tracks_caller()
        {
            return Ok(None);
        }
        self.def_site_location(callee.item, site_item).map(Some)
    }

    /// Materializes a `&'static Location<'static>` for `site_item`'s definition site.
    fn def_site_location(
        &mut self,
        item: ItemKey,
        site_item: ItemKey,
    ) -> Result<Value, BuildError> {
        let adts = self.adts;
        let site = adts.def_site(site_item).map_err(|gap| BuildError::TrackCaller {
            expr: None,
            item,
            why: "the definition site needed by the shim is unavailable (`Adts::def_site`)",
            gap: Some(gap),
        })?;
        let loc_adt = adts
            .location_adt()
            .ok_or(BuildError::NoLangFn { expr: None, name: "panic_location" })?;
        let loc_ty = self
            .subst
            .ground
            .intern(PNode::Adt(loc_adt, List::EMPTY))
            .map_err(BuildError::Erasure)?;
        let layout = self.layout(loc_ty)?;
        caller_location_at(&mut self.b, &self.layouts, layout, site).map_err(|error| match error {
            IntrinsicError::Layout(error) => layout_error(error),
            IntrinsicError::Shape { why, .. } | IntrinsicError::Unsupported { why, .. } => {
                BuildError::TrackCaller { expr: None, item, why, gap: None }
            }
        })
    }

    fn lang_drop_in_place(&mut self, ty: PTy) -> Result<(Instance, bool), BuildError> {
        let item = self
            .adts
            .lang_fn("drop_in_place")
            .ok_or(self.malformed("program declares no `drop_in_place` lang fn"))?;
        let args = self
            .subst
            .ground
            .intern_list(&[ty])
            .map_err(BuildError::Erasure)?;
        let may_unwind = self.adts.nounwind(item) != Some(true);
        Ok((Instance { item, args }, may_unwind))
    }

    fn emit_cannot_unwind(&mut self) -> Result<(), BuildError> {
        let item = self
            .adts
            .lang_fn("panic_cannot_unwind")
            .ok_or(self.malformed("program declares no `panic_cannot_unwind` lang fn"))?;
        let inst = Instance { item, args: List::EMPTY };
        let loc = self.def_site_caller_arg(inst, item, None)?;
        let r = self.func_ref(inst)?;
        let mut ps = shim_scratch::<Param>(1, self.subst.scratch);
        let mut vs = shim_scratch::<Value>(1, self.subst.scratch);
        if let Some(loc) = loc {
            with alloc = self.subst.scratch {
                ps.push(Param::of(Ty::PTR));
                vs.push(loc);
            }
        }
        let sig = self.b.sig(Conv::C, Variadic::No, &ps, &[]);
        self.b.call(Flags::NONE, r, sig, &vs);
        self.trap(TrapKind::AfterPanic)?;
        Ok(())
    }

    /// Emits a void call/invoke to `target` with `sig` and `args`. When `unwinding_pad` is `Some`,
    /// an unwind edge branches to that cleanup/terminate block; when `None`, emits a plain call.
    fn emit_void_call(
        &mut self,
        target: ShimTarget,
        sig: SigId,
        args: &[Value],
        may_unwind: bool,
        unwinding: bool,
    ) -> Result<Option<blaze_lir::Block>, BuildError> {
        if self.panic == Panic::Abort || !may_unwind {
            match target {
                ShimTarget::Direct(r) => {
                    self.b.call(Flags::NONE, r, sig, args);
                }
                ShimTarget::Pointer(p) => {
                    self.b.call_indirect(Flags::NONE, p, sig, args);
                }
            }
            return Ok(None);
        }
        let normal = self.b.create_block(BlockKind::Normal);
        let pad =
            self.b.create_block(if unwinding { BlockKind::Terminate } else { BlockKind::Cleanup });
        match target {
            ShimTarget::Direct(r) => {
                self.b.invoke(Flags::NONE, r, sig, args, normal, pad);
            }
            ShimTarget::Pointer(p) => {
                self.b.invoke_indirect(Flags::NONE, p, sig, args, normal, pad);
            }
        }
        if unwinding {
            self.b.begin(pad);
            let _exn = self.b.param(Ty::PTR);
            self.emit_cannot_unwind()?;
            self.b.begin(normal);
            return Ok(None);
        }
        self.b.begin(normal);
        Ok(Some(pad))
    }

    /// Emits `drop_in_place::<ty>` on `p + off` (thin pointer). Returns the cleanup pad if an
    /// invoke was emitted in normal mode (caller must fill the pad and `resume`).
    fn emit_drop_sized_call(
        &mut self,
        ty: PTy,
        p: Value,
        off: i32,
        unwinding: bool,
    ) -> Result<Option<blaze_lir::Block>, BuildError> {
        let (inst, may_unwind) = self.lang_drop_in_place(ty)?;
        let r = self.func_ref(inst)?;
        let ptr = self.offset_addr(p, off);
        let sig = self.b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
        self.emit_void_call(ShimTarget::Direct(r), sig, &[ptr], may_unwind, unwinding)
    }

    /// Emits `drop_in_place::<ty>` on wide pointer `(data, meta)` (for an unsized type `ty`).
    fn emit_drop_wide_call(
        &mut self,
        ty: PTy,
        data: Value,
        meta: Value,
        meta_ty: Ty,
        unwinding: bool,
    ) -> Result<Option<blaze_lir::Block>, BuildError> {
        let (inst, may_unwind) = self.lang_drop_in_place(ty)?;
        let r = self.func_ref(inst)?;
        let sig = self.b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(meta_ty)], &[]);
        self.emit_void_call(ShimTarget::Direct(r), sig, &[data, meta], may_unwind, unwinding)
    }

    /// Emits `dyn` trait object drop glue: loads vtable slot 0 and calls it with `data` if non-zero.
    fn emit_dyn_glue(&mut self, data: Value, vt: Value, unwinding: bool) -> Result<Option<blaze_lir::Block>, BuildError> {
        let pointer_align = MemAttrs::aligned(self.prim_align(Prim::Ptr)?);
        let f = self.b.load(Ty::PTR, Flags::NONE, vt, 0, pointer_align);
        let zero = self.b.null();
        let set = self.b.icmp(IntCond::Ne, f, zero);
        let yes = self.b.create_block(BlockKind::Normal);
        let next = self.b.create_block(BlockKind::Normal);
        self.b.br(Flags::NONE, set, (yes, &[]), (next, &[]));
        self.b.begin(yes);
        let sig = self.b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
        let pad = self.emit_void_call(ShimTarget::Pointer(f), sig, &[data], true, unwinding)?;
        self.b.jump((next, &[]));
        self.b.begin(next);
        Ok(pad)
    }

    /// Emits a loop dropping elements `from..len` of type `elem` (stride bytes apart) at `data`.
    /// When `!unwinding` and `Panic::Unwind`, an unwinding element `i` enters an unwinding loop
    /// dropping `i + 1..len` and then resumes `exn` (or executes `tail_after_unwind` first).
    fn emit_elements_loop(
        &mut self,
        elem: PTy,
        data: Value,
        from: Value,
        len: Value,
        stride: u64,
        unwinding: bool,
    ) -> Result<Option<blaze_lir::Block>, BuildError> {
        if !self.needs_drop_of(elem)? {
            return Ok(None);
        }
        let header = self.b.create_block(BlockKind::Normal);
        let body = self.b.create_block(BlockKind::Normal);
        let exit = self.b.create_block(BlockKind::Normal);
        self.b.jump((header, &[from]));
        self.b.begin(header);
        let i = self.b.param(self.b.usize_ty());
        let more = self.b.icmp(IntCond::Ult, i, len);
        self.b.br(Flags::NONE, more, (body, &[]), (exit, &[]));
        self.b.begin(body);
        let s = self.b.iconst(self.b.usize_ty(), u128::from(stride));
        let off = self.b.binary(Op::Mul, Flags::NONE, i, s);
        let ep = self.b.ptr_add(Flags::NONE, data, off);
        let one = self.b.iconst(self.b.usize_ty(), 1);
        let next = self.b.binary(Op::Add, Flags::NONE, i, one);
        let pad = self.emit_drop_sized_call(elem, ep, 0, unwinding)?;
        self.b.jump((header, &[next]));

        let unwind_exit = if let Some(pad) = pad {
            // Unwinding loop for `next..len`, passing `(exn, next)` to a dedicated cleanup exit.
            let u_header = self.b.create_block(BlockKind::Cold);
            let u_body = self.b.create_block(BlockKind::Cold);
            let u_exit = self.b.create_block(BlockKind::Cold);
            self.b.begin(pad);
            let exn = self.b.param(Ty::PTR);
            self.b.jump((u_header, &[next, exn]));
            self.b.begin(u_header);
            let ui = self.b.param(self.b.usize_ty());
            let uexn = self.b.param(Ty::PTR);
            let umore = self.b.icmp(IntCond::Ult, ui, len);
            self.b.br(Flags::NONE, umore, (u_body, &[]), (u_exit, &[uexn]));
            self.b.begin(u_body);
            let us = self.b.iconst(self.b.usize_ty(), u128::from(stride));
            let uoff = self.b.binary(Op::Mul, Flags::NONE, ui, us);
            let uep = self.b.ptr_add(Flags::NONE, data, uoff);
            let uone = self.b.iconst(self.b.usize_ty(), 1);
            let unext = self.b.binary(Op::Add, Flags::NONE, ui, uone);
            let _ = self.emit_drop_sized_call(elem, uep, 0, true)?;
            self.b.jump((u_header, &[unext, uexn]));
            Some(u_exit)
        } else {
            None
        };

        self.b.begin(exit);
        Ok(unwind_exit)
    }

    /// Emits drop glue for slice `[U]` or `str` given `(data, len)`.
    fn emit_slice_glue(
        &mut self,
        g: PTy,
        data: Value,
        len: Value,
        unwinding: bool,
    ) -> Result<Option<blaze_lir::Block>, BuildError> {
        let node = self.node(g)?;
        let elem = if let PNode::Slice(elem) = node {
            elem
        } else if let PNode::Str = node {
            return Ok(None);
        } else {
            return Err(self.malformed("slice drop glue asked of non-slice type"));
        };
        if !self.needs_drop_of(elem)? {
            return Ok(None);
        }
        let elay = self.layout(elem)?;
        let stride = self.layouts.get(elay).size;
        let zero = self.b.iconst(self.b.usize_ty(), 0);
        self.emit_elements_loop(elem, data, zero, len, stride, unwinding)
    }

    /// Emits `Box<T>` contents drop (`p` points to the `Box<T>` value).
    fn emit_box_contents(
        &mut self,
        list: List,
        p: Value,
        pointer_offset: i32,
        unwinding: bool,
    ) -> Result<Option<blaze_lir::Block>, BuildError> {
        let t = *self
            .subst
            .ground
            .view()
            .list(list)
            .map_err(BuildError::Erasure)?
            .first()
            .ok_or(self.malformed("a `Box` without its type argument"))?;
        let pointer_bytes = self.layouts.ptr_bytes();
        let metadata_offset = pointer_offset.checked_add(i32::from(pointer_bytes))
            .ok_or(self.malformed("a `Box` pointer metadata offset past i32"))?;
        let pointer_align = MemAttrs::aligned(self.prim_align(Prim::Ptr)?);
        let node = self.node(t)?;
        if let PNode::Dynamic(_) = node {
            let data = self.b.load(Ty::PTR, Flags::NONE, p, pointer_offset, pointer_align);
            let vt = self.b.load(Ty::PTR, Flags::NONE, p, metadata_offset, pointer_align);
            self.emit_dyn_glue(data, vt, unwinding)
        } else if let PNode::Slice(_) | PNode::Str = node {
            let data = self.b.load(Ty::PTR, Flags::NONE, p, pointer_offset, pointer_align);
            let len = self.b.load(self.b.usize_ty(), Flags::NONE, p, metadata_offset, pointer_align);
            self.emit_slice_glue(t, data, len, unwinding)
        } else {
            if self.needs_drop_of(t)? {
                let t_lay = self.layout(t)?;
                let data = self.b.load(Ty::PTR, Flags::NONE, p, pointer_offset, pointer_align);
                match self.layouts.get(t_lay).tail {
                    Tail::Sized => self.emit_drop_sized_call(t, data, 0, unwinding),
                    Tail::Slice { .. } => {
                        let len = self.b.load(self.b.usize_ty(), Flags::NONE, p, metadata_offset, pointer_align);
                        self.emit_drop_wide_call(t, data, len, self.b.usize_ty(), unwinding)
                    }
                    Tail::Dyn => {
                        let vt = self.b.load(Ty::PTR, Flags::NONE, p, metadata_offset, pointer_align);
                        self.emit_drop_wide_call(t, data, vt, Ty::PTR, unwinding)
                    }
                }
            } else {
                Ok(None)
            }
        }
    }

    /// Collects the `(offset, field_ty)` pairs for variant `variant` of ground type `ty` (of layout
    /// `lay`) that need drop, in declaration order.
    fn collect_variant_drop_fields(
        &mut self,
        ty: PTy,
        lay: LayoutId,
        variant: u32,
    ) -> Result<Guarded<'g, CapVec<(i32, PTy)>>, BuildError> {
        let mut field_tys = scratch_vec(CapVec::<PTy>::new(), self.subst.scratch);
        let mut union_member: Option<PTy> = None;
        let mut closure_env: Option<(i32, LayoutId)> = None;
        let node = self.node(ty)?;
        if let PNode::Tuple(l) | PNode::Record(_, l) = node {
            let slice = self
                .subst
                .ground
                .view()
                .list(l)
                .map_err(BuildError::Erasure)?;
            with alloc = self.subst.scratch { field_tys.extend_from_slice(slice); }
        } else if let PNode::Union(list) = node {
            // A structural union has one field per variant, unlike an ADT union.
            let members = self.subst.ground.view().list(list).map_err(BuildError::Erasure)?;
            let member = members.get(crate::u32_to_usize(variant))
                .ok_or(self.malformed("a drop variant past its structural union members"))?;
            union_member = Some(*member);
        } else if let PNode::Closure { owner, ordinal, args } = node {
            let facts = self.adts.facts();
            let c = facts
                .closure(owner, ordinal)
                .ok_or(self.malformed("a closure without facts in drop glue"))?;
            let mut argv = scratch_vec(CapVec::<PTy>::new(), self.subst.scratch);
            with alloc = self.subst.scratch {
                argv.extend_from_slice(
                    self.subst
                        .ground
                        .view()
                        .list(args)
                        .map_err(BuildError::Erasure)?,
                );
            }
            let env =
                ground(c.types, c.env, &argv, self.subst.ground, self.subst.scratch, facts)?;
            if let PNode::Tuple(el) = self.node(env)? {
                let slice = self
                    .subst
                    .ground
                    .view()
                    .list(el)
                    .map_err(BuildError::Erasure)?;
                with alloc = self.subst.scratch { field_tys.extend_from_slice(slice); }
            }
            let raw_env_off = self
                .layouts
                .field_offset(lay, 0)
                .ok_or(self.malformed("a closure environment offset missing"))?;
            let env_off = i32::try_from(raw_env_off)
                .map_err(|_| self.malformed("a closure environment offset past i32"))?;
            let env_lay = self.layout(env)?;
            closure_env = Some((env_off, env_lay));
        } else if let PNode::Adt(key, args) = node {
            let adt =
                self.adts.adt(key).ok_or(self.malformed("an ADT missing in drop glue"))?;
            if adt.kind == AdtKind::Union {
                return Ok(guard(CapVec::new(), self.subst.scratch));
            }
            let v_idx = usize::try_from(variant)
                .map_err(|_| self.malformed("a variant past its ADT"))?;
            let v = adt.variants.get(v_idx).ok_or(self.malformed("a variant past its ADT"))?;
            let mut argv = scratch_vec(CapVec::<PTy>::new(), self.subst.scratch);
            with alloc = self.subst.scratch {
                argv.extend_from_slice(
                    self.subst
                        .ground
                        .view()
                        .list(args)
                        .map_err(BuildError::Erasure)?,
                );
            }
            let fields = crate::checked_lookup::list(adt.fields, v.fields)
                .ok_or(self.malformed("a variant's fields past its ADT"))?;
            for f in fields {
                let ft = ground(
                    adt.types,
                    f.ty,
                    &argv,
                    self.subst.ground,
                    self.subst.scratch,
                    self.adts.facts(),
                )?;
                with alloc = self.subst.scratch { field_tys.push(ft); }
            }
        }
        let (base_off, vlay) = if let Some((env_off, env_lay)) = closure_env {
            (env_off, env_lay)
        } else {
            let vlay = match self.layouts.get(lay).variants {
                Variants::Multiple { .. } => self
                    .layouts
                    .variant(lay, variant)
                    .ok_or(self.malformed("a variant past its layout"))?,
                Variants::Single { .. } => lay,
            };
            (0, vlay)
        };
        let mut out = guard(CapVec::new(), self.subst.scratch);
        for (i, &ft) in field_tys.iter().chain(union_member.iter()).enumerate() {
            if !self.needs_drop_of(ft)? {
                continue;
            }
            let idx = u32::try_from(i).map_err(|_| self.malformed("a field index past u32"))?;
            let off = self
                .layouts
                .field_offset(vlay, idx)
                .and_then(|o| i32::try_from(o).ok())
                .and_then(|o| base_off.checked_add(o))
                .ok_or(self.malformed("a field offset past i32"))?;
            self.check_field_alignment(lay, off, ft)?;
            with alloc = self.subst.scratch { out.0.push((off, ft)); }
        }
        Ok(out)
    }

    /// Emits drop glue for the parts (fields / live enum variant / array elements) of `ty` at `p`.
    /// Because each part calls `drop_in_place::<field_ty>`, this never recurses on nested types.
    fn emit_parts(
        &mut self,
        ty: PTy,
        lay: LayoutId,
        p: Value,
        unwinding: bool,
    ) -> Result<(), BuildError> {
        let node = self.node(ty)?;
        if let PNode::Array(elem, _) = node {
            if !self.needs_drop_of(elem)? {
                return Ok(());
            }
            let (stride, count) = match self.layouts.get(lay).fields {
                Fields::Array { stride, count, .. } => (stride, count),
                Fields::Primitive | Fields::Struct { .. } | Fields::Union { .. } => return Err(self.malformed("an array without an array layout")),
            };
            if count == 0 {
                return Ok(());
            }
            let zero = self.b.iconst(self.b.usize_ty(), 0);
            let len = self.b.iconst(self.b.usize_ty(), u128::from(count));
            if let Some(u_exit) =
                self.emit_elements_loop(elem, p, zero, len, stride, unwinding)?
            {
                let after = self.b.create_block(BlockKind::Normal);
                self.b.jump((after, &[]));
                self.b.begin(u_exit);
                let exn = self.b.param(Ty::PTR);
                self.b.resume(exn);
                self.b.begin(after);
            }
            return Ok(());
        } else if let PNode::Adt(key, _) = node {
            if matches!(self.adts.adt(key), Some(a) if a.kind == AdtKind::Union) {
                return Ok(());
            }
        }

        match self.layouts.get(lay).variants {
            Variants::Single { index } => {
                let fields = self.collect_variant_drop_fields(ty, lay, index)?;
                let mut steps = shim_scratch::<DropStep>(fields.0.len(), self.subst.scratch);
                for &(off, ft) in fields.0.iter() {
                    with alloc = self.subst.scratch { steps.push(DropStep::DropSized { ty: ft, p, off }); }
                }
                self.emit_drop_sequence(&steps, unwinding)
            }
            Variants::Multiple { tag, count, .. } => {
                let rty = match lir(tag.prim).0 {
                    Ty::I128 => Ty::I128,
                    _ => Ty::I64,
                };
                let dmask = mask(rty.bits(self.b.ptr_bits()));
                let mut arms = scratch_vec(CapVec::<(u128, blaze_lir::Block, u32, Guarded<'g, CapVec<(i32, PTy)>>)>::new(), self.subst.scratch);
                for v in 0..count {
                    let fields = self.collect_variant_drop_fields(ty, lay, v)?;
                    if fields.0.is_empty() {
                        continue;
                    }
                    let d = self.discriminant_bits(lay, v, dmask)?;
                    let blk = self.b.create_block(BlockKind::Normal);
                    with alloc = self.subst.scratch { arms.push((d, blk, v, fields)); }
                }
                if arms.is_empty() {
                    return Ok(());
                }
                let exit = self.b.create_block(BlockKind::Normal);
                let discr = read_discriminant(&mut self.b, &self.layouts, lay, Some((p, 0)), rty)
                    .ok_or(
                    self.malformed("an enum without a readable discriminant in drop glue"),
                )?;
                let mut cases = shim_scratch::<(u128, (blaze_lir::Block, &[Value]))>(arms.len(), self.subst.scratch);
                for (d, blk, _, _) in arms.iter() {
                    with alloc = self.subst.scratch { cases.push((*d, (*blk, &[]))); }
                }
                self.b.switch(discr, (exit, &[]), &cases);
                for (_, blk, v, fields) in arms.iter() {
                    self.b.begin(*blk);
                    let mut steps = shim_scratch::<DropStep>(fields.0.len(), self.subst.scratch);
                    let tbi = self.layouts.is_tbi_ptr_variant(lay, *v);
                    for &(off, ft) in fields.0.iter() {
                        let (p, off) = if tbi {
                            let flay = self.layout(ft)?;
                            if self.layouts.get(flay).is_zst() {
                                (p, off)
                            } else {
                                let payload = self.load_tbi_payload(p, off);
                                self.in_memory(payload, flay)?
                            }
                        } else {
                            (p, off)
                        };
                        with alloc = self.subst.scratch { steps.push(DropStep::DropSized { ty: ft, p, off }); }
                    }
                    self.emit_drop_sequence(&steps, unwinding)?;
                    self.b.jump((exit, &[]));
                }
                self.b.begin(exit);
                Ok(())
            }
        }
    }

    /// Emits a single `DropStep` in either normal or unwinding mode, returning its cleanup pad
    /// when in normal mode under `Panic::Unwind`.
    fn emit_one_step(
        &mut self,
        step: DropStep,
        unwinding: bool,
    ) -> Result<Option<blaze_lir::Block>, BuildError> {
        match step {
            DropStep::DropImpl { instance, p, meta, may_unwind } => {
                let loc = if self.adts.using_caps(instance, self.subst.ground)?.tracks_caller() {
                    let site_item = self
                        .adts
                        .lang_fn("drop_in_place")
                        .ok_or(self.malformed("program declares no `drop_in_place` lang fn for `#[track_caller]` `Drop::drop` caller site"))?;
                    Some(self.def_site_location(instance.item, site_item)?)
                } else {
                    None
                };
                let r = self.func_ref(instance)?;
                match (meta, loc) {
                    (None, None) => {
                        let sig = self.b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
                        self.emit_void_call(ShimTarget::Direct(r), sig, &[p], may_unwind, unwinding)
                    }
                    (None, Some(loc)) => {
                        let sig = self.b.sig(
                            Conv::C,
                            Variadic::No,
                            &[Param::of(Ty::PTR), Param::of(Ty::PTR)],
                            &[],
                        );
                        self.emit_void_call(
                            ShimTarget::Direct(r),
                            sig,
                            &[p, loc],
                            may_unwind,
                            unwinding,
                        )
                    }
                    (Some((m, mty)), None) => {
                        let sig = self.b.sig(
                            Conv::C,
                            Variadic::No,
                            &[Param::of(Ty::PTR), Param::of(mty)],
                            &[],
                        );
                        self.emit_void_call(
                            ShimTarget::Direct(r),
                            sig,
                            &[p, m],
                            may_unwind,
                            unwinding,
                        )
                    }
                    (Some((m, mty)), Some(loc)) => {
                        let sig = self.b.sig(
                            Conv::C,
                            Variadic::No,
                            &[Param::of(Ty::PTR), Param::of(mty), Param::of(Ty::PTR)],
                            &[],
                        );
                        self.emit_void_call(
                            ShimTarget::Direct(r),
                            sig,
                            &[p, m, loc],
                            may_unwind,
                            unwinding,
                        )
                    }
                }
            }
            DropStep::DropSized { ty, p, off } => self.emit_drop_sized_call(ty, p, off, unwinding),
            DropStep::DropWide { ty, data, meta, meta_ty } => {
                self.emit_drop_wide_call(ty, data, meta, meta_ty, unwinding)
            }
            DropStep::BoxContents { list, p, pointer_offset } => {
                self.emit_box_contents(list, p, pointer_offset, unwinding)
            }
            DropStep::Parts { ty, lay, p } => {
                self.emit_parts(ty, lay, p, unwinding)?;
                Ok(None)
            }
        }
    }

    /// Emits `steps[0..]` in order. In normal mode under `Panic::Unwind`, if step `i` unwinds,
    /// its landing pad executes `steps[i+1..]` in unwinding mode (double-panic terminates) and
    /// then `resume(exn)`.
    fn emit_drop_sequence(
        &mut self,
        steps: &[DropStep],
        unwinding: bool,
    ) -> Result<(), BuildError> {
        let mut pads = scratch_vec(CapVec::<(usize, blaze_lir::Block)>::new(), self.subst.scratch);
        for (i, &step) in steps.iter().enumerate() {
            if let Some(pad) = self.emit_one_step(step, unwinding)? {
                with alloc = self.subst.scratch { pads.push((steps.len() - i - 1, pad)); }
            }
        }
        pads.reverse();
        self.emit_cleanup_ladder(&pads, |i| steps.iter().rev().nth(i).copied())
    }

    fn emit_cleanup_ladder(
        &mut self,
        pads: &[(usize, blaze_lir::Block)],
        step: impl Fn(usize) -> Option<DropStep>,
    ) -> Result<(), BuildError> {
        if pads.is_empty() {
            return Ok(());
        }
        let after = self.b.create_block(BlockKind::Normal);
        self.b.jump((after, &[]));
        let mut tail = None;
        for (pad, segment) in cleanup_segments(pads) {
            self.b.begin(pad);
            let exn = self.b.param(Ty::PTR);
            // Only an invoke may enter a landing pad. Share a cold successor
            // that receives the original exception on every incoming edge.
            let entry = self.b.create_block(BlockKind::Cold);
            self.b.jump((entry, &[exn]));
            self.b.begin(entry);
            let exn = self.b.param(Ty::PTR);
            for i in segment.rev() {
                let drop_step = step(i).ok_or(self.malformed("a cleanup depth past its drop steps"))?;
                let _ = self.emit_one_step(drop_step, true)?;
            }
            match tail {
                Some(next) => self.b.jump((next, &[exn])),
                None => self.b.resume(exn),
            }
            tail = Some(entry);
        }
        self.b.begin(after);
        Ok(())
    }

    /// Drops a custom DST struct or tuple `g` (whose last field is unsized: `[T]`, `str`,
    /// `dyn Tr`, or a nested custom DST) at wide pointer `(data, meta)`:
    /// 1. `<g as Drop>::drop((data, meta))` if `g` implements `Drop`;
    /// 2. Each sized prefix field `0..n-1` that needs drop, in declaration order;
    /// 3. The unsized tail field `n-1` via `drop_in_place::<tail>(tail_ptr, meta)` where
    ///    `tail_ptr` uses the static offset for `Tail::Slice` or `dyn_tail::tail_offset` for
    ///    `Tail::Dyn`.
    fn emit_custom_dst_drop(
        &mut self,
        g: PTy,
        lay: LayoutId,
        data: Value,
        meta: Value,
        meta_ty: Ty,
    ) -> Result<(), BuildError> {
        let mut field_tys = scratch_vec(CapVec::<PTy>::new(), self.subst.scratch);
        let node = self.node(g)?;
        if let PNode::Tuple(l) | PNode::Record(_, l) = node {
            let slice =
                self.subst.ground.view().list(l).map_err(BuildError::Erasure)?;
            with alloc = self.subst.scratch { field_tys.extend_from_slice(slice); }
        } else if let PNode::Adt(key, args) = node {
            let adt =
                self.adts.adt(key).ok_or(self.malformed("a DST ADT missing in drop glue"))?;
            if adt.kind != AdtKind::Struct || adt.variants.len() != 1 {
                return Err(
                    self.malformed("an unsized ADT that is not a single-variant struct")
                );
            }
            let v = adt
                .variants
                .first()
                .ok_or(self.malformed("a DST struct without its variant"))?;
            let mut argv = scratch_vec(CapVec::<PTy>::new(), self.subst.scratch);
            with alloc = self.subst.scratch {
                argv.extend_from_slice(
                    self.subst
                        .ground
                        .view()
                        .list(args)
                        .map_err(BuildError::Erasure)?,
                );
            }
            let fields = crate::checked_lookup::list(adt.fields, v.fields)
                .ok_or(self.malformed("a DST struct's fields past its ADT"))?;
            for f in fields {
                let ft = ground(
                    adt.types,
                    f.ty,
                    &argv,
                    self.subst.ground,
                    self.subst.scratch,
                    self.adts.facts(),
                )?;
                with alloc = self.subst.scratch { field_tys.push(ft); }
            }
        } else {
            return Err(
                self.malformed("a custom unsized type that is neither a struct nor a tuple")
            );
        }
        let (&tail_ty, prefix_tys) = field_tys
            .split_last()
            .ok_or(self.malformed("an unsized struct or tuple with no fields"))?;
        let drop_fn = self.adts.drop_impl(g, self.subst.ground)?;
        let mut steps = shim_scratch::<DropStep>(field_tys.len() + 1, self.subst.scratch);
        if let Some(item) = drop_fn {
            let args = self
                .subst
                .ground
                .intern_list(&[g])
                .map_err(BuildError::Erasure)?;
            let may_unwind = self.adts.nounwind(item) != Some(true);
            with alloc = self.subst.scratch {
                steps.push(DropStep::DropImpl {
                    instance: Instance { item, args },
                    p: data,
                    meta: Some((meta, meta_ty)),
                    may_unwind,
                });
            }
        }
        for (i, &ft) in prefix_tys.iter().enumerate() {
            if !self.needs_drop_of(ft)? {
                continue;
            }
            let idx = u32::try_from(i).map_err(|_| self.malformed("a DST field index past u32"))?;
            let off = self
                .layouts
                .field_offset(lay, idx)
                .and_then(|o| i32::try_from(o).ok())
                .ok_or(self.malformed("a DST prefix field offset past i32"))?;
            self.check_field_alignment(lay, off, ft)?;
            with alloc = self.subst.scratch { steps.push(DropStep::DropSized { ty: ft, p: data, off }); }
        }
        if self.needs_drop_of(tail_ty)? {
            let tail_ptr = match self.layouts.get(lay).tail {
                Tail::Dyn => {
                    let chain = self
                        .layouts
                        .dyn_chain(lay)
                        .ok_or(self.malformed("a `dyn`-tailed DST without its `DynChain`"))?;
                    let off = crate::dyn_tail::tail_offset(&mut self.b, chain, meta);
                    self.b.ptr_add(Flags::NONE, data, off)
                }
                Tail::Slice { .. } => {
                    let last_idx = u32::try_from(prefix_tys.len())
                        .map_err(|_| self.malformed("a DST tail index past u32"))?;
                    let off = self
                        .layouts
                        .field_offset(lay, last_idx)
                        .and_then(|o| i32::try_from(o).ok())
                        .ok_or(self.malformed("a DST slice tail offset past i32"))?;
                    self.offset_addr(data, off)
                }
                Tail::Sized => {
                    return Err(self.malformed("custom DST drop glue asked of a sized layout"));
                }
            };
            with alloc = self.subst.scratch { steps.push(DropStep::DropWide { ty: tail_ty, data: tail_ptr, meta, meta_ty }); }
        }
        self.emit_drop_sequence(&steps, false)
    }

    fn run_drop_glue(&mut self) -> Result<(), BuildError> {
        let g = *self
            .subst
            .args
            .first()
            .ok_or(self.malformed("`drop_in_place` without its type argument"))?;
        let ptr_ty = self
            .subst
            .ground
            .intern(PNode::Ptr(Mutbl::Mut, g))
            .map_err(BuildError::Erasure)?;
        let ptr_pass = self.pass_of(ptr_ty)?;
        let vals = self.begin_signature(&[ptr_pass], Pass::Ignore);

        if !self.needs_drop_of(g)? {
            self.b.ret(&[]);
            return Ok(());
        }

        let node = self.node(g)?;
        if let PNode::Coroutine { .. } = node {
            return Err(self.malformed(
                "a coroutine's `drop_in_place` glue is built by `build_coroutine` (`BuiltCoroutine::drop`), not `build_drop_glue`",
            ));
        } else if let PNode::Dynamic(_) | PNode::Slice(_) | PNode::Str = node {
            let &[data, meta] = vals.0.as_slice() else {
                return Err(self.malformed("unsized drop glue without wide pointer parameters"));
            };
            let pad = if let PNode::Dynamic(_) = node {
                self.emit_dyn_glue(data, meta, false)?
            } else {
                self.emit_slice_glue(g, data, meta, false)?
            };
            self.b.ret(&[]);
            if let Some(pad) = pad {
                self.b.begin(pad);
                let exn = self.b.param(Ty::PTR);
                self.b.resume(exn);
            }
            return Ok(());
        }

        let lay = self.layout(g)?;
        if self.layouts.get(lay).tail != Tail::Sized {
            let &[data, meta] = vals.0.as_slice() else {
                return Err(
                    self.malformed("`drop_in_place::<Dst>` without wide pointer parameters")
                );
            };
            let Pass::Wide { metadata: meta_ty } = ptr_pass else {
                return Err(self.malformed("an unsized `*mut Dst` not passed as a wide pointer"));
            };
            self.emit_custom_dst_drop(g, lay, data, meta, meta_ty)?;
            self.b.ret(&[]);
            return Ok(());
        }
        let &[p] = vals.0.as_slice() else {
            return Err(self.malformed("`drop_in_place::<T>` without its thin pointer parameter"));
        };

        let drop_fn = self.adts.drop_impl(g, self.subst.ground)?;

        // `Box<T>`: drop contents first, then run `Box`'s own `Drop::drop` (which frees) and fields.
        let box_args = if let PNode::Adt(k, list) = self.node(g)? {
            (self.adts.lang_adt(LangItem::OwnedBox) == Some(k)).then_some(list)
        } else {
            None
        };
        if let Some(list) = box_args {
            let mut fields = scratch_vec(CapVec::new(), self.subst.scratch);
            let mut cx = LayoutCx {
                ground: self.subst.ground,
                facts: self.adts.facts(),
                scratch: self.subst.scratch,
            };
            let offset = with alloc = self.subst.scratch {
                box_pointer_offset(g, &mut self.layouts, &mut cx, &mut fields)?
            };
            let pointer_offset = i32::try_from(offset)
                .map_err(|_| self.malformed("a `Box` pointer offset past i32"))?;
            let mut steps = shim_scratch::<DropStep>(3, self.subst.scratch);
            with alloc = self.subst.scratch { steps.push(DropStep::BoxContents { list, p, pointer_offset }); }
            if let Some(item) = drop_fn {
                let args = self
                    .subst
                    .ground
                    .intern_list(&[g])
                    .map_err(BuildError::Erasure)?;
                let may_unwind = self.adts.nounwind(item) != Some(true);
                with alloc = self.subst.scratch {
                    steps.push(DropStep::DropImpl {
                        instance: Instance { item, args },
                        p,
                        meta: None,
                        may_unwind,
                    });
                }
            }
            with alloc = self.subst.scratch { steps.push(DropStep::Parts { ty: g, lay, p }); }
            self.emit_drop_sequence(&steps, false)?;
            self.b.ret(&[]);
            return Ok(());
        }

        let mut steps = shim_scratch::<DropStep>(2, self.subst.scratch);
        if let Some(item) = drop_fn {
            let args = self
                .subst
                .ground
                .intern_list(&[g])
                .map_err(BuildError::Erasure)?;
            let may_unwind = self.adts.nounwind(item) != Some(true);
            with alloc = self.subst.scratch {
                steps.push(DropStep::DropImpl {
                    instance: Instance { item, args },
                    p,
                    meta: None,
                    may_unwind,
                });
            }
        }
        with alloc = self.subst.scratch { steps.push(DropStep::Parts { ty: g, lay, p }); }
        self.emit_drop_sequence(&steps, false)?;
        self.b.ret(&[]);
        Ok(())
    }

    fn run_closure_shim(&mut self, closure_ty: PTy, which: FnTrait) -> Result<(), BuildError> {
        let PNode::Closure { owner, ordinal, args } = self.node(closure_ty)? else {
            return Err(self.malformed("a closure shim asked of a non-closure type"));
        };
        let facts = self.adts.facts();
        let c = facts
            .closure(owner, ordinal)
            .ok_or(BuildError::ClosureOwnerUnchecked { owner, ordinal })?;
        if which <= c.kind {
            return Err(BuildError::UnsupportedSig {
                what: "a closure shim whose requested trait is not weaker than its closure's trait",
            });
        }
        let mut owner_args = scratch_vec(CapVec::<PTy>::new(), self.subst.scratch);
        with alloc = self.subst.scratch {
            owner_args.extend_from_slice(
                self.subst
                    .ground
                    .view()
                    .list(args)
                    .map_err(BuildError::Erasure)?,
            );
        }
        let sig_ty =
            ground(c.types, c.sig, &owner_args, self.subst.ground, self.subst.scratch, facts)?;
        let PNode::FnPtr(fl, _) = self.node(sig_ty)? else {
            return Err(self.malformed("a closure's signature is not a fn pointer"));
        };
        let mut all_sig = scratch_vec(CapVec::<PTy>::new(), self.subst.scratch);
        with alloc = self.subst.scratch {
            all_sig.extend_from_slice(
                self.subst
                    .ground
                    .view()
                    .list(fl)
                    .map_err(BuildError::Erasure)?,
            );
        }
        let (&output, inputs) = all_sig
            .split_last()
            .ok_or(self.malformed("a closure's signature without its output"))?;
        let args_tuple = {
            let l = self
                .subst
                .ground
                .intern_list(inputs)
                .map_err(BuildError::Erasure)?;
            self.subst
                .ground
                .intern(PNode::Tuple(l))
                .map_err(BuildError::Erasure)?
        };
        let target_kind = c.kind;
        let target_item = self
            .adts
            .fn_trait_method(target_kind)
            .ok_or(self.malformed("closure shim without target `Fn*` lang trait method"))?;
        let target_args = self
            .subst
            .ground
            .intern_list(&[closure_ty, args_tuple])
            .map_err(BuildError::Erasure)?;
        let target_inst = Instance { item: target_item, args: target_args };

        let env_lay = self.layout(closure_ty)?;
        let ptr_ty = self
            .subst
            .ground
            .intern(PNode::Ref(Mutbl::Not, closure_ty))
            .map_err(BuildError::Erasure)?;
        let ptr_lay = self.layout(ptr_ty)?;
        let ptr_pass = self.pass_of(ptr_ty)?;
        let self_lay = match which {
            FnTrait::Fn | FnTrait::FnMut => ptr_lay,
            FnTrait::FnOnce => env_lay,
        };
        let self_pass = match which {
            FnTrait::Fn | FnTrait::FnMut => ptr_pass,
            FnTrait::FnOnce => self.pass_of(closure_ty)?,
        };

        let mut in_lays = shim_scratch::<LayoutId>(inputs.len(), self.subst.scratch);
        let mut in_passes = shim_scratch::<Pass>(inputs.len(), self.subst.scratch);
        let mut sig_passes = shim_scratch::<Pass>(inputs.len() + 1, self.subst.scratch);
        with alloc = self.subst.scratch { sig_passes.push(self_pass); }
        for &gi in inputs {
            let l = self.layout(gi)?;
            let p = self.pass_of(gi)?;
            with alloc = self.subst.scratch {
                in_lays.push(l);
                in_passes.push(p);
                sig_passes.push(p);
            }
        }
        let ret_lay = self.layout(output)?;
        let ret_pass = self.pass_of(output)?;
        let vals = self.begin_signature(&sig_passes, ret_pass);
        let mut next = vals.0.iter().copied();
        let sret = if matches!(ret_pass, Pass::Ref | Pass::Memory { .. }) {
            Some(next.next().ok_or(self.malformed("a closure shim missing its sret pointer"))?)
        } else {
            None
        };
        let me = self.take_param(self_lay, self_pass, &mut next)?;
        let mut arg_vals = shim_scratch::<V>(inputs.len() + 1, self.subst.scratch);
        let mut arg_lays = shim_scratch::<LayoutId>(inputs.len() + 1, self.subst.scratch);
        let mut arg_passes = shim_scratch::<Pass>(inputs.len() + 1, self.subst.scratch);

        // If `which == FnOnce`, we own the closure environment and must drop it after calling
        // the `Fn`/`FnMut` body (and on unwind).
        let owned_env_ptr = match which {
            FnTrait::Fn | FnTrait::FnMut => {
                with alloc = self.subst.scratch { arg_vals.push(me); }
                None
            }
            FnTrait::FnOnce => {
                let (ptr, off) = self.in_memory(me, env_lay)?;
                let addr = self.offset_addr(ptr, off);
                with alloc = self.subst.scratch { arg_vals.push(V::One(addr)); }
                Some(addr)
            }
        };
        with alloc = self.subst.scratch {
            arg_lays.push(ptr_lay);
            arg_passes.push(ptr_pass);
        }
        for (&l, &p) in in_lays.iter().zip(in_passes.iter()) {
            with alloc = self.subst.scratch {
                arg_vals.push(self.take_param(l, p, &mut next)?);
                arg_lays.push(l);
                arg_passes.push(p);
            }
        }

        let target_ref = self.func_ref(target_inst)?;
        let env_needs_drop = owned_env_ptr.is_some() && self.needs_drop_of(closure_ty)?;
        let result = if env_needs_drop && self.panic == Panic::Unwind {
            // Invoke target so the owned closure environment is dropped even if the body unwinds.
            let mut c_passes = shim_scratch::<Pass>(arg_passes.len(), self.subst.scratch);
            let mut c_values = shim_scratch::<Value>(arg_passes.len() + 1, self.subst.scratch);
            let sret_slot = match ret_pass {
                Pass::Ref | Pass::Memory { .. } => {
                    let p = match sret {
                        Some(p) => p,
                        None => {
                            let s = self.new_slot(ret_lay, SlotKind::Temp)?;
                            self.b.slot_addr(s)
                        }
                    };
                    with alloc = self.subst.scratch { c_values.push(p); }
                    Some(p)
                }
                Pass::Ignore | Pass::Scalar { .. } | Pass::Wide { .. } | Pass::Words { .. } | Pass::Hfa { .. } => None,
            };
            for ((&v, &l), &p) in arg_vals.iter().zip(arg_lays.iter()).zip(arg_passes.iter()) {
                self.pass_arg(v, l, p, &mut c_values)?;
                with alloc = self.subst.scratch { c_passes.push(p); }
            }
            let (c_params, c_rets) = abi::sig_scratch(&c_passes, &[], ret_pass, self.subst.scratch);
            let c_sig = self.b.sig(Conv::C, Variadic::No, &c_params.0, &c_rets.0);
            let normal = self.b.create_block(BlockKind::Normal);
            let pad = self.b.create_block(BlockKind::Cleanup);
            let r = self.b.invoke(Flags::NONE, target_ref, c_sig, &c_values, normal, pad);
            self.b.begin(pad);
            let exn = self.b.param(Ty::PTR);
            if let Some(env_ptr) = owned_env_ptr {
                let _ = self.emit_drop_sized_call(closure_ty, env_ptr, 0, true)?;
            }
            self.b.resume(exn);
            self.b.begin(normal);
            self.unpack_call_result(r, ret_lay, ret_pass, sret_slot)?
        } else {
            self.call_value(
                ShimTarget::Direct(target_ref),
                &arg_vals,
                &arg_lays,
                &arg_passes,
                ret_lay,
                ret_pass,
                sret,
                None,
            )?
        };

        if let (true, Some(env_ptr)) = (env_needs_drop, owned_env_ptr) {
            if let Some(pad) = self.emit_drop_sized_call(closure_ty, env_ptr, 0, false)? {
                let after = self.b.create_block(BlockKind::Normal);
                self.b.jump((after, &[]));
                self.b.begin(pad);
                let exn = self.b.param(Ty::PTR);
                // The body returned successfully, but the shim has not transferred
                // ownership of its result to the caller yet.
                if self.needs_drop_of(output)? {
                    let (ptr, off) = self.in_memory(result, ret_lay)?;
                    let _ = self.emit_drop_sized_call(output, ptr, off, true)?;
                }
                self.b.resume(exn);
                self.b.begin(after);
            }
        }

        if matches!(self.node(output)?, PNode::Never) {
            self.trap(TrapKind::AfterDivergingCall)?;
        } else {
            self.ret_value(result, ret_lay, ret_pass, sret)?;
        }
        Ok(())
    }

    fn run_fn_shim(
        &mut self,
        callee: PTy,
        tuple: PTy,
        which: FnTrait,
        sig: Option<&FnSig<'_>>,
    ) -> Result<(), BuildError> {
        let PNode::Tuple(tl) = self.node(tuple)? else {
            return Err(self.malformed("a fn shim's arguments not a tuple"));
        };
        let mut inputs = scratch_vec(CapVec::<PTy>::new(), self.subst.scratch);
        with alloc = self.subst.scratch {
            inputs.extend_from_slice(
                self.subst
                    .ground
                    .view()
                    .list(tl)
                    .map_err(BuildError::Erasure)?,
            );
        }

        let node = self.node(callee)?;
        let (direct_inst, callee_abi, output) = if let PNode::FnDef(item, args) = node {
            let sig =
                sig.ok_or(self.malformed("a fn item shim built without its signature"))?;
            if sig.c_variadic {
                return Err(BuildError::UnsupportedSig {
                    what: "a variadic function item used as an Fn trait value",
                });
            }
            let slice = self
                .subst
                .ground
                .view()
                .list(args)
                .map_err(BuildError::Erasure)?;
            if slice != self.subst.args {
                return Err(
                    self.malformed("a fn item shim whose args do not match `subst.args`")
                );
            }
            if sig.call_inputs().count() != inputs.len() {
                return Err(
                    self.malformed("a fn item shim whose tuple and signature differ in length")
                );
            }
            let output = ground(
                sig.types,
                sig.output,
                self.subst.args,
                self.subst.ground,
                self.subst.scratch,
                self.adts.facts(),
            )?;
            let abi = self.adts.abi(item).ok_or(BuildError::NoAbi { item })?;
            (Some(Instance { item, args }), abi, output)
        } else if let PNode::FnPtr(fl, header) = node {
            if header.c_variadic {
                return Err(BuildError::UnsupportedSig {
                    what: "a variadic function pointer used as an Fn trait value",
                });
            }
            let all = self
                .subst
                .ground
                .view()
                .list(fl)
                .map_err(BuildError::Erasure)?;
            let (&output, ins) =
                all.split_last().ok_or(self.malformed("a fn pointer without its output"))?;
            if ins.len() != inputs.len() {
                return Err(self.malformed(
                    "a fn pointer shim whose tuple and signature differ in length",
                ));
            }
            let (abi, _) = Abi::from_typeck(header.abi)
                .ok_or(self.malformed("a fn pointer of unsupported ABI in fn shim"))?;
            (None, abi, output)
        } else {
            return Err(self.malformed("a fn shim asked of neither fn item nor fn pointer"));
        };
        if callee_abi == Abi::RustCall {
            return Err(self.malformed("a \"rust-call\" fn used as an `Fn*` value"));
        }

        let ptr_ty = self
            .subst
            .ground
            .intern(PNode::Ptr(Mutbl::Not, callee))
            .map_err(BuildError::Erasure)?;
        let self_ty = match which {
            FnTrait::Fn | FnTrait::FnMut => ptr_ty,
            FnTrait::FnOnce => callee,
        };
        let self_lay = self.layout(self_ty)?;
        let self_pass = self.pass_of(self_ty)?;

        let mut in_lays = shim_scratch::<LayoutId>(inputs.len(), self.subst.scratch);
        let mut shim_passes = shim_scratch::<Pass>(inputs.len() + 1, self.subst.scratch);
        with alloc = self.subst.scratch { shim_passes.push(self_pass); }
        for &gi in inputs.iter() {
            let l = self.layout(gi)?;
            let p = self.pass_of(gi)?;
            with alloc = self.subst.scratch {
                in_lays.push(l);
                shim_passes.push(p);
            }
        }
        let ret_lay = self.layout(output)?;
        let shim_ret_pass = self.pass_of(output)?;
        let vals = self.begin_signature(&shim_passes, shim_ret_pass);
        let mut next = vals.0.iter().copied();
        let sret = if matches!(shim_ret_pass, Pass::Ref | Pass::Memory { .. }) {
            Some(next.next().ok_or(self.malformed("a fn shim missing its sret pointer"))?)
        } else {
            None
        };
        let me = self.take_param(self_lay, self_pass, &mut next)?;
        let mut arg_vals = shim_scratch::<V>(inputs.len(), self.subst.scratch);
        let mut call_passes = shim_scratch::<Pass>(inputs.len(), self.subst.scratch);
        for ((&gi, &l), &sp) in inputs.iter().zip(in_lays.iter()).zip(shim_passes.iter().skip(1)) {
            with alloc = self.subst.scratch {
                arg_vals.push(self.take_param(l, sp, &mut next)?);
                call_passes.push(self.pass_of_abi(gi, callee_abi)?);
            }
        }
        let (target, loc) = match direct_inst {
            Some(inst) => {
                let loc = if sig.map_or(false, FnSig::tracks_caller)
                    || self.adts.using_caps(inst, self.subst.ground)?.tracks_caller()
                {
                    let name = match which {
                        FnTrait::Fn => "Fn::call",
                        FnTrait::FnMut => "FnMut::call_mut",
                        FnTrait::FnOnce => "FnOnce::call_once",
                    };
                    let site = self
                        .adts
                        .fn_trait_method(which)
                        .ok_or(BuildError::NoLangFn { expr: None, name })?;
                    Some(self.def_site_location(inst.item, site)?)
                } else {
                    None
                };
                (ShimTarget::Direct(self.func_ref(inst)?), loc)
            }
            None => {
                let fp = match which {
                    FnTrait::Fn | FnTrait::FnMut => {
                        let ptr = self.scalar(me)?;
                        self.b.load(Ty::PTR, Flags::NONE, ptr, 0, MemAttrs::aligned(self.prim_align(Prim::Ptr)?))
                    }
                    FnTrait::FnOnce => self.scalar(me)?,
                };
                (ShimTarget::Pointer(fp), None)
            }
        };
        let call_ret_pass = self.pass_of_abi(output, callee_abi)?;
        let reuse = if call_ret_pass == shim_ret_pass { sret } else { None };
        let res = self.call_value(
            target,
            &arg_vals,
            &in_lays,
            &call_passes,
            ret_lay,
            call_ret_pass,
            reuse,
            loc,
        )?;
        if matches!(self.node(output)?, PNode::Never) {
            self.trap(TrapKind::AfterDivergingCall)?;
        } else {
            self.ret_value(res, ret_lay, shim_ret_pass, sret)?;
        }
        Ok(())
    }

    fn run_ctor_fn(&mut self, variant: u32, sig: &FnSig<'_>) -> Result<(), BuildError> {
        let generics = sig
            .parent_count
            .checked_add(sig.own_count)
            .ok_or(self.malformed("a generic count past u32"))?;
        if usize::try_from(generics) != Ok(self.subst.args.len()) {
            return Err(self.malformed(
                "a ctor fn instance whose argument count is not its type's generic count",
            ));
        }
        let n = sig.inputs.len();
        let mut in_lays = shim_scratch::<LayoutId>(n, self.subst.scratch);
        let mut in_passes = shim_scratch::<Pass>(n, self.subst.scratch);
        for &t in sig.inputs.iter() {
            let g = ground(
                sig.types,
                t,
                self.subst.args,
                self.subst.ground,
                self.subst.scratch,
                self.adts.facts(),
            )?;
            let l = self.layout(g)?;
            let p = self.pass_of(g)?;
            with alloc = self.subst.scratch {
                in_lays.push(l);
                in_passes.push(p);
            }
        }
        let output = ground(
            sig.types,
            sig.output,
            self.subst.args,
            self.subst.ground,
            self.subst.scratch,
            self.adts.facts(),
        )?;
        let ret_lay = self.layout(output)?;
        let ret_pass = self.pass_of(output)?;
        let vals = self.begin_signature(&in_passes, ret_pass);
        let mut next = vals.0.iter().copied();
        let sret = if matches!(ret_pass, Pass::Ref | Pass::Memory { .. }) {
            Some(next.next().ok_or(self.malformed("a ctor fn missing its sret pointer"))?)
        } else {
            None
        };
        let mut fields = shim_scratch::<V>(n, self.subst.scratch);
        for (&l, &p) in in_lays.iter().zip(in_passes.iter()) {
            with alloc = self.subst.scratch { fields.push(self.take_param(l, p, &mut next)?); }
        }
        if self.layouts.get(ret_lay).is_zst() {
            self.b.ret(&[]);
            return Ok(());
        }
        let dst = match sret {
            Some(p) => p,
            None => {
                let slot = self.new_slot(ret_lay, SlotKind::Temp)?;
                self.b.slot_addr(slot)
            }
        };
        let vlay = match self.layouts.get(ret_lay).variants {
            Variants::Multiple { .. } => self
                .layouts
                .variant(ret_lay, variant)
                .ok_or(self.malformed("a variant past its enum"))?,
            Variants::Single { .. } => ret_lay,
        };
        if self.layouts.is_tbi_ptr_variant(ret_lay, variant) {
            let mut payloads =
                fields.iter().zip(in_lays.iter()).filter(|&(_, &l)| !self.layouts.get(l).is_zst());
            let (&payload, _) = payloads
                .next()
                .ok_or(self.malformed("a tagged-pointer constructor without a payload"))?;
            if payloads.next().is_some() {
                return Err(self.malformed("a tagged-pointer constructor with multiple payloads"));
            }
            self.store_tbi_payload(dst, variant, payload)?;
        } else {
            for (i, (&fv, &flay)) in fields.iter().zip(in_lays.iter()).enumerate() {
                let idx = u32::try_from(i).map_err(|_| self.malformed("a field index past u32"))?;
                let off = self
                    .layouts
                    .field_offset(vlay, idx)
                    .and_then(|o| i32::try_from(o).ok())
                    .ok_or(self.malformed("a ctor field offset past i32"))?;
                let align = self.field_alignment(ret_lay, off)?.min(self.layouts.get(flay).align);
                self.store_v_aligned(dst, off, flay, align, fv)?;
            }
            self.write_tag(ret_lay, variant, dst)?;
        }
        if sret.is_some() {
            self.b.ret(&[]);
        } else {
            let res = self.load_at(dst, 0, ret_lay)?;
            self.ret_value(res, ret_lay, ret_pass, None)?;
        }
        Ok(())
    }

    fn run_reify_shim(&mut self, callee: ItemKey, sig: &FnSig<'_>) -> Result<(), BuildError> {
        if sig.c_variadic {
            return Err(BuildError::UnsupportedSig {
                what: "a variadic function whose caller location needs reification",
            });
        }
        let generics = sig
            .parent_count
            .checked_add(sig.own_count)
            .ok_or(self.malformed("a generic count past u32"))?;
        if usize::try_from(generics) != Ok(self.subst.args.len()) {
            return Err(
                self.malformed("a reify shim whose argument count is not its fn's generic count")
            );
        }
        let abi = self.adts.abi(callee).ok_or(BuildError::NoAbi { item: callee })?;
        if abi == Abi::RustCall {
            return Err(self.malformed("a \"rust-call\" fn taken as a fn pointer"));
        }
        let n = sig.call_inputs().count();
        let mut in_lays = shim_scratch::<LayoutId>(n, self.subst.scratch);
        let mut in_passes = shim_scratch::<Pass>(n, self.subst.scratch);
        for t in sig.call_inputs() {
            let g = ground(
                sig.types,
                t,
                self.subst.args,
                self.subst.ground,
                self.subst.scratch,
                self.adts.facts(),
            )?;
            let l = self.layout(g)?;
            let p = self.pass_of_abi(g, abi)?;
            with alloc = self.subst.scratch {
                in_lays.push(l);
                in_passes.push(p);
            }
        }
        let output = ground(
            sig.types,
            sig.output,
            self.subst.args,
            self.subst.ground,
            self.subst.scratch,
            self.adts.facts(),
        )?;
        let ret_lay = self.layout(output)?;
        let ret_pass = self.pass_of_abi(output, abi)?;
        abi::check_c_hfa_args(&in_passes)
            .map_err(|why| BuildError::CAbi { item: Some(callee), why })?;
        let vals = self.begin_signature(&in_passes, ret_pass);
        let mut next = vals.0.iter().copied();
        let sret = if matches!(ret_pass, Pass::Ref | Pass::Memory { .. }) {
            Some(next.next().ok_or(self.malformed("a reify shim missing its sret pointer"))?)
        } else {
            None
        };
        let mut arg_vals = shim_scratch::<V>(n, self.subst.scratch);
        for (&l, &p) in in_lays.iter().zip(in_passes.iter()) {
            with alloc = self.subst.scratch { arg_vals.push(self.take_param(l, p, &mut next)?); }
        }
        let args = self
            .subst
            .ground
            .intern_list(self.subst.args)
            .map_err(BuildError::Erasure)?;
        let target_inst = Instance { item: callee, args };
        let loc = self.def_site_caller_arg(target_inst, callee, Some(sig))?;
        if loc.is_none() {
            return Err(BuildError::TrackCaller {
                expr: None,
                item: callee,
                why: "the reified function has no tracked caller",
                gap: None,
            });
        }
        let target_ref = self.func_ref(target_inst)?;
        let res = self.call_value(
            ShimTarget::Direct(target_ref),
            &arg_vals,
            &in_lays,
            &in_passes,
            ret_lay,
            ret_pass,
            sret,
            loc,
        )?;
        if matches!(self.node(output)?, PNode::Never) {
            self.trap(TrapKind::AfterDivergingCall)?;
        } else {
            self.ret_value(res, ret_lay, ret_pass, sret)?;
        }
        Ok(())
    }

    fn run_vtable_shim(
        &mut self,
        target: Instance,
        sig: Option<&FnSig<'_>>,
    ) -> Result<(), BuildError> {
        let is_fn_once = self.adts.fn_trait_method(FnTrait::FnOnce) == Some(target.item);
        let mut target_args = scratch_vec(CapVec::<PTy>::new(), self.subst.scratch);
        with alloc = self.subst.scratch {
            target_args.extend_from_slice(
                self.subst
                    .ground
                    .view()
                    .list(target.args)
                    .map_err(BuildError::Erasure)?,
            );
        }
        let builtin_fn_once = if let (true, &[callee_ty, tuple_ty]) = (is_fn_once, target_args.as_slice()) {
            matches!(self.node(callee_ty)?, PNode::Closure { .. } | PNode::FnDef(..) | PNode::FnPtr(..))
                .then_some((callee_ty, tuple_ty))
        } else {
            None
        };

        let mut arg_tys = scratch_vec(CapVec::<PTy>::new(), self.subst.scratch);
        let (self_ty, output, callee_abi, has_site) = if let Some((callee_ty, tuple_ty)) =
            builtin_fn_once
        {
            let PNode::Tuple(tl) = self.node(tuple_ty)? else {
                return Err(self.malformed("a `FnOnce` vtable shim's arguments not a tuple"));
            };
            with alloc = self.subst.scratch {
                arg_tys.extend_from_slice(
                    self.subst
                        .ground
                        .view()
                        .list(tl)
                        .map_err(BuildError::Erasure)?,
                );
            }
            let node = self.node(callee_ty)?;
            let output = if let PNode::Closure { owner, ordinal, args } = node {
                let facts = self.adts.facts();
                let c = facts
                    .closure(owner, ordinal)
                    .ok_or(self.malformed("a closure without facts in vtable shim"))?;
                let mut oa = scratch_vec(CapVec::<PTy>::new(), self.subst.scratch);
                with alloc = self.subst.scratch {
                    oa.extend_from_slice(
                        self.subst
                            .ground
                            .view()
                            .list(args)
                            .map_err(BuildError::Erasure)?,
                    );
                }
                let sig_ty =
                    ground(c.types, c.sig, &oa, self.subst.ground, self.subst.scratch, facts)?;
                let PNode::FnPtr(fl, _) = self.node(sig_ty)? else {
                    return Err(self.malformed("closure sig is not a fn ptr"));
                };
                *self
                    .subst
                    .ground
                    .view()
                    .list(fl)
                    .map_err(BuildError::Erasure)?
                    .last()
                    .ok_or(self.malformed("closure sig without output"))?
            } else if let PNode::FnDef(_, fn_args) = node {
                let sig =
                    sig.ok_or(self.malformed("a fn item vtable shim without its signature"))?;
                if self
                    .subst
                    .ground
                    .view()
                    .list(fn_args)
                    .map_err(BuildError::Erasure)?
                    != self.subst.args
                {
                    return Err(self.malformed("a fn item vtable shim with mismatched args"));
                }
                ground(
                    sig.types,
                    sig.output,
                    self.subst.args,
                    self.subst.ground,
                    self.subst.scratch,
                    self.adts.facts(),
                )?
            } else if let PNode::FnPtr(fl, _) = node {
                *self
                    .subst
                    .ground
                    .view()
                    .list(fl)
                    .map_err(BuildError::Erasure)?
                    .last()
                    .ok_or(self.malformed("fn ptr without output"))?
            } else {
                return Err(
                    self.malformed("unexpected receiver in built-in `FnOnce` vtable shim")
                );
            };
            (callee_ty, output, Abi::RustCall, false)
        } else {
            let sig = sig.ok_or(self.malformed("a vtable shim without its target's signature"))?;
            let abi = self.adts.abi(target.item).ok_or(BuildError::NoAbi { item: target.item })?;
            let mut inputs = sig.call_inputs();
            let first = inputs
                .next()
                .ok_or(self.malformed("a by-value vtable shim target without `self`"))?;
            let self_ty = ground(
                sig.types,
                first,
                self.subst.args,
                self.subst.ground,
                self.subst.scratch,
                self.adts.facts(),
            )?;
            let output = ground(
                sig.types,
                sig.output,
                self.subst.args,
                self.subst.ground,
                self.subst.scratch,
                self.adts.facts(),
            )?;
            for t in inputs {
                with alloc = self.subst.scratch { arg_tys.push(self.ground_sig(sig.types, t)?); }
            }
            if abi == Abi::RustCall {
                let tuple_ty = arg_tys.pop().ok_or(
                    self.malformed("a \"rust-call\" vtable shim target without its tuple"),
                )?;
                let PNode::Tuple(tl) = self.node(tuple_ty)? else {
                    return Err(self.malformed(
                        "a \"rust-call\" vtable shim target's last param is not a tuple",
                    ));
                };
                with alloc = self.subst.scratch {
                    arg_tys.extend_from_slice(
                        self.subst
                            .ground
                            .view()
                            .list(tl)
                            .map_err(BuildError::Erasure)?,
                    );
                }
            }
            (self_ty, output, abi, true)
        };

        let ptr_pass = Pass::Scalar { ty: Ty::PTR, ext: Ext::None, agg: false };
        let mut arg_lays = shim_scratch::<LayoutId>(arg_tys.len(), self.subst.scratch);
        let mut shim_passes = shim_scratch::<Pass>(1 + arg_tys.len(), self.subst.scratch);
        with alloc = self.subst.scratch { shim_passes.push(ptr_pass); }
        for &gi in arg_tys.iter() {
            let l = self.layout(gi)?;
            let p = self.pass_of_abi(gi, callee_abi)?;
            with alloc = self.subst.scratch {
                arg_lays.push(l);
                shim_passes.push(p);
            }
        }
        let ret_lay = self.layout(output)?;
        let ret_pass = self.pass_of_abi(output, callee_abi)?;
        abi::check_c_hfa_args(&shim_passes)
            .map_err(|why| BuildError::CAbi { item: Some(target.item), why })?;
        let vals = self.begin_signature(&shim_passes, ret_pass);
        let mut next = vals.0.iter().copied();
        let sret = if matches!(ret_pass, Pass::Ref | Pass::Memory { .. }) {
            Some(next.next().ok_or(self.malformed("a vtable shim missing its sret pointer"))?)
        } else {
            None
        };
        let data_ptr =
            next.next().ok_or(self.malformed("a vtable shim missing its data pointer"))?;
        let self_lay = self.layout(self_ty)?;
        let self_pass = self.pass_of_abi(self_ty, callee_abi)?;
        let self_val = self.load_at(data_ptr, 0, self_lay)?;

        let mut call_vals = shim_scratch::<V>(1 + arg_tys.len(), self.subst.scratch);
        let mut call_lays = shim_scratch::<LayoutId>(1 + arg_tys.len(), self.subst.scratch);
        let mut call_passes = shim_scratch::<Pass>(1 + arg_tys.len(), self.subst.scratch);
        with alloc = self.subst.scratch {
            call_vals.push(self_val);
            call_lays.push(self_lay);
            call_passes.push(self_pass);
        }
        for (&l, &p) in arg_lays.iter().zip(shim_passes.iter().skip(1)) {
            with alloc = self.subst.scratch {
                call_vals.push(self.take_param(l, p, &mut next)?);
                call_lays.push(l);
                call_passes.push(p);
            }
        }
        let loc = if has_site {
            self.def_site_caller_arg(target, target.item, sig)?
        } else {
            None
        };
        let target_ref = self.func_ref(target)?;
        let res = self.call_value(
            ShimTarget::Direct(target_ref),
            &call_vals,
            &call_lays,
            &call_passes,
            ret_lay,
            ret_pass,
            sret,
            loc,
        )?;
        if matches!(self.node(output)?, PNode::Never) {
            self.trap(TrapKind::AfterDivergingCall)?;
        } else {
            self.ret_value(res, ret_lay, ret_pass, sret)?;
        }
        Ok(())
    }

    /// Writes the enum/union tag of `variant` into `dst` (at offset 0) for layout `lay`.
    fn write_tag(&mut self, lay: LayoutId, variant: u32, dst: Value) -> Result<(), BuildError> {
        if let Some(tag) = self.layouts.tag_write(lay, variant) {
            let at = i32::try_from(tag.offset).map_err(|_| self.malformed("a tag past 2 GiB"))?;
            let ty = lir(tag.scalar.prim).0;
            let bits = if ty == Ty::PTR {
                crate::lower_lir::pointer_tag(&mut self.b, tag.value)
            } else {
                self.b.iconst(ty, tag.value)
            };
            // A niche can occupy a packed field at an unaligned offset.
            let align = self.prim_align(tag.scalar.prim)?.min(self.field_alignment(lay, at)?);
            self.b.store(Flags::NONE, bits, dst, at, MemAttrs::aligned(align));
        }
        Ok(())
    }

    fn load_tbi_payload(&mut self, ptr: Value, off: i32) -> V {
        let bits = self.b.load(Ty::I64, Flags::NONE, ptr, off, MemAttrs::aligned(3));
        V::One(strip_tbi_ptr(&mut self.b, bits))
    }

    fn store_tbi_payload(
        &mut self,
        ptr: Value,
        variant: u32,
        payload: V,
    ) -> Result<(), BuildError> {
        let payload = self.load_if_mem(payload)?;
        let payload = self.scalar(payload)?;
        let bits = pack_tbi_ptr(&mut self.b, payload, variant);
        self.b.store(Flags::NONE, bits, ptr, 0, MemAttrs::aligned(3));
        Ok(())
    }

    /// Calls `clone::<ft>(field_ptr)` and returns its result value, optionally returning a
    /// cleanup landing pad when `need_pad` is true under `Panic::Unwind` and `may_unwind`.
    fn call_clone_field(
        &mut self,
        clone: ItemKey,
        ft: PTy,
        field_ptr: Value,
        flay: LayoutId,
        fpass: Pass,
        sret_reuse: Option<Value>,
        need_pad: bool,
    ) -> Result<(V, Option<blaze_lir::Block>), BuildError> {
        let ptr_pass = Pass::Scalar { ty: Ty::PTR, ext: Ext::None, agg: false };
        let args = self
            .subst
            .ground
            .intern_list(&[ft])
            .map_err(BuildError::Erasure)?;
        let inst = Instance { item: clone, args };
        let loc = self.def_site_caller_arg(inst, clone, None)?;
        let target_ref = self.func_ref(inst)?;
        let may_unwind = self.adts.nounwind(clone) != Some(true);
        if !(need_pad && self.panic == Panic::Unwind && may_unwind) {
            let v = self.call_value(
                ShimTarget::Direct(target_ref),
                &[V::One(field_ptr)],
                &[flay],
                &[ptr_pass],
                flay,
                fpass,
                sret_reuse,
                loc,
            )?;
            return Ok((v, None));
        }
        let mut c_passes = shim_scratch::<Pass>(2, self.subst.scratch);
        let mut c_values = shim_scratch::<Value>(3, self.subst.scratch);
        let sret_slot = match fpass {
            Pass::Ref | Pass::Memory { .. } => {
                let p = match sret_reuse {
                    Some(p) => p,
                    None => {
                        let s = self.new_slot(flay, SlotKind::Temp)?;
                        self.b.slot_addr(s)
                    }
                };
                with alloc = self.subst.scratch { c_values.push(p); }
                Some(p)
            }
            Pass::Ignore | Pass::Scalar { .. } | Pass::Wide { .. } | Pass::Words { .. } | Pass::Hfa { .. } => None,
        };
        with alloc = self.subst.scratch {
            c_values.push(field_ptr);
            c_passes.push(ptr_pass);
        }
        if let Some(loc) = loc {
            with alloc = self.subst.scratch {
                c_values.push(loc);
                c_passes.push(ptr_pass);
            }
        }
        let (c_params, c_rets) = abi::sig_scratch(&c_passes, &[], fpass, self.subst.scratch);
        let c_sig = self.b.sig(Conv::C, Variadic::No, &c_params.0, &c_rets.0);
        let normal = self.b.create_block(BlockKind::Normal);
        let pad = self.b.create_block(BlockKind::Cleanup);
        let r = self.b.invoke(Flags::NONE, target_ref, c_sig, &c_values, normal, pad);
        self.b.begin(normal);
        let v = self.unpack_call_result(r, flay, fpass, sret_slot)?;
        Ok((v, Some(pad)))
    }

    /// Builtin `Clone::clone` for tuples, records, closures, structs, structural unions, fn items,
    /// and fn pointers (`subst.args = [Self]`), matching `blaze-build`'s `clone_fn.rs`.
    fn run_builtin_clone(&mut self, clone: ItemKey, copy: bool) -> Result<(), BuildError> {
        let &[me] = self.subst.args else {
            return Err(self.malformed("a builtin `clone` whose instance is not `[Self]`"));
        };
        let mut fields = scratch_vec(CapVec::<PTy>::new(), self.subst.scratch);
        let mut base = 0u64;
        let mut is_union = false;
        let node = self.node(me)?;
        let held = if let PNode::FnDef(..) | PNode::FnPtr(..) = node {
            None
        } else if let PNode::Tuple(l) | PNode::Record(_, l) = node {
            let slice = self
                .subst
                .ground
                .view()
                .list(l)
                .map_err(BuildError::Erasure)?;
            with alloc = self.subst.scratch { fields.extend_from_slice(slice); }
            Some(me)
        } else if let PNode::Union(l) = node {
            is_union = true;
            let slice = self
                .subst
                .ground
                .view()
                .list(l)
                .map_err(BuildError::Erasure)?;
            with alloc = self.subst.scratch { fields.extend_from_slice(slice); }
            if slice.is_empty() { None } else { Some(me) }
        } else if let PNode::Closure { owner, ordinal, args } = node {
            let facts = self.adts.facts();
            let c = facts
                .closure(owner, ordinal)
                .ok_or(self.malformed("a closure without facts in builtin `clone`"))?;
            let mut oa = scratch_vec(CapVec::<PTy>::new(), self.subst.scratch);
            with alloc = self.subst.scratch {
                oa.extend_from_slice(
                    self.subst
                        .ground
                        .view()
                        .list(args)
                        .map_err(BuildError::Erasure)?,
                );
            }
            let env =
                ground(c.types, c.env, &oa, self.subst.ground, self.subst.scratch, facts)?;
            let PNode::Tuple(el) = self.node(env)? else {
                return Err(self.malformed("a closure's environment that is not a tuple"));
            };
            let slice = self
                .subst
                .ground
                .view()
                .list(el)
                .map_err(BuildError::Erasure)?;
            with alloc = self.subst.scratch { fields.extend_from_slice(slice); }
            if !fields.is_empty() {
                let lc = self.layout(me)?;
                base = self.layouts.field_offset(lc, 0).ok_or(self.malformed(
                    "a closure type's layout without its one field, the environment",
                ))?;
            }
            Some(env)
        } else if let PNode::Adt(adt_key, adt_args) = node {
            let facts = self.adts.facts();
            let adt = facts
                .adt(adt_key)
                .ok_or(self.malformed("a builtin `clone` of an ADT without facts"))?;
            if adt.kind != AdtKind::Struct || adt.variants.len() != 1 {
                return Err(self.malformed("a builtin `clone` of an ADT that is not a struct"));
            }
            let mut argv = scratch_vec(CapVec::<PTy>::new(), self.subst.scratch);
            with alloc = self.subst.scratch {
                argv.extend_from_slice(
                    self.subst
                        .ground
                        .view()
                        .list(adt_args)
                        .map_err(BuildError::Erasure)?,
                );
            }
            for f in adt.fields.iter() {
                let g = ground(
                    adt.types,
                    f.ty,
                    &argv,
                    self.subst.ground,
                    self.subst.scratch,
                    facts,
                )?;
                with alloc = self.subst.scratch { fields.push(g); }
            }
            if fields.is_empty() { None } else { Some(me) }
        } else {
            return Err(self.malformed(
                "a builtin `clone` of a type whose `Clone` the language does not give",
            ));
        };
        let copy = copy || held.is_none();
        let me_lay = self.layout(me)?;
        let ret_pass = self.pass_of(me)?;
        let ptr_pass = Pass::Scalar { ty: Ty::PTR, ext: Ext::None, agg: false };
        let vals = self.begin_signature(&[ptr_pass], ret_pass);
        let mut next = vals.0.iter().copied();
        let sret = if matches!(ret_pass, Pass::Ref | Pass::Memory { .. }) {
            Some(next.next().ok_or(self.malformed("a builtin `clone` missing its sret pointer"))?)
        } else {
            None
        };
        let at =
            next.next().ok_or(self.malformed("a builtin `clone` missing its `&self` pointer"))?;

        if copy {
            let v = self.load_at(at, 0, me_lay)?;
            return self.ret_value(v, me_lay, ret_pass, sret);
        }

        if is_union {
            if let &[only] = fields.as_slice() {
                let (v, _) =
                    self.call_clone_field(clone, only, at, me_lay, ret_pass, sret, false)?;
                return self.ret_value(v, me_lay, ret_pass, sret);
            }
            // Even a zero-sized member can have an observable Clone implementation.
            // Only a union with no possible value can skip the call.
            if self.layouts.get(me_lay).uninhabited {
                return self.trap(TrapKind::NeverValue);
            }
            let dst = match sret {
                Some(p) => p,
                None => {
                    let slot = self.new_slot(me_lay, SlotKind::Temp)?;
                    self.b.slot_addr(slot)
                }
            };
            match self.layouts.get(me_lay).variants {
                Variants::Single { index } => {
                    let idx = usize::try_from(index)
                        .map_err(|_| self.malformed("a union variant past usize"))?;
                    if let Some(&ft) = fields.get(idx) {
                        let off = self
                            .layouts
                            .field_offset(me_lay, 0)
                            .and_then(|o| i32::try_from(o).ok())
                            .ok_or(self.malformed("a union field offset past i32"))?;
                        let flay = self.layout(ft)?;
                        let fpass = self.pass_of(ft)?;
                        let field_ptr = self.offset_addr(at, off);
                        let dst_field = self.offset_addr(dst, off);
                        let reuse =
                            matches!(fpass, Pass::Ref | Pass::Memory { .. }).then_some(dst_field);
                        let (cloned, _) =
                            self.call_clone_field(clone, ft, field_ptr, flay, fpass, reuse, false)?;
                        if reuse.is_none() {
                            self.store_v(dst, off, flay, cloned)?;
                        }
                    }
                    if sret.is_some() {
                        self.b.ret(&[]);
                    } else {
                        let res = self.load_at(dst, 0, me_lay)?;
                        self.ret_value(res, me_lay, ret_pass, None)?;
                    }
                    return Ok(());
                }
                Variants::Multiple { tag, count, .. } => {
                    let rty = match lir(tag.prim).0 {
                        Ty::I128 => Ty::I128,
                        _ => Ty::I64,
                    };
                    let dmask = mask(rty.bits(self.b.ptr_bits()));
                    let discr =
                        read_discriminant(&mut self.b, &self.layouts, me_lay, Some((at, 0)), rty)
                            .ok_or(self.malformed(
                            "a structural union without a readable discriminant in `clone`",
                        ))?;
                    let join = self.b.create_block(BlockKind::Normal);
                    let none = self.b.create_block(BlockKind::Cold);
                    let cap = usize::try_from(count)
                        .map_err(|_| self.malformed("too many union variants"))?;
                    if cap != fields.len() {
                        return Err(self.malformed("a union layout with a mismatched member count"));
                    }
                    let mut arms = shim_scratch::<(u128, u32, blaze_lir::Block)>(fields.len(), self.subst.scratch);
                    for v in 0..count {
                        let d = self.discriminant_bits(me_lay, v, dmask)?;
                        let blk = self.b.create_block(BlockKind::Normal);
                        with alloc = self.subst.scratch { arms.push((d, v, blk)); }
                    }
                    let mut cases = shim_scratch::<(u128, (blaze_lir::Block, &[Value]))>(arms.len(), self.subst.scratch);
                    for &(d, _, blk) in arms.iter() {
                        with alloc = self.subst.scratch { cases.push((d, (blk, &[]))); }
                    }
                    self.b.switch(discr, (none, &[]), &cases);
                    self.b.begin(none);
                    self.trap(TrapKind::Discriminant)?;
                    for &(_, v, blk) in arms.iter() {
                        self.b.begin(blk);
                        let Some(vlay) = self.layouts.variant(me_lay, v) else {
                            self.trap(TrapKind::Discriminant)?;
                            continue;
                        };
                        let v_idx = usize::try_from(v)
                            .map_err(|_| self.malformed("a union variant past usize"))?;
                        let &ft = fields
                            .get(v_idx)
                            .ok_or(self.malformed("a union variant past its members"))?;
                        let off = self
                            .layouts
                            .field_offset(vlay, 0)
                            .and_then(|o| i32::try_from(o).ok())
                            .ok_or(self.malformed("a union field offset past i32"))?;
                        let flay = self.layout(ft)?;
                        let fpass = self.pass_of(ft)?;
                        let field_ptr = self.offset_addr(at, off);
                        let dst_field = self.offset_addr(dst, off);
                        let reuse =
                            matches!(fpass, Pass::Ref | Pass::Memory { .. }).then_some(dst_field);
                        let (cloned, _) =
                            self.call_clone_field(clone, ft, field_ptr, flay, fpass, reuse, false)?;
                        if reuse.is_none() {
                            self.store_v(dst, off, flay, cloned)?;
                        }
                        self.write_tag(me_lay, v, dst)?;
                        self.b.jump((join, &[]));
                    }
                    self.b.begin(join);
                    if sret.is_some() {
                        self.b.ret(&[]);
                    } else {
                        let res = self.load_at(dst, 0, me_lay)?;
                        self.ret_value(res, me_lay, ret_pass, None)?;
                    }
                    return Ok(());
                }
            }
        }

        // Field-by-field clone for tuple / record / closure / struct, with reverse-order unwind
        // cleanup of already-cloned fields if a later field's `Clone::clone` panics.
        let held_ty = held.ok_or(self.malformed("non-copy builtin `clone` without held type"))?;
        let held_lay = self.layout(held_ty)?;
        let dst = match sret {
            Some(p) => p,
            None => {
                let slot = self.new_slot(me_lay, SlotKind::Temp)?;
                self.b.slot_addr(slot)
            }
        };
        let mut drops = scratch_vec(CapVec::new(), self.subst.scratch);
        let mut pads = scratch_vec(CapVec::<(usize, blaze_lir::Block)>::new(), self.subst.scratch);
        for (j, &ft) in fields.iter().enumerate() {
            let idx = u32::try_from(j).map_err(|_| self.malformed("a field index past u32"))?;
            let foff = self
                .layouts
                .field_offset(held_lay, idx)
                .ok_or(self.malformed("a field offset past its layout in builtin `clone`"))?;
            let off = base
                .checked_add(foff)
                .and_then(|o| i32::try_from(o).ok())
                .ok_or(self.malformed("a field offset past i32 in builtin `clone`"))?;
            let flay = self.layout(ft)?;
            self.check_field_alignment(me_lay, off, ft)?;
            let fpass = self.pass_of(ft)?;
            let field_ptr = self.offset_addr(at, off);
            let dst_field = self.offset_addr(dst, off);
            let reuse = matches!(fpass, Pass::Ref | Pass::Memory { .. }).then_some(dst_field);
            let (cloned, pad) =
                self.call_clone_field(clone, ft, field_ptr, flay, fpass, reuse, !drops.is_empty())?;
            if let Some(pad) = pad {
                with alloc = self.subst.scratch { pads.push((drops.len(), pad)); }
            }
            if reuse.is_none() {
                self.store_v(dst, off, flay, cloned)?;
            }
            if self.needs_drop_of(ft)? {
                with alloc = self.subst.scratch { drops.push(DropStep::DropSized { ty: ft, p: dst, off }); }
            }
        }
        self.emit_cleanup_ladder(&pads, |i| drops.get(i).copied())?;
        if sret.is_some() {
            self.b.ret(&[]);
        } else if self.layouts.get(me_lay).is_zst() {
            self.b.ret(&[]);
        } else {
            let res = self.load_at(dst, 0, me_lay)?;
            self.ret_value(res, me_lay, ret_pass, None)?;
        }
        Ok(())
    }

    /// Builtin `From::from(v: Src) -> Dst` for structural error unions (`subst.args = [Dst, Src]`),
    /// where `Src` is a strict member or strict sub-union of `Dst`.
    fn run_builtin_from(&mut self) -> Result<(), BuildError> {
        let &[dst, src] = self.subst.args else {
            return Err(self.malformed("a builtin `from` whose instance is not `[Self, T]`"));
        };
        let PNode::Union(dst_l_list) = self.node(dst)? else {
            return Err(self.malformed("a builtin `from` whose `Self` is not a structural union"));
        };
        let mut dst_members = scratch_vec(CapVec::<PTy>::new(), self.subst.scratch);
        with alloc = self.subst.scratch {
            dst_members.extend_from_slice(
                self.subst
                    .ground
                    .view()
                    .list(dst_l_list)
                    .map_err(BuildError::Erasure)?,
            );
        }

        let dst_lay = self.layout(dst)?;
        let ret_pass = self.pass_of(dst)?;
        let src_lay = self.layout(src)?;
        let src_pass = self.pass_of(src)?;
        let vals = self.begin_signature(&[src_pass], ret_pass);
        let mut next = vals.0.iter().copied();
        let sret = if matches!(ret_pass, Pass::Ref | Pass::Memory { .. }) {
            Some(next.next().ok_or(self.malformed("a builtin `from` missing its sret pointer"))?)
        } else {
            None
        };
        let v = self.take_param(src_lay, src_pass, &mut next)?;

        let mut inject_member: Option<u32> = None;
        let mut src_members = scratch_vec(CapVec::<PTy>::new(), self.subst.scratch);
        let node = self.node(src)?;
        if let PNode::Union(src_l_list) = node {
            with alloc = self.subst.scratch {
                src_members.extend_from_slice(
                    self.subst
                        .ground
                        .view()
                        .list(src_l_list)
                        .map_err(BuildError::Erasure)?,
                );
            }
            if let [only] = src_members.as_slice() {
                let j = dst_members
                    .iter()
                    .position(|dm| dm == only)
                    .ok_or(self.malformed("a builtin `from` missing a source union member"))?;
                inject_member = Some(
                    u32::try_from(j)
                        .map_err(|_| self.malformed("a union variant index past u32"))?,
                );
            }
        } else {
            let j = dst_members
                .iter()
                .position(|&dm| dm == src)
                .ok_or(self.malformed("a builtin `from` missing a source member"))?;
            inject_member = Some(
                u32::try_from(j)
                    .map_err(|_| self.malformed("a union variant index past u32"))?,
            );
        }

        if let Some(variant) = inject_member {
            if dst_members.len() == 1 {
                if variant != 0 {
                    return Err(
                        self.malformed("a single-member union injection at a non-zero variant")
                    );
                }
                return self.ret_value(v, dst_lay, ret_pass, sret);
            }
            if self.layouts.get(dst_lay).is_zst() {
                return self.ret_value(V::None, dst_lay, ret_pass, sret);
            }
            let dst_ptr = match sret {
                Some(p) => p,
                None => {
                    let slot = self.new_slot(dst_lay, SlotKind::Temp)?;
                    self.b.slot_addr(slot)
                }
            };
            let vlay = match self.layouts.get(dst_lay).variants {
                Variants::Multiple { .. } => self
                    .layouts
                    .variant(dst_lay, variant)
                    .ok_or(self.malformed("a union variant past its layout"))?,
                Variants::Single { .. } => dst_lay,
            };
            let foff = self
                .layouts
                .field_offset(vlay, 0)
                .and_then(|o| i32::try_from(o).ok())
                .ok_or(self.malformed("a union variant field offset past i32"))?;
            self.write_tag(dst_lay, variant, dst_ptr)?;
            self.store_v(dst_ptr, foff, src_lay, v)?;
            if sret.is_some() {
                self.b.ret(&[]);
            } else {
                let res = self.load_at(dst_ptr, 0, dst_lay)?;
                self.ret_value(res, dst_lay, ret_pass, None)?;
            }
            return Ok(());
        }

        // Multi-member source sub-union -> destination super-union remapping.
        let tags = union_remap(&src_members, &dst_members, self.subst.scratch)?;
        if self.layouts.get(dst_lay).is_zst() {
            return self.ret_value(V::None, dst_lay, ret_pass, sret);
        }
        let (src_ptr, src_off) = self.in_memory(v, src_lay)?;
        let dst_ptr = match sret {
            Some(p) => p,
            None => {
                let slot = self.new_slot(dst_lay, SlotKind::Temp)?;
                self.b.slot_addr(slot)
            }
        };
        let copy_member =
            |cx: &mut Self, i: u32, j: u32, member_ty: PTy| -> Result<(), BuildError> {
                let svlay = match cx.layouts.get(src_lay).variants {
                    Variants::Multiple { .. } => cx
                        .layouts
                        .variant(src_lay, i)
                        .ok_or(cx.malformed("a source union variant past its layout"))?,
                    Variants::Single { .. } => src_lay,
                };
                let dvlay = match cx.layouts.get(dst_lay).variants {
                    Variants::Multiple { .. } => cx
                        .layouts
                        .variant(dst_lay, j)
                        .ok_or(cx.malformed("a dest union variant past its layout"))?,
                    Variants::Single { .. } => dst_lay,
                };
                let soff = cx
                    .layouts
                    .field_offset(svlay, 0)
                    .and_then(|o| i32::try_from(o).ok())
                    .ok_or(cx.malformed("a source union field offset past i32"))?;
                let doff = cx
                    .layouts
                    .field_offset(dvlay, 0)
                    .and_then(|o| i32::try_from(o).ok())
                    .ok_or(cx.malformed("a dest union field offset past i32"))?;
                let mlay = cx.layout(member_ty)?;
                cx.write_tag(dst_lay, j, dst_ptr)?;
                let off = src_off.checked_add(soff).ok_or(cx.malformed("a source union field address past i32"))?;
                let pv = cx.load_at(src_ptr, off, mlay)?;
                cx.store_v(dst_ptr, doff, mlay, pv)
            };
        match self.layouts.get(src_lay).variants {
            Variants::Single { index } => {
                let idx = usize::try_from(index)
                    .map_err(|_| self.malformed("a source union variant past usize"))?;
                let &sm = src_members.get(idx).ok_or(self.malformed("a source union variant past its members"))?;
                let &tag = tags.0.get(idx).ok_or(self.malformed("a source union variant past its remap"))?;
                copy_member(self, index, tag, sm)?;
            }
            Variants::Multiple { tag, .. } => {
                let rty = match lir(tag.prim).0 {
                    Ty::I128 => Ty::I128,
                    _ => Ty::I64,
                };
                let dmask = mask(rty.bits(self.b.ptr_bits()));
                let discr = read_discriminant(
                    &mut self.b,
                    &self.layouts,
                    src_lay,
                    Some((src_ptr, src_off)),
                    rty,
                )
                .ok_or(
                    self.malformed("a source union without a readable discriminant in `from`"),
                )?;
                let join = self.b.create_block(BlockKind::Normal);
                let none = self.b.create_block(BlockKind::Cold);
                let mut arms = shim_scratch::<(u128, blaze_lir::Block, u32, u32, PTy)>(src_members.len(), self.subst.scratch);
                for (i_idx, (&sm, &j)) in src_members.iter().zip(tags.0.iter()).enumerate() {
                    let i = u32::try_from(i_idx)
                        .map_err(|_| self.malformed("a union variant index past u32"))?;
                    let d = self.discriminant_bits(src_lay, i, dmask)?;
                    let blk = self.b.create_block(BlockKind::Normal);
                    with alloc = self.subst.scratch { arms.push((d, blk, i, j, sm)); }
                }
                let mut cases = shim_scratch::<(u128, (blaze_lir::Block, &[Value]))>(arms.len(), self.subst.scratch);
                for &(d, blk, ..) in arms.iter() {
                    with alloc = self.subst.scratch { cases.push((d, (blk, &[]))); }
                }
                self.b.switch(discr, (none, &[]), &cases);
                self.b.begin(none);
                self.trap(TrapKind::Discriminant)?;
                for &(_, blk, i, j, sm) in arms.iter() {
                    self.b.begin(blk);
                    copy_member(self, i, j, sm)?;
                    self.b.jump((join, &[]));
                }
                self.b.begin(join);
            }
        }
        if sret.is_some() {
            self.b.ret(&[]);
        } else {
            let res = self.load_at(dst_ptr, 0, dst_lay)?;
            self.ret_value(res, dst_lay, ret_pass, None)?;
        }
        Ok(())
    }

    /// `#[test]` `Termination::report` C `main` wrapper (`extern "C" fn(i32, *const *const c_char) -> i32`):
    /// ignores `argc`/`argv`, calls `test()`, passes its result to `<R as Termination>::report`,
    /// and returns the resulting `ExitCode` byte zero-extended to `i32`.
    fn run_test_report_shim(
        &mut self,
        test: ItemKey,
        test_sig: &FnSig<'_>,
        report_fn: ItemKey,
        report_sig: &FnSig<'_>,
    ) -> Result<(), BuildError> {
        let generics = test_sig
            .parent_count
            .checked_add(test_sig.own_count)
            .ok_or(self.malformed("a generic count past u32"))?;
        if generics != 0 || !self.subst.args.is_empty() {
            return Err(self.malformed("a test report shim whose test fn has generic parameters"));
        }
        if test_sig.call_inputs().next().is_some() {
            return Err(self.malformed("a test report shim whose test fn takes parameters"));
        }
        let test_abi = self.adts.abi(test).ok_or(BuildError::NoAbi { item: test })?;
        let output = ground(
            test_sig.types,
            test_sig.output,
            &[],
            self.subst.ground,
            self.subst.scratch,
            self.adts.facts(),
        )?;
        let output_lay = self.layout(output)?;
        let output_pass = self.pass_of_abi(output, test_abi)?;

        let own_sig = self.b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I32), Param::of(Ty::PTR)],
            &[Param::of(Ty::I32)],
        );
        self.b.set_signature(own_sig);
        let entry = self.b.create_block(BlockKind::Normal);
        self.b.begin(entry);
        let _argc = self.b.param(Ty::I32);
        let _argv = self.b.param(Ty::PTR);

        let test_inst = Instance { item: test, args: List::EMPTY };
        let test_loc = self.def_site_caller_arg(test_inst, test, Some(test_sig))?;
        let test_ref = self.func_ref(test_inst)?;
        let r_val = self.call_value(
            ShimTarget::Direct(test_ref),
            &[],
            &[],
            &[],
            output_lay,
            output_pass,
            None,
            test_loc,
        )?;
        if matches!(self.node(output)?, PNode::Never) {
            self.trap(TrapKind::AfterDivergingCall)?;
            return Ok(());
        }

        let report_abi = self.adts.abi(report_fn).ok_or(BuildError::NoAbi { item: report_fn })?;
        let report_self_pass = self.pass_of_abi(output, report_abi)?;
        let exit_ty = ground(
            report_sig.types,
            report_sig.output,
            &[output],
            self.subst.ground,
            self.subst.scratch,
            self.adts.facts(),
        )?;
        let exit_lay = self.layout(exit_ty)?;
        let exit_pass = self.pass_of_abi(exit_ty, report_abi)?;

        let report_args = self
            .subst
            .ground
            .intern_list(&[output])
            .map_err(BuildError::Erasure)?;
        let report_inst = Instance { item: report_fn, args: report_args };
        let report_loc = self.def_site_caller_arg(report_inst, report_fn, Some(report_sig))?;
        let report_ref = self.func_ref(report_inst)?;
        let exit_val = self.call_value(
            ShimTarget::Direct(report_ref),
            &[r_val],
            &[output_lay],
            &[report_self_pass],
            exit_lay,
            exit_pass,
            None,
            report_loc,
        )?;
        if matches!(self.node(exit_ty)?, PNode::Never) {
            self.trap(TrapKind::AfterDivergingCall)?;
            return Ok(());
        }

        let exit_size = self.layouts.get(exit_lay).size;
        let status = match exit_val {
            V::None => return Err(BuildError::UnsupportedSig { what: "a `Termination::report` return type with no status byte" }),
            V::One(v) => match self.b.ty(v) {
                Ty::I1 | Ty::I8 => self.b.convert(Op::Zext, Flags::NONE, Ty::I32, v),
                Ty::I32 => v,
                _ => return Err(self.malformed("a `Termination::report` return type that is neither `ExitCode`, `u8`, nor `i32`")),
            },
            V::Mem { ptr, off, .. } => match exit_size {
                1 => {
                    let byte = self.b.load(Ty::I8, Flags::NONE, ptr, off, MemAttrs::aligned(0));
                    self.b.convert(Op::Zext, Flags::NONE, Ty::I32, byte)
                }
                4 => self.b.load(Ty::I32, Flags::NONE, ptr, off, MemAttrs::aligned(2)),
                _ => return Err(self.malformed("a `Termination::report` return type whose size is neither 1 nor 4 bytes")),
            },
            V::Two(..) => return Err(self.malformed("a `Termination::report` return type that is a scalar pair")),
        };
        self.b.ret(&[status]);
        Ok(())
    }

    fn run_builtin_fn_ptr(&mut self, sig: &FnSig<'_>) -> Result<(), BuildError> {
        let &[this] = self.subst.args else {
            return Err(self.malformed("a builtin `FnPtr` method whose instance is not [Self]"));
        };
        if !matches!(self.node(this)?, PNode::FnPtr(..)) {
            return Err(self.malformed("a builtin `FnPtr` method whose Self is not a fn pointer"));
        }
        let &[input] = sig.inputs else {
            return Err(self.malformed("a builtin `FnPtr` method without one parameter"));
        };
        let g_in = self.ground_sig(sig.types, input)?;
        let g_out = self.ground_sig(sig.types, sig.output)?;
        let in_lay = self.layout(g_in)?;
        let out_lay = self.layout(g_out)?;
        let p_in = self.pass_of(g_in)?;
        let p_out = self.pass_of(g_out)?;
        let registers = self.begin_signature(&[p_in], p_out);
        let mut params = registers.0.iter().copied();
        let sret = if matches!(p_out, Pass::Ref | Pass::Memory { .. }) {
            Some(
                params
                    .next()
                    .ok_or(self.malformed("a builtin `FnPtr` method missing its result pointer"))?,
            )
        } else {
            None
        };
        let input = self.take_param(in_lay, p_in, &mut params)?;
        let ptr = match input {
            V::One(ptr) if self.b.ty(ptr) == Ty::PTR => ptr,
            V::Mem { ptr, off, .. } if self.layouts.get(in_lay).size == u64::from(self.layouts.ptr_bytes()) => self.b.load(
                Ty::PTR,
                Flags::NONE,
                ptr,
                off,
                MemAttrs::aligned(self.layouts.get(in_lay).align.min(self.prim_align(Prim::Ptr)?)),
            ),
            V::One(_) | V::Mem { .. } | V::None | V::Two(..) => {
                return Err(BuildError::UnsupportedSig {
                    what: "a builtin `FnPtr` input that is not pointer-sized",
                });
            }
        };
        let out = *self.layouts.get(out_lay);
        let value = match out.scalar.map(|scalar| scalar.prim) {
            Some(Prim::Ptr) => V::One(ptr),
            Some(prim @ Prim::Int { .. }) => {
                let addr = self.b.convert(Op::Expose, Flags::NONE, self.b.usize_ty(), ptr);
                V::One(resize_in(&mut self.b, addr, lir(prim).0, false))
            }
            Some(Prim::F16 | Prim::F32 | Prim::F64 | Prim::F128) | None if out.size == u64::from(self.layouts.ptr_bytes()) => {
                let slot = self.new_slot(out_lay, SlotKind::Temp)?;
                let dst = self.b.slot_addr(slot);
                self.b.store(Flags::NONE, ptr, dst, 0, MemAttrs::aligned(out.align.min(self.prim_align(Prim::Ptr)?)));
                V::Mem { ptr: dst, off: 0, lay: out_lay }
            }
            Some(Prim::F16 | Prim::F32 | Prim::F64 | Prim::F128) | None => {
                return Err(BuildError::UnsupportedSig {
                    what: "a builtin `FnPtr` output that is not a pointer or integer",
                });
            }
        };
        self.ret_value(value, out_lay, p_out, sret)
    }

    fn ground_sig(&mut self, types: blaze_typeck::PTys<'_>, ty: PTy) -> Result<PTy, BuildError> {
        ground(types, ty, self.subst.args, self.subst.ground, self.subst.scratch, self.adts.facts())
    }

    fn begin_signature(&mut self, inputs: &[Pass], output: Pass) -> Guarded<'g, CapVec<Value>> {
        let (params, rets) = abi::sig_scratch(inputs, &[], output, self.subst.scratch);
        let signature = self.b.sig(Conv::C, Variadic::No, &params.0, &rets.0);
        self.b.set_signature(signature);
        let entry = self.b.create_block(BlockKind::Normal);
        self.b.begin(entry);
        with alloc = self.subst.scratch {
            let mut values = guard(CapVec::with_capacity(params.0.len()), self.subst.scratch);
            values.0.extend_from_iter(params.0.iter().map(|param| self.b.param(param.ty)));
            values
        }
    }
}

/// Builds `core::ptr::drop_in_place::<T>` for the single ground type in `subst.args[0]`,
/// directly from layout and `Adts` facts.
pub fn build_drop_glue<A: Allocator + Copy>(
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<Built<A>, BuildError> {
    if subst.args.len() != 1 {
        return Err(BuildError::Malformed {
            what: "`drop_in_place` requires exactly one type argument",
        });
    }
    let mut cx = ShimCx::new(subst, adts, alloc);
    cx.run_drop_glue()?;
    cx.finish()
}

/// Builds a thin entry shim calling closure `closure_ty` through weaker `FnTrait` `which`
/// (`Fn` -> `FnMut`/`FnOnce`, or `FnMut` -> `FnOnce`).
pub fn build_closure_shim<A: Allocator + Copy>(
    closure_ty: PTy,
    which: FnTrait,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<Built<A>, BuildError> {
    let mut cx = ShimCx::new(subst, adts, alloc);
    cx.run_closure_shim(closure_ty, which)?;
    cx.finish()
}

/// Builds the `Fn`/`FnMut`/`FnOnce` shim for a fn item (`FnDef`) or fn pointer (`FnPtr`)
/// called with argument tuple `tuple`.
pub fn build_fn_shim<A: Allocator + Copy>(
    callee: PTy,
    tuple: PTy,
    which: FnTrait,
    sig: Option<&FnSig<'_>>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<Built<A>, BuildError> {
    let mut cx = ShimCx::new(subst, adts, alloc);
    cx.run_fn_shim(callee, tuple, which, sig)?;
    cx.finish()
}

/// Builds the constructor function of tuple struct or tuple enum variant `variant`.
pub fn build_ctor_fn<A: Allocator + Copy>(
    _ctor: ItemKey,
    variant: u32,
    sig: &FnSig<'_>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<Built<A>, BuildError> {
    let mut cx = ShimCx::new(subst, adts, alloc);
    cx.run_ctor_fn(variant, sig)?;
    cx.finish()
}

/// Builds the plain fn-pointer `ReifyShim` for a `#[track_caller]` fn `callee`.
pub fn build_reify_shim<A: Allocator + Copy>(
    callee: ItemKey,
    sig: &FnSig<'_>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<Built<A>, BuildError> {
    let mut cx = ShimCx::new(subst, adts, alloc);
    cx.run_reify_shim(callee, sig)?;
    cx.finish()
}

/// Builds the by-value `self` `VTableShim` for `target`.
pub fn build_vtable_shim<A: Allocator + Copy>(
    target: Instance,
    sig: Option<&FnSig<'_>>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<Built<A>, BuildError> {
    let mut cx = ShimCx::new(subst, adts, alloc);
    cx.run_vtable_shim(target, sig)?;
    cx.finish()
}

/// Builds the language-provided `Clone::clone` shim for `Self` (`subst.args = [Self]`): a tuple,
/// record, closure, struct, structural union, fn item, or fn pointer.
pub fn build_builtin_clone<A: Allocator + Copy>(
    clone: ItemKey,
    copy: bool,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<Built<A>, BuildError> {
    let mut cx = ShimCx::new(subst, adts, alloc);
    cx.run_builtin_clone(clone, copy)?;
    cx.finish()
}

/// Builds the language-provided `From::from` shim for structural error unions
/// (`subst.args = [Dst, Src]`).
pub fn build_builtin_from<A: Allocator + Copy>(
    _from: ItemKey,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<Built<A>, BuildError> {
    let mut cx = ShimCx::new(subst, adts, alloc);
    cx.run_builtin_from()?;
    cx.finish()
}

/// Builds the `#[test]` `Termination::report` C `main` wrapper for monomorphic test fn `test`.
pub fn build_test_report_shim<A: Allocator + Copy>(
    test: ItemKey,
    test_sig: &FnSig<'_>,
    report_fn: ItemKey,
    report_sig: &FnSig<'_>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<Built<A>, BuildError> {
    let mut cx = ShimCx::new(subst, adts, alloc);
    cx.run_test_report_shim(test, test_sig, report_fn, report_sig)?;
    cx.finish()
}

/// Builds the `FnPtr` trait's address and pointer conversion methods.
pub fn build_builtin_fn_ptr<A: Allocator + Copy>(
    _method: ItemKey,
    sig: &FnSig<'_>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<Built<A>, BuildError> {
    let mut cx = ShimCx::new(subst, adts, alloc);
    cx.run_builtin_fn_ptr(sig)?;
    cx.finish()
}
